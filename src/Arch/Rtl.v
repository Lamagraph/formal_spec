(**
 * Rtl — the generic RTL primitive layer of the [Arch] layer.
 *
 * This is the **generic RTL primitive layer** of the [Arch] layer: the shared
 * building blocks (waveforms, registers, the one sequential lifting, FSM
 * primitives, clock-domain placement) that the per-cycle components — e.g.
 * [Bram] — instantiate instead of re-deriving their own time machinery.
 *
 * This module is the **bottom** of the [Arch] layer, below [Bram] and the
 * other components, and depends **only on [ClockDomain] and [Util]** (and
 * the Rocq core) — never on [Bram], [INet], or any other [Arch] module (the
 * dependency direction is acyclic and points downward). Keeping [Rtl] at
 * the bottom lets those modules be restructured on top of it without
 * introducing a cycle. The waveform algebra, sequential core,
 * and FSM primitives use only the Rocq core; [ClockDomain] is pulled in by the
 * clock-domain-placement stage ([Actor]/[actor_at], [sig_gated]), and [Util]
 * (Stdlib-only) supplies [iter] for the [sig]/[iter] bridge lemmas below.
 *
 * **Design decisions** (recorded here because the rendered code is the
 * specification):
 * * **Waveforms are every component's interface (A7/A8).** [sig A := nat -> A]
 *   — a value over the global timeline — is the type at every component
 *   boundary; a component is a function from input waveforms to output
 *   waveforms, and the machine is their composition.
 * * **Exactly one sequential primitive: [unfold] (A2/A3).** State changes only
 *   by explicit register unfolding over the clock. Registers ([reg_init],
 *   [reg_en]) and FSMs ([fsm_at]) are *named instances* of [unfold], not
 *   parallel fixpoints.
 * * **Combinational logic is pure and time-free (A1).** The next-state and
 *   output functions are pure functions with no reference to cycles or time;
 *   time enters *only* through the sequential lifting.
 * * **Clock domains are first-class parameters (A4/A5).** [Actor] and
 *   [sig_gated] are parameterized by a [ClockDomain] (a strictly-increasing
 *   embedding of local cycles into the global timeline), never a global.
 * * **Minimalism is a feature.** Deliberately *not* included: a Mux primitive
 *   (a bare [if] suffices), an n-stage pipeline (nested [reg_init] suffices),
 *   and a bus/multipoint primitive (composition of waveform functions *is* the
 *   connection, per A7). Every primitive must earn its place when the machine
 *   is built.
 *
 * **Decision codes.** The [A…] codes used across the [Arch] layer are
 * defined here, canonically:
 * * **A1 — Combinational logic is pure and time-free.** Next-state and
 *   datapath logic is a pure function [(state, input) -> (next-state,
 *   output)] with no reference to cycles or time; time enters *only*
 *   through the sequential lifting. (A Mealy transition is A1's function
 *   shape, not a separate definition.)
 * * **A2 — Sequential logic is explicit register unfolding over a clock.**
 *   State changes only by the one sequential primitive ([unfold] and its
 *   named instances); there is no implicit "the step takes [N] cycles".
 * * **A3 — A machine is a pure core lifted by a thin, generic unfolding.**
 *   The core computes; a reusable lifting ([fsm_at] / [mealy_at] /
 *   [moore_at]) unfolds it over the timeline.
 * * **A4 — Clock domains are first-class parameters, never globals.**
 * * **A5 — A clock domain is a precise embedding** (strictly increasing,
 *   local cycle -> global tick), with frequency as tick density and phase
 *   as offset.
 * * **A6 — Clock-domain crossing is explicit and isolated**, through a
 *   named synchronizing construct, never by direct signal sharing.
 * * **A7 — A component is a function from input waveforms to output
 *   waveforms**; the machine is their composition.
 * * **A8 — Interfaces are waveforms, not scalars**: component boundaries
 *   carry values over time.
 * * **A9 — All state, including latency, is explicit in the machine
 *   state.** In-flight values are explicit state fields (registers), not an
 *   implicit "the result appears later".
 * * **A10 — Quiescence, progress, and termination are predicates on the
 *   state.** They must be definable over the machine state.
 * * **A11 — Cycle-accuracy is a proved property of a trajectory, not an
 *   assumed count.** A per-cycle trajectory realizes the computation and its
 *   length matches the protocol-derived count.
 * * **A12 — Memory semantics are stated and proved.** Read latency,
 *   read-during-write behavior, and the conflict-resolution rule are stated
 *   and proved; conflicts are resolved by a documented rule or excluded.
 * * **A13 — Protocols are specified as signal waveforms and proved
 *   correct.** A protocol is specified by the per-cycle waveforms it drives
 *   and the value the receiver reconstructs, with correctness proved.
 *
 * **Delivered.** This module provides the **waveform algebra**, the
 * **sequential core** ([unfold] + the registers [reg_init]/[reg_en]), the
 * **FSM primitives** ([Fsm]/[fsm_at], [Mealy]/[mealy_at], [Moore]/[moore_at]),
 * and the **clock-domain placement** ([Actor]/[actor_at], [sig_gated]).
 *)

Require Import ClockDomain.
Require Import Util.
Require Import Stdlib.micromega.Lia.

(**************************************************************************)
(** ** The waveform algebra *)

(** [sig A] is a **waveform**: a value of type [A] over the global timeline.
    The [nat] index is a **global cycle**. This is Clash's [Signal dom a] on the
    global timeline (the domain-parameterized signal arrives in the later
    clock-domain-placement subtask, as [sig_gated]). A waveform is the
    **interface of every component** (A7/A8): a component maps input waveforms
    to output waveforms. *)
Definition sig (A : Type) : Type := nat -> A.

(** [sig_const a] is the **constant waveform**: the waveform that is [a] at
    every global cycle. *)
Definition sig_const (A : Type) (a : A) : sig A := fun _ => a.
Arguments sig_const {A} _.

(** [sig_map f s] is the **pointwise** application of [f] to the waveform [s]:
    the waveform analogue of [map]. At each global cycle [k] it is [f (s k)].
    Pure and time-free (A1) — it transforms waveforms cycle by cycle. *)
Definition sig_map (A B : Type) (f : A -> B) (s : sig A) : sig B :=
  fun k => f (s k).

(* The type parameters of the waveform operators are recoverable from their
   waveform arguments, so they are made implicit via [Arguments] — the same
   convention as the sibling [Arch] modules (e.g. [Bram.PortOp]). This is what
   lets [sig_fst]/[sig_snd] below be defined as [sig_map fst]/[sig_map snd]. *)
Arguments sig_map {A B} _ _.

(** [sig_zip s t] is the **pointwise pairing** of two waveforms [s] and [t]:
    at each global cycle [k] it is the pair [(s k, t k)]. Pure and time-free
    (A1). *)
Definition sig_zip (A B : Type) (s : sig A) (t : sig B) : sig (A * B) :=
  fun k => (s k, t k).
Arguments sig_zip {A B} _ _.

(** [sig_fst p] is the **pointwise first projection** of a paired waveform [p]
    (defined as [sig_map fst p]). Pure and time-free (A1). *)
Definition sig_fst (A B : Type) (p : sig (A * B)) : sig A := sig_map fst p.
Arguments sig_fst {A B} _.

(** [sig_snd p] is the **pointwise second projection** of a paired waveform [p]
    (defined as [sig_map snd p]). Pure and time-free (A1). *)
Definition sig_snd (A B : Type) (p : sig (A * B)) : sig B := sig_map snd p.
Arguments sig_snd {A B} _.

(**************************************************************************)
(** ** Waveform-algebra laws *)

(** Mapping a constant waveform applies the function to the constant:
    [sig_map f (sig_const a) k = f a]. Pointwise unfolding of the definitions. *)
Lemma sig_map_const (A B : Type) (f : A -> B) (a : A) (k : nat) :
  sig_map f (sig_const a) k = f a.
Proof.
  reflexivity.
Qed.

(** Pointwise mapping composes: [sig_map f (sig_map g s) k =
    sig_map (fun x => f (g x)) s k]. Pointwise unfolding of the definitions. *)
Lemma sig_map_comp (A B C : Type) (f : B -> C) (g : A -> B) (s : sig A) (k : nat) :
  sig_map f (sig_map g s) k = sig_map (fun x => f (g x)) s k.
Proof.
  reflexivity.
Qed.

(** The first projection of a zipped waveform recovers the first waveform:
    [sig_fst (sig_zip s t) k = s k]. Pointwise unfolding of the definitions. *)
Lemma sig_fst_zip (A B : Type) (s : sig A) (t : sig B) (k : nat) :
  sig_fst (sig_zip s t) k = s k.
Proof.
  reflexivity.
Qed.

(** The second projection of a zipped waveform recovers the second waveform:
    [sig_snd (sig_zip s t) k = t k]. Pointwise unfolding of the definitions. *)
Lemma sig_snd_zip (A B : Type) (s : sig A) (t : sig B) (k : nat) :
  sig_snd (sig_zip s t) k = t k.
Proof.
  reflexivity.
Qed.

(**************************************************************************)
(** ** The sequential core *)

(** [unfold a0 next s k] is the **one sequential primitive** (A2/A3): it
    unfolds the pure, time-free next-state function [next : A -> B -> A] over
    the global timeline, driven by the input waveform [s : sig B], starting
    from the initial state [a0]. It satisfies [unfold a0 next s 0 = a0] and
    [unfold a0 next s (S k) = next (unfold a0 next s k) (s k)]. It is the
    generic lifting of which [Bram.mem_at] (over [step_mem]) is a
    specialization; time enters *only* through this unfolding (A1/A2). *)
Fixpoint unfold (A B : Type) (a0 : A) (next : A -> B -> A) (s : sig B) (k : nat) : A :=
  match k with
  | 0 => a0
  | S k' => next (unfold A B a0 next s k') (s k')
  end.

(* The type parameters of [unfold] are recoverable from its value arguments
   ([a0] fixes [A], [s] fixes [B]), so they are made implicit via [Arguments]
   — the same convention as the waveform operators above. This is what lets
   [reg_init]/[reg_en] below call [unfold] with value arguments and rely on
   [A]/[B] being inferred. *)
Arguments unfold {A B} _ _ _ _.

(** [reg_init a0 s] is the **1-cycle delay** / register with an initial value
    [a0]: the waveform that is [a0] at cycle [0] and [s k] at cycle [S k]. It
    is a **named instance of [unfold]** with [next = fun _ x => x] (Clash's
    [delay]). *)
Definition reg_init (A : Type) (a0 : A) (s : sig A) : sig A :=
  unfold a0 (fun _ x => x) s.                        (* 1-cycle delay *)
Arguments reg_init {A} _ _.

(** [reg_en a0 en s] is the **gated register**: it is [a0] at cycle [0]; at
    cycle [S k] it is [s k] if the enable [en k] is [true], else the previous
    value. It is a **named instance of [unfold]** with
    [next = fun st p => if fst p then snd p else st] over the zipped
    [(enable, data)] input [sig_zip en s] (Clash's [regEn]); the enable is a
    waveform [en : sig bool]. *)
Definition reg_en (A : Type) (a0 : A) (en : sig bool) (s : sig A) : sig A :=
  unfold a0 (fun (st : A) (p : bool * A) => if fst p then snd p else st) (sig_zip en s).  (* gated *)
Arguments reg_en {A} _ _ _.

(**************************************************************************)
(** ** Sequential-core laws *)

(** The base case of the unfolding: at cycle [0] the state is the initial
    state [a0]. *)
Lemma unfold_0 (A B : Type) (a0 : A) (next : A -> B -> A) (s : sig B) :
  unfold a0 next s 0 = a0.
Proof.
  reflexivity.
Qed.

(** The step case of the unfolding: at cycle [S k] the state is [next] applied
    to the state at cycle [k] and the input at cycle [k]. *)
Lemma unfold_step (A B : Type) (a0 : A) (next : A -> B -> A) (s : sig B) (k : nat) :
  unfold a0 next s (S k) = next (unfold a0 next s k) (s k).
Proof.
  reflexivity.
Qed.

(** If [next] is a fixed-point function (it ignores its input and returns its
    state argument unchanged), the unfolding never moves: the state is [a0] at
    every cycle. *)
Lemma unfold_fixed_point (A B : Type) (a0 : A) (next : A -> B -> A) (s : sig B) (k : nat) :
  (forall a b, next a b = a) -> unfold a0 next s k = a0.
Proof.
  intro Hfp.
  induction k as [|k IH].
  - reflexivity.
  - simpl.
    rewrite IH.
    rewrite (Hfp a0 (s k)).
    reflexivity.
Qed.

(** The 1-cycle delay: [reg_init a0 s] is [a0] at cycle [0] and [s k] at
    cycle [S k]. *)
Lemma reg_init_spec (A : Type) (a0 : A) (s : sig A) (k : nat) :
  reg_init a0 s k = match k with 0 => a0 | S j => s j end.
Proof.
  induction k as [|k IH].
  - reflexivity.
  - reflexivity.
Qed.

(** The **pipelining workhorse**: pointwise mapping commutes with the register
    — a register of a mapped signal equals the mapped register. This is what
    lets an n-stage pipeline be built as nested [reg_init] without re-proving
    timing. *)
Lemma reg_init_map (A B : Type) (f : A -> B) (a0 : A) (s : sig A) (k : nat) :
  sig_map f (reg_init a0 s) k = reg_init (f a0) (sig_map f s) k.
Proof.
  induction k as [|k IH].
  - reflexivity.
  - reflexivity.
Qed.

(** Mapping a constant-delayed register: delaying a constant waveform and then
    mapping gives the mapped constant at every cycle. *)
Lemma reg_init_const (A B : Type) (f : A -> B) (a0 : A) (k : nat) :
  sig_map f (reg_init a0 (sig_const a0)) k = f a0.
Proof.
  induction k as [|k IH].
  - reflexivity.
  - reflexivity.
Qed.

(** The base case of the gated register: at cycle [0] the state is the initial
    state [a0]. *)
Lemma reg_en_0 (A : Type) (a0 : A) (en : sig bool) (s : sig A) :
  reg_en a0 en s 0 = a0.
Proof.
  reflexivity.
Qed.

(** The step case of the gated register: at cycle [S k] the state is [s k] if
    the enable [en k] is [true], else the state at cycle [k]. *)
Lemma reg_en_spec (A : Type) (a0 : A) (en : sig bool) (s : sig A) (k : nat) :
  reg_en a0 en s (S k) = if en k then s k else reg_en a0 en s k.
Proof.
  reflexivity.
Qed.

(**************************************************************************)
(** ** The [sig]/[iter] bridge *)

(** [unfold] over a **constant** input is the [iter] trajectory of the
    input-specialized step: unfolding [next] driven by the constant waveform
    [sig_const b] is the same as iterating [fun st => next st b]. This is the
    bridge between the waveform world ([unfold]/[sig]) and the [iter] world
    the component [progress] laws are stated in; it is what lets a folded
    [LeadsTo] law over a [sig] state waveform be discharged from the unfolded
    [exists n, n <= cycle_bound /\ ...] [progress] form. Induction on
    the cycle count, commuting one step past the iterated prefix ([iter_comm]). *)
Lemma unfold_const_input (A B : Type) (a0 : A) (next : A -> B -> A) (b : B)
    (k : nat) :
  unfold a0 next (sig_const b) k = iter (fun st => next st b) k a0.
Proof.
  induction k as [|k IH].
  - reflexivity.
  - simpl. rewrite IH. cbn.
    rewrite (iter_comm _ (fun st => next st b) k a0). reflexivity.
Qed.

(** [sig_iter]: the [unfold] trajectory of an input-independent step
    [fun st _ => step st] driven by the constant [tt] input is exactly the
    [iter step] trajectory from [s0] — the [sig] form of the [iter] progress
    laws. *)
Lemma sig_iter (A : Type) (step : A -> A) (s0 : A) (k : nat) :
  unfold s0 (fun st _ => step st) (sig_const tt) k = iter step k s0.
Proof.
  apply (unfold_const_input A unit s0 (fun st _ => step st) tt k).
Qed.

(** The **take** case of the gated register: when the enable is [true] at
    cycle [k], the register captures the input [s k] at cycle [S k]. *)
Lemma reg_en_take (A : Type) (a0 : A) (en : sig bool) (s : sig A) (k : nat) :
  en k = true -> reg_en a0 en s (S k) = s k.
Proof. intros H. rewrite reg_en_spec, H. reflexivity. Qed.

(** The **hold** case of the gated register: when the enable is [false] at
    cycle [k], the register keeps its previous value at cycle [S k]. *)
Lemma reg_en_hold (A : Type) (a0 : A) (en : sig bool) (s : sig A) (k : nat) :
  en k = false -> reg_en a0 en s (S k) = reg_en a0 en s k.
Proof. intros H. rewrite reg_en_spec, H. reflexivity. Qed.

(** The gated register with the enable held [true] on every cycle below [k]
    is the **delayed input**: at cycle [k] (for [k > 0]) it holds [s (k - 1)]
    — the form used to state phase-enable gating for a part: a part whose
    enable is held sees its input waveform delayed by one cycle, and a part
    whose enable drops holds its state. *)
Lemma reg_en_all_true (A : Type) (a0 : A) (en : sig bool) (s : sig A)
    (k : nat) :
  (forall j, j < k -> en j = true) -> 0 < k -> reg_en a0 en s k = s (k - 1).
Proof.
  intros Hen Hpos. destruct k as [|k']; [lia|].
  rewrite reg_en_spec. rewrite (Hen k' ltac:(lia)).
  replace (S k' - 1) with k' by lia. reflexivity.
Qed.

(**************************************************************************)
(** ** The FSM primitives *)

(* The state-type binder is spelled [St] (not [S]) so it does not shadow the
   [nat] successor [S] used in the step laws below. The public names ([Fsm],
   [fsm_at], [Mealy], [Moore], [mealy_at], [moore_at]) are unchanged. *)

(** [Fsm] is the **pure, time-free core** of a finite-state machine (A1): an
    initial state [fsm_init : St] and a next-state function
    [fsm_next : St -> I -> St] with no reference to cycles or time. The
    next-state function is the "combinational logic" that the sequential
    lifting clocks. *)
Record Fsm (St I : Type) := mkFsm { fsm_init : St; fsm_next : St -> I -> St }.
Arguments fsm_init {St I} _.
Arguments fsm_next {St I} _.
Arguments mkFsm {St I} _ _.

(** [fsm_at f i] is the **thin, reusable lifting** (A3): the state trajectory
    of the FSM [f] driven by the input waveform [i]. It is defined *as*
    [unfold], so the FSM's state trajectory is an instance of the one
    sequential core (not a parallel fixpoint). It satisfies
    [fsm_at f i 0 = f.(fsm_init)] and
    [fsm_at f i (S k) = f.(fsm_next) (fsm_at f i k) (i k)]. *)
Definition fsm_at (St I : Type) (f : Fsm St I) (i : sig I) : sig St :=
  unfold f.(fsm_init) f.(fsm_next) i.
Arguments fsm_at {St I} _ _.

(** [Mealy] is an [Fsm] plus an output function [mealy_out : St -> I -> O]
    that may depend on the **current input** (the current transition) —
    Clash's [mealy]. *)
Record Mealy (St I O : Type) := mkMealy { mealy_fsm : Fsm St I; mealy_out : St -> I -> O }.
Arguments mealy_fsm {St I O} _.
Arguments mealy_out {St I O} _.
Arguments mkMealy {St I O} _ _.

(** [Moore] is an [Fsm] plus an observation [moore_obs : St -> O] depending on
    **state only** — Clash's [moore]. *)
Record Moore (St I O : Type) := mkMoore { moore_fsm : Fsm St I; moore_obs : St -> O }.
Arguments moore_fsm {St I O} _.
Arguments moore_obs {St I O} _.
Arguments mkMoore {St I O} _ _.

(** [mealy_at m i] is the state trajectory of the underlying FSM (the
    [fsm_at] of [m.(mealy_fsm)]) **zipped with the output waveform**,
    producing [sig (St * O)]. It is a *view over the same state trajectory* —
    the [let st := fsm_at …] binds it once — so the output is a waveform
    derived from it (A8). *)
Definition mealy_at (St I O : Type) (m : Mealy St I O) (i : sig I) : sig (St * O) :=
  let st := fsm_at m.(mealy_fsm) i in
  fun k => (st k, m.(mealy_out) (st k) (i k)).
Arguments mealy_at {St I O} _ _.

(** [moore_at m i] is the state trajectory of the underlying FSM (the
    [fsm_at] of [m.(moore_fsm)]) **zipped with the output waveform**,
    producing [sig (St * O)]. It is a *view over the same state trajectory* —
    the [let st := fsm_at …] binds it once — so the output is a waveform
    derived from it (A8). *)
Definition moore_at (St I O : Type) (m : Moore St I O) (i : sig I) : sig (St * O) :=
  let st := fsm_at m.(moore_fsm) i in
  fun k => (st k, m.(moore_obs) (st k)).
Arguments moore_at {St I O} _ _.

(**************************************************************************)
(** ** FSM-primitive laws *)

(** The base case of the FSM lifting: at cycle [0] the state is the initial
    state [f.(fsm_init)]. *)
Lemma fsm_at_0 (St I : Type) (f : Fsm St I) (i : sig I) :
  fsm_at f i 0 = f.(fsm_init).
Proof.
  reflexivity.
Qed.

(** The step case of the FSM lifting: at cycle [S k] the state is
    [f.(fsm_next)] applied to the state at cycle [k] and the input at cycle
    [k]. *)
Lemma fsm_at_step (St I : Type) (f : Fsm St I) (i : sig I) (k : nat) :
  fsm_at f i (S k) = f.(fsm_next) (fsm_at f i k) (i k).
Proof.
  reflexivity.
Qed.

(** The first projection of a Mealy machine's trajectory is the state
    trajectory of the underlying FSM: [fst (mealy_at m i k) =
    fsm_at m.(mealy_fsm) i k]. *)
Lemma mealy_at_state (St I O : Type) (m : Mealy St I O) (i : sig I) (k : nat) :
  fst (mealy_at m i k) = fsm_at m.(mealy_fsm) i k.
Proof.
  reflexivity.
Qed.

(** The second projection of a Mealy machine's trajectory is the output:
    [snd (mealy_at m i k) = m.(mealy_out) (fst (mealy_at m i k)) (i k)]. *)
Lemma mealy_at_out (St I O : Type) (m : Mealy St I O) (i : sig I) (k : nat) :
  snd (mealy_at m i k) = m.(mealy_out) (fst (mealy_at m i k)) (i k).
Proof.
  reflexivity.
Qed.

(** The first projection of a Moore machine's trajectory is the state
    trajectory of the underlying FSM: [fst (moore_at m i k) =
    fsm_at m.(moore_fsm) i k]. *)
Lemma moore_at_state (St I O : Type) (m : Moore St I O) (i : sig I) (k : nat) :
  fst (moore_at m i k) = fsm_at m.(moore_fsm) i k.
Proof.
  reflexivity.
Qed.

(** The second projection of a Moore machine's trajectory is the output:
    [snd (moore_at m i k) = m.(moore_obs) (fst (moore_at m i k))]. *)
Lemma moore_at_out (St I O : Type) (m : Moore St I O) (i : sig I) (k : nat) :
  snd (moore_at m i k) = m.(moore_obs) (fst (moore_at m i k)).
Proof.
  reflexivity.
Qed.

(**************************************************************************)
(** ** Clock-domain placement *)

(* [A] is recoverable from an [Actor] (through [ac_sig]), so it is made implicit
   in the projections and the constructor — the same convention as the sibling
   [Arch] modules (e.g. [Bram.PortOp], whose [D] is recoverable through
   [po_wdata]). This is what lets [mkActor dom sig] read naturally. *)

(** [Actor A] is a signal **placed on the global timeline** by its clock
    domain:
    * [ac_domain] — the [ClockDomain] the signal is driven by;
    * [ac_sig] — the signal, indexed by the domain's *local* cycles (local
      cycle [k] occurs at global step [cd_ticks (ac_domain a) k]).

    An actor is thus a signal "placed on the global timeline" by its clock
    domain. The concrete layer is built on this generic form: [Bram]'s ports
    are exactly [Actor (PortOp D)], so the generic [Actor] here is what the
    concrete components instantiate. *)
Record Actor (A : Type) := mkActor { ac_domain : ClockDomain; ac_sig : nat -> A }.
Arguments ac_domain {A} _.
Arguments ac_sig {A} _.
Arguments mkActor {A} _ _.

(** [actor_at a g] is the value of actor [a] at global step [g]:
    [Some (ac_sig a k)] if the domain ticks at [g] (at local cycle [k], i.e.
    [cd_local_at (ac_domain a) g = Some k]), else [None]. It is decided by
    [cd_local_at] (the global-to-local inverse from [ClockDomain] — reused, not
    redefined). *)
Definition actor_at (A : Type) (a : Actor A) (g : nat) : option A :=
  match cd_local_at a.(ac_domain) g with
  | Some k => Some (a.(ac_sig) k)
  | None => None
  end.
Arguments actor_at {A} _ _.

(** [sig_gated dom dflt s] is a waveform **gated by a clock domain**: at a tick
    of [dom] (local cycle [k], i.e. [cd_local_at dom g = Some k]) it is [s k],
    otherwise the default [dflt]. This **generalizes** [Bram.ops_at]'s
    per-actor contribution, where the [None] case contributes nothing. It is
    decided by [cd_local_at] (reused, not redefined). *)
Definition sig_gated (A : Type) (dom : ClockDomain) (dflt : A) (s : sig A) : sig A :=
  fun g => match cd_local_at dom g with
           | Some k => s k
           | None => dflt
           end.
Arguments sig_gated {A} _ _ _.

(**************************************************************************)
(** ** Clock-domain-placement laws *)

(** If the domain ticks at [g] (at local cycle [k]), the actor's value at [g]
    is [Some (ac_sig a k)]. *)
Lemma actor_at_some (A : Type) (a : Actor A) (g k : nat) :
  cd_local_at a.(ac_domain) g = Some k -> actor_at a g = Some (a.(ac_sig) k).
Proof.
  intro H.
  unfold actor_at.
  rewrite H.
  simpl.
  reflexivity.
Qed.

(** If the domain does not tick at [g], the actor's value at [g] is [None]. *)
Lemma actor_at_none (A : Type) (a : Actor A) (g : nat) :
  cd_local_at a.(ac_domain) g = None -> actor_at a g = None.
Proof.
  intro H.
  unfold actor_at.
  rewrite H.
  simpl.
  reflexivity.
Qed.

(** At a tick of [dom] (local cycle [k]), the gated waveform is [s k]. *)
Lemma sig_gated_tick (A : Type) (dom : ClockDomain) (dflt : A) (s : sig A) (g k : nat) :
  cd_local_at dom g = Some k -> sig_gated dom dflt s g = s k.
Proof.
  intro H.
  unfold sig_gated.
  simpl.
  rewrite H.
  simpl.
  reflexivity.
Qed.

(** Off a tick of [dom], the gated waveform is the default [dflt]. *)
Lemma sig_gated_off (A : Type) (dom : ClockDomain) (dflt : A) (s : sig A) (g : nat) :
  cd_local_at dom g = None -> sig_gated dom dflt s g = dflt.
Proof.
  intro H.
  unfold sig_gated.
  simpl.
  rewrite H.
  simpl.
  reflexivity.
Qed.
