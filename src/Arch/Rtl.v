(**
 * Rtl — the generic RTL primitive layer of the [Arch] layer.
 *
 * This is the **generic RTL primitive layer** of the [Arch] layer: the shared
 * building blocks (waveforms, registers, the one sequential lifting, FSM
 * primitives, clock-domain placement) that the per-cycle components — [Bram],
 * [Channel], and later the explicit machine — instantiate instead of
 * re-deriving their own time machinery.
 *
 * This module sits in the [Arch] layer of the {@ docs/design.md} layout: it is
 * the **bottom** of the layer, below [Bram]/[Channel]/[Datapath], and depends
 * **only on [ClockDomain] and Stdlib** — never on [Bram], [INet], or any other
 * [Arch] module (the dependency direction is acyclic and points downward).
 * Keeping [Rtl] at the bottom lets those modules be restructured on top of it
 * without introducing a cycle. (The waveform algebra delivered here uses only
 * the Rocq core; [ClockDomain] is pulled in by the later clock-domain-placement
 * subtask.)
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
 * **Staged delivery.** This module delivers the **waveform algebra** and the
 * **sequential core** ([unfold] + the registers [reg_init]/[reg_en]). The FSM
 * primitives and the clock-domain placement are added in later subtasks.
 *)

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
   convention as the sibling [Arch] modules (e.g. [Bram.PortOp]/[Bram.Actor]).
   This is what lets [sig_fst]/[sig_snd] below be defined as [sig_map fst]/
   [sig_map snd]. *)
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
