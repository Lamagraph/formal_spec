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
 * **Staged delivery.** This subtask delivers the **waveform algebra** only.
 * The sequential core ([unfold] + registers), the FSM primitives, and the
 * clock-domain placement are added in later subtasks.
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
