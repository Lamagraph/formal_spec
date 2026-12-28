(**
 * ActivePairsLoader — the abstract active-pairs loader interface (signature only).
 *
 * This module defines the **abstract active-pairs loader** — the interface
 * that turns a bare address pair (from the active-pairs storage) into an
 * **oriented, ready-to-reduce** pair of prepared agents (for the reducer). It
 * is an **abstract module type** ([LoaderSig]): **one interface, swappable
 * internals**. Different implementations (a two-phase load, a pipelined load,
 * a speculative load) plug in without changing the machine that consumes the
 * interface. **The load strategy, the phase layout, and the concrete
 * handshake are implementation details** — they are how an implementation
 * discharges the contract, not part of it.
 *
 * **The role: the out-of-reducer preparer.** The loader is the preparer
 * anticipated by DECIDE-R4 ([LamaGraph.Arch.Reducer]): it takes a bare address
 * pair and loads the two agents through the memory contents view
 * ([MemorySig], #100), returning them **in input order** — [pa1] is the
 * agent at [a1] and [pa2] the agent at [a2]. Orientation by agent type
 * (DECIDE-L1/L4) was never stated as a law and has been removed
 * with the orientation-parameter bundle (#100): no contract in this file orients pairs,
 * and the reducer absorbs symmetry. Dataflow: the active-pairs storage
 * ([LamaGraph.Arch.ActivePairsStorage], #50) hands the loader a bare
 * [(nat * nat)]; the memory view hands it decoded agents; the loader
 * hands the reducer the loaded [(PreparedAgent * PreparedAgent)].
 *
 * **DECIDE-L1 — the loader is the preparer.** The loader discharges
 * DECIDE-R4's "out-of-reducer preparer": load the two agents at the
 * given addresses, in input order. (No orientation criterion is
 * stated anywhere: see the note in the role paragraph above.)
 *
 * **DECIDE-L2 — the logical specification.** [prepare] is the logical
 * specification of the load over a word view [c : nat -> mem_cfg.D]
 * and the separate decode parameter [Dec]: it decodes the two words
 * at the given addresses, in input order. It is pure and time-free.
 * The machine below is a port-driven, clock/sig-aware realisation of
 * this specification: [step] consumes one read response per cycle
 * ([option mem_cfg.D]) and [req] presents the address awaiting a
 * response. The composition feeds [step] from the (snapshot) memory
 * contents through [feed_step] / [feed_traj]; the correspondence law
 * [corr_prepare] relates the fed trajectory to [prepare].
 *
 * **DECIDE-L3 — memory and decode are separate binders.** The
 * clocked memory is abstracted by [Mem.MemorySig] ([Mem]) and decode
 * by [DecodeSig] ([MemContents]); both are **module-type parameters**
 * of [LoaderSig]. Memory stores words and never decodes; the loader
 * never threads a memory state — it consumes read responses only.
 *
 * **DECIDE-L5 — Moore machine with a result window.** The machine is
 * **Moore**: the address pair is **baked in at [init]**; [step] takes
 * the read response for the address presented by [req] (or [None]
 * when idle). [PrepareRes] ([PPair] / [PFail]) distinguishes
 * "**handled**" (a response value) from "**not handled yet**" ([None]
 * in the [out] window) — mirroring the storage's [GetRes] / [SaveRes].
 * The [progress] law is stated in terms of the [out] window.
 *
 * **The contract.** [prepare_failure] / [prepare_correct] /
 * [prepare_success] pin [prepare] to [Dec.decode] of the two words.
 * The machine laws pin the request/response handshake ([req_*]),
 * the output stability ([out_stable] / [out_sticky]), and the
 * latency bound ([cycle_bound] / [progress] / [corr_prepare]).
 *
 * **The progress law.** [progress] is stated in two held-response
 * phases: holding response [d1] reaches an intermediate state within
 * [cycle_bound s (Some d1)], then holding response [d2] reaches a
 * handled state within [cycle_bound] of that intermediate state.
 * [corr_prepare] bounds the fed trajectory from [init] by
 * [2 * cycle_bound (init p) None].
 *
 * **The in-flight window (A10).** The [in_flight] window is the A10
 * quiescence predicate: a predicate on the state indicating "a pair is in
 * flight" (the in-flight pair has not yet been handled, i.e. [out s = None]).
 * The [in_flight_consistent] law states its relation to the [out]
 * window: [in_flight s = true <-> out s = None].
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.micromega.Lia.
Require Import ClockDomain.
Require Import Util.
Require Import Rtl.
Require Import Ltl.
Require Import LamaGraph.Arch.Agent.
Require Import LamaGraph.Arch.ComputeUnitContext.
Require Import LamaGraph.Arch.Mem.
Require Import MemContents.

Open Scope nat_scope.

(**************************************************************************)
(** ** The loader response *)

(** [PrepareRes A P] is the **loader response** of the machine:
    * [PPair pa1 pa2] — handled: the loaded pair [(pa1, pa2)] was
      produced, in input order ([pa1] at [a1], [pa2] at [a2]);
    * [PFail] — handled: a load failed (an address did not decode to an
      agent).
    It distinguishes "**handled**" (a [PrepareRes] value) from "**not handled
    yet**" ([None] in the [out] window). (DECIDE-L5, mirrors the storage's
    [GetRes] / [SaveRes].) *)
Inductive PrepareRes (A : Type) (P : EncParams) :=
  | PPair : PreparedAgent A P -> PreparedAgent A P -> PrepareRes A P
  | PFail : PrepareRes A P.

(**************************************************************************)
(** ** The active-pairs loader interface *)

(** [LoaderSig clk ctx mem_cfg MemClk Dec] is the **abstract active-pairs
    loader** for the clock domain [clk.dom], the shared context [ctx]
    (the label type [ctx.A], the encoding [ctx.P]), the memory
    configuration [mem_cfg], the clocked memory [MemClk], and the
    decode parameter [Dec]: one interface, swappable internals. An
    implementation provides the **machine** (DECIDE-L5): the opaque
    state [state], the operations [init] / [step], the windows
    [req] / [out] / [fetched_pair] / [cycle_bound], and the proofs of
    the progress / correspondence laws. [prepare] and its three
    contract lemmas are derived here from [Dec.decode].
    * [clk : ClockCfg] is a **module-type parameter** (A4): every inhabitant
      is clock-parametrized by [clk.dom : ClockDomain]; it is the same
      [ClockDomain] threaded through the [Rtl] sequential primitives (unfold,
      reg_init, fsm_at). It is unused in the signature body — it pins the
      clock domain on the interface (every inhabitant is clock-parametrized),
      mirroring [ReducerSig] / [AllocatorSig] / [ActivePairsStorageSig].
    * [ctx : ComputeUnitContext] is the **shared compute-unit context**
      (Option C, task #92): the label type [ctx.A] and the encoding [ctx.P]
      shared by construction with the other components.
    * [mem_cfg : MemCfg] is the **memory configuration** (the word type
      [mem_cfg.D]).
    * [MemClk : Mem.MemorySig clk mem_cfg] is the clocked memory the
      loader's responses come from (DECIDE-L3).
    * [Dec : DecodeSig ctx mem_cfg] is the swappable decode from a word
      to a prepared agent (DECIDE-L3).
    * The declarations are [Parameter]s (or derived [Definition]s /
      [Lemma]s): in Rocq 9 a module type's abstract declarations
      (types, operations, and the law statements) are all [Parameter]s —
      an implementing module supplies the definitions and the proofs. *)
Module Type LoaderSig (clk : ClockCfg) (ctx : ComputeUnitContext)
    (mem_cfg : MemCfg) (MemClk : Mem.MemorySig clk mem_cfg)
    (Dec : DecodeSig ctx mem_cfg).

  (** [prepare c (a1, a2)] is the **logical specification** of the
      load: it decodes the words [c a1] and [c a2] through [Dec]
      and returns them **in input order**:
      * [Some (pa1, pa2)] — success: both words decode, with [pa1]
        the agent decoded from [c a1] and [pa2] the agent decoded
        from [c a2];
      * [None] — failure: at least one word does not decode. *)
  Definition prepare (c : nat -> mem_cfg.D) (p : nat * nat)
      : option (PreparedAgent ctx.A ctx.P * PreparedAgent ctx.A ctx.P) :=
    match Dec.decode (c (fst p)), Dec.decode (c (snd p)) with
    | Some pa1, Some pa2 => Some (pa1, pa2)
    | _, _ => None
    end.

  (**************************************************************************)
  (** ** The contract — derived from [prepare] *)

  (** **Law 1 — prepare_failure.** [prepare c (a1, a2)] fails ([None])
      **iff** one of the two decodes fails: [Dec.decode (c a1) = None],
      or [Dec.decode (c a2) = None]. *)
  Lemma prepare_failure : forall (c : nat -> mem_cfg.D) (a1 a2 : nat),
    prepare c (a1, a2) = None
    <-> Dec.decode (c a1) = None \/ Dec.decode (c a2) = None.
  Proof.
    intros c a1 a2. unfold prepare. cbn.
    destruct (Dec.decode (c a1)) eqn:E1;
      destruct (Dec.decode (c a2)) eqn:E2; simpl; intuition congruence.
  Qed.

  (** **Law 2 — prepare_correct.** If [prepare c (a1, a2)] succeeds
      with [(pa1, pa2)], then the output is **exactly** the two decoded
      agents, in input order: [pa1] is the agent decoded from [c a1]
      and [pa2] the one decoded from [c a2]. *)
  Lemma prepare_correct : forall (c : nat -> mem_cfg.D) (a1 a2 : nat)
        (pa1 pa2 : PreparedAgent ctx.A ctx.P),
    prepare c (a1, a2) = Some (pa1, pa2) ->
      Dec.decode (c a1) = Some pa1 /\
        Dec.decode (c a2) = Some pa2.
  Proof.
    intros c a1 a2 pa1 pa2 H. unfold prepare in H. cbn in H.
    destruct (Dec.decode (c a1)) eqn:E1;
      destruct (Dec.decode (c a2)) eqn:E2; simpl in H; try discriminate H.
    injection H as H1 H2. subst. auto.
  Qed.

  (** **Law 3 — prepare_success.** If both words decode, [prepare]
      succeeds with exactly those two agents, in input order. *)
  Lemma prepare_success : forall (c : nat -> mem_cfg.D) (a1 a2 : nat)
        (pa1 pa2 : PreparedAgent ctx.A ctx.P),
    Dec.decode (c a1) = Some pa1 ->
    Dec.decode (c a2) = Some pa2 ->
    prepare c (a1, a2) = Some (pa1, pa2).
  Proof.
    intros c a1 a2 pa1 pa2 H1 H2. unfold prepare. cbn.
    rewrite H1, H2. reflexivity.
  Qed.

  (**************************************************************************)
  (** ** The machine — the *how* — added (DECIDE-L5) *)

  (** [state] is the loader's **opaque machine state**. It is **local**:
      it carries the loading phase + in-flight data (the address pair,
      the loaded agents), **not** the net/memory/stack. Its layout is
      an implementation detail; the only windows into it are [req] /
      [out] / [fetched_pair] / [cycle_bound]. *)
  Parameter state : Type.

  (** [init p] creates the **initial state** from the address pair
      [p]. The pair is **baked into** the state. *)
  Parameter init : (nat * nat) -> state.

  (** [step s inp] advances the machine by **one cycle**: the next
      state after [s] consuming the read response [inp] for the
      address presented by [req s] ([None] when idle). *)
  Parameter step : state -> option mem_cfg.D -> state.

  (** [req s] is the **read request** presented by the state [s]:
      [Some a] while a response for address [a] is awaited, [None]
      once handled (or when no request is pending). *)
  Parameter req : state -> option nat.

  (** [out s] is the **loader response** in the state [s]: [Some r]
      (where [r] is [PPair pa1 pa2] / [PFail]) when the in-flight pair
      is **handled**, [None] otherwise. *)
  Parameter out : state -> option (PrepareRes ctx.A ctx.P).

  (** [fetched_pair s] is the address pair fetched at [init] (65-T7:
      retained so [free_target] can free the first LHS agent at Free time). *)
  Parameter fetched_pair : state -> nat * nat.

  (** **fetched_pair_init.** A freshly seeded loader retains its pair (65-T7). *)
  Parameter fetched_pair_init : forall (p : nat * nat), fetched_pair (init p) = p.

  (** **fetched_pair_step.** The retained pair is stable under [step],
      for every input. *)
  Parameter fetched_pair_step : forall (s : state) (inp : option mem_cfg.D),
    fetched_pair (step s inp) = fetched_pair s.

  (**************************************************************************)
  (** ** The feed machinery *)

  (** [feed_step c ls] advances the loader by one cycle, feeding it
      the word [c a] for the address [a] presented by [req ls]
      ([None] when no request is pending). *)
  Definition feed_step (c : nat -> mem_cfg.D) (ls : state) : state :=
    step ls (match req ls with Some a => Some (c a) | None => None end).

  (** [feed_traj c k ls] is the [k]-fold [feed_step c] trajectory
      from [ls]. *)
  Definition feed_traj (c : nat -> mem_cfg.D) : nat -> state -> state :=
    iter (feed_step c).

  (**************************************************************************)
  (** ** The cycle bound *)

  (** [cycle_bound s inp] is the **latency bound** for handling the
      in-flight pair from state [s] when the held response is [inp]:
      the number of cycles within which a held response completes. *)
  Parameter cycle_bound : state -> option mem_cfg.D -> nat.

  (** [cycle_bound_step_mono]: [cycle_bound] is **monotone
      non-increasing** under one loader step (any input): stepping
      does not increase the bound evaluated with any input. *)
  Parameter cycle_bound_step_mono : forall (s : state)
      (inp1 inp2 : option mem_cfg.D),
    cycle_bound (step s inp1) inp2 <= cycle_bound s inp2.

  (** [cycle_bound_some_le_none]: a held response ([Some d]) is no
      slower than no response ([None]). *)
  Parameter cycle_bound_some_le_none : forall (s : state) (d : mem_cfg.D),
    cycle_bound s (Some d) <= cycle_bound s None.

  (** **init_cycle_bound.** Uniform cap on [cycle_bound] at seeded
      initial states, for every input. *)
  Parameter init_cycle_bound : nat.

  Parameter cycle_bound_init : forall (p : nat * nat) (inp : option mem_cfg.D),
    cycle_bound (init p) inp <= init_cycle_bound.

  (**************************************************************************)
  (** ** The request laws *)

  (** **req_init.** A freshly seeded loader requests the first address
      of its pair. *)
  Parameter req_init : forall (p : nat * nat), req (init p) = Some (fst p).

  (** **req_consistent.** The request window is consistent with the
      output window: unhandled ([out s = None]) iff a request is
      pending ([req s <> None]). *)
  Parameter req_consistent : forall (s : state),
    out s = None <-> req s <> None.

  (** **req_stable_waiting.** With no response ([inp = None]) the
      request is stable: [req (step s None) = req s]. *)
  Parameter req_stable_waiting : forall (s : state) (inp : option mem_cfg.D),
    inp = None -> req (step s inp) = req s.

  (** **req_none_when_done.** Once handled, no request is pending. *)
  Lemma req_none_when_done : forall (s : state),
    out s <> None -> req s = None.
  Proof.
    intros s Hout. destruct (req s) eqn:Er; [| reflexivity].
    exfalso. apply Hout. apply (proj2 (req_consistent s)).
    rewrite Er. discriminate.
  Qed.

  (** **init_out_none.** A freshly seeded loader has handled nothing
      yet. *)
  Lemma init_out_none : forall (p : nat * nat), out (init p) = None.
  Proof.
    intros p. apply (proj2 (req_consistent (init p))).
    rewrite req_init. discriminate.
  Qed.

  (**************************************************************************)
  (** ** The progress law (DECIDE-L5) *)

  (** **progress.** From any state [s] where the in-flight pair is
      **not yet handled** ([out s = None]), holding response [d1]
      reaches an intermediate state within [cycle_bound s (Some d1)],
      and then holding response [d2] reaches a handled state within
      [cycle_bound] of that intermediate state. It is **per-pair**
      (the loader's responsibility is one active pair) and
      **uniformly bounded** (the bound is computable from the state).
      A [Parameter] every implementation must prove (A10: progress
      is a predicate on the state). *)
  Parameter progress : forall (s : state) (d1 d2 : mem_cfg.D),
    out s = None ->
    exists n1 n2,
      n1 <= cycle_bound s (Some d1) /\
      n2 <= cycle_bound (iter (fun s' => step s' (Some d1)) n1 s) (Some d2) /\
      out (iter (fun s' => step s' (Some d2)) n2
             (iter (fun s' => step s' (Some d1)) n1 s)) <> None.

  (**************************************************************************)
  (** ** The [sig] waveform and the folded progress law *)

  (** [sig_state c s] is the **state waveform** of the loader from
      start state [s], fed by the word view [c]: the [Rtl.sig]
      trajectory of [feed_step c] driven by the constant [tt] input
      (a named instance of [unfold], A2/A3). *)
  Definition sig_state (c : nat -> mem_cfg.D) (s : state) : Rtl.sig state :=
    unfold s (fun st _ => feed_step c st) (sig_const tt).

  (** The waveform is the [feed_traj] trajectory. *)
  Lemma sig_state_iter : forall (c : nat -> mem_cfg.D) (s : state) (k : nat),
    sig_state c s k = iter (feed_step c) k s.
  Proof. intros c s k. unfold sig_state. apply sig_iter. Qed.

  (** **progress_sig.** The **folded** form of the two-phase
      progress law for the fed trajectory: from an unhandled start
      state, a response is produced within [2 * cycle_bound s None]
      on the [sig_state c] waveform, stated as a [LeadsTo] so the
      [Ltl]/[LtlTac] layer fires on it. Each phase is bounded by
      [cycle_bound s None] via [cycle_bound_some_le_none] and
      [cycle_bound_step_mono] (iterated). Stated as a [Parameter]:
      the held-response [progress] law alone does not determine the
      fed trajectory (a step's effect may depend on the response
      value, not only on its presence), so this feed-progress law is
      discharged by implementations alongside [progress]. *)
  Parameter progress_sig : forall (c : nat -> mem_cfg.D) (s : state),
    out s = None ->
    LeadsTo (2 * cycle_bound s None)
      (fun k => k = 0 /\ out s = None)
      (fun k => out (sig_state c s k) <> None).

  (**************************************************************************)
  (** ** The correspondence law (P1) *)

  (** **corr_prepare.** From the initial state [init p], there is a
      cycle [k] within [2 * cycle_bound (init p) None] at which the
      fed trajectory has **handled** the in-flight pair, and at [k]
      the [out] window equals the logical specification
      [prepare c p]'s result (as a [PrepareRes]). *)
  Parameter corr_prepare : forall (p : nat * nat) (c : nat -> mem_cfg.D),
    exists k, k <= 2 * cycle_bound (init p) None /\
      match prepare c p with
      | Some (pa1, pa2) =>
          out (feed_traj c k (init p)) = Some (PPair ctx.A ctx.P pa1 pa2)
      | None =>
          out (feed_traj c k (init p)) = Some (PFail ctx.A ctx.P)
      end.

  (** **corr_prepare_done.** At any fed iterate whose [out] is a
      [PPair], the logical specification [prepare c p] produced
      exactly that pair. *)
  Parameter corr_prepare_done : forall (p : nat * nat) (c : nat -> mem_cfg.D)
        (k : nat) (pa1 pa2 : PreparedAgent ctx.A ctx.P),
    out (feed_traj c k (init p)) = Some (PPair ctx.A ctx.P pa1 pa2) ->
    prepare c p = Some (pa1, pa2).

  (**************************************************************************)
  (** ** The in-flight window (A10) *)

  (** [in_flight s] is [true] iff a pair is **in flight** in the state
      [s] (the in-flight pair has not yet been handled, i.e. [out s = None]).
      It is the A10 quiescence predicate: the protocol's readiness-check
      consults it before presenting a new pair. *)
  Parameter in_flight : state -> bool.

  (** **in_flight_consistent.** The [in_flight] window is
      **consistent** with the [out] window: [in_flight s = true <-> out s = None]
      (a pair is in flight iff not yet handled). *)
  Parameter in_flight_consistent : forall (s : state),
    in_flight s = true <-> out s = None.

  (** **out_stable.** The [out] window is **value-stable** once
      handled: a produced response is the same response in all
      subsequent states, for every input. Stronger than [out_sticky]
      ([<> None]); required by the A7b wiring (issue #76), which
      feeds the [RhsShape] part the LHS label pair read from [out]
      on every [CtlPrepare] cycle — the input must not change while
      [Rhs] runs its progress iteration. *)
  Parameter out_stable : forall (s : state) (inp : option mem_cfg.D),
    out s <> None -> out (step s inp) = out s.

  (** **out_sticky.** The [out] window is **sticky**: once a response
      has been produced, it remains available in all subsequent
      states, for every input. Derived from [out_stable]. *)
  Lemma out_sticky : forall (s : state) (inp : option mem_cfg.D),
    out s <> None -> out (step s inp) <> None.
  Proof.
    intros s inp H. rewrite (out_stable s inp H). exact H.
  Qed.

End LoaderSig.
