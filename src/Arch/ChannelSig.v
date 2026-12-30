(**
 * ChannelSig — the channel interface
 *)

(** A **channel** is the request/response handshake between a requester
    ([RequesterSig], from [Protocol]) and a responder ([ChannelResponder],
    below) over a shared [ProtocolParams] [p], in the **generalized**
    shape used by the [ProtoGet] / [ProtoAlloc] / [ProtoSave] /
    [ProtoFree] functors: a joint [state] (protocol phase + requester
    auxiliary state + a per-transaction snapshot), a [pstep] taking the
    **live** responder state as a separate argument, and the per-cycle
    trajectory [PQ] into [state * Resp.t]. This file is the **interface
    only**: [ChannelSig] is an abstract signature over that shape;
    [MakeChannelSig] is the single generic wrapper that turns a
    [ChannelBody] (the raw shape) into a [ChannelSig] (the shape + the
    folded [sig_state] / [progress_sig] laws). There is no generic
    protocol construction: the controller uses the generalized shape,
    with each [Proto*] functor re-deriving its own [pprogress] /
    [pcorrect]. *)

(** **Channel width (communication cost).** Every channel carries a
    [ChannelWidth] bundle — a **compute-unit signature-level parameter**:
    [width] (bits moved per cycle), [width_pos], [size] (the payload of
    a request, in bits), and [size_pos] (every request carries at least
    one payload bit). Each future instance supplies its **own** [width];
    the channel's [cycle_bound] adds the transfer cost
    [transfer_cycles width (size r)] = ceil([size r] / [width]) cycles to
    the responder's bound, so communication cost is *estimated from the
    signature parameters*, not hidden in a proof. *)

(** **No circularity.** [ChannelSig] / [MakeChannelSig] depend only on
    [ClockCfg], [ProtocolParams], the role Sigs, and [Rtl]/[Ltl]; the
    connector instantiates channels from them. The four protocol FSMs stay
    in the connector as instances. *)

(** **Layering.** [ChannelSig] sits in the **[Arch] layer**, above
    [ClockDomain], [Util], [Rtl], [Ltl], [LtlTac], [Protocol], and the
    role Sigs. *)

(**************************************************************************)
Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Logic.Classical_Prop.
Require Import LamaGraph.Arch.ClockDomain.
Require Import LamaGraph.Arch.Util.
Require Import LamaGraph.Arch.Tactics.
Require Import LamaGraph.Arch.Rtl.
Require Import LamaGraph.Arch.Ltl.
Require Import LamaGraph.Arch.LtlTac.
Require Import LamaGraph.Arch.Protocol.

(**************************************************************************)
(** ** The shared protocol phase *)

(** [ChannelPhase] is the **single** phase type of every channel (the four
    [Proto*] functors previously each defined an identical copy). Sharing it
    is what makes [phase_of] / [is_done] / [is_handshake] generic. *)
Inductive ChannelPhase := CheckReady | Request | Wait | Done.

(**************************************************************************)
(** ** Transfer cost *)

(** [transfer_cycles width bits] is the number of cycles to move [bits]
    payload bits over a channel of [width] bits per cycle: the ceiling of
    [bits / width]. *)
Definition transfer_cycles (width bits : nat) : nat :=
  (bits + width - 1) / width.

(** A zero-bit payload costs zero cycles (for a positive width). *)
Lemma transfer_cycles_0 (width : nat) :
  0 < width -> transfer_cycles width 0 = 0.
Proof.
  intros Hw. unfold transfer_cycles. apply Nat.div_small. lia.
Qed.

(** The transfer cost covers the payload: [bits <= width * transfer_cycles].
    This is what lets a cost-aware bound be used as an upper bound on the
    transfer time. *)
Lemma transfer_cycles_covers (width bits : nat) :
  0 < width -> bits <= transfer_cycles width bits * width.
Proof.
  intros Hw. unfold transfer_cycles.
  pose proof (Nat.div_mod (bits + width - 1) width ltac:(lia)) as Hdm.
  pose proof (Nat.mod_upper_bound (bits + width - 1) width ltac:(lia)) as Hmod.
  lia.
Qed.

(**************************************************************************)
(** ** The width bundle *)

(** [ChannelWidth (p)] is the **compute-unit signature-level parameter
    bundle** of a channel: its [width] (bits per cycle), the proof that the
    width is positive, [size], the payload of a request of type [p.R]
    in bits, and [size_pos], the proof that every request carries at least
    one payload bit. Each channel instance supplies its own bundle; nothing in
    the generic layer fixes a width. *)
Module Type ChannelWidth (p : ProtocolParams).
  (** [width] is the channel's width in bits per cycle. *)
  Parameter width : nat.
  (** The width is positive (a zero-width channel moves nothing). *)
  Parameter width_pos : 0 < width.
  (** [size r] is the payload of the request [r], in bits. *)
  Parameter size : p.R -> nat.
  (** Every request carries at least one payload bit. *)
  Parameter size_pos : forall (r : p.R), 0 < size r.
End ChannelWidth.

(** A positive payload costs at least one cycle (for a positive width):
    [transfer_cycles_covers] bounds the payload by
    [transfer_cycles * width], so a zero cycle count would force a
    zero payload, contradicting [size_pos]. Consumed by
    [cycle_bound_gt_resp] (in [ChannelSigDefs]), which
    uses the positivity to show the cost-aware [cycle_bound] strictly
    exceeds the responder's bound. *)
Module TransferCyclesPos (p : ProtocolParams) (cfg : ChannelWidth p).

  Lemma transfer_cycles_pos (r : p.R) :
    0 < transfer_cycles cfg.width (cfg.size r).
  Proof.
    destruct (Nat.eq_dec (transfer_cycles cfg.width (cfg.size r)) 0)
      as [Hz|Hnz]; [|lia].
    exfalso.
    pose proof (transfer_cycles_covers cfg.width (cfg.size r) cfg.width_pos)
      as Hcov.
    rewrite Hz in Hcov. simpl in Hcov.
    pose proof (cfg.size_pos r). lia.
  Qed.
End TransferCyclesPos.

(**************************************************************************)
(** ** The channel responder role *)

(** [ChannelResponder (p)] is the responder role for a channel: the
    single-port [step] / [out] / [in_flight] / [cycle_bound] port, the
    [progress] law, and the [sig_state] waveform trio. The concrete
    responders ([MakeAllocResponder], [MakeGetResponder], …) carry a
    **snapshot-aware** [resp_valid] (four arguments, base + state), so
    validity is not part of this role: the channel layer only needs the
    port and the [progress] law from the responder, and takes the
    snapshot-aware validity from the [ChannelBody] instead. *)
Module Type ChannelResponder (p : ProtocolParams).
  (** [t] is the responder's opaque state. *)
  Parameter t : Type.
  (** [step s r] advances the responder by one cycle on port input [r]. *)
  Parameter step : t -> option p.R -> t.
  (** [out s r] is the response this cycle. *)
  Parameter out : t -> option p.R -> option p.S.
  (** [in_flight s] is [true] iff a request is in flight in [s]. *)
  Parameter in_flight : t -> bool.
  (** [cycle_bound s r] bounds the cycles to handle the in-flight request. *)
  Parameter cycle_bound : t -> option p.R -> nat.
  (** **progress.** A presented request is handled within [cycle_bound]. *)
  Parameter progress : forall (s : t) (r : option p.R),
    r <> None -> exists n, n <= cycle_bound s r /\
      out (iter (fun s' => step s' r) n s) r <> None.

  (** [sig_state r s] is the **state waveform** of the responder from start
      state [s] with the request [r] **held**: the [Rtl.sig] trajectory of
      the input-specialized step driven by the constant [tt] input (a named
      instance of [unfold], A2/A3). Declared as a [Parameter]: a signature's
      [Definition] / [Lemma] proofs are not inherited by implementors, and
      the single generic home of this trio is [ResponderSigState] below,
      which responders [Include] instead of restating it. *)
  Parameter sig_state : option p.R -> t -> Rtl.sig t.

  (** The waveform is the held-input [iter] trajectory. *)
  Parameter sig_state_iter : forall (r : option p.R) (s : t) (k : nat),
    sig_state r s k = iter (fun s' => step s' r) k s.

  (** **progress_sig.** The **folded** form of [progress]: from cycle 0
      with the request [r] presented, a response appears within
      [cycle_bound s r] on the [sig_state] waveform — stated as a
      [LeadsTo] so the [Ltl]/[LtlTac] layer fires on it. Derived from the
      unfolded [progress] via [sig_state_iter] — no new guardrail is
      imposed on implementations. *)
  Parameter progress_sig : forall (s : t) (r : option p.R), r <> None ->
    LeadsTo (cycle_bound s r)
      (fun k => k = 0 /\ r <> None)
      (fun k => out (sig_state r s k) r <> None).
End ChannelResponder.

(**************************************************************************)
(** ** The generic responder waveform layer *)

(** [ResponderShape] bundles the inputs of the responder waveform
    layer: a state type [t], request / response types [R] / [S], a
    [step], an [out], a [cycle_bound] and the unfolded [progress]
    law. Rocq functors take module (type) binders only, never term
    binders such as [Type], so these term-level inputs are bundled
    in this module type and the functor below takes a single
    [ResponderShape] argument. *)
Module Type ResponderShape.
  Parameter t : Type.
  Parameter R : Type.
  Parameter S : Type.
  Parameter step : t -> option R -> t.
  Parameter out : t -> option R -> option S.
  Parameter cycle_bound : t -> option R -> nat.
  Parameter progress : forall (s : t) (r : option R), r <> None ->
    exists n, n <= cycle_bound s r /\
      out (iter (fun s' => step s' r) n s) r <> None.
End ResponderShape.

(** [ResponderSigState] is the **single** generic home of the responder
    [sig_state] / [sig_state_iter] / [progress_sig] trio: given a
    [ResponderShape] [P], it derives the held-input state waveform
    and its folded [LeadsTo] form. The concrete responders
    ([MakeAllocResponder], [MakeFreeResponder], [MakeGetResponder],
    [MakeSaveResponder]) supply a local, **unannotated** [Params]
    aliasing their own [t] / [step] / [out] / [cycle_bound] /
    [progress] (annotating it with [ResponderShape] would seal its
    definitions and break the [ChannelResponder] signature match on
    [sig_state]) and [Include] an instantiation of this functor
    instead of restating the trio. This is the role-only waveform
    layer: it carries no validity contract and no snapshot awareness. *)
Module ResponderSigState (P : ResponderShape).

  (** [sig_state r s] is the **state waveform** of the responder from start
      state [s] with the request [r] **held**: the [Rtl.sig] trajectory of
      the input-specialized step driven by the constant [tt] input (a named
      instance of [unfold], A2/A3). *)
  Definition sig_state (r : option P.R) (s : P.t) : Rtl.sig P.t :=
    unfold s (fun st _ => P.step st r) (sig_const tt).

  (** The waveform is the held-input [iter] trajectory. *)
  Lemma sig_state_iter : forall (r : option P.R) (s : P.t) (k : nat),
    sig_state r s k = iter (fun s' => P.step s' r) k s.
  Proof. intros r s k. unfold sig_state. apply sig_iter. Qed.

  (** **progress_sig.** The **folded** form of [progress]: from cycle 0
      with the request [r] presented, a response appears within
      [P.cycle_bound s r] on the [sig_state] waveform — stated as a
      [LeadsTo] so the [Ltl]/[LtlTac] layer fires on it. Derived from the
      unfolded [progress] via [sig_state_iter] — no new guardrail is
      imposed on implementations. *)
  Lemma progress_sig : forall (s : P.t) (r : option P.R), r <> None ->
    LeadsTo (P.cycle_bound s r)
      (fun k => k = 0 /\ r <> None)
      (fun k => P.out (sig_state r s k) r <> None).
  Proof.
    intros s r Hr. ltl_progress (P.progress s r Hr) sig_state_iter.
  Qed.
End ResponderSigState.

(**************************************************************************)
(** ** The channel body (the generalized shape) *)

(** [ChannelBody (p) (cfg) (Req) (Resp)] is the **generalized shape** of
    a channel: the snapshot type [Snap], the joint [state], the phase
    window [phase_of], the [pstep] (live responder state threaded in), the
    trajectory [PQ] and its one-step law, the snapshot-aware [resp_valid]
    window, and the two unfolded laws. Implementations are the [Proto*]
    functors; they supply exactly these [Parameter] items. The folded
    [sig_state] / [progress_sig] laws are derived from them once in
    [ChannelSigDefs] below. *)
Module Type ChannelBody (p : ProtocolParams) (cfg : ChannelWidth p)
    (Req : RequesterSig p) (Resp : ChannelResponder p).

  (** [Snap] is the per-transaction snapshot carried in the joint state
      (e.g. the frozen storage / allocator state at transaction start). *)
  Parameter Snap : Type.

  (** [state] is the joint state: [ChannelPhase * Req.t * Snap]. Opaque
      here; implementations define it as that product. *)
  Parameter state : Type.

  (** [phase_of] is the phase window into the joint state. *)
  Parameter phase_of : state -> ChannelPhase.

  (** [pstep st live] advances the joint state by one cycle, given the
      **live** responder state [live] (D2). Returns the next joint state
      and the request presented on the port this cycle. *)
  Parameter pstep : state -> Resp.t -> state * option p.R.

  (** [PQ rq snap live c] is the per-cycle trajectory: the joint state and
      the live responder state after [c] cycles from the requester state
      [rq], the snapshot [snap], and the live responder state [live].
      [PQ ... 0] starts in [Request]; each [S c] step is one [pstep] plus
      one responder step. *)
  Parameter PQ : Req.t -> Snap -> Resp.t -> nat -> state * Resp.t.

  (** **PQ_step.** The one-step unfolding of [PQ]: cycle [S k] is one
      [pstep] (driven by the live responder state at cycle [k]) plus one
      responder step. Implementations prove it by [reflexivity] (it is
      definitional in the [Fixpoint]); the signature needs it as a law
      because [PQ] is opaque here. *)
  Parameter PQ_step : forall (rq : Req.t) (snap : Snap) (live : Resp.t)
      (k : nat),
    PQ rq snap live (S k)
      = (fst (pstep (fst (PQ rq snap live k)) (snd (PQ rq snap live k))),
         Resp.step (snd (PQ rq snap live k))
           (snd (pstep (fst (PQ rq snap live k)) (snd (PQ rq snap live k))))).

  (** [resp_valid base s r resp] is the snapshot-aware response-validity
      window: [resp] is a valid response to [r] from the snapshot [base]
      when the responder is in state [s]. *)
  Parameter resp_valid : Resp.t -> Resp.t -> option p.R -> p.S -> Prop.

  (** **pprogress.** From a requester state with a request presented
      ([Req.req rq = Some r]) and a quiescent live responder
      ([Resp.in_flight live = false]), the channel reaches [Done] within
      [Resp.cycle_bound live (Some r) + 1] cycles, at a cycle [c > 0] whose
      preceding responder state is exactly the held-request trajectory
      ([snd (PQ ... (c - 1)) = iter (fun s' => Resp.step s' (Some r))
      (c - 1) live]). This is the uniform core of the four [Proto*]
      [pprogress] laws (the [ProtoAlloc] / [ProtoFree] first-[Done]
      minimality is a refinement, not needed here). *)
  Parameter pprogress : forall (rq : Req.t) (snap : Snap) (live : Resp.t)
      (r : p.R),
    Req.req rq = Some r -> Resp.in_flight live = false ->
    exists c, c <= Resp.cycle_bound live (Some r) + 1 /\
      phase_of (fst (PQ rq snap live c)) = Done /\ c > 0 /\
      snd (PQ rq snap live (c - 1))
        = iter (fun s' => Resp.step s' (Some r)) (c - 1) live.

  (** **correct.** A response produced on the held-request trajectory from
      [live] is valid from the snapshot [base]. *)
  Parameter correct : forall (base live : Resp.t) (r : p.R) (s : p.S)
      (n : nat),
    Resp.out (iter (fun s' => Resp.step s' (Some r)) n live) (Some r)
      = Some s ->
    resp_valid base (iter (fun s' => Resp.step s' (Some r)) n live)
      (Some r) s.

End ChannelBody.

(**************************************************************************)
(** ** The channel derived laws (single home) *)

(** [ChannelSigDefs (clk) (p) (cfg) (Req) (Resp) (Body)] is the **single
    generic home** of the channel's derived waveform / folded laws: given a
    [ChannelBody] [Body], it derives the [sig_state] / [is_done_at] /
    [is_handshake_at] / [cycle_bound] definitions and the
    [cycle_bound_gt_resp] / [sig_state_0] / [sig_state_step] /
    [progress_sig] lemmas, once. [ChannelSig] declares these fields as
    [Parameter]s: a signature's [Definition] / [Lemma] proofs are not
    inherited by implementors, so restating them in both the type and the
    wrapper would duplicate them. [MakeChannelSig] is therefore just an
    [Include] of this functor, and each [Proto*] supplies a thin [Body]
    alias module. *)
Module ChannelSigDefs (clk : ClockCfg) (p : ProtocolParams)
    (cfg : ChannelWidth p) (Req : RequesterSig p) (Resp : ChannelResponder p)
    (Body : ChannelBody p cfg Req Resp).
  Include Body.
  (** [sig_state rq snap live] is the **state waveform** of the channel
      from the requester state [rq], snapshot [snap], and live responder
      state [live]: the [Rtl.sig] projection of the [PQ] trajectory. It is
      a definition over [PQ], so every implementation inherits it — the
      trajectory *is* the waveform, by construction. *)
  Definition sig_state (rq : Req.t) (snap : Snap) (live : Resp.t) :
    Rtl.sig state :=
    fun k => fst (PQ rq snap live k).

  (** [is_done_at rq snap live c] holds iff the trajectory at cycle [c] is
      in the [Done] phase. *)
  Definition is_done_at (rq : Req.t) (snap : Snap) (live : Resp.t)
      (c : nat) : Prop :=
    phase_of (sig_state rq snap live c) = Done.

  (** [is_handshake_at rq snap live c] holds iff the trajectory at cycle
      [c] is in the [Request] or [Wait] phase. *)
  Definition is_handshake_at (rq : Req.t) (snap : Snap) (live : Resp.t)
      (c : nat) : Prop :=
    phase_of (sig_state rq snap live c) = Request \/
    phase_of (sig_state rq snap live c) = Wait.

  (** [cycle_bound live r] is the **cost-aware** bound on the cycles to
      [Done]: the responder's bound, plus one presentation cycle, plus the
      transfer cost of the request payload at the channel's [width]. *)
  Definition cycle_bound (live : Resp.t) (r : p.R) : nat :=
    Resp.cycle_bound live (Some r) + 1
    + transfer_cycles cfg.width (cfg.size r).

  Module TCP := TransferCyclesPos p cfg.
  (** The cost-aware [cycle_bound] strictly exceeds the responder's
      bound: the presentation cycle and the (positive) transfer cost
      add at least one cycle. *)
  Lemma cycle_bound_gt_resp : forall (live : Resp.t) (r : p.R),
    Resp.cycle_bound live (Some r) < cycle_bound live r.
  Proof.
    intros live r. unfold cycle_bound.
    pose proof (TCP.transfer_cycles_pos r) as Hpos.
    lia.
  Qed.

  (** The waveform starts at the [PQ] base state. *)
  Lemma sig_state_0 : forall (rq : Req.t) (snap : Snap) (live : Resp.t),
    sig_state rq snap live 0 = fst (PQ rq snap live 0).
  Proof. reflexivity. Qed.

  (** The waveform advances by one [pstep] per cycle. *)
  Lemma sig_state_step : forall (rq : Req.t) (snap : Snap) (live : Resp.t)
      (k : nat),
    sig_state rq snap live (S k)
      = fst (pstep (fst (PQ rq snap live k)) (snd (PQ rq snap live k))).
  Proof.
    intros rq snap live k. unfold sig_state. rewrite PQ_step. reflexivity.
  Qed.

  (** **progress_sig.** The **folded** form of [pprogress]: from a cycle
      where the request is presented and the responder is quiescent, the
      channel reaches [Done] within [cycle_bound live r] on the [sig_state]
      waveform — stated as a [LeadsTo] over [Rtl.sig Prop], so the
      [Ltl]/[LtlTac] layer fires on it. Derived from the unfolded
      [pprogress] via [sig_state] — no new guardrail is imposed on
      implementations. *)
  Lemma progress_sig : forall (rq : Req.t) (snap : Snap) (live : Resp.t)
      (r : p.R),
    Req.req rq = Some r -> Resp.in_flight live = false ->
    LeadsTo (cycle_bound live r)
      (fun k => k = 0 /\ Req.req rq = Some r /\ Resp.in_flight live = false)
      (fun k => phase_of (sig_state rq snap live k) = Done).
  Proof.
    intros rq snap live r Hreq Hidle. ltl_leadsto.
    destruct Hphi as [Hk0 _]. subst k.
    destruct (pprogress rq snap live r Hreq Hidle) as [c [Hc [Hdone _]]].
    exists c. split; [unfold cycle_bound; lia|]. exact Hdone.
  Qed.
End ChannelSigDefs.

(**************************************************************************)
(** ** The channel signature (body + folded laws) *)

(** [ChannelSig (clk) (p) (cfg) (Req) (Resp)] is the **channel interface**:
    the [ChannelBody] shape plus the folded waveform laws. The derived
    fields are [Parameter]s — the single proofs live in [ChannelSigDefs]
    above (a signature's [Definition] / [Lemma] proofs are not inherited
    by implementors, so they cannot be stated with proofs here).
    [clk] pins the clock domain (A4) even though the handshake itself is
    clock-agnostic at this level. *)
Module Type ChannelSig (clk : ClockCfg) (p : ProtocolParams)
    (cfg : ChannelWidth p) (Req : RequesterSig p) (Resp : ChannelResponder p).
  Include (ChannelBody p cfg Req Resp).
  (** [sig_state rq snap live] is the **state waveform** of the channel
      from the requester state [rq], snapshot [snap], and live responder
      state [live]: the [Rtl.sig] projection of the [PQ] trajectory. *)
  Parameter sig_state : Req.t -> Snap -> Resp.t -> Rtl.sig state.

  (** [is_done_at rq snap live c] holds iff the trajectory at cycle [c] is
      in the [Done] phase. *)
  Parameter is_done_at : Req.t -> Snap -> Resp.t -> nat -> Prop.

  (** [is_handshake_at rq snap live c] holds iff the trajectory at cycle
      [c] is in the [Request] or [Wait] phase. *)
  Parameter is_handshake_at : Req.t -> Snap -> Resp.t -> nat -> Prop.

  (** [cycle_bound live r] is the **cost-aware** bound on the cycles to
      [Done]: the responder's bound, plus one presentation cycle, plus the
      transfer cost of the request payload at the channel's [width]. *)
  Parameter cycle_bound : Resp.t -> p.R -> nat.

  (** The cost-aware [cycle_bound] strictly exceeds the responder's
      bound: the presentation cycle and the (positive) transfer cost
      add at least one cycle. *)
  Parameter cycle_bound_gt_resp : forall (live : Resp.t) (r : p.R),
    Resp.cycle_bound live (Some r) < cycle_bound live r.

  (** The waveform starts at the [PQ] base state. *)
  Parameter sig_state_0 : forall (rq : Req.t) (snap : Snap) (live : Resp.t),
    sig_state rq snap live 0 = fst (PQ rq snap live 0).

  (** The waveform advances by one [pstep] per cycle. *)
  Parameter sig_state_step : forall (rq : Req.t) (snap : Snap) (live : Resp.t)
      (k : nat),
    sig_state rq snap live (S k)
      = fst (pstep (fst (PQ rq snap live k)) (snd (PQ rq snap live k))).

  (** **progress_sig.** The **folded** form of [pprogress]: from a cycle
      where the request is presented and the responder is quiescent, the
      channel reaches [Done] within [cycle_bound live r] on the [sig_state]
      waveform — stated as a [LeadsTo] over [Rtl.sig Prop], so the
      [Ltl]/[LtlTac] layer fires on it. Derived from the unfolded
      [pprogress] via [sig_state] — no new guardrail is imposed on
      implementations. *)
  Parameter progress_sig : forall (rq : Req.t) (snap : Snap) (live : Resp.t)
      (r : p.R),
    Req.req rq = Some r -> Resp.in_flight live = false ->
    LeadsTo (cycle_bound live r)
      (fun k => k = 0 /\ Req.req rq = Some r /\ Resp.in_flight live = false)
      (fun k => phase_of (sig_state rq snap live k) = Done).
End ChannelSig.

(**************************************************************************)
(** ** The generic wrapper *)

(** [MakeChannelSig (clk) (p) (cfg) (Req) (Resp) (Body)] turns a
    [ChannelBody] into a [ChannelSig]: it is just an [Include] of
    [ChannelSigDefs] over the body, so the derived waveform and folded
    laws are proved once, in [ChannelSigDefs]. This is the single generic
    construction of the channel layer: each [Proto*] supplies a thin
    [Body] alias module. *)
Module MakeChannelSig (clk : ClockCfg) (p : ProtocolParams)
    (cfg : ChannelWidth p) (Req : RequesterSig p) (Resp : ChannelResponder p)
    (Body : ChannelBody p cfg Req Resp) : ChannelSig clk p cfg Req Resp.
  Include (ChannelSigDefs clk p cfg Req Resp Body).
End MakeChannelSig.

(**************************************************************************)
(** ** Joint-trajectory bridge scheme *)

(** [JointTraj] bundles, for one channel, the generalized trajectory
    [traj] (the [Core] [get_traj] / [alloc_traj] / [free_traj] /
    [save_traj] fixpoints, which start in **any** phase) together with
    the joint-state constructor [mk_state] and the one-step / base
    laws relating [traj] to the channel's [PQ] (which starts in
    [Request] at cycle 0). Both trajectories have the same one-step
    recurrence (one [pstep] plus one [Resp.step]), so those four
    laws are all the correspondence needs. *)

Module Type JointTraj (p : ProtocolParams)
    (Req : RequesterSig p) (Resp : ChannelResponder p).
  (** [state] is the joint state: phase + requester state + snapshot. *)
  Parameter state : Type.
  (** [snap] is the snapshot type carried in the joint state. *)
  Parameter snap : Type.
  (** [pstep st live] advances the joint state by one cycle, given the
      live responder state [live]. *)
  Parameter pstep : state -> Resp.t -> state * option p.R.
  (** [PQ] is the channel trajectory from [Request] at cycle 0. *)
  Parameter PQ : Req.t -> snap -> Resp.t -> nat -> state * Resp.t.
  (** [traj] is the generalized trajectory from an arbitrary entry
      joint state. *)
  Parameter traj : state -> Resp.t -> nat -> state * Resp.t.
  (** [mk_state ph rq snap] is the joint state of phase [ph] with
      requester state [rq] and snapshot [snap]. *)
  Parameter mk_state : ChannelPhase -> Req.t -> snap -> state.
  (** The one-step unfolding of [traj]. *)
  Parameter Htraj_S : forall (st0 : state) (live : Resp.t) (n : nat),
    traj st0 live (S n) =
      let (st, live') := traj st0 live n in
      let (st', resp_in) := pstep st live' in
      (st', Resp.step live' resp_in).
  (** The one-step unfolding of [PQ], in the same let-form. *)
  Parameter HPQ_S : forall (rq : Req.t) (snap0 : snap) (live : Resp.t)
      (n : nat),
    PQ rq snap0 live (S n) =
      let (st, live') := PQ rq snap0 live n in
      let (st', resp_in) := pstep st live' in
      (st', Resp.step live' resp_in).
  (** [PQ] starts in [Request]. *)
  Parameter HPQ_0 : forall (rq : Req.t) (snap0 : snap) (live : Resp.t),
    PQ rq snap0 live 0 = (mk_state Request rq snap0, live).
  (** [traj] starts at its entry state. *)
  Parameter Htraj_0 : forall (st0 : state) (live : Resp.t),
    traj st0 live 0 = (st0, live).
End JointTraj.

(** [JointTrajBridge] is the **single** proof of the joint-state vs
    [PQ] trajectory correspondence for every channel, from a
    [JointTraj] bundle. The [CheckReady] -> [Request] entry step
    ([Hstep]) is a hypothesis of [traj_from_checkready], not of the
    functor, since it depends on the entry requester state. Instances
    ([get_traj_from_checkready], [alloc_traj_from_checkready],
    [free_traj_from_checkready{,2}], [get_traj_from_request]) supply
    the bundle from their [Ctrl.P*] windows and discharge it by
    [reflexivity] (the [S] / base laws) and [Hstep] by
    [cbn; rewrite Hreq, Hidle], keeping their statements verbatim.

    The bundle takes the concrete [state] / [snap] / [pstep] / [PQ]
    windows rather than a [ChannelBody] itself: through the [Core]
    parameter projection, [Body.state] / [Body.Snap] do not unfold
    (even for [fst] / [destruct]), which is why the [Infra*] lemmas
    have always used [Ctrl.P*.PQ] / [Ctrl.P*.pstep] directly. The
    bundle re-bundles exactly those windows; [ChannelBody] still
    folds [PQ_step] / [pprogress] / [correct] for the [Sig] layer. *)

Module JointTrajBridge
  (p : ProtocolParams)
  (Req : RequesterSig p) (Resp : ChannelResponder p)
  (T : JointTraj p Req Resp).

  Lemma traj_from_request (rq : Req.t) (snap : T.snap) (live : Resp.t)
      (n : nat) :
    T.traj (T.mk_state Request rq snap) live n = T.PQ rq snap live n.
  Proof.
    induction n as [| n IH].
    - rewrite (T.Htraj_0 _ _). rewrite (T.HPQ_0 _ _ _). reflexivity.
    - rewrite (T.Htraj_S _ _ n). rewrite (T.HPQ_S _ _ _ n). rewrite IH.
      cbn_unlet_cbn. reflexivity.
  Qed.

  Lemma traj_from_checkready (rq : Req.t) (snap : T.snap) (live : Resp.t)
      (r : p.R)
      (Hreq : Req.req rq = Some r) (Hidle : Resp.in_flight live = false)
      (Hstep : T.pstep (T.mk_state CheckReady rq snap) live
                = (T.mk_state Request (Req.step rq) snap, None))
      (c : nat) :
    T.traj (T.mk_state CheckReady rq snap) live (S c)
      = T.PQ (Req.step rq) snap (Resp.step live None) c.
  Proof.
    induction c as [| c IH].
    - rewrite (T.Htraj_S _ _ 0). rewrite (T.Htraj_0 _ _).
      rewrite (T.HPQ_0 _ _ _). cbn [fst snd]. rewrite Hstep. reflexivity.
    - rewrite (T.Htraj_S _ _ (S c)). rewrite (T.HPQ_S _ _ _ c). rewrite IH.
      cbn_unlet_cbn. reflexivity.
  Qed.

End JointTrajBridge.

(**************************************************************************)
(** ** Channel progress scheme *)

(** [ChannelHandshake] bundles, for one channel, the **raw windows** its
    [pprogress] proof needs: the joint [state], the snapshot type [snap],
    [phase_of], [pstep], the [PQ] trajectory, and the [handshake]
    predicate — a state is in the handshake with requester state [rq'] and
    snapshot [snap0] iff it is in [Request] or [Wait] carrying exactly
    those. The step facts ([Hhandshake_req] / [_done] / [_wait]) are the
    only channel-specific content of the [pstep] in the handshake: the
    request is presented, a response moves to [Done], and no response
    holds [Wait] with the stepped requester. As with [JointTraj], the
    bundle takes the concrete windows rather than a [ChannelBody] itself,
    so its facts are discharged by [simpl] / [rewrite] on the concrete
    [pstep] definitions. *)

Module Type ChannelHandshake (p : ProtocolParams)
    (Req : RequesterSig p) (Resp : ChannelResponder p).
  (** [state] is the joint state: phase + requester state + snapshot. *)
  Parameter state : Type.
  (** [snap] is the snapshot type carried in the joint state. *)
  Parameter snap : Type.
  (** [phase_of] is the phase window into the joint state. *)
  Parameter phase_of : state -> ChannelPhase.
  (** [pstep st live] advances the joint state by one cycle, given the
      live responder state [live]. *)
  Parameter pstep : state -> Resp.t -> state * option p.R.
  (** [PQ] is the channel trajectory from [Request] at cycle 0. *)
  Parameter PQ : Req.t -> snap -> Resp.t -> nat -> state * Resp.t.
  (** [handshake st rq' snap0] holds iff [st] is in [Request] or [Wait]
      carrying requester state [rq'] and snapshot [snap0]. *)
  Parameter handshake : state -> Req.t -> snap -> Prop.
  (** The one-step unfolding of [PQ]. *)
  Parameter HPQ_S : forall (rq : Req.t) (snap0 : snap) (live : Resp.t)
      (n : nat),
    PQ rq snap0 live (S n) =
      let (st, live') := PQ rq snap0 live n in
      let (st', resp_in) := pstep st live' in
      (st', Resp.step live' resp_in).
  (** [PQ] starts in the handshake with the entry requester state. *)
  Parameter HPQ_0 : forall (rq : Req.t) (snap0 : snap) (live : Resp.t),
    handshake (fst (PQ rq snap0 live 0)) rq snap0 /\
    snd (PQ rq snap0 live 0) = live.
  (** A handshake state is never [Done]. *)
  Parameter Hhandshake_not_done : forall (st : state) (rq' : Req.t)
      (snap0 : snap),
    handshake st rq' snap0 -> phase_of st <> Done.
  (** A handshake state is in [Request] or [Wait]. *)
  Parameter Hhandshake_phase : forall (st : state) (rq' : Req.t)
      (snap0 : snap),
    handshake st rq' snap0 ->
    phase_of st = Request \/ phase_of st = Wait.
  (** In the handshake, the request presented is the held request. *)
  Parameter Hhandshake_req : forall (st : state) (rq' : Req.t)
      (snap0 : snap) (live' : Resp.t) (r : p.R),
    handshake st rq' snap0 -> Req.req rq' = Some r ->
    snd (pstep st live') = Some r.
  (** In the handshake, an available response moves to [Done]. *)
  Parameter Hhandshake_done : forall (st : state) (rq' : Req.t)
      (snap0 : snap) (live' : Resp.t) (r : p.R),
    handshake st rq' snap0 -> Req.req rq' = Some r ->
    Resp.out live' (Some r) <> None ->
    phase_of (fst (pstep st live')) = Done.
  (** In the handshake, no response holds [Wait] with the stepped
      requester. *)
  Parameter Hhandshake_wait : forall (st : state) (rq' : Req.t)
      (snap0 : snap) (live' : Resp.t) (r : p.R),
    handshake st rq' snap0 -> Req.req rq' = Some r ->
    Resp.out live' (Some r) = None ->
    handshake (fst (pstep st live')) (Req.step rq') snap0.
End ChannelHandshake.

(**************************************************************************)
(** ** The generic handshake machine *)

(** The handshake machine shared by [ProtoGet] / [ProtoSave], proved
    **once** here. The four [Proto*] machines were byte-identical modulo
    channel names, so the machine is a term-level core
    ([handshake_pstep] / [handshake_phase_of] / [handshake_pred] and
    their five laws), polymorphic over the requester / responder state
    and request / response types and over the role operations.
    [ProtoGet] and [ProtoSave] alias their [pstep] / [PQ] /
    [phase_of] to the core, applied to their **concrete** requester /
    responder operations, so type inference picks the concrete request
    type ([unit] / [nat] / [nat * nat]) rather than a channel
    parameter's [p.R] projection: downstream proofs destruct / rewrite
    on the concrete [match] on [option] in [pstep] (e.g. the
    [CheckReady] readiness test), and that syntactic matching
    distinguishes [option unit] from [option p_get.R] even though they
    are convertible. A pure module functor over [RequesterSig] /
    [ChannelResponder] would seal the roles through those signatures
    and reintroduce the [p.R] projection in every [Proto*] [pstep],
    breaking those proofs without changing any statement.
    [ProtoAlloc] and [ProtoFree] keep local [pstep] / [PQ] /
    [phase_of] definitions: their downstream proofs reduce on the
    local match form via [cbn [delta]] lists, which do not unfold
    through the alias. *)

Definition handshake_pstep {RQ RT R SP : Type}
    (rq_step : RQ -> RQ) (rq_req : RQ -> option R)
    (rq_consume : RQ -> SP -> RQ)
    (resp_out : RT -> option R -> option SP)
    (resp_in_flight : RT -> bool)
    (st : ChannelPhase * RQ * RT) (live : RT) :
    (ChannelPhase * RQ * RT) * option R :=
  match st with
  | (CheckReady, rq, snap0) =>
      let rq' := rq_step rq in
      let ready := andb (match rq_req rq with
                         | None => false
                         | Some _ => true end)
                    (negb (resp_in_flight live)) in
      let phase' := if ready then Request else CheckReady in
      ((phase', rq', snap0), None)
  | (Request, rq, snap0) =>
      let rq' := rq_step rq in
      let resp_in := rq_req rq in
      let out := resp_out live resp_in in
      let phase' := match out with
                    | None => Wait
                    | Some _ => Done end in
      ((phase', rq', snap0), resp_in)
  | (Wait, rq, snap0) =>
      let rq' := rq_step rq in
      let resp_in := rq_req rq in
      let out := resp_out live resp_in in
      let phase' := match out with
                    | None => Wait
                    | Some _ => Done end in
      ((phase', rq', snap0), resp_in)
  | (Done, rq, snap0) =>
      let resp_in := rq_req rq in
      match resp_out live resp_in with
      | Some s =>
          let rq' := rq_consume rq s in
          ((CheckReady, rq', snap0), None)
      | None =>
          ((CheckReady, rq, snap0), None)
      end
  end.

Definition handshake_phase_of {RQ RT : Type}
    (st : ChannelPhase * RQ * RT) : ChannelPhase :=
  match st with (ph, _, _) => ph end.

(** [handshake_pred st rq' snap0] holds iff [st] is in [Request] or
    [Wait] carrying requester state [rq'] and snapshot [snap0]. *)
Definition handshake_pred {RQ RT : Type}
    (st : ChannelPhase * RQ * RT) (rq' : RQ) (snap0 : RT) : Prop :=
  st = (Request, rq', snap0) \/ st = (Wait, rq', snap0).

(** [handshake_PQ] is the trajectory of the handshake machine from
    [Request] at cycle 0: each step applies [handshake_pstep] to the
    joint state and [resp_step] to the live responder state. Only
    [ProtoGet] and [ProtoSave] alias their [PQ] to this fixpoint
    (with their concrete operations), so the one-step and
    initial-cycle facts below transport by [exact] for them;
    [ProtoAlloc] and [ProtoFree] keep local [PQ] fixpoints. *)
Fixpoint handshake_PQ {RQ RT R SP : Type}
    (rq_step : RQ -> RQ) (rq_req : RQ -> option R)
    (rq_consume : RQ -> SP -> RQ)
    (resp_out : RT -> option R -> option SP)
    (resp_in_flight : RT -> bool)
    (resp_step : RT -> option R -> RT)
    (rq : RQ) (snap0 : RT) (live : RT) (c : nat) :
    (ChannelPhase * RQ * RT) * RT :=
  match c with
  | 0 => ((Request, rq, snap0), live)
  | S c' =>
      let (st_prev, resp_prev) :=
        handshake_PQ rq_step rq_req rq_consume resp_out resp_in_flight
          resp_step rq snap0 live c' in
      let (st, resp_in) :=
        handshake_pstep rq_step rq_req rq_consume resp_out
          resp_in_flight st_prev resp_prev in
      (st, resp_step resp_prev resp_in)
  end.

Lemma handshake_HPQ_S {RQ RT R SP : Type}
    (rq_step : RQ -> RQ) (rq_req : RQ -> option R)
    (rq_consume : RQ -> SP -> RQ)
    (resp_out : RT -> option R -> option SP)
    (resp_in_flight : RT -> bool)
    (resp_step : RT -> option R -> RT) :
  forall (rq : RQ) (snap0 : RT) (live : RT) (n : nat),
    handshake_PQ rq_step rq_req rq_consume resp_out resp_in_flight
      resp_step rq snap0 live (S n) =
      let (st, live') :=
        handshake_PQ rq_step rq_req rq_consume resp_out resp_in_flight
          resp_step rq snap0 live n in
      let (st', resp_in) :=
        handshake_pstep rq_step rq_req rq_consume resp_out
          resp_in_flight st live' in
      (st', resp_step live' resp_in).
Proof. reflexivity. Qed.

Lemma handshake_HPQ_0 {RQ RT R SP : Type}
    (rq_step : RQ -> RQ) (rq_req : RQ -> option R)
    (rq_consume : RQ -> SP -> RQ)
    (resp_out : RT -> option R -> option SP)
    (resp_in_flight : RT -> bool)
    (resp_step : RT -> option R -> RT) :
  forall (rq : RQ) (snap0 : RT) (live : RT),
    handshake_pred (fst (handshake_PQ rq_step rq_req rq_consume resp_out
      resp_in_flight resp_step rq snap0 live 0)) rq snap0 /\
    snd (handshake_PQ rq_step rq_req rq_consume resp_out resp_in_flight
      resp_step rq snap0 live 0) = live.
Proof.
  intros rq snap0 live. split; [left; reflexivity | reflexivity].
Qed.

Lemma handshake_PQ_step {RQ RT R SP : Type}
    (rq_step : RQ -> RQ) (rq_req : RQ -> option R)
    (rq_consume : RQ -> SP -> RQ)
    (resp_out : RT -> option R -> option SP)
    (resp_in_flight : RT -> bool)
    (resp_step : RT -> option R -> RT) :
  forall (rq : RQ) (snap0 : RT) (live : RT) (k : nat),
    handshake_PQ rq_step rq_req rq_consume resp_out resp_in_flight
      resp_step rq snap0 live (S k) =
      (fst (handshake_pstep rq_step rq_req rq_consume resp_out
              resp_in_flight
              (fst (handshake_PQ rq_step rq_req rq_consume resp_out
                      resp_in_flight resp_step rq snap0 live k))
              (snd (handshake_PQ rq_step rq_req rq_consume resp_out
                      resp_in_flight resp_step rq snap0 live k))),
       resp_step
         (snd (handshake_PQ rq_step rq_req rq_consume resp_out
                 resp_in_flight resp_step rq snap0 live k))
         (snd (handshake_pstep rq_step rq_req rq_consume resp_out
                 resp_in_flight
                 (fst (handshake_PQ rq_step rq_req rq_consume resp_out
                         resp_in_flight resp_step rq snap0 live k))
                 (snd (handshake_PQ rq_step rq_req rq_consume resp_out
                         resp_in_flight resp_step rq snap0 live k))))).
Proof.
  intros rq snap0 live k. simpl.
  destruct (handshake_PQ rq_step rq_req rq_consume resp_out resp_in_flight
              resp_step rq snap0 live k) as [st resp] eqn:E.
  cbn [fst snd].
  destruct (handshake_pstep rq_step rq_req rq_consume resp_out
              resp_in_flight st resp) as [st' rin].
  reflexivity.
Qed.

Lemma handshake_Hhandshake_not_done {RQ RT R SP : Type}
    (rq_step : RQ -> RQ) (rq_req : RQ -> option R)
    (rq_consume : RQ -> SP -> RQ)
    (resp_out : RT -> option R -> option SP)
    (resp_in_flight : RT -> bool)
    (resp_step : RT -> option R -> RT)
    (st : ChannelPhase * RQ * RT) (rq' : RQ) (snap0 : RT) :
  handshake_pred st rq' snap0 ->
  handshake_phase_of st <> Done.
Proof.
  intros H Hdone. destruct H as [H|H]; subst st;
    simpl in Hdone; discriminate Hdone.
Qed.

Lemma handshake_Hhandshake_phase {RQ RT R SP : Type}
    (rq_step : RQ -> RQ) (rq_req : RQ -> option R)
    (rq_consume : RQ -> SP -> RQ)
    (resp_out : RT -> option R -> option SP)
    (resp_in_flight : RT -> bool)
    (resp_step : RT -> option R -> RT)
    (st : ChannelPhase * RQ * RT) (rq' : RQ) (snap0 : RT) :
  handshake_pred st rq' snap0 ->
  handshake_phase_of st = Request \/ handshake_phase_of st = Wait.
Proof. intros [H|H]; subst st; simpl; auto. Qed.

Lemma handshake_Hhandshake_req {RQ RT R SP : Type}
    (rq_step : RQ -> RQ) (rq_req : RQ -> option R)
    (rq_consume : RQ -> SP -> RQ)
    (resp_out : RT -> option R -> option SP)
    (resp_in_flight : RT -> bool)
    (resp_step : RT -> option R -> RT)
    (st : ChannelPhase * RQ * RT) (rq' : RQ) (snap0 : RT)
    (live' : RT) (r : R) :
  handshake_pred st rq' snap0 -> rq_req rq' = Some r ->
  snd (handshake_pstep rq_step rq_req rq_consume resp_out
    resp_in_flight st live') = Some r.
Proof.
  intros [H|H] Hreq; subst st; simpl;
    rewrite Hreq; reflexivity.
Qed.

Lemma handshake_Hhandshake_done {RQ RT R SP : Type}
    (rq_step : RQ -> RQ) (rq_req : RQ -> option R)
    (rq_consume : RQ -> SP -> RQ)
    (resp_out : RT -> option R -> option SP)
    (resp_in_flight : RT -> bool)
    (resp_step : RT -> option R -> RT)
    (st : ChannelPhase * RQ * RT) (rq' : RQ) (snap0 : RT)
    (live' : RT) (r : R) :
  handshake_pred st rq' snap0 -> rq_req rq' = Some r ->
  resp_out live' (Some r) <> None ->
  handshake_phase_of (fst (handshake_pstep rq_step rq_req rq_consume
    resp_out resp_in_flight st live')) = Done.
Proof.
  intros [H|H] Hreq Hout; subst st; simpl;
    rewrite Hreq.
  - destruct (resp_out live' (Some r)) eqn:E; [reflexivity|].
    exfalso. apply Hout. reflexivity.
  - destruct (resp_out live' (Some r)) eqn:E; [reflexivity|].
    exfalso. apply Hout. reflexivity.
Qed.

Lemma handshake_Hhandshake_wait {RQ RT R SP : Type}
    (rq_step : RQ -> RQ) (rq_req : RQ -> option R)
    (rq_consume : RQ -> SP -> RQ)
    (resp_out : RT -> option R -> option SP)
    (resp_in_flight : RT -> bool)
    (resp_step : RT -> option R -> RT)
    (st : ChannelPhase * RQ * RT) (rq' : RQ) (snap0 : RT)
    (live' : RT) (r : R) :
  handshake_pred st rq' snap0 -> rq_req rq' = Some r ->
  resp_out live' (Some r) = None ->
  handshake_pred (fst (handshake_pstep rq_step rq_req rq_consume
    resp_out resp_in_flight st live')) (rq_step rq') snap0.
Proof.
  intros [H|H] Hreq Hout; subst st; simpl;
    rewrite Hreq, Hout; simpl; unfold handshake_pred;
    right; reflexivity.
Qed.

(** [ChannelProgress] is the **single** proof of the channel [pprogress]
    law, from a [ChannelHandshake] bundle and the
    responder's [progress] law. It proves the **strong** form: the first
    [Done] cycle [c] is within [Resp.cycle_bound] + 1, is positive, has
    the held-request responder trajectory at [c - 1], is in the handshake
    at [c - 1], and no earlier cycle is [Done]. The [Proto*] instances
    ([ProtoGet] / [ProtoAlloc] / [ProtoSave] / [ProtoFree]) supply only
    the bundle; their channel-specific [is_done_at] / [is_handshake_at]
    forms (and the [ProtoAlloc] / [ProtoFree] first-[Done] minimality,
    which is exactly the last conjunct) are thin conversions of this
    lemma. The weak [ChannelBody.pprogress] form is its first four
    conjuncts. *)

Module ChannelProgress (p : ProtocolParams)
    (Req : RequesterSig p) (Resp : ChannelResponder p)
    (T : ChannelHandshake p Req Resp).

Lemma pprogress (rq : Req.t) (snap : T.snap) (live : Resp.t) (r : p.R) :
  Req.req rq = Some r -> Resp.in_flight live = false ->
  exists c, c <= Resp.cycle_bound live (Some r) + 1 /\
    T.phase_of (fst (T.PQ rq snap live c)) = Done /\ c > 0 /\
    snd (T.PQ rq snap live (c - 1))
      = iter (fun s' : Resp.t => Resp.step s' (Some r)) (c - 1) live /\
    (T.phase_of (fst (T.PQ rq snap live (c - 1))) = Request \/
     T.phase_of (fst (T.PQ rq snap live (c - 1))) = Wait) /\
    (forall c', c' < c ->
       T.phase_of (fst (T.PQ rq snap live c')) <> Done).
Proof.
  intros Hreq _Hidle.
  set (f := fun s' : Resp.t => Resp.step s' (Some r)).
  set (is_done := fun c : nat =>
    T.phase_of (fst (T.PQ rq snap live c)) = Done).
  set (in_hw := fun c : nat => exists reqc : Req.t,
    T.handshake (fst (T.PQ rq snap live c)) reqc snap /\
    Req.req reqc = Some r /\ snd (T.PQ rq snap live c) = iter f c live).
  (* PREFIX: before the first Done, the trajectory is Done or in the
     handshake with the held request on the held-request trajectory. *)
  assert (PREFIX : forall c, (forall c', c' < c -> ~ is_done c') ->
            is_done c \/ in_hw c).
  { intros c Hprem. induction c as [| k IH].
    - right.
      destruct (T.HPQ_0 rq snap live) as [Hhs Hsnd].
      exists rq. split; [exact Hhs|]. split; [exact Hreq|].
      rewrite Hsnd. reflexivity.
    - assert (Hnotdone : ~ is_done k).
      { apply Hprem. lia. }
      assert (HIH : is_done k \/ in_hw k).
      { apply IH. intros c' Hc'. apply Hprem. lia. }
      destruct HIH as [Hdone | Hinhw].
      + exfalso. apply Hnotdone. exact Hdone.
      + destruct Hinhw as [reqc [Hhs [Hreqc Hrespc]]].
        destruct (Resp.out (iter f k live) (Some r)) eqn:Hout.
        * left. unfold is_done.
          rewrite (T.HPQ_S rq snap live k).
          destruct (T.PQ rq snap live k) as [st resp] eqn:E.
          cbn [fst snd] in Hhs, Hrespc.
          destruct (T.pstep st resp) as [st' resp_in] eqn:Ep.
          assert (Hstep : T.phase_of (fst (T.pstep st resp)) = Done).
          { apply (T.Hhandshake_done st reqc snap resp r Hhs Hreqc).
            rewrite Hrespc. rewrite Hout. discriminate. }
          rewrite Ep in Hstep. cbn in Hstep |- *. exact Hstep.
        * right. exists (Req.step reqc). split.
          -- rewrite (T.HPQ_S rq snap live k).
             destruct (T.PQ rq snap live k) as [st resp] eqn:E.
             cbn [fst snd] in Hhs, Hrespc.
             destruct (T.pstep st resp) as [st' resp_in] eqn:Ep.
             assert (Hwait : T.handshake (fst (T.pstep st resp))
                            (Req.step reqc) snap).
             { apply (T.Hhandshake_wait st reqc snap resp r Hhs Hreqc).
               rewrite Hrespc. exact Hout. }
             rewrite Ep in Hwait. cbn in Hwait. exact Hwait.
          -- split.
             ++ rewrite <- Hreqc. apply (Req.req_stable reqc).
                intro Hn. rewrite Hreqc in Hn. discriminate Hn.
             ++ rewrite (T.HPQ_S rq snap live k).
                destruct (T.PQ rq snap live k) as [st resp] eqn:E.
                cbn [fst snd] in Hhs, Hrespc.
                destruct (T.pstep st resp) as [st' resp_in] eqn:Ep.
                assert (Hrin : snd (T.pstep st resp) = Some r).
                { apply (T.Hhandshake_req st reqc snap resp r Hhs Hreqc). }
                rewrite Ep in Hrin. cbn in Hrin. subst resp_in.
                rewrite Hrespc. rewrite (iter_step _ f k live).
                reflexivity. }
  (* MIN: a Done below n has a first Done below n. *)
  assert (MIN : forall n, (exists c, c < n /\ is_done c) ->
            exists c, c < n /\ is_done c /\
              forall c', c' < c -> ~ is_done c').
  { intros n Hn. revert Hn. induction n as [| n IHn].
    - intros [c [Hclt _]]. lia.
    - intros Hn.
      destruct (classic (is_done n)) as [Hdn | Hndn].
      + destruct (classic (exists c, c < n /\ is_done c))
          as [Hearlier | Hno_earlier].
        * destruct (IHn Hearlier) as [c [Hclt [Hcdone Hcfirst]]].
          exists c. split; [lia|]. split; [exact Hcdone|exact Hcfirst].
        * exists n. split; [lia|]. split; [exact Hdn|].
          intros c' Hclt Hd. apply Hno_earlier. exists c'.
          split; assumption.
      + assert (Hn' : exists c, c < n /\ is_done c).
        { destruct Hn as [c [Hclt Hcdone]].
          assert (Hcn : c <> n).
          { intro Heq. subst c. apply Hndn. exact Hcdone. }
          exists c. split; [lia|exact Hcdone]. }
        destruct (IHn Hn') as [c [Hclt [Hcdone Hcfirst]]].
        exists c. split; [lia|]. split; [exact Hcdone|exact Hcfirst]. }
  (* The responder handles the held request within its bound. *)
  set (B := Resp.cycle_bound live (Some r)).
  assert (Hprog : exists n0, n0 <= B /\
            Resp.out (iter f n0 live) (Some r) <> None).
  { apply (Resp.progress live (Some r)). discriminate. }
  destruct Hprog as [n0 [Hn0b Hn0out]].
  destruct (classic (exists c, c < n0 /\ is_done c)) as [Hearly | Hnoearly].
  - destruct (MIN n0 Hearly) as [c [Hclt [Hcdone Hcfirst]]].
    assert (Hcpos : c > 0).
    { destruct c as [| c'].
      - exfalso. unfold is_done in Hcdone.
        destruct (T.HPQ_0 rq snap live) as [Hhs _].
        apply (T.Hhandshake_not_done _ _ _ Hhs). exact Hcdone.
      - lia. }
    assert (Hconn : in_hw (c - 1)).
    { assert (HP : is_done (c - 1) \/ in_hw (c - 1)).
      { apply PREFIX. intros c' Hlt Hd. apply (Hcfirst c'). lia. exact Hd. }
      destruct HP as [Hd | Hinhw].
      - exfalso. apply (Hcfirst (c - 1)). lia. exact Hd.
      - exact Hinhw. }
    destruct Hconn as [reqc [Hhs [Hreqc Hrespc]]].
    exists c. split; [lia|]. split; [exact Hcdone|]. split; [exact Hcpos|].
    split; [exact Hrespc|]. split; [apply (T.Hhandshake_phase _ _ _ Hhs)|].
    exact Hcfirst.
  - assert (Hnoearly' : forall c, c < n0 -> ~ is_done c).
    { intros c Hc Hd. apply Hnoearly. exists c. split; assumption. }
    assert (HPREFIX : is_done n0 \/ in_hw n0).
    { apply PREFIX. exact Hnoearly'. }
    destruct HPREFIX as [Hdone | Hinhw].
    + assert (Hn0pos : n0 > 0).
      { destruct n0 as [| n0'].
        - exfalso. unfold is_done in Hdone.
          destruct (T.HPQ_0 rq snap live) as [Hhs _].
          apply (T.Hhandshake_not_done _ _ _ Hhs). exact Hdone.
        - lia. }
      assert (Hconn : in_hw (n0 - 1)).
      { assert (HP : is_done (n0 - 1) \/ in_hw (n0 - 1)).
        { apply PREFIX. intros c' Hlt Hd. apply (Hnoearly' c'). lia. exact Hd. }
        destruct HP as [Hd | Hinhw].
        - exfalso. apply (Hnoearly' (n0 - 1)). lia. exact Hd.
        - exact Hinhw. }
      destruct Hconn as [reqc [Hhs [Hreqc Hrespc]]].
      exists n0. split; [lia|]. split; [exact Hdone|]. split; [exact Hn0pos|].
      split; [exact Hrespc|]. split; [apply (T.Hhandshake_phase _ _ _ Hhs)|].
      exact Hnoearly'.
    + destruct Hinhw as [reqn0 [Hhs [Hreqn0 Hrespn0]]].
      exists (S n0).
      assert (Hsub : S n0 - 1 = n0) by lia.
      rewrite Hsub.
      split; [lia|]. split.
      * unfold is_done.
        rewrite (T.HPQ_S rq snap live n0).
        destruct (T.PQ rq snap live n0) as [st resp] eqn:E.
        cbn [fst snd] in Hhs, Hrespn0.
        destruct (T.pstep st resp) as [st' resp_in] eqn:Ep.
        assert (Hstep : T.phase_of (fst (T.pstep st resp)) = Done).
        { apply (T.Hhandshake_done st reqn0 snap resp r Hhs Hreqn0).
          rewrite Hrespn0. exact Hn0out. }
        rewrite Ep in Hstep. cbn in Hstep |- *. exact Hstep.
      * split; [lia|]. split; [exact Hrespn0|].
        split; [apply (T.Hhandshake_phase _ _ _ Hhs)|].
        intros c' Hlt Hd.
        destruct (Nat.eq_dec c' n0) as [Heq | Hne].
        -- subst c'. apply (T.Hhandshake_not_done _ _ _ Hhs). exact Hd.
        -- apply (Hnoearly' c'); [lia|]. exact Hd.
Qed.

End ChannelProgress.

(**************************************************************************)
(** ** [pq_no_done_before]: the requester aux is constant before the first [Done] *)

(** [pq_no_done_before] is the single proof of the "no earlier [Done]"
    implies "aux still initial" fact shared by the alloc and free
    channels ([pa_pq_no_done_before_impl_initial_aux] /
    [pf_pq_no_done_before_impl_initial_aux]). It is parameterised over
    the requester / snapshot / live types, the trajectory [PQ], the
    one-step function [pstep], the responder step [rstep] (only the
    [HPQ_S] unfolding mentions it; the aux projection never does), the
    requester step [step], and the [is_done_at] predicate. The only
    channel-specific content is discharged as hypotheses: the let-form
    one-step unfolding [HPQ_S] and base case [HPQ_0] of [PQ], the
    aux-step fact [Hpstep_aux] (a non-[Done] [pstep] steps the aux by
    [step]), the [is_done_at] iff against the phase, and [Hstep] (the
    initial aux is [step]-fixed). Each channel proves those small side
    conditions and applies this lemma, preserving its statement
    verbatim. *)

Lemma pq_no_done_before
  {RQ SNAP LIVE RESP : Type}
  (PQ : RQ -> SNAP -> LIVE -> nat -> ((ChannelPhase * RQ) * SNAP) * LIVE)
  (pstep : ((ChannelPhase * RQ) * SNAP) -> LIVE
           -> ((ChannelPhase * RQ) * SNAP) * RESP)
  (rstep : LIVE -> RESP -> LIVE)
  (step : RQ -> RQ)
  (is_done_at : RQ -> SNAP -> LIVE -> nat -> Prop)
  (HPQ_S : forall (rq : RQ) (snap : SNAP) (live : LIVE) (c : nat),
     PQ rq snap live (S c) =
       let (st_prev, resp_prev) := PQ rq snap live c in
       let (st, resp_in) := pstep st_prev resp_prev in
       (st, rstep resp_prev resp_in))
  (HPQ_0 : forall (rq : RQ) (snap : SNAP) (live : LIVE),
     PQ rq snap live 0 = ((Request, rq, snap), live))
  (Hpstep_aux : forall (st : ((ChannelPhase * RQ) * SNAP)) (live : LIVE),
     fst (fst st) <> Done ->
     snd (fst (fst (pstep st live))) = step (snd (fst st)))
  (Hdone_iff : forall (rq : RQ) (snap : SNAP) (live : LIVE) (c : nat),
     is_done_at rq snap live c
     <-> fst (fst (fst (PQ rq snap live c))) = Done)
  (rq : RQ) (snap : SNAP) (live : LIVE) (c : nat)
  (Hstep : step rq = rq) :
  (forall c', c' < c -> ~ is_done_at rq snap live c') ->
  snd (fst (fst (PQ rq snap live c))) = rq.
Proof.
  induction c as [| c' IH].
  - intros _. rewrite HPQ_0. cbn. reflexivity.
  - intros Hprem.
    assert (Hprem' : forall c'', c'' < c' -> ~ is_done_at rq snap live c'').
    { intros c'' Hlt. apply Hprem. lia. }
    assert (Haux_c' : snd (fst (fst (PQ rq snap live c'))) = rq).
    { apply IH. exact Hprem'. }
    destruct (PQ rq snap live c') as [st_c' live_c'] eqn:Hdestr.
    destruct st_c' as [ph_rq snap_c].
    destruct ph_rq as [ph rq_c].
    cbn in Haux_c'.
    rewrite (HPQ_S rq snap live c').
    rewrite Hdestr.
    cbn_unlet_cbn.
    destruct ph as [ | | | ].
    + assert (Hne : fst (fst (CheckReady, rq_c, snap_c)) <> Done)
        by (cbn; discriminate).
      pose proof (Hpstep_aux (CheckReady, rq_c, snap_c) live_c' Hne)
        as Haux. cbn in Haux.
      rewrite Haux. rewrite Haux_c'. exact Hstep.
    + assert (Hne : fst (fst (Request, rq_c, snap_c)) <> Done)
        by (cbn; discriminate).
      pose proof (Hpstep_aux (Request, rq_c, snap_c) live_c' Hne)
        as Haux. cbn in Haux.
      rewrite Haux. rewrite Haux_c'. exact Hstep.
    + assert (Hne : fst (fst (Wait, rq_c, snap_c)) <> Done)
        by (cbn; discriminate).
      pose proof (Hpstep_aux (Wait, rq_c, snap_c) live_c' Hne)
        as Haux. cbn in Haux.
      rewrite Haux. rewrite Haux_c'. exact Hstep.
    + assert (Hdone : is_done_at rq snap live c').
      { apply (proj2 (Hdone_iff rq snap live c')). rewrite Hdestr. cbn.
        reflexivity. }
      exfalso. apply (Hprem c'); [lia | exact Hdone].
Qed.

(**************************************************************************)
(** ** [PhaseWindows]: the [is_done_at] / [is_handshake_at] windows over a [PQ] trajectory *)

(** [PhaseWindows] is the **single** home of the cycle windows
    [is_done_at] / [is_handshake_at] and their three conversions to the
    phase, formerly copied verbatim in [ProtoGet] / [ProtoAlloc] /
    [ProtoFree] (and absent in [ProtoSave], whose [pprogress] is stated
    directly in [phase_of] form). It is parameterised by [PQ] **only**,
    bundled with the requester / snapshot / live types it is indexed by
    in [PhaseWindowsParams] (module binders are module types, so the
    [PQ] function cannot be a bare functor parameter): every channel
    state has the [ChannelPhase * RQ * SNAP] triple shape, so
    [phase_of] is the first projection, written as a [match] (the form
    definitionally shared with [handshake_phase_of]), and the
    conversion lemmas state the phase condition in that [phase_of]
    form — so existing [apply] / [exact] call sites convert without
    change. Each [Proto*] defines a local [Params] bundle carrying
    [RQ] / [SNAP] / [LIVE] and the channel's [PQ] itself, then
    [Include Params] (making the channel's [PQ] an alias of
    [Params.PQ], the same constant the included windows use) and
    [Include (PhaseWindows Params)] — [Include]s, not alias
    [Definition]s, so [unfold Ctrl.PA.is_done_at] (and its [PF] /
    [PG] counterparts) still unfolds straight to the [match] on the
    trajectory, with [destruct (Ctrl.PA.PQ ...)] matching it. This is
    **not** [ChannelSigDefs.is_done_at]: that
    one tests [phase_of (sig_state ...)] on the folded signature state,
    a definitionally different encoding of the same fact. *)
Module Type PhaseWindowsParams.
  Parameter RQ : Type.
  Parameter SNAP : Type.
  Parameter LIVE : Type.
  Parameter PQ : RQ -> SNAP -> LIVE -> nat -> ((ChannelPhase * RQ) * SNAP) * LIVE.
End PhaseWindowsParams.

Module PhaseWindows (P : PhaseWindowsParams).

  (** [phase_of] is the first projection of the joint state. It is
      written as a [match], not [fst (fst st)]: the two are equal after
      destructing the state but not definitionally for an abstract
      state, and [handshake_phase_of] is the [match] form, so the
      [match] form is what converts with it. *)
  Definition phase_of (st : (ChannelPhase * P.RQ) * P.SNAP) : ChannelPhase :=
    match st with (ph, _, _) => ph end.

  (** [is_done_at rq snap live c]: the [P.PQ] trajectory at cycle [c]
      is in the [Done] phase. *)
  Definition is_done_at (rq : P.RQ) (snap : P.SNAP)
      (live : P.LIVE) (c : nat) : Prop :=
    match fst (P.PQ rq snap live c) with
    | (Done, _, _) => True
    | _ => False end.

  (** [is_handshake_at rq snap live c]: the [P.PQ] trajectory at cycle
      [c] is in the [Request] or [Wait] phase (the handshake). *)
  Definition is_handshake_at (rq : P.RQ) (snap : P.SNAP)
      (live : P.LIVE) (c : nat) : Prop :=
    match fst (fst (fst (P.PQ rq snap live c))) with
    | Request => True
    | Wait => True
    | _ => False end.

  Lemma is_done_at_of_phase : forall (rq : P.RQ) (snap : P.SNAP) (live : P.LIVE) (c : nat),
    phase_of (fst (P.PQ rq snap live c)) = Done -> is_done_at rq snap live c.
  Proof. intros rq snap live c Hdone. unfold is_done_at.
    destruct (P.PQ rq snap live c) as [[[ph rq'] s0] resp].
    simpl in Hdone |- *. destruct ph; try (exfalso; discriminate Hdone); exact I. Qed.

  Lemma is_handshake_at_of_phase : forall (rq : P.RQ) (snap : P.SNAP) (live : P.LIVE) (c : nat),
    phase_of (fst (P.PQ rq snap live c)) = Request \/
    phase_of (fst (P.PQ rq snap live c)) = Wait -> is_handshake_at rq snap live c.
  Proof. intros rq snap live c Hphase. unfold is_handshake_at.
    destruct (P.PQ rq snap live c) as [[[ph rq'] s0] resp].
    simpl in Hphase |- *. destruct ph; try (exfalso; destruct Hphase as [Hh|Hh]; discriminate Hh); exact I. Qed.

  Lemma phase_of_done_of_is_done_at : forall (rq : P.RQ) (snap : P.SNAP) (live : P.LIVE) (c : nat),
    is_done_at rq snap live c -> phase_of (fst (P.PQ rq snap live c)) = Done.
  Proof. intros rq snap live c Hdone. unfold is_done_at in Hdone.
    destruct (P.PQ rq snap live c) as [[[ph rq'] s0] resp].
    simpl in Hdone |- *. destruct ph; try (exfalso; exact Hdone); reflexivity. Qed.

End PhaseWindows.
