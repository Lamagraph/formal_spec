(**************************************************************************)
(** * ChannelSig — the channel interface (issue #92, S31) *)

(** A **channel** is the request/response handshake between a requester
    ([RequesterSig]) and a responder ([ResponderSig]) over a shared
    [ProtocolParams] [p], in the **generalized** shape used by the
    [ProtoGet] / [ProtoAlloc] / [ProtoSave] / [ProtoFree] functors: a joint
    [state] (protocol phase + requester auxiliary state + a per-transaction
    snapshot), a [pstep] taking the **live** responder state as a separate
    argument (D2), and the per-cycle trajectory [PQ] into [state * Resp.t].
    This file is the **interface only** (Option 1, #92): [ChannelSig] is an
    abstract signature over that shape; [MakeChannelSig] is the single
    generic wrapper that turns a [ChannelBody] (the raw shape) into a
    [ChannelSig] (the shape + the folded [sig_state] / [progress_sig] laws).
    No generic construction on [MakeProtocol]'s shape is attempted —
    [MakeProtocol] is never instantiated, and the controller uses the
    generalized shape, so a [MakeChannel] on that shape would be dead code
    or a machine redefinition. *)

(** **Channel width (communication cost).** Every channel carries a
    [ChannelWidth] bundle — a **compute-unit signature-level parameter**:
    [width] (bits moved per cycle), [width_pos], and [size] (the payload of
    a request, in bits). Each future instance supplies its **own** [width];
    the channel's [cycle_bound] adds the transfer cost
    [transfer_cycles width (size r)] = ceil([size r] / [width]) cycles to
    the responder's bound, so communication cost is *estimated from the
    signature parameters*, not hidden in a proof. *)

(** **No circularity.** [ChannelSig] / [MakeChannelSig] depend only on
    [ClockCfg], [ProtocolParams], the role Sigs, and [Rtl]/[Ltl]; the
    connector instantiates channels from them. The four protocol FSMs stay
    in the connector as instances (locked decision 2). *)

(**************************************************************************)
Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.micromega.Lia.
Require Import LamaGraph.Arch.ClockDomain.
Require Import LamaGraph.Arch.Util.
Require Import LamaGraph.Arch.Rtl.
Require Import LamaGraph.Arch.Ltl.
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
    width is positive, and [size], the payload of a request of type [p.R]
    in bits. Each channel instance supplies its own bundle; nothing in the
    generic layer fixes a width. *)
Module Type ChannelWidth (p : ProtocolParams).
  (** [width] is the channel's width in bits per cycle. *)
  Parameter width : nat.
  (** The width is positive (a zero-width channel moves nothing). *)
  Parameter width_pos : 0 < width.
  (** [size r] is the payload of the request [r], in bits. *)
  Parameter size : p.R -> nat.
End ChannelWidth.

(**************************************************************************)
(** ** The channel responder role *)

(** [ChannelResponder (p)] is the responder role for a channel: the
    [ResponderSig] port minus the validity contract. The concrete
    responders ([MakeAllocResponder], [MakeGetResponder], …) carry a
    **snapshot-aware** [resp_valid] (four arguments, base + state), so they
    do not inhabit [ResponderSig]; the channel layer only needs the port
    and the [progress] law from the responder, and takes the snapshot-aware
    validity from the [ChannelBody] instead. *)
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
End ChannelResponder.

(**************************************************************************)
(** ** The channel body (the generalized shape) *)

(** [ChannelBody (p) (cfg) (Req) (Resp)] is the **generalized shape** of
    a channel: the snapshot type [Snap], the joint [state], the phase
    window [phase_of], the [pstep] (live responder state threaded in), the
    trajectory [PQ] and its one-step law, the snapshot-aware [resp_valid]
    window, and the two unfolded laws. Implementations are the [Proto*]
    functors; they supply exactly these [Parameter] items. The folded
    [sig_state] / [progress_sig] laws are derived from them once in
    [ChannelSig] / [MakeChannelSig] below. *)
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
(** ** The channel signature (body + folded laws) *)

(** [ChannelSig (clk) (p) (cfg) (Req) (Resp)] is the **channel interface**:
    the [ChannelBody] shape plus the folded waveform laws, all inherited
    from the body. [clk] pins the clock domain (A4) even though the
    handshake itself is clock-agnostic at this level. *)
Module Type ChannelSig (clk : ClockCfg) (p : ProtocolParams)
    (cfg : ChannelWidth p) (Req : RequesterSig p) (Resp : ChannelResponder p).
  Include (ChannelBody p cfg Req Resp).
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
    intros rq snap live r Hreq Hidle. unfold LeadsTo.
    intros k [Hk0 _]. subst k.
    destruct (pprogress rq snap live r Hreq Hidle) as [c [Hc [Hdone _]]].
    exists c. split; [unfold cycle_bound; lia|]. exact Hdone.
  Qed.
End ChannelSig.

(**************************************************************************)
(** ** The generic wrapper *)

(** [MakeChannelSig (clk) (p) (cfg) (Req) (Resp) (Body)] turns a
    [ChannelBody] into a [ChannelSig]: it includes the body and restates
    the derived waveform and folded laws (the same text as in
    [ChannelSig] — a signature's derived fields cannot be inherited by
    [Include], so the wrapper restates them; this file is their single
    home). This is the single generic construction of the channel layer
    (the compaction point for S32: each [Proto*] supplies a thin [Body]
    alias module, and the folded law is proved once, here). *)
Module MakeChannelSig (clk : ClockCfg) (p : ProtocolParams)
    (cfg : ChannelWidth p) (Req : RequesterSig p) (Resp : ChannelResponder p)
    (Body : ChannelBody p cfg Req Resp) : ChannelSig clk p cfg Req Resp.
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
    intros rq snap live r Hreq Hidle. unfold LeadsTo.
    intros k [Hk0 _]. subst k.
    destruct (pprogress rq snap live r Hreq Hidle) as [c [Hc [Hdone _]]].
    exists c. split; [unfold cycle_bound; lia|]. exact Hdone.
  Qed.
End MakeChannelSig.

(**************************************************************************)
(** ** Joint-trajectory bridge scheme (issue #98, S5) *)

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
      cbn. repeat (rewrite let_pair_eq). cbn. reflexivity.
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
      cbn. repeat (rewrite let_pair_eq). cbn. reflexivity.
  Qed.

End JointTrajBridge.
