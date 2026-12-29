(**
 * Protocol — shared channel parameters and the requester role interface.
 *
 * This module holds only what the channel layer shares: the channel
 * type parameters ([ProtocolParams]) and the **requester** role
 * ([RequesterSig]). Communications are **peer-to-peer**: a **requester**
 * module drives a **responder** module over a single request/response
 * channel.
 *
 * The **responder** role, the handshake phase type, and the channel
 * shape live in [ChannelSig]: [ChannelResponder] is the responder role
 * (the single-port [step] / [out] / [in_flight] / [cycle_bound] port plus
 * the [progress] law and the [sig_state] waveform trio), and
 * [ChannelPhase] is the single phase type of every channel. The
 * concrete [Proto*] functors in [ComputeUnitProto] instantiate that
 * shape channel by channel and re-derive each channel's [pprogress] /
 * [pcorrect] there. There is no generic protocol functor in this
 * module.
 *
 * **The requester role.** [RequesterSig (p)] is parameterized by the
 * shared channel type parameters [ProtocolParams] (the request type [R]
 * and the response type [S]): a Moore [step] (no per-cycle input — the
 * incoming datum is baked in at init, like the Loader), the [req] window
 * (the request to send when ready), the [consume] operation (folds the
 * response in), and the [req_stable] law (the request is held while
 * present).
 *
 * **Layering.** [Protocol] sits in the **[Arch] layer** and imports
 * nothing: both declarations below use only Rocq prelude types. It is
 * **clock-agnostic**: the requester role carries no clock parameter
 * (the clock domain is pinned on the concrete modules).
 *
 * **Scope of this module.** The **discharge of the laws**
 * ([req_stable], and the responder-side laws in [ChannelSig]) is with
 * the concrete machines; the signature's satisfiability is established
 * when an implementation is built.
 *)

 (**************************************************************************)
 (** ** The protocol parameters *)

 (** [ProtocolParams] packages the two **type parameters** of the peer-to-peer
     protocol: the **request type** [R] and the **response type** [S] of the
     single request/response channel. It is a **module type** (rather than a
     record) because Rocq module types cannot be parameterized directly by
     term types — the role interfaces ([RequesterSig], and [ChannelResponder] in [ChannelSig]) are
     parameterized by this module type instead (mirroring the [MemCfg] /
     [RegionCfg] idiom). A concrete protocol instantiates it with
     the channel's request and response types, e.g. [Module MyP :
     ProtocolParams. Definition R := nat. Definition S := nat. End MyP.].
     Sharing **one** [ProtocolParams] across both roles is what ties the
     requester's request type to the responder's request type (and likewise for
     the response type) — the two roles communicate over the **same** channel. *)
 Module Type ProtocolParams.
   (** The **request type** of the channel. *)
   Parameter R : Type.

   (** The **response type** of the channel. *)
   Parameter S : Type.
 End ProtocolParams.


 (**************************************************************************)
 (** ** The requester role interface *)

 (** [RequesterSig (p)] is the **requester** role of the peer-to-peer protocol:
     a Moore machine that produces a request and consumes a response over a
     single request/response port (request type [p.R], response type [p.S]).
     An implementation provides an opaque state [t], the per-cycle transition
     [step] (Moore — no per-cycle input), the request window [req], the
     [consume] operation (folds the response in), and the proof of the
     [req_stable] law (the request is held while present). The concrete
     requester (e.g. the Loader) is Moore: the incoming datum is baked in at
     init, so [step] takes no per-cycle input.
     * The declarations are [Parameter]s: in Rocq 9 a module type's abstract
       declarations (types, operations, and the law statements) are all
       [Parameter]s — an implementing module supplies the definitions and the
       proofs. *)
 Module Type RequesterSig (p : ProtocolParams).

   (** [t] is the requester's **opaque state**. Its layout is an
       implementation detail; the windows into it are [req] and [progress]. (Mirrors the
       opaque-state pattern of the part Sigs.) *)
   Parameter t : Type.

   (** [step s] advances the requester by **one cycle**: the next state after
       [s]. It is **Moore** (no per-cycle input): the incoming datum is
       **baked in at init** (like the Loader), so the transition
       needs no input. It is the per-cycle transition (A2: state changes only
       by an explicit step; there is no implicit "the step takes N cycles"). *)
   Parameter step : t -> t.

   (** [req s] is the **request to send** in the state [s], when ready: [Some r]
       when the requester has a request to present on the port, [None]
       otherwise. It is the request window of the single request/response port. *)
   Parameter req : t -> option p.R.

   (** [consume s resp] **folds the response in**: the next requester state
       after consuming the responder's response [resp]. It is applied at the
       protocol's Done phase, when the response has appeared. *)
   Parameter consume : t -> p.S -> t.

    (** [progress s] is the **monotonic progress counter** of the requester:
        a [nat] that rises as the requester's transaction advances ([0] at
        start, increasing through the intermediate states, reaching its
        maximum when the transaction is complete). It is a **window** into the
        opaque state [t] (alongside [req]) that lets the composite machine
        detect transaction completion without exposing [t]'s structure. It is
        a [Parameter] with **no law**: its monotonicity is a property of the
        concrete adapter, not a signature obligation. *)
    Parameter progress : t -> nat.

   (**************************************************************************)
   (** ** The stability law (the request is held while present) *)

   (** **req_stable (the request is held while present).** While the requester
       has a request ([req s <> None]), the request is **stable** under a step:
       [req (step s) = req s]. This pins the request while it is present, so
       the protocol's held-request handshake holds the **same** request across
       the Request/Wait phases (the responder's [progress] law then applies to
       the protocol's responder trajectory). *)
   Parameter req_stable : forall (s : t),
     req s <> None -> req (step s) = req s.
 End RequesterSig.

