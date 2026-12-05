(**
 * Protocol — the generic peer-to-peer protocol template (role interfaces).
 *
 * This module defines the **generic peer-to-peer protocol template** — the
 * communication abstraction between components of the computation unit. All
 * communications are **peer-to-peer**: a **requester** module drives a
 * **responder** module over a single request/response channel, and each
 * communicating pair gets a **local protocol** — a state machine over the
 * **joint state** of the two modules (requester + responder) plus a small
 * phase that sequences the request/response handshake.
 *
 * **The fixed construction (DECIDE-16).** The protocol is a **fixed
 * construction**, not a swappable interface. It is a **functor** over the two
 * role Sigs declared here ([ResponderSig] and [RequesterSig]), and its two
 * laws ([pprogress], [pcorrect]) are **proved from the modules' contracts** —
 * the responder's [progress] and [correct] laws. This mirrors DECIDE-16 (the
 * scheduler is the fixed combinator, not a swappable policy): the
 * *construction* is fixed and proved; only the *modules* plugged into it vary.
 * Developers implement the *modules*; the architect builds the *protocols* +
 * *controller*. Because the protocol is a functor over abstract role Sigs, it
 * is implementation-detail-free: it reads only the roles' windows and assumes
 * only their laws, so it transfers to any conforming module.
 *
 * **The role interfaces.** This module declares the two **abstract** role
 * module types the protocol functor is parameterized by, both parameterized by
 * the shared channel type parameters [ProtocolParams] (the request type [R]
 * and the response type [S]):
 * * [ResponderSig (p)] — the **responder** role: a single request/response
 *   port (request type [p.R], response type [p.S]), a Mealy [step], the [out]
 *   response window, the **per-port** [in_flight] window, the [cycle_bound],
 *   the [progress] law (the held-request handshake), and the
 *   [resp_valid] / [correct] contract (the response is valid).
 * * [RequesterSig (p)] — the **requester** role: a Moore [step] (no
 *   per-cycle input — the incoming datum is baked in at init, like the
 *   Loader), the [req] window (the request to send when ready), the [consume]
 *   operation (folds the response in), and the [req_stable] law (the request
 *   is held while present).
 *
 * **Per-port [in_flight] (D2).** The concrete responders (Allocator, Storage,
 * Mem) each have **two** differently-typed ports, but the protocol drives
 * **one** port and holds the other idle. The protocol's readiness-check needs
 * to know the **driven** port is free, so the [in_flight] window is
 * **per-port**: the abstract [ResponderSig] carries a single [in_flight : t ->
 * bool] for its single port, and a concrete 2-port module adapts by exposing
 * the driven port's predicate (the other port held idle). The concrete
 * adapters are the composition task (#57).
 *
 * **Layering.** [Protocol] sits in the **[Arch] layer**, above the part Sigs
 * it is parameterized by. It [Require Import]s [Util] (for [iter]) in addition
 * to Rocq Stdlib ([PeanoNat]) — Arch→Arch, a valid downward dependency. It is
 * **clock-agnostic** at this level: the role interfaces carry no clock
 * parameter (the protocol sequences the handshake over the modules' own
 * per-cycle [step]s; the clock domain is pinned on the concrete modules).
 *
 * **Deferred scope (out of this module).** The **protocol functor**
 * ([MakeProtocol] — the [phase] machine, [pstep], and the [pprogress] /
 * [pcorrect] laws) is added in S4. The **concrete adapters** (adapting the
 * 2-port modules to [ResponderSig], choosing the driven port and holding the
 * other idle) are the composition task (#57). The **pipelined extension**
 * (multiple requests in flight at once) is left open — the serialized-for-v1
 * scope is one request at a time. The **discharge of the laws** ([progress] /
 * [correct] / [req_stable]) is with the concrete machines; the signature's
 * satisfiability is established when an implementation is built.
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Util.

Open Scope nat_scope.

 (**************************************************************************)
 (** ** The protocol parameters *)

 (** [ProtocolParams] packages the two **type parameters** of the peer-to-peer
     protocol: the **request type** [R] and the **response type** [S] of the
     single request/response channel. It is a **module type** (rather than a
     record) because Rocq module types cannot be parameterized directly by
     term types — the role interfaces ([ResponderSig] / [RequesterSig]) are
     parameterized by this module type instead (mirroring the [LoaderParams] /
     [MemCfg] / [RegionCfg] idiom). A concrete protocol instantiates it with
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
 (** ** The responder role interface *)

 (** [ResponderSig (p)] is the **responder** role of the peer-to-peer protocol:
     a single request/response port (request type [p.R], response type [p.S]).
     An implementation provides an opaque state [t], the per-cycle transition
     [step], the response window [out], the **per-port** [in_flight] window,
     the [cycle_bound], and proofs of the [progress] law (the held-request
     handshake) and the [resp_valid] / [correct] contract (the response is
     valid). The concrete 2-port responders (Allocator, Storage, Mem) adapt to
     this single-port interface in the composition task (#57), exposing the
     driven port's predicate and holding the other port idle.
     * The declarations are [Parameter]s: in Rocq 9 a module type's abstract
       declarations (types, operations, and the law statements) are all
       [Parameter]s — an implementing module supplies the definitions and the
       proofs. *)
 Module Type ResponderSig (p : ProtocolParams).

   (** [t] is the responder's **opaque state**. Its layout is an
       implementation detail; the only windows into it are [out] / [in_flight]
       / [cycle_bound]. (Mirrors the opaque-state pattern of the part Sigs.) *)
   Parameter t : Type.

   (** [step s r] advances the responder by **one cycle**: the next state after
       consuming the request [r] on the port. It is **Mealy** (A1: a pure
       [state, input -> next-state, output]): the request [r] is the per-cycle
       input ([None] = no request this cycle). *)
   Parameter step : t -> option p.R -> t.

   (** [out s r] is the **response** this cycle: [Some resp] when the in-flight
       request is **handled**, [None] otherwise. It is the response window of
       the single request/response port. *)
   Parameter out : t -> option p.R -> option p.S.

   (** [in_flight s] is [true] iff a request is **in flight** in the state [s]
       (presented on the port and not yet handled). It is the A10 quiescence
       predicate for the **driven port**: the protocol's readiness-check
       consults it before presenting a new request. It is **per-port** (D2):
       the abstract [ResponderSig] carries one [in_flight] for its single port,
       and a concrete 2-port module adapts by exposing the driven port's
       predicate (the other port held idle). *)
   Parameter in_flight : t -> bool.

   (** [cycle_bound s r] is the **uniform bound** on the number of cycles to
       handle the in-flight request [r], computable from the state [s] and the
       port input. *)
   Parameter cycle_bound : t -> option p.R -> nat.

   (**************************************************************************)
   (** ** The progress law (the held-request handshake) *)

   (** **progress.** From any state [s] with a **request** presented on the
       port ([r <> None]), the request is **handled** — a response is produced
       ([out <> None]) — within [cycle_bound s r] cycles. It is **per-request**
       and **uniformly bounded** (the bound is computable from the state and
       the port). The request is **held** on the port across the [n] cycles
       (the held-request handshake); the implementation guarantees it is
       handled (and not double-processed) within the bound. A [Parameter] every
       implementation must prove (A10: progress is a predicate on the state +
       port). The protocol's [pprogress] law is derived from it. *)
   Parameter progress : forall (s : t) (r : option p.R),
     r <> None -> exists n, n <= cycle_bound s r /\
       out (iter (fun s' => step s' r) n s) r <> None.

   (**************************************************************************)
   (** ** The correctness contract (the response is valid) *)

   (** [resp_valid s r resp] is the **validity predicate** on the response:
       [resp] is a **valid** response to the request [r] from the state [s]. It
       is the contract the responder's [correct] law discharges — the protocol
       derives its [pcorrect] law from it. *)
   Parameter resp_valid : t -> option p.R -> p.S -> Prop.

   (** **correct (the response is valid).** If [out s r] produces a response
       [resp], then [resp] is **valid** for the request [r] from the state [s]:
       [resp_valid s r resp]. This is the responder's correctness contract; the
       protocol's [pcorrect] law is a direct application of it. *)
   Parameter correct : forall (s : t) (r : option p.R) (resp : p.S),
     out s r = Some resp -> resp_valid s r resp.
 End ResponderSig.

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
       implementation detail; the only window into it is [req]. (Mirrors the
       opaque-state pattern of the part Sigs.) *)
   Parameter t : Type.

   (** [step s] advances the requester by **one cycle**: the next state after
       [s]. It is **Moore** (no per-cycle input): the incoming datum is
       **baked in at init** (like the Loader, DECIDE-L5), so the transition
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
