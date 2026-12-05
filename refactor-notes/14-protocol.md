# 14 — Peer-to-Peer Protocol Template

Task #55 adds `src/Arch/Protocol.v` — the **generic peer-to-peer protocol
template**, the communication abstraction between components of the computation
unit. All communications are **peer-to-peer**: each communicating pair gets a
**local protocol = a state machine over the joint state of the two modules**
(requester + responder). The protocol is a **fixed construction** (a functor
over the two modules' Sigs), proved from the modules' contracts — not a
swappable interface (DECIDE-16: the scheduler is the fixed combinator). This
file records the design decisions locked in the 2026-12-05 design discussion.

> **Source-of-truth note.** The *formal specification* — the abstract role
> interfaces and the protocol functor with its laws — lives in the `.v` source
> (rocqdoc is the spec, per the project's "the code is the specification"
> principle). This file holds the **decisions and rationale only**; where it
> sketches the interface, that sketch is informal and the `.v` is authoritative.

## The role: the peer-to-peer protocol template (the fixed construction)

Every communication between components of the computation unit is
**peer-to-peer**: a **requester** module drives a **responder** module over a
single request/response channel. Each communicating pair gets a **local
protocol** — a state machine over the **joint state** of the two modules
(requester + responder) plus a small **phase** that sequences the
request/response handshake.

The protocol is a **fixed construction**, not a swappable interface. It is a
**functor** over the two modules' Sigs (`RequesterSig` and `ResponderSig`), and
its two laws (`pprogress`, `pcorrect`) are **proved from the modules'
contracts** — the responder's `progress` and `correct` laws. This mirrors
DECIDE-16 (the scheduler is the fixed combinator, not a swappable policy): the
*construction* is fixed and proved; only the *modules* plugged into it vary.
Developers implement the *modules*; the architect builds the *protocols* +
*controller*.

Because the protocol is a functor over abstract role Sigs, it is
implementation-detail-free: it reads only the roles' windows and assumes only
their laws, so it transfers to any conforming module.

## Decisions locked

- **D1 — abstract role interfaces (parameterization) — LOCKED.** The concrete
  responders (Allocator, Storage, Mem) each have **two** differently-typed
  ports, but the protocol uses **one** request/response channel. The template
  therefore defines two **abstract** module types — `ResponderSig (R S : Type)`
  and `RequesterSig (R S : Type)` — and is a **functor** over them. The
  concrete 2-port modules are adapted to `ResponderSig` in the composition task
  (#57), holding the other port idle. This keeps the template generic and
  implementation-detail-free.
- **D2 — per-port `in_flight` — LOCKED.** The concrete responders' `in_flight`
  window covers **both** ports, but the protocol's readiness-check needs to
  know the **driven** port is free. Decision: the `in_flight` window is
  **per-port**. This requires **revising the #54 whole-module `in_flight`
  windows to per-port** (Allocator, Storage, Mem): each gains one
  `in_flight_<port>` predicate per port, and the `in_flight_consistent` law
  becomes per-port. The abstract `ResponderSig` carries a single
  `in_flight : t -> bool` (for its single port); a concrete module adapts by
  exposing the relevant port's predicate. This revision is folded into #55 as a
  prerequisite (S2).
- **D3 — requester is a Moore machine + consume op — LOCKED.** The concrete
  requester (e.g. the Loader) is **Moore** (its `step` takes no per-cycle
  input; the incoming datum is baked in at `init`). The template models the
  requester with a Moore `step : t -> t`, a `req : t -> option R` window (the
  request to send when ready), and a `consume : t -> S -> t` operation (folds
  the responder's response into the requester state at the Done phase). A
  `req_stable` law pins the request while it is present (so the held-request
  handshake holds the same request across the Request/Wait phases).
- **D4 — serialized for v1 — LOCKED.** One request in flight at a time; the
  readiness-check phase uses the responder's per-port `in_flight` window.
  Pipelined extension left open.

## The abstract interfaces (informal sketch)

The `.v` is authoritative; the sketches below show the **shape** of each role
interface, not the full statements.

`ResponderSig (R S : Type)` — the **responder** role (a single
request/response port; request type `R`, response type `S`):

```
Module Type ResponderSig (R S : Type).
  Parameter t : Type.                                  (* opaque state *)
  Parameter step : t -> option R -> t.                 (* Mealy: request in *)
  Parameter out  : t -> option R -> option S.          (* response this cycle *)
  Parameter in_flight : t -> bool.                     (* per-port: a request is in flight *)
  Parameter cycle_bound : t -> option R -> nat.        (* uniform bound *)
  Parameter progress : forall (s : t) (r : option R),
    r <> None -> exists n, n <= cycle_bound s r /\
      out (iter (fun s' => step s' r) n s) r <> None.  (* held-request handshake *)
  Parameter resp_valid : t -> option R -> S -> Prop.   (* validity predicate *)
  Parameter correct : forall (s : t) (r : option R) (resp : S),
    out s r = Some resp -> resp_valid s r resp.        (* the response is valid *)
End ResponderSig.
```

`RequesterSig (R S : Type)` — the **requester** role (a Moore machine that
produces a request and consumes a response):

```
Module Type RequesterSig (R S : Type).
  Parameter t : Type.                                  (* opaque state *)
  Parameter step : t -> t.                             (* Moore: no per-cycle input *)
  Parameter req : t -> option R.                       (* the request to send, when ready *)
  Parameter consume : t -> S -> t.                     (* fold the response in *)
  Parameter req_stable : forall (s : t),
    req s <> None -> req (step s) = req s.             (* the request is held while present *)
End RequesterSig.
```

## The protocol functor (the fixed construction)

`MakeProtocol (Req : RequesterSig R S) (Resp : ResponderSig R S)` — the
**fixed construction**:

- `phase := CheckReady | Request | Wait | Done`.
- `state := Req.t * Resp.t * phase` (the joint state + the phase).
- `pstep : state -> state` — advances **both** modules (calls each module's
  `step` with the inputs the phase decides); no central driver:
  - `CheckReady`: advance both (responder idle, `None`); move to `Request` iff
    `Req.req <> None` **and** `Resp.in_flight = false` (the readiness-check).
  - `Request`: present `Req.req` on the responder port; move to `Done` iff `Resp.out <> None` (observes the immediate cycle-0 response), else `Wait`.
  - `Wait`: hold `Req.req` on the responder port; move to `Done` iff
    `Resp.out <> None` (the response appeared).
  - `Done`: consume the response into the requester (`Req.consume`), drop the
    request (responder idle); move to `CheckReady`.
- `pprogress` — from a state where the requester has a request `r` and the
  responder is not in flight, the handshake reaches `Done` within
  `Resp.cycle_bound resp (Some r) + 1` cycles from the `Request` phase.
  **Derived from the responder's `progress` law** (the request is held on the
  port across the Request/Wait phases by `req_stable`, so the responder's
  progress law applies to the protocol's responder trajectory).
- `pcorrect` — the response that appears is valid:
  `Resp.out (iter (fun s' => Resp.step s' (Some r)) n resp) (Some r) = Some s
  -> Resp.resp_valid (iter … n resp) (Some r) s`. **Derived from the
  responder's `correct` law** (a direct application).

## The per-port `in_flight` revision (S2)

The protocol's readiness-check (the `CheckReady` phase) needs to know the
**driven** port is free — not the whole module. The #54 whole-module
`in_flight` windows therefore become **per-port**:

- **Allocator**: `in_flight_alloc`, `in_flight_free` (+ `in_flight_alloc_consistent`,
  `in_flight_free_consistent`). The set-clause keys on the port's own request
  (`ar <> None` / `fr <> None`); the clear-clause keys on the port's own
  response (`alloc_out <> None` / `free_out = true`).
- **Storage**: `in_flight_get`, `in_flight_save` (+ per-port consistent laws;
  set on `gr <> None` / `sr <> None`, clear on `get_out <> None` /
  `save_out <> None`).
- **Mem**: `in_flight_read`, `in_flight_write` (+ per-port consistent laws;
  set on `rin <> None` / `win <> None`, clear on `read_out <> None` /
  `write_out = true`).

The whole-module quiescence (for A10) is the disjunction of the per-port
predicates; the rocqdoc notes this. The Loader's `in_flight` (Moore, single
`out` window) is **unchanged** — it is already per-"port" (one port).

**Why.** The protocol drives **one** port of a (possibly 2-port) responder and
holds the other idle. Its readiness-check must fire only when the *driven* port
is free; a whole-module `in_flight` would be true whenever *either* port is
busy, blocking a legitimate request on the driven port. Per-port windows make
the readiness-check precise.

## Layering

`Protocol` sits in `Arch`, above the part Sigs it is parameterized by. It
`Require Import`s `Util` (for `iter`) in addition to Rocq Stdlib — Arch→Arch,
a valid downward dependency. It depends on the per-port `in_flight` windows
(S2).

## Deferred (out of scope)

- **The concrete adapters** — adapting the 2-port modules (Allocator, Storage,
  Mem) to `ResponderSig` (choosing the driven port, holding the other idle) is
  the composition task (#57).
- **The pipelined extension** — multiple requests in flight at once; the
  serialized-for-v1 scope is one request at a time.
- **The discharge of the laws** — the `progress` / `correct` / `req_stable`
  laws are `Parameter`s (or functor hypotheses); their discharge is with the
  concrete machines. The signature's satisfiability is established when an
  implementation is built.
