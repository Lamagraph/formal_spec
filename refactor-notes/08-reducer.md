# 08 — Reducer Module (abstract interface)

The **reducer** computes the *abstract* splice — the *what* of a reduction,
separated from the *where* (the placement, owned by the allocator). This file
records the design decisions locked in the 2026-12-03 design discussion.

> **Source-of-truth note.** The *formal specification* — the `ReducerSig`
> module type and its laws — lives in the `.v` source (rocqdoc is the spec, per
> the project's "the code is the specification" principle). This file holds the
> **decisions and rationale only**; where it sketches the interface, that sketch
> is informal and the `.v` is authoritative.

## The role: the *what*, not the *where*

The reducer computes the **abstract** splice (the *what*); the allocator (#45,
`AllocatorSig`) is the *where* (the placement). The membrane between them is the
`SpliceDesc` delta (DECIDE-12, `06-modular-decomposition.md` §5): the reducer
emits the delta, the allocator consumes it.

The reducer's **pure core** is a **single pure operation** — it owns **no state**
(unlike the allocator's free-list). It accepts the two prepared agents (the
oriented active pair) and the pre-allocated range bases, and returns the result.
The reducer as a whole is a **clocked machine** (DECIDE-R8): it carries **opaque
local** state (the phase + in-flight data), **not** global state — it never sees
the net/memory/stack.

**Pre-allocation of the fresh-id ranges, orientation of the active pair, and the
free/keep decision on failure are all out-of-reducer machinery** — they sit
outside the pure `reduce` operation.

## Decisions locked

- **DECIDE-R1 (single pure operation) — LOCKED.** The reducer is one pure
  function `reduce : PreparedAgent -> PreparedAgent -> nat -> nat -> option
  ReductionResult`. No state, no I/O. *Why:* it is the *what* (the pure splice);
  the *where* (placement) is the allocator; keeping the reducer stateless and
  pure makes it trivially composable and provably correct against `raw_splice`.
- **DECIDE-R2 (3-field result, no `freed`) — LOCKED.** The result is the
  3-field delta (new nodes, wires, rewiring). No `freed` field. *Why:* the
  reducer reports success/error only; the out-of-reducer machinery decides
  whether the active pair was reduced (→ free it) or failed (→ keep it). Freeing
  is a control-flow decision, not part of the splice.
- **DECIDE-R3 (range bases aligned with the allocator) — LOCKED.** Each range is
  a **base** (`nat`), aligned with the allocator's `AOk base`. The count is the
  requested size (`n_agents` for the agent range, `2·n_wires` for the wire
  range), computed by the reducer from the rule's RHS. *Why:* the allocator
  hands out a base; the reducer draws concrete ids from `[base, base + count)`.
  This mirrors the allocator's `AOk base` and keeps the two halves of the
  interface consistent.
- **DECIDE-R4 (orientation delegated to the preparer) — LOCKED.** An
  out-of-reducer preparer produces the **oriented** active pair (pa1's label =
  `fst (ru_lhs r)`, pa2's label = `snd (ru_lhs r)`). The reducer assumes the
  pair is oriented (a precondition, not a new input). *Why:* orientation is a
  property of the *pair selection*, not of the splice; the reducer's job is to
  apply the rule to an already-oriented pair.
- **DECIDE-R5 (boundary from the agent encoding) — LOCKED.** The boundary (for
  the rewiring) is derived from the aux port fields' connection targets
  `(pf_addr, pf_port)` = a `port_ref`. *Why:* the agent encoding (the asymmetric
  port-field encoding, #30) already stores each aux port's connection target —
  no new endpoint type or machinery is needed.
- **DECIDE-R6 (prepared agent = full decoded agent) — LOCKED.** The prepared
  agent preserves **all** information of the current agent encoding: the
  recovered label + the payload + the port fields (main + aux). *Why:* the
  reducer must be able to reconstruct the agent's full state (for the splice);
  dropping the payload would lose information the decode must faithfully
  preserve.
- **DECIDE-R7 (local refinement) — LOCKED.** The reducer's refinement is
  *local*: the delta (the `ReductionResult`) is aligned with the rule's RHS +
  interface, captured by the **five laws** (unchanged from #46). The reducer is
  **local** — in = active pair + range bases, out = the delta; it **never sees**
  the net/memory/stack (no global state). The global `raw_splice`-based
  `soundness` law is **out of the reducer's contract** — it is a property of the
  *composition* (reducer + global state update), a separate concern. This
  **resolves** the `view`/`apply` glue ⚑ point from #46 (no glue is needed
  because the refinement is local). *Why:* a local refinement keeps the
  contract self-contained and provable in isolation; the global soundness is a
  composition-level property that belongs to the machine, not the reducer.
- **DECIDE-R8 (clock + progress pinned on `ReducerSig`) — LOCKED.** `ReducerSig`
  is extended from a pure function to a machine:
  * The clock domain is pinned on the interface via the `ClockCfg` module-type
    parameter (`clk : ClockCfg`, with `clk.dom : ClockDomain`) — every
    inhabitant is clock-parametrized (A4: clock domains are first-class
    parameters, never globals). This is the same `ClockDomain` type threaded
    through the `Rtl` sequential primitives (`unfold`, `reg_init`, `fsm_at`,
    …). (A bare `ClockDomain` record cannot be a module-type parameter —
    module-type parameters must be module types — so it is wrapped in
    `ClockCfg`, mirroring the `ReducerParams` pattern.)
  * `progress` is a **`Parameter`** — every inhabitant must *prove* it. It is
    **per-pair** (the reducer's responsibility is one active pair) and
    **uniformly bounded** (within `cycle_bound` cycles, a bound computable from
    the state).
  * The **pure core is kept** (`reduce` + the five laws); the **machine is
    added** (opaque `state`, `init`, `step`, the `busy`/`done`/`cycle_bound`
    windows, and the `progress` law).
  * *Why:* the machine is the *how* (the per-cycle trajectory, A1/A2/A3); the
    pure core is the *what* (A1: it stays pure and time-free). Pinning the clock
    domain and the progress law on the interface makes them a contract every
    implementation must satisfy (M1).
- **DECIDE-R9 (`ReducerCfg` → `ReducerParams` rename) — LOCKED.** The abstract
  `Reducer.v.ReducerCfg` (module type) is renamed to `ReducerParams` to kill the
  name collision with `Datapath.v`'s concrete `ReducerCfg A` **record**
  (`rc_sys`/`rc_codec`/`rc_k`/`rc_data`). The two are different things (abstract
  interface config vs. concrete machine config) and must not share a name.
  *Why:* a shared name for two different things is a maintenance trap; the
  rename keeps the abstract interface config distinct from the concrete machine
  config.

## The abstract interface

The reducer is an **abstract module type** (`ReducerSig`), not a concrete
implementation. The goal is *one interface, swappable internals*: the machine is
a **functor** over `ReducerSig`, and different implementations (e.g. a
`raw_splice`-based splice, an optimized splice) plug in without changing the
machine. **The splice algorithm is an implementation detail** — it is how an
implementation discharges the contract, not part of it. (This is what keeps the
interface swappable.)

Informal sketch (the `.v` is authoritative):

```
PreparedAgent (A : Type) (P : EncParams) :=
  { pa_label   : A;
    pa_payload : nat;
    pa_ports   : list (port_field P) }

ReductionResult (A : Type) :=
  { rr_nodes  : list (nat * A);            (* RHS agents, ids in the agent range *)
    rr_wires  : list (nat * nat);          (* RHS wires, ends in the wire range *)
    rr_rewire : list (port_ref * port_ref) (* boundary endpoints redirected *) }

(* ReducerParams packages (A, S, P): Rocq module-type parameters must be module
   types, so ReducerSig is parameterized by a params module (mirroring the
   allocator's RegionCfg / AllocatorSig (cfg : RegionCfg) pattern). Renamed from
   ReducerCfg (DECIDE-R9) to kill the collision with Datapath.v's concrete
   ReducerCfg A record. *)
Module Type ReducerParams.
  A : Type; S : System A; P : EncParams
End ReducerParams.

(* ClockCfg packages the clock domain (DECIDE-R8, A4): a bare ClockDomain record
   cannot be a module-type parameter (module-type parameters must be module
   types), so it is wrapped in ClockCfg — the same pattern as ReducerParams.
   Every inhabitant is clock-parametrized by clk.dom. Same ClockDomain type as
   the Rtl sequential primitives (unfold, reg_init, fsm_at, …). *)
Module Type ClockCfg.
  dom : ClockDomain
End ClockCfg.

Module Type ReducerSig (clk : ClockCfg) (cfg : ReducerParams).
  (* ---- the pure core (the *what*) — kept from #46 ---- *)
  reduce : PreparedAgent cfg.A cfg.P -> PreparedAgent cfg.A cfg.P
           -> nat -> nat -> option (ReductionResult cfg.A)
  (* the local-refinement contract (DECIDE-R7) — each implementation proves
     these: reduce_rule / result_nodes / result_wires / rewire_new / rewire_old *)

  (* ---- the machine (the *how*) — added (DECIDE-R8) ---- *)
  state : Type                                   (* opaque local state *)
  init  : PreparedAgent cfg.A cfg.P -> PreparedAgent cfg.A cfg.P
          -> nat -> nat -> state                 (* pair + range bases baked in *)
  step  : state -> state                         (* advance one cycle *)
  busy        : state -> bool                    (* a reduction is in flight *)
  done        : state -> bool                    (* the in-flight pair is handled *)
  cycle_bound : state -> nat                     (* uniform bound on cycles to done *)
  (* the progress law — a Parameter every inhabitant proves (per-pair, uniform
     bound): from any busy state, the in-flight pair is handled within
     cycle_bound cycles. iter f n a = the n-fold iteration of f on a. *)
  progress : forall (s : state),
             busy s = true -> exists n, n <= cycle_bound s /\ done (iter step n s) = true
End ReducerSig.
```

## The contract (five laws + progress)

The five laws are the **local refinement** (DECIDE-R7): the delta is aligned
with the rule's RHS + interface. The reducer never sees the net/memory/stack.

- **`reduce_rule`** — `reduce … = Some res` ⇒ a rule exists for the two labels.
- **`result_nodes`** — the nodes are the RHS agents (labels in order, distinct
  ids, ids in the agent range `[ba, ba + n_agents)`).
- **`result_wires`** — the wires are the RHS wires (count, distinct wire-ends,
  wire-ends in the wire range `[bw, bw + 2·n_wires)`).
- **`rewire_new`** — the rewiring's new endpoints are in the agent range, and
  their port numbers match the rule's interface (`ru_iface r`) in boundary
  order.
- **`rewire_old`** — the rewiring's old endpoints are exactly the connected
  boundary ports of the two prepared agents, in boundary order.
- **`progress`** — the **progress law** (DECIDE-R8): from any busy state, the
  in-flight pair is handled within `cycle_bound` cycles
  (`forall s, busy s = true -> exists n, n <= cycle_bound s /\ done (iter step n s) = true`).
  It is **per-pair** (the reducer's responsibility is one active pair) and
  **uniformly bounded** (the bound is computable from the state). A `Parameter`
  every inhabitant proves.

The global `raw_splice`-based `soundness` law is **out of the reducer's
contract** (DECIDE-R7): it is a property of the *composition* (reducer + global
state update), not of the reducer. The `view`/`apply` glue ⚑ point it gated is
**resolved** — no glue is needed because the refinement is local.

## What is NOT the reducer's job

- **No pre-allocation of id ranges** — the allocator's job.
- **No orientation of the active pair** — the preparer's job.
- **No freeing of the active pair** — the out-of-reducer machinery's decision.
- **No global state, no I/O.** The reducer has **no global state** (no
  net/memory/stack); it does carry **opaque local** machine state (the phase +
  in-flight data).
- **No global state update** — applying the delta to the net is out of the
  reducer's job; it belongs to the *composition* (reducer + global state
  update).

## ⚑ Points for future discussion / investigation

Each point below is **open** (not locked):

- **Placement bijection** — the exact bijection from the RHS's internal ids
  onto the pre-allocated ranges (a detail of the implementation; the stated
  laws only require the ids to lie in the range, be distinct, and match the RHS
  labels/ports).
- **Range type** — whether the range base reuses the allocator's `AllocRes` or
  is a plain `nat` base (currently a plain `nat` base).
- **Orientation criterion** — the exact ordering criterion the preparer uses
  (by agent type, by id, …); a detail of the out-of-reducer preparer.

> **Resolved.** The **soundness glue (`view`/`apply`)** ⚑ point is **RESOLVED
> by DECIDE-R7**: the refinement is local, so no glue is needed. The global
> `raw_splice`-based `soundness` is out of the reducer's contract (a property
> of the composition).

## Scope of the implementation task

**Signature only** (like #45): implement the `ReducerSig` module type + the
supporting definitions (`PreparedAgent`, `ReductionResult`) + the contract laws,
with rocqdoc. **No concrete implementation** — the laws remain declarations
(the signature's satisfiability is established when a concrete reducer is
built). All implementations deferred.

## Deferred (out of scope)

- **The concrete machine implementation** — the `raw_splice`-based reducer
  (the pure core + the machine block).
- **The out-of-reducer machinery** — pre-allocation, orientation, free/keep, and
  the global state update (applying the delta to the net).
- **The global `raw_splice`-based `soundness`** — now explicitly out of the
  reducer's contract per DECIDE-R7 (a property of the composition).
- **The machine composition** — wiring the reducer into the per-cycle machine.
