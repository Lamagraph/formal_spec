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

The reducer is a **single pure operation** — it owns **no state** (unlike the
allocator's free-list). It accepts the two prepared agents (the oriented active
pair) and the pre-allocated range bases, and returns the result.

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
  reducer must be able to reconstruct the agent's full state (for the splice and
  for the soundness law's `view`); dropping the payload would lose information
  the decode must faithfully preserve.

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

(* ReducerCfg packages (A, S, P): Rocq module-type parameters must be module
   types, so ReducerSig is parameterized by a config module (mirroring the
   allocator's RegionCfg / AllocatorSig (cfg : RegionCfg) pattern). *)
Module Type ReducerCfg.
  A : Type; S : System A; P : EncParams
End ReducerCfg.

Module Type ReducerSig (cfg : ReducerCfg).
  reduce : PreparedAgent cfg.A cfg.P -> PreparedAgent cfg.A cfg.P
           -> nat -> nat -> option (ReductionResult cfg.A)
  (* the contract — each implementation proves these: *)
  (* reduce_rule / result_nodes / result_wires / rewire_new / rewire_old *)
End ReducerSig.
```

## The contract (five laws + one deferred)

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
- **`soundness` (⚑ DEFERRED)** — viewing the two prepared agents as an active
  pair `(a1, a2)` in a well-formed net `N`, applying the result to `N` yields a
  net **isomorphic to `raw_splice N a1 a2 r`**. The load-bearing law; its exact
  statement depends on the `view`/`apply` glue (a ⚑ point for future
  discussion) and is **not declared** in this signature — it is documented and
  added when the glue is pinned.

## What is NOT the reducer's job

- **No pre-allocation of id ranges** — the allocator's job.
- **No orientation of the active pair** — the preparer's job.
- **No freeing of the active pair** — the out-of-reducer machinery's decision.
- **No I/O, no state.**

## ⚑ Points for future discussion / investigation

Each point below is **open** (not locked):

- **Soundness glue (`view`/`apply`)** — the exact statements of `view` (the
  decode machinery: memory region → prepared agent, reusing `Memory`'s
  bit-level decoding) and `apply` (the placement machinery: result + net →
  net), and the isomorphism. Gates the `soundness` law.
- **Placement bijection** — the exact bijection from the RHS's internal ids
  onto the pre-allocated ranges (a detail of the implementation; the stated
  laws only require the ids to lie in the range, be distinct, and match the RHS
  labels/ports).
- **Range type** — whether the range base reuses the allocator's `AllocRes` or
  is a plain `nat` base (currently a plain `nat` base).
- **Orientation criterion** — the exact ordering criterion the preparer uses
  (by agent type, by id, …); a detail of the out-of-reducer preparer.

## Scope of the implementation task

**Signature only** (like #45): implement the `ReducerSig` module type + the
supporting definitions (`PreparedAgent`, `ReductionResult`) + the contract laws,
with rocqdoc. **No concrete implementation** — the laws remain declarations
(the signature's satisfiability is established when a concrete reducer is
built). All implementations deferred.

## Deferred (out of scope)

- **Concrete implementations** — the `raw_splice`-based reducer.
- **The out-of-reducer machinery** — pre-allocation, orientation, free/keep.
- **The `view`/`apply` glue** — gates the `soundness` law.
- **The machine composition** — wiring the reducer into the per-cycle machine.
