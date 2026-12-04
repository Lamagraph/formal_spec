# 10 — Active-Pairs Loader Module (abstract interface)

The **active-pairs loader** turns a bare address pair (from the
active-pairs storage) into an **oriented, ready-to-reduce** pair of prepared
agents (for the reducer). This file records the design decisions locked in
the 2026-12-04 design discussion.

> **Source-of-truth note.** The *formal specification* — the `LoaderSig`
> module type and its laws — lives in the `.v` source (rocqdoc is the spec,
> per the project's "the code is the specification" principle). This file
> holds the **decisions and rationale only**; where it sketches the
> interface, that sketch is informal and the `.v` is authoritative.

## The role: the out-of-reducer preparer

The loader is the **out-of-reducer preparer** anticipated by DECIDE-R4
(`08-reducer.md`): the reducer's precondition is an *oriented* active pair,
and "orientation is a property of the *pair selection*, not of the splice".
It also **resolves the open ⚑ "orientation criterion" point** in that note —
the criterion is **by agent type**. The reducer explicitly excludes
orientation from its job ("What is NOT the reducer's job. No pre-allocation,
no orientation, ...").

Dataflow (the loader is the middleman):

```
ActivePairsStorage ──(address pair a1,a2)──▶  LOADER  ──(oriented PreparedAgent pair)──▶ Reducer
MemoryReader ────────(decoded agents)────────▶      │
                                                    └─ load both, order by agent type
```

- **Upstream:** the storage (#50, `ActivePairsStorageSig`) hands it a bare
  address pair `(nat * nat)`.
- **Upstream:** the memory reader (not yet specified) hands it decoded agents.
- **Downstream:** the reducer (#46/#47, `ReducerSig`) consumes an *oriented*
  pair of `PreparedAgent`s (its precondition per DECIDE-R4).
- **The loader's one job:** turn a bare address pair into an oriented,
  ready-to-reduce pair. Load + orient. Nothing else.

## Decisions locked

- **DECIDE-L1 (the loader is the preparer) — LOCKED.** The loader discharges
  DECIDE-R4's "out-of-reducer preparer" and resolves the ⚑ orientation-
  criterion point: orientation is **by agent type**.
- **DECIDE-L2 (single pure operation) — LOCKED.** The pure core is the
  **single pure operation** `prepare : rd.t -> (nat * nat) -> rd.t * option
  (PreparedAgent A P * PreparedAgent A P)`. The loader owns **no state of its
  own** in the core (unlike the storage's buffer); it **threads the reader's
  state** (`rd.t`) in and out. No I/O in the core (A1: pure and time-free).
- **DECIDE-L3 (reader as an external module) — LOCKED.** The memory reader is
  a **sibling component** (like `ActivePairsStorageSig`), abstracted by the
  module type `MemoryReaderSig` and passed as a **module-type parameter**
  `rd` of `LoaderSig`. The loader consumes only the **minimal contract** the
  reader must meet (`t`, `read`); the reader's own full spec (laws, machine)
  is a separate deferred task. This keeps the loader decoupled from the
  not-yet-specified reader — `MemoryReaderSig` is the seam. (User decision
  2026-12-04: "Reader is an external module, similar to active pairs
  storage.") `MemoryReaderSig` lives **inside** `ActivePairsLoader.v` (the
  loader's view of the reader): a separate reader module would import
  `LoaderParams` from the loader and vice-versa — a cycle. When the reader
  gets its full spec, its sig can be hoisted to its own module.
- **DECIDE-L4 (orientation by agent type, parameterized order) — LOCKED.**
  The orientation order `le : A -> A -> bool` is a **module-type parameter**
  of `LoaderParams` (explicit and swappable, not hardcoded). It is a
  **reflexive** order (a preorder): `le a a = true`, so that **same-type
  pairs are orientable in either order** — there is **no tie-break**. (User
  decision 2026-12-04: "no tie here. Order is important to allow reducer do
  not think about symmetry. If two agent have same type, all ok.") The output
  satisfies `le (pa_label pa1) (pa_label pa2) = true`.
- **DECIDE-L5 (Moore machine with a result window) — LOCKED.** The machine is
  **Moore** (like `ReducerSig`): the address pair and the initial reader
  state are **baked in at `init`**; `step` takes **no per-cycle input**.
  `PrepareRes` (`PPair`/`PFail`) distinguishes "**handled**" (a response
  value) from "**not handled yet**" (`None` in the `out` window) — mirroring
  the storage's `GetRes`/`SaveRes`. The `progress` law is stated in terms of
  the `out` window. (User decision 2026-12-04: "Add machine block.")
- **DECIDE-L6 (`PreparedAgent` moves to a shared module) — LOCKED.**
  `PreparedAgent` + the boundary vocabulary (`aux_target` /
  `boundary_targets` / `connected_boundary`) **move from `Reducer.v` to a new
  module `Agent.v`**, so that both the loader (producer) and the reducer
  (consumer) depend on `Agent` — a single source of truth with **no
  loader→reducer edge**. (User decision 2026-12-04: "Move to a shared
  module" / "Let create Agent.v".) The move is a verbatim relocation
  (behavior-preserving; `dune build` green is the check).

## The abstract interface

The loader is an **abstract module type** (`LoaderSig`), not a concrete
implementation. The goal is *one interface, swappable internals*: the machine
is a **functor** over `LoaderSig`, and different implementations (a two-phase
load, a pipelined load, a speculative load) plug in without changing the
machine. **The load strategy, the phase layout, and the concrete handshake
are implementation details** — they are how an implementation discharges the
contract, not part of it.

Informal sketch (the `.v` is authoritative):

```
Module Type MemoryReaderSig (cfg : LoaderParams).
  Parameter t    : Type.
  Parameter read : t -> nat -> t * option (PreparedAgent cfg.A cfg.P).
End MemoryReaderSig.

Module Type LoaderParams.
  Parameter A  : Type.
  Parameter P  : EncParams.
  Parameter le : A -> A -> bool.   (* reflexive; orients by agent type *)
End LoaderParams.

PrepareRes A P := PPair pa1 pa2 | PFail

Module Type LoaderSig (clk : ClockCfg) (cfg : LoaderParams) (rd : MemoryReaderSig cfg).
  (* pure core *)
  Parameter prepare : rd.t -> (nat * nat)
                    -> rd.t * option (PreparedAgent cfg.A cfg.P * PreparedAgent cfg.A cfg.P).
  (* the three laws: prepare_failure / prepare_correct / prepare_oriented *)

  (* machine — Moore (DECIDE-L5) *)
  Parameter state       : Type.
  Parameter init        : (nat * nat) -> rd.t -> state.
  Parameter step        : state -> state.
  Parameter out         : state -> option (PrepareRes cfg.A cfg.P).
  Parameter cycle_bound : state -> nat.
  Parameter progress : forall (s : state),
    out s = None -> exists n, n <= cycle_bound s /\ out (iter step n s) <> None.
End LoaderSig.
```

## Layering

`ActivePairsLoader` sits in the **`Arch` layer**, above `Agent` (for
`PreparedAgent`) and `Memory` (for `EncParams`), and beside `Reducer` /
`Allocator` / `ActivePairsStorage`. It `Require Import`s `ClockDomain` (for
`ClockCfg`), `Util` (for `iter`), `Memory` (for `EncParams`), and `Agent`
(for `PreparedAgent`). It is **region-agnostic** (no `Layout`, no `Memory`
bundle) — it reasons about bare addresses and decoded agents.

`Agent` sits in `Arch`, above `Memory` (for `EncParams` / `port_field`) and
`LamaGraph.INet.Net` (for `port_ref`). Dependency direction stays acyclic:
`Agent.v → {Memory, INet.Net}`; `ActivePairsLoader.v → {Agent, Memory,
ClockDomain, Util}`; `Reducer.v → {Agent, Memory, INet.*, ClockDomain,
Util}`.

## The contract (three laws)

- **`prepare_failure`** — `snd (prepare s (a1, a2)) = None` ⇔ the first load
  `rd.read s a1` fails, or the second load (at the state the first left)
  fails. The loader fabricates no failure and hides none.
- **`prepare_correct`** — `snd (prepare s (a1, a2)) = Some (pa1, pa2)` ⇒ the
  output is **exactly** the two loaded agents, in some order (`pa1` at `a1`
  and `pa2` at `a2`, or swapped). No fabrication, no loss.
- **`prepare_oriented`** — `snd (prepare s (a1, a2)) = Some (pa1, pa2)` ⇒
  `le (pa_label pa1) (pa_label pa2) = true`. The output is oriented by agent
  type; same-type pairs are orientable in either order (reflexive `le`, no
  tie-break).

Together the three laws **pin the output uniquely** up to the same-type case:
*when* it fails (L1), *what* it returns (L2 — exactly the loaded agents), and
*how* it's ordered (L3 — by agent type).

## What is NOT the loader's job

- **No address selection.** Which pair to load is the storage's job (#50).
- **No reduction.** The oriented pair is handed to the reducer (#46/#47).
- **No memory management.** The reader decodes the agents; the loader never
  reads/writes the memory regions.
- **No orientation policy beyond `le`.** The order is the parameter
  (DECIDE-L4), not a hardcoded choice.

## Scope of the implementation task

**Signature only** (decided 2026-12-04): implement the `LoaderSig` module
type + the supporting definitions (`LoaderParams`, `MemoryReaderSig`,
`PrepareRes`) + the law statements, with rocqdoc. Plus the `PreparedAgent`
move to `Agent.v` (DECIDE-L6). **No concrete implementation** — the laws
remain declarations (the signature's satisfiability is established when an
implementation is built). All implementations deferred.

## Deferred (out of scope for the abstract interface)

- **The memory reader's full spec** — `MemoryReaderSig` is the minimal seam;
  the reader's laws and machine are a separate task.
- **The storage/reducer handshake** — the per-cycle protocol that feeds the
  loader's `init` (the address pair from the storage) and consumes its `out`
  (the oriented pair to the reducer) is the "communication protocol" deferred
  by the task.
- **Concrete implementations** — a two-phase load, a pipelined load, a
  speculative load; including the discharge of the `progress` law. The
  signature's satisfiability is established when an implementation is built.
