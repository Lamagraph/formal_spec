# 06 — Contract-Based Modular Decomposition (module-level design)

> **Status:** PROPOSED — under discussion. This is the **module-level** design
> that the target design (04) is now built on: each functional unit is an
> **independent module with a fixed interface and a parameterized
> implementation**, so that an implementation can be swapped without redesigning
> the other components. **04 is the architecture-level view** (how the modules
> compose into the machine); **this file is the interface-level view** (what each
> module is: its interface, contract, and the `SpliceDesc` membrane).
>
> Logged from the design discussion of 2026-12-02. The open forks (§7) are
> mirrored in `03-design-details.md` (theme I) and `04` (DECIDE-12…16).

---

## 1. Motivation — the coupling to break

The current `reduce_step` (`src/Arch/Datapath.v:1754`) is a big-step function
composing five sub-functions, **all operating on the shared `Memory P L`
bundle**:

| Current function | Concern | Line |
|---|---|---|
| `rd_load_pair` | pop the active pair off the stack | 154 |
| `rd_load_agents` | load the two agents of the pair | 161 |
| `rd_apply_rule` | look up the rule for the pair's labels | 173 |
| `rd_write_result` | **compute the splice AND assign concrete slots** (alloc new agents, free old, rewire, mint wires) | 496 |
| `rd_update_stack` | push the newly-created active pairs | 1439 |

**The crux:** `rd_write_result` fuses two independent concerns —

- **(a) the reduction** — the pure splice: remove `a`,`b`; insert the RHS;
  rewire the boundary links;
- **(b) the allocation** — assign concrete BRAM addresses to the new agents,
  free the old ones.

Today they are welded together, so the allocation strategy cannot be swapped
without touching the splice logic, and vice versa. The goal is to break this
coupling by making each concern an independent module with a **fixed
interface** and a **parameterized implementation**.

---

## 2. Proposed module decomposition

Six independent modules, each with a fixed interface (a signature) and a
parameterized implementation:

| # | Module | Job | State it owns | Fixed interface | Swappable implementation |
|---|--------|-----|---------------|-----------------|--------------------------|
| 1 | **Allocator** | assign / free concrete slots | `in_free`, `wires_free`, `types_free` | `alloc(region) → option (idx × St)`, `free(region, idx) → St` | first-fit · pool · bitmap |
| 2 | **Reducer core** | compute the *abstract* splice | none (pure) | `splice(S, N, a, b) → option SpliceDesc` | `raw_splice` · optimized |
| 3 | **Active-pair mgr** | the active-pairs stack | `ap_height` + stack words | `top → option cell`, `push(cell)`, `pop` | LIFO · FIFO · priority |
| 4 | **Scheduler** | sequence the phases | the FSM state | `next(MState) → (MState × Out)` | the phase policy |
| 5 | **Memory** | the BRAM-backed store | `mem_in/ap/wires/types` | `read(region, idx)`, `write(region, idx, v)` | BRAM · regfile |
| 6 | **Bus** | the communication fabric | channel state | `send(msg)`, `recv → option msg` | handshake · credit |

Mapping from the current code:

- **Active-pair mgr** ← `rd_load_pair` (pop) + `rd_update_stack` (push) +
  `new_active_pairs` (compute the newly-created pairs).
- **Reducer core** ← the rewire/splice half of `rd_write_result` +
  `rd_apply_rule` (rule lookup).
- **Allocator** ← the alloc/free half of `rd_write_result` (currently inline).
- **Memory** ← the `mem_in/ap/wires/types` fields of the `Memory P L` bundle.
- **Bus** ← the existing `Channel` (already proven, task #38).
- **Scheduler** ← the sequencing currently inlined in `reduce_step`.

---

## 3. Allocator (detail)

- **Fixed interface:**
  - `alloc : Region → option (idx × AllocState)`
  - `free  : Region → idx → AllocState`
  - where `Region := IN | Wires | Types` and `AllocState` carries the
    free-lists (`in_free`, `wires_free`, `types_free`).
- **Contract:**
  - *Pre* — the free-list is well-formed (`NoDup`, every idx in range).
  - *Post* — `alloc` returns a **fresh** idx (not currently allocated) and
    updates the list; `free` marks idx free and updates the list.
  - *Invariant* — the free-list stays well-formed after each operation.
- **Implementation parameter:** first-fit (scan for the first free slot) vs
  pool (bitmap) vs …
- **Swappability:** swapping first-fit → pool touches **only** the allocator.
  Reducer core, scheduler, and memory are unchanged.

---

## 4. Reducer core (detail)

- **Fixed interface:**
  - `splice : (S : System A) → Net A → a → b → option SpliceDesc`
- **Contract:**
  - *Pre* — `N` is well-formed; `(a, b)` is an active pair with a rule in `S`.
  - *Post* — the `SpliceDesc` is a well-formed delta, and **applying it to `N`
    yields a net isomorphic to `raw_splice`'s output** (the functional spec in
    `INet.Rewrite`).
- **Implementation parameter:** `raw_splice` (the current algorithm) vs an
  optimized splice.
- **Swappability:** swapping the splice algorithm touches **only** the reducer
  core. Allocator, scheduler, and memory are unchanged.

---

## 5. Keystone — the `SpliceDesc`

Separating (a) from (b) requires an **intermediate representation** the reducer
core emits and the allocator consumes. This is the load-bearing new type. It is
a **delta** — it describes only what the reduction *changes*, not the whole
output net:

```
SpliceDesc := {
  new_agents : list (nat × A);             (* RHS agents, fresh abstract ids *)
  rewired    : list (port_ref × port_ref); (* boundary endpoints redirected *)
  new_wires  : list (nat × nat);           (* RHS wires, freshened ends *)
  freed      : list nat                    (* = [a, b] *)
}
```

- The **reducer core** produces `SpliceDesc` — the *what* (pure: no free-list,
  no concrete addresses).
- The **allocator** consumes it — the *where*: it mints concrete addresses for
  `new_agents` (from `in_free`), frees `freed`, applies the `rewired` port
  updates, and returns the concretized net. **Everything not named in `freed`
  is preserved** — the surviving ("kept") agents are implicit, not listed.

This is precisely the abstract/concrete split: the reducer core lives at the
`INet` level, the allocator at the `Arch` level, and `SpliceDesc` is the
membrane between them.

**Why a delta, not a snapshot (no `kept` field).** An earlier draft carried a
`kept : list (nat × A)` field (the agents of `N` other than `a`,`b`). It is
dropped for three reasons:
- **Redundant.** The allocator preserves everything it does not free; the
  `rewired` entries name the surviving agents whose boundary ports change
  (looked up in memory). Nothing in the concretization requires enumerating the
  survivors.
- **Wrong complexity.** A reduction is *local* (it touches the redex `a`,`b`
  and their immediate neighbors), so the SpliceDesc should be *O(local)*.
  `kept` is *O(N)* — the whole surviving net — which would make the membrane
  traffic O(N) for an O(local) operation and dominate the step's cycle count in
  the per-cycle machine.
- **Leaks the net.** Listing the whole surviving net across the membrane
  undermines the opacity that is the point of having a membrane.

The cost is a slightly less direct verification of the reducer-core contract
("isomorphic to `raw_splice`'s output"): one applies the delta to `N` and
compares, rather than comparing agent lists. That is a minor proof convenience
not worth O(N) membrane traffic.

---

## 6. Why modular (vs the superseded monolithic `machine_next`)

The refinement theorem is stated against the **contracts**, not the
implementations:

```
machine_refines_step :
  forall (alloc reducer apm mem bus),
    Allocator.contract alloc ->
    ReducerCore.contract reducer ->
    APM.contract apm ->
    Memory.contract mem ->
    Bus.contract bus ->
    machine_refines_step alloc reducer apm mem bus.
```

The correctness proof becomes **implementation-independent** — it holds for
*any* allocator / reducer that meets its contract. That is the payoff of the
parameterization: the proof is written once, against the contracts, and every
future implementation is checked against the same contracts.

This is why 04 is now built on the modular decomposition rather than the earlier
monolithic `machine_next` (a single controller FSM with the reduction and
allocation fused): the monolithic design would have made the refinement theorem
implementation-*specific* (re-proved for each allocator / splice algorithm),
whereas the modular design makes it implementation-*independent*.

Guardrail alignment: each module's combinational core is pure and time-free
(A1); each is lifted by the single `Rtl.unfold` (A2/A3); the bus keeps
components as waveform transformers (A7/A8); in-flight values stay explicit in
state (A9); quiescence/progress/termination remain stateable (A10); the
trajectory-backed cycle-accuracy (A11) is the composition of the module
trajectories.

---

## 7. Open forks (to discuss next)

1. **`SpliceDesc` shape** — **RESOLVED (locked):** the record, as a **4-field
   delta** (no `kept`) — see §5 for the rationale. Carrying the abstract
   `Net A` directly was rejected (it would leak all of `raw_splice`'s structure
   across the membrane); a snapshot record with a `kept` field was rejected
   (O(N) membrane traffic for an O(local) operation).
2. **State ownership** — does each module *own* its state (allocator owns the
   free-lists, APM owns the stack), or do they all still thread the shared
   `Memory P L` bundle? Owning state is cleaner but changes the `Memory`
   bundle's shape.
3. **Bus vs shared state** — do modules talk over the `Channel` (waveform
   transformers, per A7/A8) or call each other's combinational cores directly
   (state transformers)? This decides whether the bus is a real module or just
   wiring.
4. **Granularity** — one Allocator for all three regions, or three? One
   Reducer core, or split "rule lookup" from "splice"?
5. **Scheduler's status** — is the Scheduler itself a parameterized module, or
   the *fixed* combinator that wires the other five?

### Leanings (provisional — to confirm; #1 is now locked)

1. The **4-field delta record** (no `kept`) — **locked.** It is the honest
   *shape of the change* a splice makes, keeps `raw_splice`'s internals
   private, and stays O(local) across the membrane (see §5).
2. **Modules own their state** — that is what makes the interfaces honest.
3. **Bus as a real module** — it is already proven (`Channel`, #38) and makes
   the design match the hardware.
4. **One Allocator** — regions are a parameter, not separate modules.
5. **Scheduler is the fixed combinator** — it is the composition, not a
   swappable policy.
