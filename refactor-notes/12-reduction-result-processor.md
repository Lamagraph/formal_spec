# 12 — Reduction-Result Processor Module (abstract interface)

The **reduction-result processor** applies the **reduction delta** to the
co-processor's **global state**: it writes the new agents and wires to memory,
performs the rewiring (which *is* writing port fields), and detects the
newly-created active pairs on the boundary, emitting save-requests to the
active-pairs storage. This file records the design decisions locked in the
2026-12-05 design discussion.

> **Source-of-truth note.** The *formal specification* — the
> `ReductionResultProcessorSig` module type and its laws — lives in the `.v`
> source (rocqdoc is the spec, per the project's "the code is the
> specification" principle). This file holds the **decisions and rationale
> only**; where it sketches the interface, that sketch is informal and the
> `.v` is authoritative.

## The role: the delta-applier + encoding boundary + boundary detector

The processor is the **"apply the delta to global state"** piece that the
reducer (`08-reducer.md`, DECIDE-R7) explicitly excludes from its own
contract. It sits at the **end of the dataflow**:

```
ActivePairsStorage ──(pair)──▶ Loader ──(oriented pair)──▶ Reducer ──(delta)──▶ [PROCESSOR]
                                                                              │
                          ┌───────────────────────────────────────────────────┘
                          ▼
              memory writes (agents, wires, rewiring)  +  save-requests
                          │                                    │
                          ▼                                    ▼
                       MEMORY                          ActivePairsStorage
```

- **Upstream:** the reducer (#46/#47, `ReducerSig`) emits the **delta**
  (`ReductionResult`: the new nodes, the new wires, the rewiring).
- **Downstream (seam 1):** the **writer** — a pure "write addr+data as-is"
  operation that lands the re-encoded agents/wires/port-fields in memory.
- **Downstream (seam 2):** the **active-pairs storage** (#50,
  `ActivePairsStorageSig`) — the processor calls `save_pair` per detected
  boundary pair.
- **The processor's one job:** consume the delta and apply it to the
  co-processor's global state. Write the agents, write the wires, rewire
  (write port fields), detect + save the new boundary pairs. Nothing else.

## Decisions locked

- **DECIDE-P1 (role & locality) — LOCKED.** The processor is the
  **delta-applier + encoding boundary + boundary detector**. It is
  **local** (DECIDE-R7): it never sees the net as a whole — only the delta +
  the two seams it drives (the writer, the storage). The global
  `raw_splice`-based soundness stays a **composition-layer** law, not the
  processor's. (User decision 2026-12-05.)
- **DECIDE-P2 (two seams) — LOCKED.**
  - **Writer** = a **pure "write addr+data as-is"** seam
    (`MemoryWriterSig`): opaque `t` + a window `mem` + `write : t -> nat ->
    cfg.D -> t`. **No structural encoding or conversion** in the writer — it
    writes the data as-is. `cfg.D` is the memory-form (asymmetric) write-data;
    the processor hands it already-re-encoded data. The seam mirrors
    `MemoryReaderSig` on the read side (a pure, synchronous operation); a
    concrete `MemoryWriterSig` instance is a future task — it can be built on
    the clocked `MemSig` (#52) or a simpler register file.
  - **Storage** = **thread `st.t`** and reuse
    `ActivePairsStorageSig.save_pair` per detected pair. **No new storage seam
    type**; the OOM response stays visible to the processor. (User decision
    2026-12-05: "reuse the storage, no new seam".)
- **DECIDE-P3 (symmetric input, re-encode at the boundary) — LOCKED.**
  `ApplyDesc` carries **symmetric** agents; the processor is the **only**
  component that sees agents in symmetric form. The reducer emits symmetric;
  the processor **re-encodes symmetric→asymmetric** before writing. The
  re-encoding lives in the processor's contract (`encode_correct`); the writer
  stays a minimal as-is seam. (User decision 2026-12-05: "the reducer emits
  full-symmetry ports; the processor must correctly encode".)
- **DECIDE-P4 (exact boundary detection on the symmetric form) — LOCKED.**
  **Exact** main-port→main-port detection on the *symmetric* form
  (`new_boundary_pairs d`): a newly-created active pair is one whose main port
  (port 0) of an agent in the result targets the main port of another agent;
  both addresses are available for storage. Detection is on the symmetric form
  because the **asymmetric** port encoding hides the target (the main port's
  target is not a field in the asymmetric word) — the symmetric form is where
  the link is visible. The global "exactly the concrete `new_active_pairs`"
  equivalence is a composition-layer law, not the processor's. (User decision
  2026-12-05.)
- **DECIDE-P5 (Moore machine + seven relational laws) — LOCKED.** The machine
  is **Moore** (`init d wr st` / `step` / `done` / `cycle_bound` /
  `progress`): the delta and the initial writer/storage states are **baked in
  at `init`**; `step` takes **no per-cycle input**. The **seven relational
  laws** are stated in terms of the seams' behavior (the `mem` window, the
  `stored` window, the `encode` / `new_boundary_pairs` helpers). (User
  decision 2026-12-05.)

## The abstract interface

The processor is an **abstract module type**
(`ReductionResultProcessorSig`), not a concrete implementation. The goal is
*one interface, swappable internals*: the machine is a **functor** over
`ReductionResultProcessorSig`, and different implementations (a batch writer,
a pipelined writer, a speculative boundary detector) plug in without changing
the machine. **The concrete write strategy, the encoding, and the boundary
detection are implementation details** — they are how an implementation
discharges the contract, not part of it.

Informal sketch (the `.v` is authoritative):

```
Module Type ProcessorParams.
  Parameter A : Type.          (* the label type *)
  Parameter P : EncParams.     (* the port-field encoding *)
  Parameter D : Type.          (* the memory-form (asymmetric) write-data *)
End ProcessorParams.

Module Type MemoryWriterSig (cfg : ProcessorParams).
  Parameter t     : Type.
  Parameter mem   : t -> nat -> cfg.D.
  Parameter write : t -> nat -> cfg.D -> t.
End MemoryWriterSig.

ApplyDesc A P := { ad_nodes : list (nat * PreparedAgent A P);
                   ad_wires : list (nat * (nat * nat));
                   ad_rewire : list (port_ref * port_ref) }

ApplyRes := AApplied | AOom

Module Type ReductionResultProcessorSig (clk : ClockCfg) (cfg : ProcessorParams)
    (wr : MemoryWriterSig cfg)
    (ap_alloc_cfg : RegionCfg) (ap_alloc : AllocatorSig clk ap_alloc_cfg)
    (ap_mem_cfg : MemCfg) (ap_mem : MemSig clk ap_mem_cfg)
    (st : ActivePairsStorageSig clk ap_alloc_cfg ap_alloc ap_mem_cfg ap_mem).
  (* pure helpers (time-free, A1) *)
  Parameter enc_nodes        : list (nat * PreparedAgent cfg.A cfg.P) -> list (nat * cfg.D).
  Parameter enc_wires        : list (nat * (nat * nat)) -> list (nat * cfg.D).
  Parameter enc_rewire       : list (port_ref * port_ref) -> list (nat * cfg.D).
  Parameter encode           : ApplyDesc cfg.A cfg.P -> list (nat * cfg.D).
  Parameter new_boundary_pairs : ApplyDesc cfg.A cfg.P -> list (nat * nat).
  (* pure core (A1) *)
  Parameter apply : wr.t -> st.t -> ApplyDesc cfg.A cfg.P -> wr.t * st.t * ApplyRes.
  (* the seven contract laws *)
  Parameter encode_correct       : ...
  Parameter nodes_written        : ...
  Parameter wires_written        : ...
  Parameter rewire_applied       : ...
  Parameter boundary_pairs_saved : ...
  Parameter no_fabrication       : ...
  Parameter oom_only_on_save     : ...
  (* machine — Moore (DECIDE-P5) *)
  Parameter state       : Type.
  Parameter init        : ApplyDesc cfg.A cfg.P -> wr.t -> st.t -> state.
  Parameter step        : state -> state.
  Parameter done        : state -> bool.
  Parameter cycle_bound : state -> nat.
  Parameter progress : forall (s : state),
    done s = false -> exists n, n <= cycle_bound s /\ done (iter step n s) = true.
End ReductionResultProcessorSig.
```

## Layering

`ReductionResultProcessor` sits in the **`Arch` layer**, at the same level as
`Allocator` / `Reducer` / `ActivePairsStorage`. It `Require Import`s
`ClockDomain` (for `ClockCfg`), `Util` (for `iter`), `Agent` (for
`PreparedAgent` and `EncParams` / `port_field`), `LamaGraph.INet.Net` (for
`port_ref`), `Allocator` (for `RegionCfg` / `AllocatorSig`), `Mem` (for
`MemCfg` / `MemSig`), and `ActivePairsStorage` (for
`ActivePairsStorageSig` / `save_pair` / `SaveRes`). Dependency direction stays
acyclic: `ReductionResultProcessor.v → {ClockDomain, Util, Agent, INet.Net,
Allocator, Mem, ActivePairsStorage}`.

## The contract (seven laws)

The laws are **relational**: they relate the pure core's output (`apply`) to
the seams' observable behavior (the `mem` window, the `stored` window) and the
pure helpers (`encode` / `new_boundary_pairs`). The writer's `t` and the
storage's `t` are **opaque** to the signature, so the laws speak through the
windows, not through state equality.

- **`encode_correct`** — `encode d` is the **concatenation** of the node,
  wire, and rewire encodings. Pins `encode` as the union of the three
  per-kind encodings (no fabrication, no loss at the concatenation level).
- **`nodes_written`** — every (address, word) in the node encoding is at the
  address of a node in the delta: the node writes are placed at the nodes'
  concrete ids (the **addresses** are correct; the **words** — the faithful
  re-encoding — are discharged by the implementation).
- **`wires_written`** — every (address, word) in the wire encoding is at the
  wire-slot of a wire in the delta.
- **`rewire_applied`** — every (address, word) in the rewire encoding is at
  the address of an old endpoint of a rewire in the delta ("rewiring is
  writing").
- **`boundary_pairs_saved`** — the processor saves **exactly** the
  newly-created boundary pairs, observed through the storage's `stored` window
  (a multiset, up to `Permutation`): **no fabrication** (always — `stored st'`
  is a permutation of `stored st0 ++ l` for some `l` drawn from
  `new_boundary_pairs d`) and **no loss** (on `AApplied` — `stored st'` is a
  permutation of `stored st0 ++ new_boundary_pairs d`).
- **`no_fabrication`** — every word in the final writer state is either
  **unchanged** from the initial state or is a word from `encode d`: the final
  memory is fully explained by the initial memory + the encoded writes (no
  address holds a word that came from nowhere). The complementary "no loss"
  direction (every write lands, modulo overwrites) needs last-occurrence
  semantics over the opaque `write` and is pinned by the implementation.
- **`oom_only_on_save`** — the OOM is **only** from a save: `AOom` ⟹ the
  storage **ended full** — the backing allocator's region is **full** (no free
  cell in the region: `forall i, ap_alloc_cfg.rc_lo <= i <
  ap_alloc_cfg.rc_hi -> ap_alloc.is_free (fst st') i = false`, where `st'` is
  the final storage state and `fst st'` its allocator component); and with no
  boundary pairs to save, the response is `AApplied`.

Together the seven laws **characterize the application**: the encoding is the
union of the three per-kind encodings (L1), the writes land at the right
addresses (L2–L4), the storage sees exactly the new boundary pairs (L5), the
memory sees only the encoded writes (L6), and the OOM is only from a save (L7).

## The progress law

- **`progress`** — from any non-done state `s`, the delta is fully applied
  within `cycle_bound s` cycles. It is **per-delta** and **uniformly
  bounded**, and **local** — over the processor's own `state`, no
  net/global state in the contract. (A10: progress is a predicate on the
  state.)

## What is NOT the processor's job

- **No splice computation.** Computing the splice is the reducer's job.
- **No allocation.** Managing which addresses are free/live is the
  allocator's job.
- **No orientation.** Orienting the active pair is the loader's job.
- **No global soundness.** The global `raw_splice`-based soundness is a
  composition-layer law.
- **No concrete writer/storage.** The concrete writer and storage
  implementations are separate tasks.

## Scope of the implementation task

**Signature only** (decided 2026-12-05): implement the
`ReductionResultProcessorSig` module type + the supporting definitions
(`ProcessorParams`, `MemoryWriterSig`, `ApplyDesc`, `ApplyRes`) + the law
statements, with rocqdoc. **No concrete implementation** — the laws remain
declarations (the signature's satisfiability is established when an
implementation is built). All implementations deferred.

## Deferred (out of scope for the abstract interface)

- **Concrete implementations** — the **concrete Moore machine** (the
  per-cycle `step` + the discharge of the `progress` law); the **concrete
  encoding** (the symmetric→asymmetric re-encoding via `pack_pf_main` /
  `pack_pf_aux`); and the **concrete writer** (built on the clocked `MemSig`
  #52 or a register file). The signature's satisfiability is established when
  an implementation is built.
- **The instantiation of `cfg.D`** to a concrete word type.
- **The global soundness law** — the "exactly the concrete
  `new_active_pairs`" equivalence and the `raw_splice`-based soundness are
  composition-layer laws, deferred to the composition task.
