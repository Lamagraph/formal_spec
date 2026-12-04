# 11 — Memory Reader/Writer Module (abstract interface)

The **abstract memory** provides **word-level storage** over virtual
addresses: a **reader** (returns a word by address) and a **writer** (accepts
an address and a word and writes it), each with an **independent fixed
latency** (a read completes in n cycles, a write in m cycles; DDR-like). This
file records the design decisions locked in the 2026-12-04 design discussion.

> **Source-of-truth note.** The *formal specification* — the `MemSig` module
> type and its laws — lives in the `.v` source (rocqdoc is the spec, per the
> project's "the code is the specification" principle). This file holds the
> **decisions and rationale only**; where it sketches the interface, that
> sketch is informal and the `.v` is authoritative.

## The role: word-level storage

The memory is the **word-level storage** the datapath components read from and
write to. It sits in the `Arch` layer beside `Allocator` / `Reducer` /
`ActivePairsStorage`, and is **region-agnostic** and **encoding-agnostic**: it
reasons about bare virtual addresses and words of a generic type `D`, not
about the concrete `Memory` RTL layout.

Dataflow (the memory is the storage at the center):

```
Datapath components ──(read: address)──────────▶  MEMORY  ──(word)──────────▶ Datapath components
                 ◀─────────────(ack)────────────     │
                 ──(write: address, word)──────────▶  └─ read port + write port
```

- **Read port:** takes a virtual address, returns a word after `read_lat`
  cycles.
- **Write port:** takes a virtual address and a word, acks after `write_lat`
  cycles.
- **Core invariant (RYW):** if a write of `d` to `a` completes, and a later
  read of `a` completes with no write to `a` in between, the read returns
  exactly `d`.

## Decisions locked

- **DECIDE-M1 (single interface, two ports) — LOCKED.** One interface `MemSig`
  with two ports (read + write); RYW couples them (like the allocator's
  alloc+free ports). (User decision 2026-12-04.)
- **DECIDE-M2 (generic word type) — LOCKED.** The word type `D : Type` is a
  **module-type parameter** of `MemCfg` — the memory stores words of whatever
  type the client chooses; the interface is agnostic to the word's structure.
  (User decision 2026-12-04: "generic D".)
- **DECIDE-M3 (latencies as parameters) — LOCKED.** The latencies are
  **parameters** (`read_lat` / `write_lat` in `MemCfg`), not an
  implementation-computed `cycle_bound s`: a memory's latency is a fixed
  property of the hardware (DDR-like), not a function of the current state.
  (User decision 2026-12-04: "independent read/write latencies".)
- **DECIDE-M4 (the window is the contents) — LOCKED.** The window is the
  contents: `mem : t -> nat -> D` (the single source of truth). It is the only
  window into the opaque state `t`.
- **DECIDE-M5 (no default value) — LOCKED.** `init` carries **no** content
  guarantee: reading an address without a prior write gives no guarantee on
  the data (no default value). (User decision 2026-12-04: "no guarantee on
  data".)
- **DECIDE-M6 (all addresses valid) — LOCKED.** All virtual addresses are
  valid: the interface imposes **no** address-validity check; any provided
  address can be read and written. (User decision 2026-12-04: "all virtual
  addresses valid".)
- **DECIDE-M7 (held-request handshake) — LOCKED.** The machine is a two-port
  **Mealy** machine with a **held-request handshake**: one in-flight request
  per port, held across its latency cycles until it completes. The machine's
  state is `t` (no separate machine state). (User decision 2026-12-04:
  "held-request handshake".)
- **DECIDE-M8 (read-at-complete; read-old on same-cycle conflict) — LOCKED.**
  A completed read returns the contents **at its completion cycle** — the
  start-of-cycle contents `mem s a` — so it sees every write that completed
  **before** it, and **not** a write that completes in the **same** cycle
  (read-old). This is what makes RYW hold. (Pins the same-cycle read/write
  conflict rule, A12.)
- **DECIDE-M9 (RYW as a Parameter law, full case) — LOCKED.** The RYW
  invariant is a `Parameter` law (not merely derived/documented), stated in
  the **full case**: the middle phase is an **arbitrary** trajectory (any mix
  of reads and writes to *other* addresses), with the only restriction that
  **no step completes a write to `a`**. (User decision 2026-12-04: "RYW as a
  Parameter", "full case".)

## The abstract interface

The memory is an **abstract module type** (`MemSig`), not a concrete
implementation. The goal is *one interface, swappable internals*: the machine
is a **functor** over `MemSig`, and different implementations (a synchronous
RAM, a multi-bank pipelined memory, a DDR controller) plug in without changing
the machine. **The bank layout, the pipeline, and the concrete handshake are
implementation details** — they are how an implementation discharges the
contract, not part of it.

Informal sketch (the `.v` is authoritative):

```
Module Type MemCfg.
  Parameter D : Type.          (* the word type — generic *)
  Parameter read_lat : nat.    (* read latency, cycles *)
  Parameter write_lat : nat.   (* write latency, cycles *)
End MemCfg.

Module Type MemSig (clk : ClockCfg) (cfg : MemCfg).
  (* opaque state + window *)
  Parameter t : Type.
  Parameter mem : t -> nat -> cfg.D.
  Parameter init : t.
  (* machine — two-port Mealy (read port: option nat; write port: option (nat * cfg.D)) *)
  Parameter step      : t -> option nat -> option (nat * cfg.D) -> t.
  Parameter read_out  : t -> option nat -> option (nat * cfg.D) -> option cfg.D.
  Parameter write_out : t -> option nat -> option (nat * cfg.D) -> bool.
  (* contract laws (six) *)
  Parameter read_out_correct : ...
  Parameter write_out_correct : ...
  Parameter write_local : ...
  Parameter no_write_no_change : ...
  Parameter no_write_req_no_completion : ...
  Parameter no_read_req_no_response : ...
  (* progress laws (two) *)
  Parameter progress_read : ...
  Parameter progress_write : ...
  (* the RYW law (full case: arbitrary middle trajectory, no write to a) *)
  Parameter ryw : ...
End MemSig.
```

## Layering

`Mem` sits in the **`Arch` layer**, at the same level as `Allocator` /
`Reducer` / `ActivePairsStorage`. It `Require Import`s `ClockDomain` (for
`ClockCfg`) and `Util` (for `iter`) in addition to Rocq Stdlib (`PeanoNat`,
`Lists`). It is **region-agnostic** and **encoding-agnostic** (no `Layout`, no
`Memory` bundle) — it reasons about bare addresses and words of the generic
type `D`. Dependency direction stays acyclic: `Mem.v → {ClockDomain, Util}`.

## The contract (six laws)

- **`read_out_correct`** — a completed read of `a` returns `mem s a` (the
  start-of-cycle contents; read-old). Holds for any write-port input.
- **`write_out_correct`** — a completed write of `d` to `a` sets
  `mem (step …) a = d`. Holds for any read-port input.
- **`write_local`** — a completed write to `a` changes no other address.
- **`no_write_no_change`** — no write completes ⇒ the contents are unchanged.
- **`no_write_req_no_completion`** — a write completes only if a write request
  is held on the port (`win = None ⇒ write_out = false`).
- **`no_read_req_no_response`** — a read responds only if a read request is
  held on the port (`rin = None ⇒ read_out = None`).

Together the six laws **characterize the contents evolution**: the contents
change **only** at the address of a **completed** write, and **only** to the
written value. (The two handshake laws close the gap that a completion/response
could occur with no request held.)

## The progress laws (two)

- **`progress_read`** — a read request completes within `read_lat` cycles
  (held-request handshake).
- **`progress_write`** — a write request completes within `write_lat` cycles
  (held-request handshake).

They are **per-request** and **uniformly bounded** (the bound is the configured
latency, DECIDE-M3), and **local** — over the memory's own `t` + ports, no
net/global state in the contract.

## The RYW law (the core invariant, full case)

`ryw` is the **read-your-writes** invariant, stated in the **full case**:
- **Phase 1 (write):** from `s`, a write of `d` to `a` is held on the write
  port (read port idle) and **completes**, reaching `s1`.
- **Middle:** `s2` is reachable from `s1` by a trajectory (a list of states,
  head `s1`, last `s2`) in which **no step completes a write to `a`**.
  Unrelated reads (any address) and writes to **other** addresses are freely
  allowed.
- **Phase 2 (read):** from `s2`, a read of `a` is held on the read port (write
  port idle) and **completes**, returning `d1`.
Then `d1 = d`.

**Derivation.** The law decomposes into three facts, each a consequence of the
contract:
1. `write_out_correct` — the completed write sets `mem s1 a = d`.
2. **Trajectory stability** — `mem s2 a = mem s1 a`: no step of the middle
   trajectory completes a write to `a`, so `mem … a` is invariant along it (a
   step that completes a write to `b <> a` changes only `b`, by
   `write_local`; a step that completes no write changes nothing, by
   `no_write_no_change`; a step with no write request completes no write, by
   `no_write_req_no_completion`).
3. `read_out_correct` — the completed read returns `mem s2 a`.
Chaining: `d1 = mem s2 a = mem s1 a = d`.

## What is NOT the memory's job

- **No address validity.** All addresses are valid (DECIDE-M6); the memory
  never rejects an address.
- **No decoding.** The memory stores and returns **words** of type `D`; it does
  not decode them into agents or any higher-level structure. (The loader's
  `MemoryReaderSig` seam decodes; that is a different, higher-level
  abstraction.)
- **No allocation.** Managing which addresses are free/live is the allocator's
  job (#45/#49).

## Scope of the implementation task

**Signature only** (decided 2026-12-04): implement the `MemSig` module type +
the supporting definition (`MemCfg`) + the law statements, with rocqdoc.
**No concrete implementation** — the laws remain declarations (the signature's
satisfiability is established when an implementation is built). All
implementations deferred.

## Deferred (out of scope for the abstract interface)

- **Concrete implementations** — a synchronous RAM, a multi-bank pipelined
  memory, a DDR controller; including the discharge of the two `progress` laws
  and `ryw`. The signature's satisfiability is established when an
  implementation is built.
- **The instantiation of `cfg.D`** to a concrete word type.
- **The integration with the loader's `MemoryReaderSig` seam** — the loader's
  reader decodes agents (a higher-level abstraction); integrating the two is a
  separate task.
