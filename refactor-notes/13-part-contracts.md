# 13 — Part Contracts (completion)

Task #54 **extends the existing part signatures to complete their contracts**,
so the computation-unit composition (#56 signature / #57 composition) can be
proved **black-box from the part contracts** (the guardrail). This file records
the design decisions locked in the 2026-12-05 design discussion.

> **Source-of-truth note.** The *formal specification* — the extended part
> module types and their laws — lives in the `.v` source (rocqdoc is the spec,
> per the project's "the code is the specification" principle). This file holds
> the **decisions and rationale only**; where it sketches the interface, that
> sketch is informal and the `.v` is authoritative.

## The role: completing the part contracts (the guardrail)

Each part module was designed as an **abstract module type** — *one interface,
swappable internals* (`07-allocator.md`, `09-active-pairs-storage.md`,
`08-reducer.md`, `10-active-pairs-loader.md`, `12-reduction-result-processor.md`,
`11-memory.md`). Each has a **pure core** (the safety laws) and, for the clocked
parts, a **machine** (the liveness laws). But the contracts are **incomplete**:

- nothing connects a machine to its pure core (the machine is a clocked version
  of the core, but no law says so);
- the components that thread a sibling's state through their Moore machine bake
  it in but expose no way to read it back;
- the two seams (the reader, the writer) carry no contract;
- the in-flight state is not a predicate on the state (so quiescence is not
  stateable, A10);
- the delta type is not unified (the reducer's `ReductionResult` and the
  processor's `ApplyDesc` are two shapes of the same thing, bridged by a
  converter);
- the two-port machines' joint case (both ports active in the same cycle) is
  silent.

The **computation-unit composition** (#56 signature / #57 composition) composes
the six part signatures and states the **unit-level laws** (progress, one-step
soundness, invariant preservation). Those unit laws are proved (#57)
**black-box from the part contracts**: the parts' opaque `t` is invisible to the
composition functor, so the proof necessarily goes through the contracts and
transfers to **any conforming implementation**. Completing the part contracts
(this task) is what makes that black-box proof possible: the unit laws must be
*designable* against contracts that (a) connect each machine to its pure core
(P1) and (b) expose what the composition reads (P2, the `in_flight` windows).

## Decisions locked

- **P1 (machine↔core correspondence, 5 parts) — LOCKED.** Allocator, Storage,
  Reducer, Loader, Processor each have a pure core (safety laws) and a machine
  (liveness laws) with nothing connecting them. Add a **refinement law** to
  each: when the machine handles a request (other port idle), its response = the
  pure core's result **and** its final state = the pure core's result state
  (**propositional equality**). This is the machine↔core refinement (P1 in the
  design-principles family: a concrete model refines an abstract model, and the
  refinement is proved).
- **P2 (result / projection windows, 3 parts) — LOCKED.** Components that thread
  a sibling's state through their Moore machine bake it in but expose no way to
  read it back. Add: `Reducer.result : state → option (ReductionResult A P)`;
  `Loader.rd_state : state → rd.t`; `Processor.wr_state : state → wr.t`,
  `Processor.st_state : state → st.t`, `Processor.res : state → option ApplyRes`.
  Each is tied to the pure-core result by a correspondence law (P1).
- **P3 (seam contracts, both seams) — LOCKED.** Reader (`MemoryReaderSig`): add
  a `mem` window + a **decode-function parameter** + `read_correct` (relates
  `read` to memory contents + decode) + `read_mem_stable` (a read changes no
  address). Writer (`MemoryWriterSig`): add `write_correct` (`mem (write s a d)
  a = d`) + `write_local` (a write changes no other address).
- **Busy / in-flight windows (4 parts) — LOCKED.** Allocator, Storage, Mem,
  Loader: add an `in_flight`/busy window (a predicate on state: a request is in
  flight on the port) + a consistency law. This is the **A10 quiescence
  predicate** (quiescence, progress, and termination are predicates on the
  state); it enables the protocol readiness-check. Reducer already has `busy`;
  Processor derives `busy ≡ ~done`.
- **P10 (unified delta type) — LOCKED.** Remove the separate wires field: wires
  exist only in rule RHS and are **unified with the rewiring** (a RHS wire is a
  direct port-to-port connection in the interface, not an independent addressed
  entity). `ReductionResult` becomes `ReductionResult A P` with `rr_nodes :
  list (nat * PreparedAgent A P)` (full symmetric agents, was labels) and
  `rr_rewire` (old→new rewires + RHS wire connections); `rr_wires` removed.
  `ApplyDesc` drops `ad_wires`. The two types now align 1:1 (no converter). The
  `result_wires`/`wires_written` laws are removed; the wire range base `bw` and
  the allocator's wires region drop out. **Isolated nodes are forbidden.** (The
  math-model cleanup — removing `nt_wires` from `Net` — is a separate task, #58;
  the RTL delta-type change here is decoupled from it.)
- **F (joint-port behavior, Allocator + Storage) — LOCKED.** The two-port Mealy
  machines' progress laws are per-port; the joint case (both ports active in the
  same cycle) is silent. **Specify** it: a joint progress law (both requests
  handled within a joint bound) + a joint correspondence law.

## The implementation-detail-free constraint

Every extension is a **window**, a **law**, or a **swappable parameter** — never
a mechanism. The signatures stay *one interface, swappable internals*; the
extensions add *what* (observations + invariants) and never *how*. The mechanism
stays in each module's implementation. This is what keeps the black-box proof
(the guardrail) valid: the composition reads only windows and assumes only laws,
so it transfers to any conforming implementation.

## Per-part extension list

| Part | P1 correspondence | P2 projection | P3 seam | busy/in-flight | P10 unified delta | F joint |
|---|---|---|---|---|---|---|
| **Allocator** | `corr_alloc`, `corr_free` | — | — | `in_flight` + `in_flight_consistent` | — | `progress_joint`, `corr_joint` |
| **Storage** | `corr_get`, `corr_save` | — | — | `in_flight` + `in_flight_consistent` | — | `progress_joint`, `corr_joint` |
| **Reducer** | `corr_reduce` | `result` | — | (has `busy`) | `ReductionResult A P` (drop `rr_wires`) | — |
| **Loader** | `corr_prepare` | `rd_state` | reader: `mem` + `decode` + `read_correct` + `read_mem_stable` | `in_flight` + `in_flight_consistent` | — | — |
| **Processor** | `corr_apply` | `wr_state`, `st_state`, `res` | writer: `write_correct` + `write_local` | (derives `busy ≡ ~done`) | `ApplyDesc` (drop `ad_wires`) | — |
| **Mem** | — | — | — | `in_flight` + `in_flight_consistent` | — | — |

## The shape of the extensions (informal sketch)

The `.v` is authoritative; the sketches below show the **shape** of each
extension type (a representative instance per type), not the full statements.

**P1 — the correspondence law** (machine↔core refinement; the other port idle).
Representative instance (the allocator's alloc port):

```
(* from any state s with an allocation request n (free port idle), there is a
   cycle k within cycle_bound at which the machine has handled the request, and
   at k the response = the pure core's result and the state = the pure core's
   result state (propositional equality). *)
corr_alloc : forall (s : t) (n : nat),
  exists k, k <= cycle_bound s (Some n) None /\
    exists r : AllocRes,
      alloc_out (iter (fun s' => step s' (Some n) None) k s) (Some n) None = Some r /\
      r = snd (alloc s n) /\
      iter (fun s' => step s' (Some n) None) k s = fst (alloc s n).
```

**P2 — the projection window** (read back the threaded sibling state / result).
Representative instances:

```
(* Reducer: the reduction result in the state (ties the machine to reduce). *)
result : state -> option (ReductionResult cfg.A cfg.P).
(* Loader: the reader state threaded through the machine (ties to prepare). *)
rd_state : state -> rd.t.
(* Processor: the writer / storage states + the response (tie to apply). *)
wr_state : state -> wr.t.
st_state : state -> st.t.
res      : state -> option ApplyRes.
```

**P3 — the seam contracts** (the reader and the writer gain a contract).

```
(* MemoryReaderSig (the encoding boundary on the read side). *)
mem    : t -> nat -> cfg.D.                       (* the contents window *)
decode : cfg.D -> option (PreparedAgent cfg.A cfg.P).  (* swappable parameter *)
read_correct   : read s a returns Some pa iff decode (mem s a) = Some pa.
read_mem_stable: a read changes no address (mem (fst (read s a)) b = mem s b).

(* MemoryWriterSig (the as-is seam on the write side). *)
write_correct : mem (write s a d) a = d.
write_local   : a write to a changes no other address b <> a.
```

**Busy / in-flight window** (the A10 quiescence predicate). Representative
instances:

```
(* Mealy parts (Allocator / Storage / Mem): a predicate on the state. *)
in_flight : t -> bool.
in_flight_consistent : (* in_flight reflects the handshake: a request is in
                          flight iff presented and not yet handled. *)

(* Moore part (Loader): consistent with the out window. *)
in_flight : state -> bool.
in_flight_consistent : forall s, in_flight s = true <-> out s = None.
```

**P10 — the unified delta type** (wires unified with the rewiring).

```
(* was: ReductionResult A = { rr_nodes : list (nat * A);
                              rr_wires : list (nat * nat);
                              rr_rewire : list (port_ref * port_ref) } *)
ReductionResult (A : Type) (P : EncParams) :=
  { rr_nodes  : list (nat * PreparedAgent A P);   (* full symmetric agents *)
    rr_rewire : list (port_ref * port_ref) }      (* old->new + RHS wires *)

(* ApplyDesc drops ad_wires; the two types now align 1:1 (no converter). *)
ApplyDesc (A : Type) (P : EncParams) :=
  { ad_nodes  : list (nat * PreparedAgent A P);
    ad_rewire : list (port_ref * port_ref) }
```

**F — the joint-port laws** (both ports active in the same cycle).
Representative instance (the allocator):

```
(* both requests handled within the joint bound (the same cycle_bound). *)
progress_joint : forall (s : t) (ar : option nat) (fr : option (nat * nat)),
  ar <> None -> fr <> None ->
    exists n, n <= cycle_bound s ar fr /\
      alloc_out (iter (fun s' => step s' ar fr) n s) ar fr <> None /\
      free_out  (iter (fun s' => step s' ar fr) n s) ar fr = true.

(* at the handling point, both responses match the pure core and the state
   matches the pure core's result of applying both operations in the pinned
   order. *)
corr_joint : ...
```

## Layering

The layering is **unchanged**: every part stays in the `Arch` layer, and the
dependency direction stays acyclic. The extensions add windows, laws, and
swappable parameters to the existing module types; they introduce no new module
and no new dependency. (The reader's `mem` window needs a word type; the
decision to add a `D : Type` parameter to `LoaderParams` — mirroring
`ProcessorParams.D` / `MemCfg.D` — is recorded in the plan's S3.)

## Scope of the implementation task

**Signature only**, matching #45–#53 (rocqdoc, laws as `Parameter` declarations,
no concrete implementation). The subtasks:

- **S2** — P10 unified delta type (`Reducer.v` + `ReductionResultProcessor.v`).
- **S3** — P3 seam contracts (`ActivePairsLoader.v` reader +
  `ReductionResultProcessor.v` writer).
- **S4** — P2 projection windows (`Reducer.v` + `ActivePairsLoader.v` +
  `ReductionResultProcessor.v`).
- **S5** — P1 correspondence laws (all 5 parts).
- **S6** — busy/in-flight windows (`Allocator.v` + `ActivePairsStorage.v` +
  `Mem.v` + `ActivePairsLoader.v`).
- **S7** — F joint-port behavior (`Allocator.v` + `ActivePairsStorage.v`).

## Deferred (out of scope)

- **The math-model cleanup** — removing `nt_wires` from `Net` is #58, a
  separate task. The RTL delta-type change (P10) is **decoupled** from it: after
  this task the Arch delta types do not reference `nt_wires`.
- **The computation-unit composition** — #56 (signature) / #57 (composition)
  consume the completed part contracts; they are separate tasks.
- **Concrete implementations** — the discharge of the new laws (the
  correspondence, the joint, the in-flight consistency) is deferred with the
  concrete machines; the signature's satisfiability is established when an
  implementation is built.
