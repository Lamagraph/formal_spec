# Compute-unit signatures — interconnection diagram

High-level view of the `Arch` signature layer: every `Module Type` in
`src/Arch/` (plus the abstract `INet` model it is proved against), and how
they depend on each other through module-type parameters.

**Source of truth:** the `.v` files. This page is a navigation aid derived
from the parameter lists in the sources; if a signature changes, update the
diagram to match.

## Reading the diagram

- A solid arrow `X --> Y` means **“`X` is parameterized by `Y`”** — `Y`
  appears in `X`’s module-type parameter list (as a configuration, a
  signature instance, or a shared foundation such as `clk` / `ctx`).
- A dotted arrow marks a non-binder relation: an `Include`, a field that
  merely *shapes like* a signature, an adapter input, or a downward
  dependency that is not a module-type parameter.
- Two instances of the same signature (e.g. the main allocator and the
  active-pairs allocator) are collapsed into one node; the parameter list
  in the source distinguishes them by name (`alloc_cfg`/`Alloc` vs
  `ap_alloc_cfg`/`ApAlloc`).
- `CoreSig` and `InfraSig` take the **identical** part bundle. The full
  edge set is drawn for `CoreSig`; `InfraSig` is the same bundle.
  `ComputeUnitSig` deliberately does **not** take `agent_tag` or
  `align` — the packaging functor `MakeComputeUnitImpl` supplies them
  internally. The loader and the processor share the single memory
  contents view `MemorySig` (#100); the clocked memory machine
  `MemSig` is parameterized by nothing in the CU layer — it lives only
  in `Mem.v`.

## Main diagram

```mermaid
flowchart TB
    subgraph COMP["Composition layers"]
        ComputeUnitSig["ComputeUnitSig<br/>(external interface)"]
        CoreSig["CoreSig<br/>(includes MakeController)"]
        InfraSig["InfraSig<br/>(includes MakeInfra)"]
    end

    subgraph PARTS["Compute-unit parts"]
        MemorySig["MemorySig<br/>(pure contents view, #100)"]
        LoaderSig["LoaderSig"]
        ReducerParams["ReducerParams"]
        ReducerSig["ReducerSig"]
        ProcessorSig["ReductionResultProcessorSig"]
        RhsMap["RhsMap"]
        RhsMapLaws["RhsMapLaws"]
        RhsShapeSig["RhsShapeSig"]
        RhsSizeAlignment["RhsSizeAlignment"]
        AgentSizeSig["AgentSizeSig"]
        AgentTag["AgentTag"]
    end

    subgraph FOUND["Shared foundations"]
        ClockCfg["ClockCfg"]
        Ctx["ComputeUnitContext<br/>(A, P)"]
        RegionCfg["RegionCfg"]
        AllocatorSig["AllocatorSig"]
        MemCfg["MemCfg"]
        MemView["MemView<br/>(t / mem / init)"]
        MemSig["MemSig<br/>(clocked memory, Mem.v only)"]
        Storage["ActivePairsStorageSig"]
    end

    subgraph MATH["Abstract INet model (downward dependency)"]
        NetSig["NetSig"]
        NetParam["NetParam"]
    end

    %% Foundations
    AllocatorSig --> ClockCfg
    AllocatorSig --> RegionCfg
    MemView --> MemCfg
    MemSig --> ClockCfg
    MemSig --> MemCfg
    MemSig -. "Include" .-> MemView
    MemorySig --> ClockCfg
    MemorySig --> Ctx
    MemorySig --> MemCfg
    MemorySig -. "Include" .-> MemView
    Storage --> ClockCfg
    Storage --> RegionCfg
    Storage --> AllocatorSig
    Storage --> MemCfg
    Storage --> MemView

    %% Loader part
    LoaderSig --> ClockCfg
    LoaderSig --> Ctx
    LoaderSig --> MemCfg
    LoaderSig --> MemorySig

    %% Reducer part
    ReducerParams --> Ctx
    ReducerSig --> ClockCfg
    ReducerSig --> Ctx
    ReducerSig --> ReducerParams

    %% Processor part
    ProcessorSig --> ClockCfg
    ProcessorSig --> Ctx
    ProcessorSig --> MemCfg
    ProcessorSig --> MemorySig
    ProcessorSig --> RegionCfg
    ProcessorSig --> AllocatorSig
    ProcessorSig --> MemView
    ProcessorSig --> Storage

    %% RHS shape / sizing
    RhsMap --> Ctx
    RhsMapLaws --> Ctx
    RhsMapLaws --> RhsMap
    RhsShapeSig --> ClockCfg
    RhsShapeSig --> Ctx
    RhsShapeSig -. "rhs_map field, not a binder" .-> RhsMap
    AgentTag --> Ctx
    AgentTag --> AgentSizeSig
    RhsSizeAlignment --> ClockCfg
    RhsSizeAlignment --> Ctx
    RhsSizeAlignment --> ReducerParams
    RhsSizeAlignment --> AgentSizeSig
    RhsSizeAlignment --> AgentTag
    RhsSizeAlignment --> RhsShapeSig

    %% Core composition (InfraSig takes the same bundle)
    CoreSig --> ClockCfg
    CoreSig --> Ctx
    CoreSig --> RegionCfg
    CoreSig --> AllocatorSig
    CoreSig --> MemCfg
    CoreSig --> MemView
    CoreSig --> Storage
    CoreSig --> MemorySig
    CoreSig --> LoaderSig
    CoreSig --> ReducerParams
    CoreSig --> ReducerSig
    CoreSig --> ProcessorSig
    CoreSig --> RhsShapeSig
    CoreSig --> AgentSizeSig
    CoreSig --> AgentTag
    CoreSig --> RhsSizeAlignment
    CoreSig -. "same part bundle as" .-> InfraSig

    %% External interface (no agent_tag / align)
    ComputeUnitSig --> ClockCfg
    ComputeUnitSig --> Ctx
    ComputeUnitSig --> RegionCfg
    ComputeUnitSig --> AllocatorSig
    ComputeUnitSig --> MemCfg
    ComputeUnitSig --> MemView
    ComputeUnitSig --> Storage
    ComputeUnitSig --> MemorySig
    ComputeUnitSig --> LoaderSig
    ComputeUnitSig --> ReducerParams
    ComputeUnitSig --> ReducerSig
    ComputeUnitSig --> ProcessorSig
    ComputeUnitSig --> RhsShapeSig
    ComputeUnitSig --> AgentSizeSig
    ComputeUnitSig -. "rep_inv over Net ctx.A (not a binder)" .-> NetSig

    %% Abstract model
    NetParam -. "ListNet instantiates" .-> NetSig
```

## Protocol / channel layer

The request/response transport used inside the controller’s `Proto*`
functors (`ProtoGet`, `ProtoAlloc`, `ProtoSave`, `ProtoFree`). It is **not**
a parameter of `ComputeUnitSig` / `CoreSig` / `InfraSig`; the controller
instantiates it over the parts.

```mermaid
flowchart TB
    ProtocolParams["ProtocolParams<br/>(R, S)"]
    ResponderSig["ResponderSig"]
    RequesterSig["RequesterSig"]
    ChannelWidth["ChannelWidth"]
    ChannelResponder["ChannelResponder"]
    ChannelBody["ChannelBody"]
    ChannelSig["ChannelSig"]
    ClockCfg["ClockCfg"]

    ResponderSig --> ProtocolParams
    RequesterSig --> ProtocolParams
    ChannelWidth --> ProtocolParams
    ChannelResponder --> ProtocolParams
    ChannelBody --> ProtocolParams
    ChannelBody --> ChannelWidth
    ChannelBody --> RequesterSig
    ChannelBody --> ChannelResponder
    ChannelSig --> ClockCfg
    ChannelSig --> ProtocolParams
    ChannelSig --> ChannelWidth
    ChannelSig --> RequesterSig
    ChannelSig --> ChannelResponder
    ChannelSig -. "Include" .-> ChannelBody
```

## How to view the rendered diagram

This project does not render Mermaid in its own build (`dune build @doc`
renders rocqdoc only; Markdown files are not processed by it). Use one of:

1. **GitHub (simplest).** Push this file and open
   `docs/cu-signatures.md` in the GitHub web UI — fenced `mermaid` blocks
   render automatically in the file view.
2. **mermaid.live.** Open <https://mermaid.live>, paste the contents of
   either `mermaid` block, and it renders live (no install).
3. **VS Code.** Install the *Markdown Preview Mermaid Support* extension,
   open the file, and use the Markdown preview (`Ctrl/Cmd+Shift+V`).
4. **CLI (SVG/PNG export).** Install Node.js, then
   `npm install -g @mermaid-js/mermaid-cli`. Extract one diagram block to
   a `.mmd` file and run:

   ```sh
   mmdc -i diagram.mmd -o diagram.svg
   ```

   (requires a Chromium/Puppeteer download on first run).
