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
  `ComputeUnitSig` deliberately does **not** take `Bridge`, `agent_tag`,
  or `align` — the packaging functor `MakeComputeUnitImpl` supplies them
  internally.

## Main diagram

```mermaid
flowchart TB
    subgraph COMP["Composition layers"]
        ComputeUnitSig["ComputeUnitSig<br/>(external interface)"]
        CoreSig["CoreSig<br/>(includes MakeController)"]
        InfraSig["InfraSig<br/>(includes MakeInfra)"]
    end

    subgraph PARTS["Compute-unit parts"]
        LoaderParams["LoaderParams"]
        MemoryReaderSig["MemoryReaderSig"]
        LoaderSig["LoaderSig"]
        ReducerParams["ReducerParams"]
        ReducerSig["ReducerSig"]
        ProcessorParams["ProcessorParams"]
        MemoryWriterSig["MemoryWriterSig"]
        ProcessorSig["ReductionResultProcessorSig"]
        RhsMap["RhsMap"]
        RhsMapLaws["RhsMapLaws"]
        RhsShapeSig["RhsShapeSig"]
        RhsSizeAlignment["RhsSizeAlignment"]
        AgentSizeSig["AgentSizeSig"]
        AgentTag["AgentTag"]
    end

    subgraph SEAMS["Memory seams (Mem-backed adapters)"]
        ReaderSeamData["ReaderSeamData"]
        WriterSeamData["WriterSeamData"]
        MakeReaderSeam["MakeReaderSeam (functor)"]
        MakeWriterSeam["MakeWriterSeam (functor)"]
    end

    subgraph FOUND["Shared foundations"]
        ClockCfg["ClockCfg"]
        Ctx["ComputeUnitContext<br/>(A, P)"]
        RegionCfg["RegionCfg"]
        AllocatorSig["AllocatorSig"]
        MemCfg["MemCfg"]
        MemSig["MemSig"]
        Storage["ActivePairsStorageSig"]
        MemoryBridge["MemoryBridge"]
    end

    subgraph MATH["Abstract INet model (downward dependency)"]
        NetSig["NetSig"]
        NetParam["NetParam"]
    end

    %% Foundations
    AllocatorSig --> ClockCfg
    AllocatorSig --> RegionCfg
    MemSig --> ClockCfg
    MemSig --> MemCfg
    Storage --> ClockCfg
    Storage --> AllocatorSig
    Storage --> MemSig

    %% Loader part
    LoaderParams --> Ctx
    MemoryReaderSig --> ClockCfg
    MemoryReaderSig --> Ctx
    MemoryReaderSig --> LoaderParams
    LoaderSig --> ClockCfg
    LoaderSig --> Ctx
    LoaderSig --> LoaderParams
    LoaderSig --> MemoryReaderSig

    %% Reducer part
    ReducerParams --> Ctx
    ReducerSig --> ClockCfg
    ReducerSig --> Ctx
    ReducerSig --> ReducerParams

    %% Processor part
    ProcessorParams --> Ctx
    MemoryWriterSig --> ClockCfg
    MemoryWriterSig --> Ctx
    MemoryWriterSig --> ProcessorParams
    ProcessorSig --> ClockCfg
    ProcessorSig --> Ctx
    ProcessorSig --> ProcessorParams
    ProcessorSig --> MemoryWriterSig
    ProcessorSig --> AllocatorSig
    ProcessorSig --> MemSig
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

    %% Memory seams
    ReaderSeamData --> Ctx
    ReaderSeamData --> MemCfg
    WriterSeamData --> ClockCfg
    WriterSeamData --> Ctx
    WriterSeamData --> MemCfg
    WriterSeamData --> MemSig
    MakeReaderSeam --> ClockCfg
    MakeReaderSeam --> Ctx
    MakeReaderSeam --> MemCfg
    MakeReaderSeam --> MemSig
    MakeReaderSeam --> ReaderSeamData
    MakeReaderSeam -. "produces" .-> MemoryReaderSig
    MakeWriterSeam --> ClockCfg
    MakeWriterSeam --> Ctx
    MakeWriterSeam --> MemCfg
    MakeWriterSeam --> MemSig
    MakeWriterSeam --> WriterSeamData
    MakeWriterSeam -. "produces" .-> MemoryWriterSig

    %% Reader/writer bridge
    MemoryBridge --> ClockCfg
    MemoryBridge --> Ctx
    MemoryBridge --> LoaderParams
    MemoryBridge --> ProcessorParams
    MemoryBridge --> MemoryReaderSig
    MemoryBridge --> MemoryWriterSig

    %% Core composition (InfraSig takes the same bundle)
    CoreSig --> ClockCfg
    CoreSig --> Ctx
    CoreSig --> AllocatorSig
    CoreSig --> MemSig
    CoreSig --> Storage
    CoreSig --> LoaderParams
    CoreSig --> MemoryReaderSig
    CoreSig --> LoaderSig
    CoreSig --> ReducerParams
    CoreSig --> ReducerSig
    CoreSig --> ProcessorParams
    CoreSig --> MemoryWriterSig
    CoreSig --> MemoryBridge
    CoreSig --> ProcessorSig
    CoreSig --> RhsShapeSig
    CoreSig --> AgentSizeSig
    CoreSig --> AgentTag
    CoreSig --> RhsSizeAlignment
    CoreSig -. "same part bundle as" .-> InfraSig

    %% External interface (no Bridge / agent_tag / align)
    ComputeUnitSig --> ClockCfg
    ComputeUnitSig --> Ctx
    ComputeUnitSig --> AllocatorSig
    ComputeUnitSig --> MemSig
    ComputeUnitSig --> Storage
    ComputeUnitSig --> LoaderParams
    ComputeUnitSig --> MemoryReaderSig
    ComputeUnitSig --> LoaderSig
    ComputeUnitSig --> ReducerParams
    ComputeUnitSig --> ReducerSig
    ComputeUnitSig --> ProcessorParams
    ComputeUnitSig --> MemoryWriterSig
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
