(**
 * MemContents — the CU's decode parameter.
 *
 * This module defines [DecodeSig], the **decode** parameter of the
 * co-processor's main memory: the agent decoded from a stored word,
 * or [None] if the word does not decode to an agent. It is a
 * **swappable parameter** (the encoding is an implementation detail),
 * separated from the clocked memory signature ([Mem.MemorySig], task
 * #103) because memory stores and returns **words** and never decodes
 * them. It has no [clk] binder (decode is pure, combinational) and
 * no laws: it is a bare parameter the loader takes as a module binder
 * (module binders cannot take term functions directly).
 *)

Require Import LamaGraph.Arch.Agent.
Require Import LamaGraph.Arch.ComputeUnitContext.
Require Import LamaGraph.Arch.Mem.

Open Scope nat_scope.

(**************************************************************************)
(** ** The decode parameter *)

(** [DecodeSig ctx cfg] is the **decode** parameter: the agent decoded
    from a memory word of type [cfg.D], or [None] if the word does not
    decode to an agent. It is a **swappable parameter** (the encoding is
    an implementation detail), separated from the clocked memory
    signature ([Mem.MemorySig], task #103) because memory stores and
    returns **words** and never decodes them. It has no [clk] binder
    (decode is pure, combinational) and no laws: it is a bare parameter
    the loader takes as a module binder (module binders cannot take
    term functions directly). *)
Module Type DecodeSig (ctx : ComputeUnitContext) (cfg : MemCfg).
  Parameter decode : cfg.D -> option (PreparedAgent ctx.A ctx.P).
End DecodeSig.
