(**
 * Splice — facade for the split splice modules.
 *
 * The splice property sections have been split out into eleven focused
 * modules, which this module [Require]s and re-[Export]s: [Boundary]
 * (connection/boundary lookup), [WireResolve] (wire-endpoint resolution and
 * link canonicalization/dedup), [Rewire] (endpoint rewiring), [RawSplice]
 * (the [raw_splice] construction), [SpliceLookup] (lookup-on-a-concatenation,
 * agent-label, main-port and rewire-characterization facts), [RewireValid]
 * (connection-lookup, hand-off-port-uniqueness and rewire-validity facts),
 * [RewireInj] (distinct-links and rewire-injectivity facts),
 * [WireResolveProps] (wire-component facts and reverse-resolution-chain
 * lemmas), [WireSeparation] (wire-link endpoint-separation lemmas and
 * counting helpers), [ResolveWalk] (the [t_chain]/[t_nodup]/[t_step]/[t_last]
 * resolution-walk machinery) and [HalfSwap] (the orientation-symmetry /
 * half-swap invariance lemmas).
 *
 * This module holds no definitions of its own: it exists so that modules
 * that [Require Import Splice] (e.g. [SpliceProps], [Step], the [Commutation*] layers,
 * [Rewrite], [ListNet]) can use the split modules' definitions unqualified —
 * [Require Import] does not transitively expose a module's imports, so the
 * explicit [Export] block is the compatibility surface.
 *
 * This module sits between [Freshen] and [Rewrite] in the
 * {@ docs/design.md} layout: it depends on [Net], [NetIso], [Freshen],
 * [Agent] and the eleven split splice modules and is depended on by
 * [SpliceProps], [Step], the [Commutation*] layers, [Rewrite] and [ListNet].
 *)

Require Import Boundary.
Require Import WireResolve.
Require Import Rewire.
Require Import RawSplice.
Require Import SpliceLookup.
Require Import RewireValid.
Require Import RewireInj.
Require Import WireResolveProps.
Require Import WireSeparation.
Require Import ResolveWalk.
Require Import HalfSwap.

(* Re-export the split splice modules so that modules that [Require Import
   Splice] (e.g. [SpliceProps], [Step], the [Commutation*] layers, [Rewrite], [ListNet])
   can use their definitions unqualified: [Require Import] does not
   transitively expose a module's imports, so the explicit [Export] is
   needed. *)
Export Boundary.
Export WireResolve.
Export Rewire.
Export RawSplice.
Export SpliceLookup.
Export RewireValid.
Export RewireInj.
Export WireResolveProps.
Export WireSeparation.
Export ResolveWalk.
Export HalfSwap.
