(**
 * RoundTrip — the lambda-calculus / interaction-net round trip.
 *
 * Proves that the encoding
 * ([LamaGraph.LambdaCalculus.Encode.encode]) and the decoding
 * ([LamaGraph.LambdaCalculus.Decode.decode]) are inverses on closed terms:
 * for every well-scoped-in-an-empty-context term [l],
 * [decode (encode l) = l].
 *
 * **De Bruijn equality is the right notion.** The terms are de Bruijn-indexed
 * ([LamaGraph.LambdaCalculus.Huet.Terms.lambda]), so there is no α-renaming to
 * quotient by: the round trip is *plain* syntactic equality, not equality up to
 * renaming. This is what makes the statement [decode (encode l) = l] (rather
 * than [≈α]) both meaningful and provable.
 *
 * **Strategy.** The decoding reads the net's unique free port (its interface)
 * against the empty context. So the round trip reduces to two facts about the
 * encoding of a closed term:
 *
 *   * the encoded net is well-formed and its *only* free port is the output
 *     port ([encode_interface_singleton]); and
 *   * reading that output port with link-count fuel yields the original term
 *     ([LamaGraph.LambdaCalculus.Decode.decode_port_fuel_some]).
 *
 * The first fact is the main new work here: it follows from the encoding
 * invariant ([LamaGraph.LambdaCalculus.Encode.encode_ok_thm]) and the
 * observation that, in the encoding of a closed term, every agent port is a
 * link endpoint except the output port ([encode_aux_free_char]).
 *
 * This module sits in the [LambdaCalculus] layer of the
 * {@ docs/design.md} layout: it depends on [LamaGraph.INet],
 * [LamaGraph.LambdaCalculus.Agents], [LamaGraph.LambdaCalculus.Encode], and
 * [LamaGraph.LambdaCalculus.Decode], and is the equivalence half of the
 * lambda/IN round trip.
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Logic.Classical.
Require Import Stdlib.micromega.Lia.
Require Import LamaGraph.INet.Net.
Require Import LamaGraph.LambdaCalculus.Agents.
Require Import LamaGraph.LambdaCalculus.Encode.
Require Import LamaGraph.LambdaCalculus.Decode.
Require Import LamaGraph.LambdaCalculus.Huet.Terms.

(* [Net] opens [type_scope] (for [/\] and [\/]); [nat_scope] is opened last so
   that [+] and comparisons resolve to their [nat] meanings in term positions. *)
Open Scope type_scope.
Open Scope nat_scope.
Open Scope bool_scope.

Arguments mkNet {A} _ _.

(**************************************************************************)
(** ** Well-formedness of the closed encoding *)

(** With an empty context, relative well-formedness is exactly
    [well_formed]: the "dangling context end" allowance of [rel_wf] is
    vacuous, so each link end must name a present agent. *)
Lemma rel_wf_nil_well_formed (N : Net lam_agent) (Hrel : rel_wf N nil) :
  well_formed lam_agent lam_arity N.
Proof.
  destruct Hrel as [Hids Hlinks Hports Hcanon Hends].
  split.
  - exact Hids.
  - intros a b p q Hin.
    pose proof (Hlinks a b p q Hin) as Hlw.
    destruct Hlw as [Hla Hlb Hpa Hpb].
    split.
    + destruct Hla as [Ha | Hc].
      { exact Ha. }
      { exfalso. apply Hc. }
    + split.
      * destruct Hlb as [Hb | Hc].
        { exact Hb. }
        { exfalso. apply Hc. }
      * intros la lb Hla' Hlb'.
        split; [exact (Hpa la Hla') | exact (Hpb lb Hlb')].
  - exact Hports.
  - exact Hcanon.
  - exact Hends.
Qed.

(** The encoding of a closed term is a well-formed net. *)
Lemma encode_well_formed (l : lambda) (Hrange : in_range l 0) :
  well_formed lam_agent lam_arity (encode l).
Proof.
  pose proof (encode_ok_thm l nil 0 (fun pr Hpr => match Hpr with end) (@NoDup_nil port_ref) Hrange) as Hok.
  unfold encode_ok in Hok.
  destruct Hok as [Hnetok _].
  destruct Hnetok as [Hrel _ _ _ _ _ _].
  change (rel_wf (encode l) nil) in Hrel.
  exact (rel_wf_nil_well_formed (encode l) Hrel).
Qed.
