(**
 * NetSig — the representation-independent net interface.
 *
 * This module type is the abstract interface that the representation-
 * independent math layer (MakeMath) is proved over. It carries the
 * structural predicates, the operations ([splice], [step]), and the LAWS
 * (axioms) that the math theorems (trichotomy, diamond, confluence,
 * nf_unique) require. The concrete list instance (ListNet) discharges each
 * law by [exact]-ing the concrete lemma it is lifted from.
 *
 * The interface is SELF-CONTAINED: the laws reference only the interface's
 * own components ([Net]/[id]/[port]/[Rule]/[well_formed]/[is_active_pair]/
 * [net_iso]/[iso_map]/[splice]/[step]/[fires]). It has no dependency on any
 * concrete module (LamaGraph.INet.Net, LamaGraph.INet.Agent,
 * LamaGraph.INet.Splice, ...).
 *
 * Two abstractions replace the concrete rule/iso projections that a
 * representation-independent interface must not expose:
 * - [fires N a b r] abstracts the concrete rule-structure + orientation
 *   premises: [well_formed (ru_rhs r)], [conn_valid ... (ru_conn r)],
 *   [agent_label N a = Some (fst (ru_lhs r))], [agent_label N b = Some
 *   (snd (ru_lhs r))]. The concrete instance (ListNet) defines it as that
 *   conjunction.
 * - [iso_map N1 N2 Hiso x] abstracts the concrete iso's renaming
 *   (LamaGraph.INet.NetIso.ni_map Hiso x).
 *
 * Law provenance (each law is lifted from the named concrete lemma):
 * - [pair_disjoint]       <- LamaGraph.INet.Net.pair_disjoint
 * - [is_active_pair_sym]  <- LamaGraph.INet.Step.is_active_pair_sym
 * - [step_pres_wf]        <- LamaGraph.INet.Step.step_pres_wf
 * - [step_preserves_pair] <- LamaGraph.INet.SpliceProps.step_preserves_pair
 *                           (uses [iso_map])
 * - [splice_pres_pair]    <- LamaGraph.INet.SpliceProps.raw_splice_pres_pair
 * - [splice_wf]           <- LamaGraph.INet.SpliceProps.raw_splice_wf
 *                           (uses [fires])
 * - [step_commuting]      <- LamaGraph.INet.Commutation.step_commuting
 *                           (uses [fires])
 *
 * [orientation_symmetric] is a CONDITION (not a law): it gates the
 * confluence theorems (the swapped-orientation subcase). It does not exist
 * yet concretely and is left unused until the confluence theorems are filled
 * in.
 *)

Module Type NetSig.

  (* ---- Parameters (the representation) ---- *)

  Parameter A : Type.
  Parameter Ar : A -> nat.
  Parameter Net : Type.
  Parameter id : Type.
  Parameter port : Type.
  Parameter Rule : Type.

  (* ---- Structural predicates ---- *)

  Parameter well_formed : Net -> Prop.
  Parameter is_active_pair : Net -> id -> id -> Prop.
  Parameter net_iso : Net -> Net -> Type.
  Parameter iso_map : forall N1 N2, net_iso N1 N2 -> id -> id.
  Parameter fires : Net -> id -> id -> Rule -> Prop.

  (* ---- Operations ---- *)

  Parameter splice : Net -> id -> id -> Rule -> Net.
  (* [step] is Type-sorted (not Prop) to match the concrete
     LamaGraph.INet.Step.step, whose constructor carries the computational
     net_iso witness and the fired Rule. *)
  Parameter step : Net -> Net -> Type.

  (* ---- Laws (axioms; the instance discharges each) ---- *)

  (* Two active pairs in a well-formed net that share an agent are the same
     pair: if [a = c] then [b = d]. Lifted from
     LamaGraph.INet.Net.pair_disjoint. *)
  Axiom pair_disjoint :
    forall (N : Net) (H : well_formed N) (a b c d : id),
      is_active_pair N a b -> is_active_pair N c d -> a = c -> b = d.

  (* An active pair is symmetric in its two agents (the main--main link is
     undirected). Lifted from LamaGraph.INet.Step.is_active_pair_sym. *)
  Axiom is_active_pair_sym :
    forall (N : Net) (a b : id),
      is_active_pair N a b -> is_active_pair N b a.

  (* Firing a rule on a well-formed net yields a well-formed net. Lifted from
     LamaGraph.INet.Step.step_pres_wf. *)
  Axiom step_pres_wf :
    forall (N N' : Net),
      step N N' -> well_formed N'.

  (* Reducing one active pair ([a], [b]) leaves every other active pair
     ([c], [d]) intact, up to the isomorphism by which the reduction's target
     [N'] represents the splice of [N] at ([a], [b]) with [r]. The preserved
     pair in [N'] is ([iso_map ... c], [iso_map ... d]). Uses [iso_map].
     Lifted from LamaGraph.INet.SpliceProps.step_preserves_pair. *)
  Axiom step_preserves_pair :
    forall (N N' : Net) (a b c d : id) (r : Rule)
      (Hiso : net_iso (splice N a b r) N')
      (Hwf : well_formed N)
      (Hap_ab : is_active_pair N a b)
      (Hap_cd : is_active_pair N c d)
      (Hdisj : a <> c /\ a <> d /\ b <> c /\ b <> d),
      is_active_pair N' (iso_map (splice N a b r) N' Hiso c)
                        (iso_map (splice N a b r) N' Hiso d).

  (* Reducing an active pair ([a], [b]) leaves every OTHER active pair
     ([c], [d]) intact, at the concrete ids (no isomorphism needed). Lifted
     from LamaGraph.INet.SpliceProps.raw_splice_pres_pair. *)
  Axiom splice_pres_pair :
    forall (N : Net) (a b c d : id) (r : Rule)
      (Hwf : well_formed N)
      (Hap_ab : is_active_pair N a b)
      (Hap_cd : is_active_pair N c d)
      (Hdisj : a <> c /\ a <> d /\ b <> c /\ b <> d),
      is_active_pair (splice N a b r) c d.

  (* Splicing a rule that [fires] at ([a], [b]) on a well-formed net yields a
     well-formed net. Uses [fires] (which bundles the concrete rule-structure
     and orientation premises). Lifted from
     LamaGraph.INet.SpliceProps.raw_splice_wf. *)
  Axiom splice_wf :
    forall (N : Net) (a b : id) (r : Rule)
      (Hwf : well_formed N)
      (Hap : is_active_pair N a b)
      (Hf : fires N a b r),
      well_formed (splice N a b r).

  (* The two double-splices of disjoint pairs are isomorphic: splicing [r1]
     then [r2] is isomorphic to splicing [r2] then [r1]. The second splice
     reuses the original ([c], [d]) ids; [splice] handles freshening
     internally. Uses [fires]. Lifted from
     LamaGraph.INet.Commutation.step_commuting. *)
  Axiom step_commuting :
    forall (N : Net) (a b c d : id) (r1 r2 : Rule)
      (Hwf : well_formed N)
      (Hap_ab : is_active_pair N a b)
      (Hap_cd : is_active_pair N c d)
      (Hdisj : a <> c /\ a <> d /\ b <> c /\ b <> d)
      (Hf1 : fires N a b r1)
      (Hf2 : fires N c d r2),
      net_iso (splice (splice N a b r1) c d r2)
              (splice (splice N c d r2) a b r1).

  (* ---- Condition (not a law) ---- *)

  (* Gates the confluence theorems (the swapped-orientation subcase). Does not
     exist yet concretely; left unused until the confluence theorems are
     filled in. *)
  Parameter orientation_symmetric : Rule -> Prop.

End NetSig.
