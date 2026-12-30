(**
 * NetSig — the representation-independent net interface.
 *
 * This module type is the abstract interface that the representation-
 * independent math layer (MakeMath) is proved over. It carries the
 * structural predicates, the operations ([splice], [step]), and the LAWS
 * that the math theorems (trichotomy, diamond, confluence,
 * nf_unique) require. The confluence theorems are proved by the SN-free
 * strong-confluence route (see [MakeMath]: [diamond_bounded],
 * [strong_confluence], [confluence_one_step], and [confluence]); the laws
 * below are exactly that route's requirements. Every entry below is a
 * [Parameter] — an obligation the instance must PROVIDE: a [Definition]
 * for representation data (types, predicates, operations) and a proved
 * [Lemma] for each law. A module type introduces no global axioms, so
 * instantiating it cannot leak assumptions into the theorems: the
 * concrete list instance (ListNet) supplies each law by [exact]-ing the
 * concrete lemma it is lifted from.
 *
 * The interface is SELF-CONTAINED: the laws reference only the interface's
 * own components ([Net]/[id]/[port]/[Rule]/[well_formed]/[is_active_pair]/
 * [net_iso]/[iso_map]/[splice]/[step]/[fires]/[orientation_symmetric]). It
 * has no dependency on any concrete module (LamaGraph.INet.Net,
 * LamaGraph.INet.Agent, LamaGraph.INet.Splice, ...).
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
 * - [splice_pres_pair]    <- LamaGraph.INet.SpliceProps.raw_splice_pres_pair
 * - [splice_wf]           <- LamaGraph.INet.SpliceWf.raw_splice_wf
 *                           (uses [fires])
 * - [step_commuting]      <- LamaGraph.INet.CommutationAssemble.step_commuting
 *                           (uses [fires])
 * - [step_decomp]         <- the concrete [LamaGraph.INet.Step.step_intro]
 *                           decomposition
 * - [step_intro]          <- the concrete [LamaGraph.INet.Step.step_intro]
 *                           (the introduction rule for [step])
 * - [net_iso_refl]        <- LamaGraph.INet.NetIso.net_iso_reflexive
 * - [net_iso_sym]         <- LamaGraph.INet.NetIso.net_iso_symmetric
 * - [net_iso_trans]       <- LamaGraph.INet.NetIso.net_iso_transitive
 * - [net_iso_pres_wf]     <- LamaGraph.INet.NetIso.net_iso_pres_wf
 * - [fires_deterministic] <- the system's rule table is a function of the
 *                           pair's labels and is symmetric in the pair
 *                           ([sys_rules] + [sys_sym] in
 *                           LamaGraph.INet.Agent.System)
 * - [fires_swapped_symmetric] <- a rule that fires at both orientations of a
 *                           pair has a symmetric LHS
 * - [orientation_symmetric_swap] <- splicing an orientation-symmetric rule at
 *                           ([a],[b]) is isomorphic to splicing it at
 *                           ([b],[a])
 * - [splice_pres_fires]   <- splicing at ([a],[b]) preserves the firing of a
 *                           disjoint pair ([c],[d])
 *
 * DERIVED in [MakeMath] (not Parameters here): [step_pres_wf] (from
 * [step_decomp] + [splice_wf] + [net_iso_pres_wf]), [pair_case_exists]
 * (from [pair_disjoint] + [is_active_pair_sym] + [id_dec]), and
 * [step_iso_compat_l] (from the iso-preservation laws + [splice_iso_compat]).
 * The remaining 18 laws are irreducible over this abstract interface:
 * each constrains an opaque predicate/operation ([is_active_pair],
 * [well_formed], [net_iso], [fires], [splice], [step]) that the interface
 * does not define, and none follows from the others. The former
 * splice-block section ([splice_is_decomp], [splice_block_iso]) was
 * removed: [MakeMath] never used it.
 *
 * [orientation_symmetric] is a CONDITION (not a law): it gates the
 * swapped-orientation subcase of the confluence theorems. A rule is
 * orientation-symmetric when swapping its two LHS agents leaves it unchanged
 * (its LHS is symmetric). The concrete instance defines it as [fst (ru_lhs r)
 * = snd (ru_lhs r)].
 *)

(** [pair_case I a b c d] is the TYPE-SORTED case analysis of two pairs
    ([a], [b]) and ([c], [d]) over an id type [I]: the two pairs are the same
    pair, the swapped pair, or fully disjoint. It is [Type]-sorted (not
    [Prop]) so that the confluence proof — whose conclusion is a [Type]-sorted
    sig — can case-split on it: Coq forbids eliminating a [Prop] (such as the
    [Prop]-sorted trichotomy) to build a [Type]. The constructors carry the
    witnessing equalities / inequalities (which are [Prop]; that is fine — the
    inductive itself lives in [Type], so eliminating it to build a [Type] is
    legal). [MakeMath] derives the witness from the instance's decidable
    equality [id_dec] (e.g. [Nat.eq_dec] when [I = nat]) by case-splitting
    on it directly, which is legal because it eliminates a [Type] to build
    a [Type]. *)
Inductive pair_case (I : Type) (a b c d : I) : Type :=
| pc_same : a = c -> b = d -> pair_case I a b c d
| pc_swapped : a = d -> b = c -> pair_case I a b c d
| pc_disjoint : a <> c -> a <> d -> b <> c -> b <> d -> pair_case I a b c d.

Module Type NetSig.

  (* ---- Parameters (the representation) ---- *)

  Parameter A : Type.
  Parameter Ar : A -> nat.
  Parameter Net : Type.
  Parameter id : Type.
  (* Decidable equality on [id]: DATA, not a law. The instance supplies it
     computably (e.g. [Nat.eq_dec] when [id = nat]); [MakeMath] derives
     [pair_case_exists] from it. *)
  Parameter id_dec : forall x y : id, {x = y} + {x <> y}.
  Parameter port : Type.
  Parameter Rule : Type.

  (* ---- Structural predicates ---- *)

  Parameter well_formed : Net -> Prop.
  Parameter is_active_pair : Net -> id -> id -> Prop.
  Parameter net_iso : Net -> Net -> Type.
  Parameter iso_map : forall N1 N2, net_iso N1 N2 -> id -> id.
  Parameter fires : Net -> id -> id -> Rule -> Prop.
  (* Gates the swapped-orientation subcase of the confluence theorems: a rule
     is orientation-symmetric when swapping its two LHS agents leaves it
     unchanged — both its LHS labels and its interface wiring. The concrete
     instance defines it as the label symmetry [fst (ru_lhs r) = snd
     (ru_lhs r)] together with the interface's half-swap invariance (the
     meta-level law that the rule wires its RHS into the net identically in
     either orientation). *)
  Parameter orientation_symmetric : Rule -> Prop.

  (* ---- Operations ---- *)

  Parameter splice : Net -> id -> id -> Rule -> Net.
  (* [step] is Type-sorted (not Prop) to match the concrete
     LamaGraph.INet.Step.step, whose constructor carries the computational
     net_iso witness and the fired Rule. *)
  Parameter step : Net -> Net -> Type.

  (* ---- Laws (Parameters; the instance provides a proved Lemma each) ---- *)

  (* Two active pairs in a well-formed net that share an agent are the same
     pair: if [a = c] then [b = d]. Lifted from
     LamaGraph.INet.Net.pair_disjoint. *)
  Parameter pair_disjoint :
    forall (N : Net) (H : well_formed N) (a b c d : id),
      is_active_pair N a b -> is_active_pair N c d -> a = c -> b = d.

  (* An active pair is symmetric in its two agents (the main--main link is
     undirected). Lifted from LamaGraph.INet.Step.is_active_pair_sym. *)
  Parameter is_active_pair_sym :
    forall (N : Net) (a b : id),
      is_active_pair N a b -> is_active_pair N b a.

  (* NOTE: [is_active_pair_has_agents] is no longer a Parameter here. Its only
     use was to supply [splice_iso_compat]'s agent-presence premises; the
     law now takes [is_active_pair] directly, and the instance derives
     agent presence from that (concretely, an active pair is defined by
     agent presence plus a main--main link). *)

  (* NOTE: [step_pres_wf] is no longer a Parameter here. It is DERIVED in
     [MakeMath] from [step_decomp], [splice_wf], and [net_iso_pres_wf]:
     a step's target is isomorphic to a well-formed splice. See the
     [step_pres_wf] lemma in [MakeMath]. *)

  (* Reducing an active pair ([a], [b]) leaves every OTHER active pair
     ([c], [d]) intact, at the concrete ids (no isomorphism needed). Lifted
     from LamaGraph.INet.SpliceProps.raw_splice_pres_pair. *)
  Parameter splice_pres_pair :
    forall (N : Net) (a b c d : id) (r : Rule)
      (Hwf : well_formed N)
      (Hap_ab : is_active_pair N a b)
      (Hap_cd : is_active_pair N c d)
      (Hdisj : a <> c /\ a <> d /\ b <> c /\ b <> d),
      is_active_pair (splice N a b r) c d.

  (* Splicing a rule that [fires] at ([a], [b]) on a well-formed net yields a
     well-formed net. Uses [fires] (which bundles the concrete rule-structure
     and orientation premises). Lifted from
     LamaGraph.INet.SpliceWf.raw_splice_wf. *)
  Parameter splice_wf :
    forall (N : Net) (a b : id) (r : Rule)
      (Hwf : well_formed N)
      (Hap : is_active_pair N a b)
      (Hf : fires N a b r),
      well_formed (splice N a b r).

  (* NOTE: [step_commuting] (the two double-splices of disjoint pairs are
     isomorphic) is a Parameter below, lifted from
     [LamaGraph.INet.CommutationAssemble.step_commuting]. *)

  (* NOTE: [pair_case_exists] is no longer a Parameter here. It is DERIVED in
     [MakeMath] from [pair_disjoint], [is_active_pair_sym], the derived
     [pair_disjoint_full], and the data [id_dec]: case-splitting on
     decidable equality builds the [Type]-sorted witness directly, so no
     [Prop]-to-[Type] elimination is needed. See the [pair_case_exists]
     lemma in [MakeMath]. *)

  (* A step decomposes into the fired rule [r], the active pair ([a], [b]),
     the source's well-formedness, the pair's activity, the rule's firing, and
     the iso by which the target [N'] represents the splice of [N] at
     ([a], [b]) with [r]. Lifted from the concrete
     [LamaGraph.INet.Step.step_intro] (whose extra premises [sys_rules ... =
     Some r] and [ru_lhs r = (alpha, beta)] are absorbed into [fires] and the
     determinism law [fires_deterministic]). *)
  Parameter step_decomp : forall (N N' : Net), step N N' ->
    { r : Rule & { a : id & { b : id &
      { H : net_iso (splice N a b r) N' &
        well_formed N /\ is_active_pair N a b /\ fires N a b r } } } }.

  (* A step can be FORMED by splicing a firing rule at an active pair: if [r]
     fires at ([a], [b]) in a well-formed net [N] and [N'] is isomorphic to the
     splice, then [N] steps to [N']. This is the introduction rule for [step]
     (the dual of [step_decomp]); it lets the confluence proof build the second
     step of a double-splice. Lifted from the concrete
     [LamaGraph.INet.Step.step_intro]. *)
  Parameter step_intro :
    forall (N N' : Net) (a b : id) (r : Rule)
      (Hwf : well_formed N)
      (Hap : is_active_pair N a b)
      (Hf : fires N a b r)
      (Hiso : net_iso (splice N a b r) N'),
      step N N'.

  (* NOTE: [step_iso_compat_l] (source-iso compatibility of [step]) is no
     longer a Parameter here. It is DERIVED in [MakeMath] from the basic
     iso-preservation laws ([net_iso_pres_wf], [net_iso_pres_active_pair],
     [net_iso_pres_fires]) and [splice_iso_compat]. See the [step_iso_compat_l]
     lemma in [MakeMath]. *)

  (* [net_iso] is an equivalence on well-formed nets: reflexive, symmetric
     (the source must be well-formed), and transitive. Lifted from
     [LamaGraph.INet.NetIso.net_iso_reflexive / net_iso_symmetric /
     net_iso_transitive]. *)
  Parameter net_iso_refl :
    forall (N : Net), well_formed N -> net_iso N N.
  Parameter net_iso_sym :
    forall (N1 N2 : Net), net_iso N1 N2 -> well_formed N1 -> net_iso N2 N1.
  Parameter net_iso_trans :
    forall (N1 N2 N3 : Net), net_iso N1 N2 -> net_iso N2 N3 -> net_iso N1 N3.
  (* [net_iso] preserves well-formedness: the isomorphic image of a
     well-formed net is well-formed. Lifted from
     [LamaGraph.INet.NetIso.net_iso_pres_wf]. Needed by the confluence and
     nf_unique proofs to establish the well-formedness of the nets they
     build isomorphisms on. *)
  Parameter net_iso_pres_wf :
    forall (N1 N2 : Net), net_iso N1 N2 -> well_formed N1 -> well_formed N2.

  (* [net_iso] preserves active pairs: the image of an active pair under the
     iso is active in the target. Lifted from
     [LamaGraph.INet.NetIso.net_iso_pres_active_pair]. *)
  Parameter net_iso_pres_active_pair :
    forall (N1 N2 : Net) (a b : id) (Hiso : net_iso N1 N2),
      is_active_pair N1 a b
      -> is_active_pair N2 (iso_map N1 N2 Hiso a) (iso_map N1 N2 Hiso b).

  (* [net_iso] preserves firing: the image of a firing rule under the iso
     fires at the image pair in the target. The source must be well-formed:
     label preservation ([net_iso_label]) needs it, since without unique
     agent ids the label lookup need not commute with the renaming. Lifted
     from the concrete [LamaGraph.INet.NetIso.net_iso_label]. *)
  Parameter net_iso_pres_fires :
    forall (N1 N2 : Net) (a b : id) (r : Rule)
      (Hiso : net_iso N1 N2) (Hwf : well_formed N1),
      fires N1 a b r -> fires N2 (iso_map N1 N2 Hiso a) (iso_map N1 N2 Hiso b) r.

  (* The splice commutes with isomorphism: splicing [N1] at ([a],[b]) with [r]
     is isomorphic to splicing [N2] at the image pair with [r]. The source
     must be well-formed, as required by
     [LamaGraph.INet.Rewrite.raw_splice_iso_compat]. *)
  Parameter splice_iso_compat :
    forall (N1 N2 : Net) (a b : id) (r : Rule)
      (Hiso : net_iso N1 N2)
      (Hwf : well_formed N1)
      (Hap : is_active_pair N1 a b),
      net_iso (splice N1 a b r) (splice N2 (iso_map N1 N2 Hiso a) (iso_map N1 N2 Hiso b) r).

  (* Determinism: the rule fired at a physical pair (in either orientation) is
     unique. If two rules fire at ([a],[b]) and ([c],[d]) and the two pairs are
     the same physical pair (in either orientation), then the two rules are
     equal. (The system's rule table is a function of the pair's labels and is
     symmetric in the pair: [sys_rules alpha beta = sys_rules beta alpha].) *)
  Parameter fires_deterministic :
    forall (N : Net) (a b c d : id) (r1 r2 : Rule),
      ((a = c /\ b = d) \/ (a = d /\ b = c)) ->
      fires N a b r1 -> fires N c d r2 -> r1 = r2.

  (* A rule that fires at BOTH orientations of a pair is orientation-symmetric
     (its LHS is symmetric: swapping the two agents leaves the rule unchanged).
     This is the bridge from the swapped-orientation subcase of the diamond to
     the [orientation_symmetric] condition. *)
  Parameter fires_swapped_symmetric :
    forall (N : Net) (a b : id) (r : Rule),
      fires N a b r -> fires N b a r -> orientation_symmetric r.

  (* Splicing an orientation-symmetric rule at ([a], [b]) is isomorphic to
     splicing it at ([b], [a]). Gates the swapped-orientation subcase of the
     diamond: the two splices (same rule, opposite orientation) are
     isomorphic. *)
  Parameter orientation_symmetric_swap :
    forall (N : Net) (a b : id) (r : Rule),
      orientation_symmetric r ->
      net_iso (splice N a b r) (splice N b a r).

  (* Splicing at ([a], [b]) with [r1] preserves the firing of a DISJOINT pair
     ([c], [d]) with [r2]: the pair's agents survive the splice with their
     labels intact, so [r2] still fires at ([c], [d]) in the spliced net. This
     lets the diamond's disjoint subcase form the second step of the
     double-splice. *)
  Parameter splice_pres_fires :
    forall (N : Net) (a b c d : id) (r1 r2 : Rule)
      (Hwf : well_formed N)
      (Hap_ab : is_active_pair N a b)
      (Hap_cd : is_active_pair N c d)
      (Hdisj : a <> c /\ a <> d /\ b <> c /\ b <> d)
      (Hf1 : fires N a b r1)
      (Hf2 : fires N c d r2),
      fires (splice N a b r1) c d r2.

  Parameter step_commuting :
    forall (N : Net) (a b c d : id) (r1 r2 : Rule)
      (Hwf : well_formed N)
      (Hap_ab : is_active_pair N a b)
      (Hap_cd : is_active_pair N c d)
      (Hdisj : a <> c /\ a <> d /\ b <> c /\ b <> d)
      (Hf1 : fires N a b r1)
      (Hf2 : fires N c d r2),
      net_iso (splice (splice N a b r1) c d r2)
              (splice (splice N c d r2) a b r1).

End NetSig.
