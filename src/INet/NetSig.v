(**
 * NetSig — the representation-independent net interface.
 *
 * This module type is the abstract interface that the representation-
 * independent math layer (MakeMath) is proved over. It carries the
 * structural predicates, the operations ([splice], [step]), and the LAWS
 * (axioms) that the math theorems (trichotomy, diamond, confluence,
 * nf_unique) require. The confluence theorems are proved by the SN-free
 * strong-confluence route (see [MakeMath]: [diamond_bounded],
 * [strong_confluence], [confluence_one_step], and [confluence]); the laws
 * below are exactly that route's requirements. The concrete list instance
 * (ListNet) discharges each law by [exact]-ing the concrete lemma it is
 * lifted from.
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
 * - [step_pres_wf]        <- LamaGraph.INet.Step.step_pres_wf
 * - [splice_pres_pair]    <- LamaGraph.INet.SpliceProps.raw_splice_pres_pair
 * - [splice_wf]           <- LamaGraph.INet.SpliceWf.raw_splice_wf
 *                           (uses [fires])
 * - [step_commuting]      <- LamaGraph.INet.Commutation.step_commuting
 *                           (uses [fires])
 * - [step_decomp]         <- the concrete [LamaGraph.INet.Step.step_intro]
 *                           decomposition
 * - [step_intro]          <- the concrete [LamaGraph.INet.Step.step_intro]
 *                           (the introduction rule for [step])
 * - [step_iso_compat_l]   <- LamaGraph.INet.Rewrite.step_iso_compat_l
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
 * - [pair_case_exists]    <- the concrete [LamaGraph.INet.Step.active_pairs_
 *                           trichotomy], re-derived as a [Type]-sorted
 *                           [pair_case] witness (see the [pair_case] doc)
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
    legal). The concrete instance discharges [pair_case_exists] by a COMPUTABLE
    case analysis (e.g. [Nat.eqb] when [I = nat]), which is legal because it
    eliminates a [Type] ([bool]) to build a [Type]. *)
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
  Parameter port : Type.
  Parameter Rule : Type.

  (* ---- Structural predicates ---- *)

  Parameter well_formed : Net -> Prop.
  Parameter is_active_pair : Net -> id -> id -> Prop.
  (* An id is an agent of the net (present in its agent list). Needed to state
     the injectivity of a block-carrying renaming (the [ni_inj] clause of the
     concrete [net_iso]). Lifted from [LamaGraph.INet.Net.has_agent]. *)
  Parameter has_agent : Net -> id -> Prop.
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

  (* An active pair consists of two agents present in the net. Lifted from the
     concrete [LamaGraph.INet.Step.is_active_pair] definition. *)
  Axiom is_active_pair_has_agents :
    forall (N : Net) (a b : id),
      is_active_pair N a b -> has_agent N a /\ has_agent N b.

  (* Firing a rule on a well-formed net yields a well-formed net. Lifted from
     LamaGraph.INet.Step.step_pres_wf. *)
  Axiom step_pres_wf :
    forall (N N' : Net),
      step N N' -> well_formed N'.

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
     LamaGraph.INet.SpliceWf.raw_splice_wf. *)
  Axiom splice_wf :
    forall (N : Net) (a b : id) (r : Rule)
      (Hwf : well_formed N)
      (Hap : is_active_pair N a b)
      (Hf : fires N a b r),
      well_formed (splice N a b r).

  (* NOTE: [step_commuting] (the two double-splices of disjoint pairs are
     isomorphic) is no longer an axiom here. It is DERIVED in [MakeMath] from
     [commutation_blocks_correspond] + [splice_block_iso]. See the
     [step_commuting] lemma in [MakeMath]. *)

  (* The two active pairs are the same, swapped, or disjoint — as a
     TYPE-SORTED [pair_case] witness. The confluence proof case-splits on this
     to build its [Type]-sorted sig; a [Prop]-sorted trichotomy cannot be
     eliminated to build a [Type] (Coq's Prop-to-Type elimination restriction).
     Lifted from the concrete [LamaGraph.INet.Step.active_pairs_trichotomy]
     (which is [Prop]-sorted); the instance re-derives it computably. *)
  Axiom pair_case_exists :
    forall (N : Net) (H : well_formed N) (a b c d : id),
      is_active_pair N a b -> is_active_pair N c d ->
      pair_case id a b c d.

  (* A step decomposes into the fired rule [r], the active pair ([a], [b]),
     the source's well-formedness, the pair's activity, the rule's firing, and
     the iso by which the target [N'] represents the splice of [N] at
     ([a], [b]) with [r]. Lifted from the concrete
     [LamaGraph.INet.Step.step_intro] (whose extra premises [sys_rules ... =
     Some r] and [ru_lhs r = (alpha, beta)] are absorbed into [fires] and the
     determinism law [fires_deterministic]). *)
  Axiom step_decomp : forall (N N' : Net), step N N' ->
    { r : Rule & { a : id & { b : id &
      { H : net_iso (splice N a b r) N' &
        well_formed N /\ is_active_pair N a b /\ fires N a b r } } } }.

  (* A step can be FORMED by splicing a firing rule at an active pair: if [r]
     fires at ([a], [b]) in a well-formed net [N] and [N'] is isomorphic to the
     splice, then [N] steps to [N']. This is the introduction rule for [step]
     (the dual of [step_decomp]); it lets the confluence proof build the second
     step of a double-splice. Lifted from the concrete
     [LamaGraph.INet.Step.step_intro]. *)
  Axiom step_intro :
    forall (N N' : Net) (a b : id) (r : Rule)
      (Hwf : well_formed N)
      (Hap : is_active_pair N a b)
      (Hf : fires N a b r)
      (Hiso : net_iso (splice N a b r) N'),
      step N N'.

  (* NOTE: [step_iso_compat_l] (source-iso compatibility of [step]) is no
     longer an axiom here. It is DERIVED in [MakeMath] from the basic
     iso-preservation axioms ([net_iso_pres_wf], [net_iso_pres_active_pair],
     [net_iso_pres_fires]) and [splice_iso_compat]. See the [step_iso_compat_l]
     lemma in [MakeMath]. *)

  (* [net_iso] is an equivalence on well-formed nets: reflexive, symmetric
     (the source must be well-formed), and transitive. Lifted from
     [LamaGraph.INet.NetIso.net_iso_reflexive / net_iso_symmetric /
     net_iso_transitive]. *)
  Axiom net_iso_refl :
    forall (N : Net), well_formed N -> net_iso N N.
  Axiom net_iso_sym :
    forall (N1 N2 : Net), net_iso N1 N2 -> well_formed N1 -> net_iso N2 N1.
  Axiom net_iso_trans :
    forall (N1 N2 N3 : Net), net_iso N1 N2 -> net_iso N2 N3 -> net_iso N1 N3.
  (* [net_iso] preserves well-formedness: the isomorphic image of a
     well-formed net is well-formed. Lifted from
     [LamaGraph.INet.NetIso.net_iso_pres_wf]. Needed by the confluence and
     nf_unique proofs to establish the well-formedness of the nets they
     build isomorphisms on. *)
  Axiom net_iso_pres_wf :
    forall (N1 N2 : Net), net_iso N1 N2 -> well_formed N1 -> well_formed N2.

  (* [net_iso] preserves active pairs: the image of an active pair under the
     iso is active in the target. Lifted from
     [LamaGraph.INet.NetIso.net_iso_pres_active_pair]. *)
  Axiom net_iso_pres_active_pair :
    forall (N1 N2 : Net) (a b : id) (Hiso : net_iso N1 N2),
      is_active_pair N1 a b
      -> is_active_pair N2 (iso_map N1 N2 Hiso a) (iso_map N1 N2 Hiso b).

  (* [net_iso] preserves firing: the image of a firing rule under the iso
     fires at the image pair in the target. Lifted from the concrete
     [LamaGraph.INet.Rewrite] label/active-pair preservation. *)
  Axiom net_iso_pres_fires :
    forall (N1 N2 : Net) (a b : id) (r : Rule)
      (Hiso : net_iso N1 N2),
      fires N1 a b r -> fires N2 (iso_map N1 N2 Hiso a) (iso_map N1 N2 Hiso b) r.

  (* The splice commutes with isomorphism: splicing [N1] at ([a],[b]) with [r]
     is isomorphic to splicing [N2] at the image pair with [r]. Lifted from
     [LamaGraph.INet.Rewrite.raw_splice_iso_compat]. *)
  Axiom splice_iso_compat :
    forall (N1 N2 : Net) (a b : id) (r : Rule)
      (Hiso : net_iso N1 N2)
      (Haa : has_agent N1 a)
      (Hba : has_agent N1 b),
      net_iso (splice N1 a b r) (splice N2 (iso_map N1 N2 Hiso a) (iso_map N1 N2 Hiso b) r).

  (* Determinism: the rule fired at a physical pair (in either orientation) is
     unique. If two rules fire at ([a],[b]) and ([c],[d]) and the two pairs are
     the same physical pair (in either orientation), then the two rules are
     equal. (The system's rule table is a function of the pair's labels and is
     symmetric in the pair: [sys_rules alpha beta = sys_rules beta alpha].) *)
  Axiom fires_deterministic :
    forall (N : Net) (a b c d : id) (r1 r2 : Rule),
      ((a = c /\ b = d) \/ (a = d /\ b = c)) ->
      fires N a b r1 -> fires N c d r2 -> r1 = r2.

  (* A rule that fires at BOTH orientations of a pair is orientation-symmetric
     (its LHS is symmetric: swapping the two agents leaves the rule unchanged).
     This is the bridge from the swapped-orientation subcase of the diamond to
     the [orientation_symmetric] condition. *)
  Axiom fires_swapped_symmetric :
    forall (N : Net) (a b : id) (r : Rule),
      fires N a b r -> fires N b a r -> orientation_symmetric r.

  (* Splicing an orientation-symmetric rule at ([a], [b]) is isomorphic to
     splicing it at ([b], [a]). Gates the swapped-orientation subcase of the
     diamond: the two splices (same rule, opposite orientation) are
     isomorphic. *)
  Axiom orientation_symmetric_swap :
    forall (N : Net) (a b : id) (r : Rule),
      orientation_symmetric r ->
      net_iso (splice N a b r) (splice N b a r).

  (* Splicing at ([a], [b]) with [r1] preserves the firing of a DISJOINT pair
     ([c], [d]) with [r2]: the pair's agents survive the splice with their
     labels intact, so [r2] still fires at ([c], [d]) in the spliced net. This
     lets the diamond's disjoint subcase form the second step of the
     double-splice. *)
  Axiom splice_pres_fires :
    forall (N : Net) (a b c d : id) (r1 r2 : Rule)
      (Hwf : well_formed N)
      (Hap_ab : is_active_pair N a b)
      (Hap_cd : is_active_pair N c d)
      (Hdisj : a <> c /\ a <> d /\ b <> c /\ b <> d)
      (Hf1 : fires N a b r1)
      (Hf2 : fires N c d r2),
      fires (splice N a b r1) c d r2.

  (**************************************************************************)
  (** ** Option B: the abstract splice-block decomposition *)

  (* [Block] is the abstract splice block: the kept / fresh / wire part of a
     single splice. It is OPAQUE in the interface (the concrete instance
     defines it as the appropriate structure). The three blocks partition the
     agents and links that [splice] produces: the kept block is the surviving
     structure of the source net (minus the fired pair, boundary-rewired), the
     fresh block is the freshened RHS of the rule, and the wire block is the
     links materialized by the rule's wires. *)
  Parameter Block : Type.

  (* The block decomposition of a single splice: (kept, fresh, wire). The
     triple is right-associated so that [fst] / [fst (snd _)] / [snd (snd _)]
     pick out the kept / fresh / wire block. *)
  Parameter splice_decomp : Net -> id -> id -> Rule -> (Block * (Block * Block)).

  (* Combining the three blocks back into a net. *)
  Parameter splice_combine : Block -> Block -> Block -> Net.

  (* Round-trip: a splice is exactly the combination of its three blocks. *)
  Axiom splice_is_decomp :
    forall (N : Net) (a b : id) (r : Rule),
      splice N a b r =
      splice_combine (fst (splice_decomp N a b r))
                     (fst (snd (splice_decomp N a b r)))
                     (snd (snd (splice_decomp N a b r))).

  (* A renaming [f] CARRIES a block [B1] to a block [B2]: the agents and links
     of [B1], renamed by [f], are exactly those of [B2]. This is the abstract
     form of the concrete "the renamed block list equals the target block list"
     fact. Opaque in the interface; the concrete instance defines it. *)
  Parameter carries : (id -> id) -> Block -> Block -> Prop.

  (* The block-correspondence -> isomorphism PRINCIPLE: a renaming [f] that
     carries the three blocks of one splice to the three blocks of another
     (kept to kept, fresh to fresh, wire to wire) witnesses an isomorphism
     between the two splices. This is the general law that a net is determined
     by its splice blocks up to renaming; it is what lets [MakeMath] derive
     [step_commuting] (the two double-splices have corresponding blocks) and
     [step_iso_compat_l] (splicing commutes with a source iso) without taking
     them as black-box axioms. *)
  Axiom splice_block_iso :
    forall (N1 N2 : Net) (a1 b1 a2 b2 : id) (r1 r2 : Rule) (f : id -> id),
      carries f (fst (splice_decomp N1 a1 b1 r1))
               (fst (splice_decomp N2 a2 b2 r2)) ->
      carries f (fst (snd (splice_decomp N1 a1 b1 r1)))
               (fst (snd (splice_decomp N2 a2 b2 r2))) ->
      carries f (snd (snd (splice_decomp N1 a1 b1 r1)))
               (snd (snd (splice_decomp N2 a2 b2 r2))) ->
      (forall x y,
         has_agent (splice N1 a1 b1 r1) x -> has_agent (splice N1 a1 b1 r1) y
         -> f x = f y -> x = y) ->
      net_iso (splice N1 a1 b1 r1) (splice N2 a2 b2 r2).

  (* The block-correspondence for the COMMUTATION: the two double-splices of
     disjoint pairs have corresponding blocks (there exists a renaming that
     carries the kept / fresh / wire blocks of one to those of the other). This
     is the basic locality fact that, together with [splice_block_iso], yields
     [step_commuting] in [MakeMath]. It is "more basic" than [step_commuting]
     itself: it asserts only the block correspondence (an existential over a
     renaming), not the full isomorphism witness. Lifted from the concrete
     [LamaGraph.INet.Commutation] block decomposition (the [sc_C]/[sc_F1]/
     [sc_F2] agent blocks and the [sc_links_*] link blocks). *)
  Axiom commutation_blocks_correspond :
    forall (N : Net) (a b c d : id) (r1 r2 : Rule)
      (Hwf : well_formed N)
      (Hap_ab : is_active_pair N a b)
      (Hap_cd : is_active_pair N c d)
      (Hdisj : a <> c /\ a <> d /\ b <> c /\ b <> d)
      (Hf1 : fires N a b r1)
      (Hf2 : fires N c d r2),
      { f : id -> id &
        carries f (fst (splice_decomp (splice N a b r1) c d r2))
                 (fst (splice_decomp (splice N c d r2) a b r1))
        /\ carries f (fst (snd (splice_decomp (splice N a b r1) c d r2)))
                 (fst (snd (splice_decomp (splice N c d r2) a b r1)))
        /\ carries f (snd (snd (splice_decomp (splice N a b r1) c d r2)))
                 (snd (snd (splice_decomp (splice N c d r2) a b r1)))
        /\ (forall x y,
             has_agent (splice (splice N a b r1) c d r2) x
             -> has_agent (splice (splice N a b r1) c d r2) y
             -> f x = f y -> x = y) }.

End NetSig.
