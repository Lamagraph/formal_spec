(**
 * Step — the step relation, its closure, and normal forms.
 *
 * Holds the rewrite step ([step]) of an interaction net under a rule
 * system, its reflexive-transitive closure [step_star], the notions of
 * normal form and normalizability, and the [active_pairs_trichotomy] —
 * one concern: the reduction relation itself, stated modulo [net_iso].
 *
 * This module sits in the [INet] stack of the {@ docs/design.md} layout:
 * it depends on [Splice] and [SpliceProps] (and through them on [Net],
 * [NetIso], [Freshen] and [Agent]) and is depended on by [Rewrite],
 * which develops the confluence machinery on top of it.
 *)

Require Import Stdlib.Logic.Classical.
Require Import Net.
Require Import NetIso.
Require Import Splice.
Require Import SpliceProps.
Require Import LamaGraph.INet.Agent.

(* [Net] opens [type_scope] globally, and that opens transitively here. In
   Rocq 9.3 the notation [/\] is declared only in [type_scope], so it must
   stay open; but an open [type_scope] makes the infix [+] resolve to a
   type-level operator rather than [Nat.add], which would break the
   arithmetic below. Opening [nat_scope] afterwards restores [+]
   to [Nat.add] (later-opened scopes win), while [/\] remains available from
   [type_scope]. The product type [*] is unaffected: it appears in a type
   position, where it is interpreted as [prod] regardless of the open scopes. *)
Open Scope nat_scope.
(**************************************************************************)
(** ** The step relation *)

(** [is_active_pair] is symmetric in its two agents: the main–main link
    joining them is undirected. *)
Lemma is_active_pair_sym (A : Type) (Ar : A -> nat) (N : Net A) (a b : nat)
      (H : is_active_pair A Ar N a b) : is_active_pair A Ar N b a.
Proof.
  unfold is_active_pair in H.
  unfold is_active_pair.
  destruct H as [Hneq H1].
  destruct H1 as [Ha H2].
  destruct H2 as [Hb Hl].
  unfold has_link in Hl.
  unfold has_link.
  split.
  { intro Heq. exact (Hneq (eq_sym Heq)). }
  split.
  { exact Hb. }
  split.
  { exact Ha. }
  { destruct Hl as [Hl|Hl].
    { right. exact Hl. }
    { left. exact Hl. } }
Qed.

(** [step A S N N'] holds when [N'] is obtained from [N] by firing one rule
    of the system [S]: for some active pair ([a], [b]) of [N] whose labels
    are ([α], [β]) in the orientation of the rule's LHS, with
    [sys_rules S α β = Some r] and [ru_lhs r = (α, β)], the net [N'] is
    isomorphic to the raw splice of [N] at ([a], [b]) with [r].

    The orientation premise [ru_lhs r = (α, β)] pins which agent of the pair
    plays the "first" role of the rule (see the orientation convention of
    [raw_splice]); [sys_valid_lhs] alone yields only the disjunction of the
    two orders. The final premise lets [N'] be any representative of the
    isomorphism class of the raw splice; [step_iso_compat_r] exploits this.

    [step] is [Type]-sorted (not [Prop]) because its constructor carries the
    computational [net_iso] witness and the fired [Rule]; this lets a proof
    that packages such witnesses (e.g. the [Type]-sorted [step_star_iso] used
    by the diamond) be built by destructing a [step]. *)
Inductive step (A : Type) (S : System A) : Net A -> Net A -> Type :=
step_intro : forall (N N' : Net A) (a b : nat) (α β : A) (r : Rule A),
  well_formed A (sys_arity S) N
  -> is_active_pair A (sys_arity S) N a b
  -> agent_label A N a = Some α
  -> agent_label A N b = Some β
  -> sys_rules S α β = Some r
  -> ru_lhs r = (α, β)
  -> net_iso A (sys_arity S) (raw_splice A (sys_arity S) N a b r) N'
  -> step A S N N'.

(** Firing a rule of [S] on a well-formed net yields a well-formed net. *)
Lemma step_pres_wf (A : Type) (S : System A) (N N' : Net A)
      (H : step A S N N') : well_formed A (sys_arity S) N'.
Proof.
  set (Ar := sys_arity S).
  destruct H as [N N' a b α β r Hwf Hap Hla Hlb Hr Hlhs Hiso].
  assert (Hrhs : well_formed A Ar (ru_rhs r)).
  { exact (sys_valid_wf A S α β r Hr). }
  assert (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r)).
  { exact (sys_valid_conn A S α β r Hr). }
  assert (Hsp : well_formed A Ar (raw_splice A Ar N a b r)).
  { exact (raw_splice_wf A Ar N a b r α β Hla Hlb Hlhs Hwf Hap Hrhs Hconn). }
  exact (net_iso_pres_wf A Ar (raw_splice A Ar N a b r) N' Hiso Hsp).
Qed.

(** A step starts from a well-formed net: the well-formedness premise of
    [step_intro] is recorded in the step itself. *)
Lemma step_pres_wf_source (A : Type) (S : System A) (N N' : Net A)
      (H : step A S N N') : well_formed A (sys_arity S) N.
Proof.
  destruct H as [N N' a b α β r Hwf Hap Hla Hlb Hr Hlhs Hiso].
  exact Hwf.
Qed.

(** [step] is compatible with isomorphism of the target: if [N] steps to
    [N'] and [N''] is isomorphic to [N'], then [N] steps to [N'']. *)
Lemma step_iso_compat_r (A : Type) (S : System A) (N N' N'' : Net A)
      (H : step A S N N') (Hiso : net_iso A (sys_arity S) N' N'') :
  step A S N N''.
Proof.
  set (Ar := sys_arity S).
  destruct H as [N N' a b α β r Hwf Hap Hla Hlb Hr Hlhs Hiso0].
  refine (step_intro A S N N'' a b α β r Hwf Hap Hla Hlb Hr Hlhs _).
  exact (net_iso_transitive A Ar (raw_splice A Ar N a b r) N' N'' Hiso0 Hiso).
Qed.

(**************************************************************************)
(** ** The star closure *)

(** [step_star A S N M] holds when [M] is reachable from [N] by a finite
    (possibly empty) sequence of steps of [S]. Defined as its own inductive
    rather than via [ReflTransCl], which is not available in this Stdlib.

    [step_star] is [Type]-sorted (not [Prop]) so that the confluence proof,
    whose goal is a [Type]-sorted sig, can induct on a [step_star] hypothesis:
    a [Prop] inductive cannot be eliminated into a [Type] goal. This makes
    [normalizes_to] and [is_normalizable] [Type]-sorted as well (see below). *)
Inductive step_star (A : Type) (S : System A) : Net A -> Net A -> Type :=
| step_star_refl : forall (N : Net A), step_star A S N N
| step_star_cons : forall (N N' M : Net A),
    step A S N N' -> step_star A S N' M -> step_star A S N M.

(** [step_star] is transitive. *)
Lemma step_star_trans (A : Type) (S : System A) (N M P : Net A)
      (H1 : step_star A S N M) (H2 : step_star A S M P) :
  step_star A S N P.
Proof.
  induction H1 as [N | N N' M Hstep Hstar IH].
  { exact H2. }
  { exact (step_star_cons A S N N' P Hstep (IH H2)). }
Qed.

(** [step_star] closes under a further step, up to isomorphism of the
    target: a star sequence from [N] to [M] followed by one step from [M]
    to [M'] reaches any net isomorphic to [M'] (in particular [M'] itself,
    by [net_iso_reflexive]).

    This is the correct replacement for the naive statement "a star
    sequence is invariant under isomorphism of its target" ([step_star N M]
    and [net_iso M M'] implying [step_star N M']), which is false in the
    zero-step case: in a rule-free system [N] star-reaches only itself, yet
    [N] is isomorphic to other nets. *)
Lemma step_star_step_iso (A : Type) (S : System A) (N M M' M'' : Net A)
      (Hstar : step_star A S N M)
      (Hstep : step A S M M')
      (Hiso : net_iso A (sys_arity S) M' M'') :
  step_star A S N M''.
Proof.
  assert (Hstep' : step A S M M'').
  { exact (step_iso_compat_r A S M M' M'' Hstep Hiso). }
  induction Hstar as [N | N N' M Hstep0 Hstar IH].
  { exact (step_star_cons A S N M'' M'' Hstep' (step_star_refl A S M'')). }
  { exact (step_star_cons A S N N' M'' Hstep0 (IH Hstep Hstep')). }
Qed.

(** [step_star_iso A S N1 N2] holds when [N2] is reachable from [N1] by a
    finite (possibly empty) sequence of steps of [S], up to renaming: some
    concrete net [M] with [N1 ->* M] is isomorphic to [N2]. This is the
    reachability notion appropriate for the "nets up to renaming" model: the
    concrete [step_star] is not closed under isomorphism of its target in the
    zero-step case (see [step_star_step_iso]), so a diamond stated with
    [step_star] is false when two steps fire the same pair and yield distinct
    representatives of one isomorphism class. [step_star_iso] fixes this by
    allowing the target to be matched up to [net_iso]. *)
Definition step_star_iso (A : Type) (S : System A) (N1 N2 : Net A) : Type :=
  { M : Net A & step_star A S N1 M * net_iso A (sys_arity S) M N2 }.

(**************************************************************************)
(** ** Normal forms and normalizability *)

(** [is_normal_form A Ar N] holds when [N] contains no active (reducible)
    pair: no rule can fire on it. *)
Definition is_normal_form (A : Type) (Ar : A -> nat) (N : Net A) : Prop :=
  forall a b, ~ is_active_pair A Ar N a b.

(** [normalizes_to A S N N'] holds when [N'] is a normal form reachable
    from [N] by a (possibly empty) sequence of steps of [S].
    [Type]-sorted (a pair of the normal-form proof and the star witness)
    because [step_star] is [Type]-sorted; a [Prop] conjunction cannot hold a
    [Type] component. *)
Definition normalizes_to (A : Type) (S : System A) (N N' : Net A) : Type :=
  is_normal_form A (sys_arity S) N' * step_star A S N N'.

(** [is_normalizable A S N] holds when some normal form is reachable from
    [N] by a (possibly empty) sequence of steps of [S]. [Type]-sorted
    (a sig carrying the witnessing normal form) because [normalizes_to] is
    [Type]-sorted; a [Prop] existential cannot hold a [Type] component. *)
Definition is_normalizable (A : Type) (S : System A) (N : Net A) : Type :=
  { N' : Net A & normalizes_to A S N N' }.

(** [is_strongly_normalizable A S N] holds when no infinite step-sequence
    starts from [N] — equivalently, every reduction sequence from [N] is
    finite. This is the "no infinite sequence" characterization,
    chosen over the inductive one because it is the form used by the
    normalizable-implies-SN result. *)
Definition is_strongly_normalizable (A : Type) (S : System A) (N : Net A) : Prop :=
  forall (f : nat -> Net A), f 0 = N -> (forall n, step A S (f n) (f (n + 1))) -> False.

(** A normal form has no outgoing step: no rule can fire on it. *)
Lemma nf_no_step (A : Type) (S : System A) (N N' : Net A)
      (Hnf : is_normal_form A (sys_arity S) N) :
  step A S N N' -> False.
Proof.
  intro Hstep.
  destruct Hstep as [N N' a b α β r Hwf Hap _ _ _ _ _].
  apply Hnf in Hap.
  exact Hap.
Qed.

(** A single step is a (one-element) star sequence. *)
Lemma step_star_step (A : Type) (S : System A) (N N' : Net A)
      (H : step A S N N') : step_star A S N N'.
Proof.
  exact (step_star_cons A S N N' N' H (step_star_refl A S N')).
Qed.

(** A normal form normalizes to itself (the empty sequence). *)
Lemma normalizes_to_of_nf (A : Type) (S : System A) (N : Net A)
      (Hnf : is_normal_form A (sys_arity S) N) :
  normalizes_to A S N N.
Proof.
  exact (pair Hnf (step_star_refl A S N)).
Qed.

(** A normal form is normalizable (to itself). *)
Lemma is_normalizable_of_nf (A : Type) (S : System A) (N : Net A)
      (Hnf : is_normal_form A (sys_arity S) N) :
  is_normalizable A S N.
Proof.
  exact (existT (fun N' => normalizes_to A S N N') N (normalizes_to_of_nf A S N Hnf)).
Qed.

(**************************************************************************)
(** ** Pair preservation and commutation *)

(** Two DISTINCT active pairs in a well-formed net share no agents at all:
    they are pairwise disjoint. This is the four-inequality form of
    [pair_disjoint] and is the disjointness precondition for
    [raw_splice_pres_pair] and [step_commuting]. The premise [Hdist] says the
    two pairs are not the same pair in either orientation. *)
Lemma pair_disjoint_full (A : Type) (Ar : A -> nat) (N : Net A) (H : well_formed A Ar N)
      (a b c d : nat)
      (Hab : is_active_pair A Ar N a b)
      (Hcd : is_active_pair A Ar N c d)
      (Hdist : ~ ((a = c /\ b = d) \/ (a = d /\ b = c))) :
  a <> c /\ a <> d /\ b <> c /\ b <> d.
Proof.
  split; [ | split; [ | split; [ | ]]].
  - (* a <> c *)
    intro Hac.
    apply Hdist. left. split; [exact Hac | ].
    apply (pair_disjoint A Ar N H a b c d Hab Hcd). exact Hac.
  - (* a <> d *)
    intro Had.
    apply Hdist. right. split; [exact Had | ].
    apply (pair_disjoint A Ar N H a b d c Hab (is_active_pair_sym A Ar N c d Hcd)).
    exact Had.
  - (* b <> c *)
    intro Hbc.
    apply Hdist. right. split.
    + apply (pair_disjoint A Ar N H b a c d (is_active_pair_sym A Ar N a b Hab) Hcd).
      exact Hbc.
    + exact Hbc.
  - (* b <> d *)
    intro Hbd.
    apply Hdist. left. split.
    + apply (pair_disjoint A Ar N H b a d c
         (is_active_pair_sym A Ar N a b Hab) (is_active_pair_sym A Ar N c d Hcd)).
      exact Hbd.
    + exact Hbd.
Qed.

(**************************************************************************)
(** ** Confluence support lemmas *)

(** Support lemmas for the confluence development ([diamond], [confluence],
    [nf_unique]): step/iso compatibility, splice-preservation facts, the
    active-pair trichotomy, and the [step_star_iso] closure properties. *)

(** Two active pairs in a well-formed net are either the same pair (in either
    orientation) or fully disjoint (sharing no agent). This trichotomy is the
    case split used by the confluence proof. *)
Lemma active_pairs_trichotomy (A : Type) (Ar : A -> nat) (N : Net A) (H : well_formed A Ar N)
      (a b c d : nat)
      (Hab : is_active_pair A Ar N a b)
      (Hcd : is_active_pair A Ar N c d) :
  (a = c /\ b = d) \/ (a = d /\ b = c) \/ (a <> c /\ a <> d /\ b <> c /\ b <> d).
Proof.
  destruct (classic (a = c)) as [Hac|Hac].
  - (* a = c: then b = d by pair_disjoint. *)
    left. split; [exact Hac | ].
    apply (pair_disjoint A Ar N H a b c d Hab Hcd). exact Hac.
  - (* a <> c *)
    destruct (classic (a = d)) as [Had|Had].
    + (* a = d: then b = c by pair_disjoint (second pair swapped). *)
      right. left. split; [exact Had | ].
      apply (pair_disjoint A Ar N H a b d c Hab (is_active_pair_sym A Ar N c d Hcd)). exact Had.
    + (* a <> c and a <> d: the pairs are distinct in both orientations, hence
         fully disjoint. *)
      right. right.
      apply (pair_disjoint_full A Ar N H a b c d Hab Hcd).
      { intro Hsame.
        destruct Hsame as [H1|H1].
        - destruct H1 as [Hac' Hbd]. apply Hac. exact Hac'.
        - destruct H1 as [Had' Hbc]. apply Had. exact Had'. }
Qed.

(** [step_star] preserves well-formedness forward: a star sequence from a
    well-formed net ends in a well-formed net. *)
Lemma step_star_pres_wf (A : Type) (S : System A) (N M : Net A)
      (Hstar : step_star A S N M) (Hwf : well_formed A (sys_arity S) N) :
  well_formed A (sys_arity S) M.
Proof.
  set (Ar := sys_arity S).
  induction Hstar as [N | N N' M Hstep Hstar IH].
  - exact Hwf.
  - exact (IH (step_pres_wf A S N N' Hstep)).
Qed.

(** [step_star_iso] carries well-formedness from source to target: if [N2] is
    reachable from [N1] up to renaming and [N1] is well-formed, so is [N2]. *)
Lemma star_iso_source (A : Type) (S : System A) (N1 N2 : Net A)
      (H : step_star_iso A S N1 N2) (Hwf : well_formed A (sys_arity S) N1) :
  well_formed A (sys_arity S) N2.
Proof.
  set (Ar := sys_arity S).
  destruct H as [M [Hstar Hiso]].
  assert (HwfM : well_formed A Ar M).
  { exact (step_star_pres_wf A S N1 M Hstar Hwf). }
  exact (net_iso_pres_wf A Ar M N2 Hiso HwfM).
Qed.

(** A single step is a [step_star_iso] (witness the target, reflexive iso). *)
Lemma atmost1_to_star_iso (A : Type) (S : System A) (N M : Net A)
      (H : step A S N M) :
  step_star_iso A S N M.
Proof.
  set (Ar := sys_arity S).
  refine (existT _ M _).
  constructor.
  - exact (step_star_step A S N M H).
  - exact (net_iso_reflexive A Ar M (step_pres_wf A S N M H)).
Qed.

(** A [step_star] sequence is a [step_star_iso] (witness the target, reflexive
    iso). The source must be well-formed so the target is, for the reflexive
    iso. *)
Lemma star_to_star_iso (A : Type) (S : System A) (N M : Net A)
      (Hstar : step_star A S N M) (Hwf : well_formed A (sys_arity S) N) :
  step_star_iso A S N M.
Proof.
  set (Ar := sys_arity S).
  refine (existT _ M _).
  constructor.
  - exact Hstar.
  - exact (net_iso_reflexive A Ar M (step_star_pres_wf A S N M Hstar Hwf)).
Qed.

(** A [net_iso] is a [step_star_iso] (witness the source, reflexive star). *)
Lemma iso_to_star_iso (A : Type) (S : System A) (N M : Net A)
      (Hiso : net_iso A (sys_arity S) N M) :
  step_star_iso A S N M.
Proof.
  set (Ar := sys_arity S).
  refine (existT _ N _).
  constructor.
  - exact (step_star_refl A S N).
  - exact Hiso.
Qed.

(** A star sequence starting from a normal form is trivial: its endpoint is
    isomorphic to the start. The [step_star_cons] case contradicts the
    normal-form hypothesis via [nf_no_step]. The source must be well-formed for
    the reflexive iso in the base case. *)
Lemma star_from_nf_is_refl (A : Type) (S : System A) (N M : Net A)
      (Hnf : is_normal_form A (sys_arity S) N)
      (Hstar : step_star A S N M)
      (Hwf : well_formed A (sys_arity S) N) :
  net_iso A (sys_arity S) N M.
Proof.
  set (Ar := sys_arity S).
  induction Hstar as [N | N N' M Hstep Hstar IH].
  - exact (net_iso_reflexive A Ar N Hwf).
  - exfalso.
    exact (nf_no_step A S N N' Hnf Hstep).
Qed.

