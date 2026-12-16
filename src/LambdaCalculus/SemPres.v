(**
 * SemPres — lambda-side normalization theory.
 *
 * This module develops the normalization metatheory of the untyped, de
 * Bruijn lambda calculus, as provided by the vendored Huet library
 * ([LamaGraph.LambdaCalculus.Huet]). It is the lambda-side half of the
 * semantic-preservation result (S5): it establishes that beta-normal forms
 * are unique and that a normalizing term has a canonical normal form. The
 * interaction-net side (S5b) must then be shown to agree with this normal
 * form under [encode]/[decode].
 *
 * **Design note — [normalizes] is a sigma type, not a [Prop].** The natural
 * statement "[l] normalizes" is the proposition
 * [exists nf, red l nf /\ is_normal_form nf]. However, the Calculus of
 * Inductive Constructions forbids eliminating a [Prop]-valued proof to
 * produce a [Set]-valued term, so a function
 * [lambda_nf : (normalizes l) -> lambda] cannot be defined by matching on a
 * [Prop]-valued existential. We therefore take the standard Coq idiom:
 * [normalizes l] is the sigma type
 * [{nf : lambda | red l nf /\ is_normal_form nf}], whose first projection
 * is the normal form. Uniqueness of the normal form ([nf_unique], by
 * [confluence_beta_reduction]) is what makes [lambda_nf] well-defined
 * (independent of the chosen witness).
 *
 * This module sits in the [LambdaCalculus] layer of the
 * {@ docs/design.md} layout: it depends only on the vendored Huet library
 * (which sits below all project layers, like Stdlib) and on no IN-model
 * module, so it is independent of the #59 confluence work that blocks S5b.
 *)

Require Import LamaGraph.LambdaCalculus.Huet.Terms.
Require Import LamaGraph.LambdaCalculus.Huet.Reduction.
Require Import LamaGraph.LambdaCalculus.Huet.Confluence.

(**************************************************************************)
(** ** Normal forms and normalization *)

(** A term is in beta-normal form if it has no beta-redex, i.e. no single
    [red1] step is possible from it. *)
Definition is_normal_form (l : lambda) : Prop := ~ exists l', red1 l l'.

(** [normalizes l] packages a normal form of [l] together with the evidence
    that it is reached by [red] and is in normal form. It is a sigma type
    (not a [Prop]) so that the normal form can be projected out; see the
    module header for the rationale. A term that is already in normal form
    normalizes to itself, via [refl_red]. *)
Definition normalizes (l : lambda) : Type :=
  {nf : lambda | red l nf /\ is_normal_form nf}.

(** The (unique) beta-normal form of a normalizing term. Well-defined
    because normal forms are unique ([nf_unique], by
    [confluence_beta_reduction]): any two witnesses of [normalizes l]
    project to equal terms. *)
Definition lambda_nf (l : lambda) (H : normalizes l) : lambda := proj1_sig H.

(**************************************************************************)
(** ** Properties of normal forms *)

(** A normal form cannot reduce to a different term: if [m] is in normal
    form and [red m n], then [m = n]. The [one_step_red] case of [red]
    contradicts [is_normal_form m]; the [refl_red] case is trivial; and the
    [trans_red] case follows by induction (the intermediate term inherits
    normal-formhood from [m]). *)
Lemma red_from_nf (m n : lambda) (Hnf : is_normal_form m) (H : red m n) : m = n.
Proof.
  induction H.
  - exfalso. apply Hnf. exists N. exact H.
  - reflexivity.
  - pose proof (IHred1 Hnf) as Hmn.
    rewrite Hmn in Hnf.
    pose proof (IHred2 Hnf) as HnP.
    rewrite Hmn, HnP.
    reflexivity.
Qed.

(** Normal forms are unique: if [l] reduces to two normal forms [nf1] and
    [nf2], then [nf1 = nf2]. By confluence ([confluence_beta_reduction]),
    [nf1] and [nf2] join at some [u]; since both are normal forms, each
    equals [u] ([red_from_nf]). *)
Lemma nf_unique (l nf1 nf2 : lambda) (H1 : red l nf1) (H2 : red l nf2)
    (Hnf1 : is_normal_form nf1) (Hnf2 : is_normal_form nf2) : nf1 = nf2.
Proof.
  pose proof (confluence_beta_reduction l nf1 H1 nf2 H2) as Hjoin.
  destruct Hjoin as [u [Hu1 Hu2]].
  pose proof (red_from_nf nf1 u Hnf1 Hu1) as Heq1.
  pose proof (red_from_nf nf2 u Hnf2 Hu2) as Heq2.
  rewrite Heq1, Heq2.
  reflexivity.
Qed.

(** A term that is already in normal form normalizes (to itself, via
    [refl_red]). *)
Lemma normalizes_of_nf (l : lambda) (Hnf : is_normal_form l) : normalizes l.
Proof.
  exact (exist (fun nf => red l nf /\ is_normal_form nf) l
           (conj (refl_red l) Hnf)).
Qed.

(** [lambda_nf l H] is reached from [l] by [red]. *)
Lemma lambda_nf_red (l : lambda) (H : normalizes l) : red l (lambda_nf l H).
Proof.
  unfold lambda_nf.
  exact (proj1 (proj2_sig H)).
Qed.

(** [lambda_nf l H] is in normal form. *)
Lemma lambda_nf_nf (l : lambda) (H : normalizes l) : is_normal_form (lambda_nf l H).
Proof.
  unfold lambda_nf.
  exact (proj2 (proj2_sig H)).
Qed.
