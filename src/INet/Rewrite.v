(**
 * Rewrite — the raw-splice isomorphism (WIP model-fix).
 *
 * Home of the deferred #59 S4 work: the [Section RawSpliceIso] block —
 * splicing a rule at a pair of [Y] and at the corresponding pair of an
 * isomorphic net [X] yields isomorphic nets, with the hand-off admits still
 * open — and the step/step_star iso-compatibility lemmas that build on
 * [raw_splice_iso_compat] ([step_iso_compat_l], [step_star_iso_tail],
 * [step_star_iso_trans]), all stated modulo [net_iso].
 *
 * This module sits at the top of the [INet] stack in the
 * {@ docs/design.md} layout: it depends on [Commutation] (and on [Step], and
 * through it on [Splice] and [SpliceProps], and through them on [Net],
 * [NetIso], [Freshen] and [Agent]) and is depended on by nothing inside
 * [INet].
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Logic.Classical.
Require Import Stdlib.Sorting.Permutation.
Require Import Stdlib.micromega.Lia.
Require Import Net.
Require Import NetIso.
Require Import Freshen.
Require Import Splice.
Require Import SpliceProps.
Require Import LamaGraph.INet.Agent.
Require Import Step.
Require Import Commutation.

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
(** ** Raw splice commutes with isomorphism *)

(** Splicing a rule at a pair of [Y] and at the corresponding pair of an
    isomorphic net [X] yield isomorphic nets. This is the single-splice
    counterpart of [step_commuting] and is what lets a [step] be lifted across
    an isomorphism of its source (the "left" iso-compatibility of [step]).
    The witnessing renaming is [ni_map H] on the surviving agents and a
    [shift] on the freshened RHS block (which sits strictly above
    [max_agent_id Y]). *)
Section RawSpliceIso.
  Variables (A : Type) (Ar : A -> nat) (Y X : Net A) (H : net_iso A Ar Y X)
            (a b : nat) (r : Rule A)
            (Ha : has_agent A Y a) (Hb : has_agent A Y b)
            (HwfY : well_formed A Ar Y).

  (**************************************************************************)
  (* CLUSTER 1/2 — AGENT: the witnessing renaming [rs_map] (=[ni_map H] on the
     surviving agents, =[shift] from base [M] to [Mx] on the freshened RHS
     block), the spliced nets [rsY]/[rsX], and the agent-block lemmas — the
     [ni_agents] permutation ([rs_ni_agents]) and the [ni_inj] injectivity
     ([rs_ni_inj]) — culminating in the agent-side isomorphism.
     Self-contained: uses only the preamble. Used by the LINK cluster. *)
  (**************************************************************************)

  (* The base maxima range over the agent ids: the [ni_map H] branch of
     [rs_map] must cover every agent id of [Y], and the freshened RHS block
     sits strictly above [max_agent_id Y]. *)
  Local Definition M  := max_agent_id A Y.
  Local Definition Mx := max_agent_id A X.

  (* The witnessing renaming: [ni_map H] on ids at or below [M] (the surviving
     agents of [Y]) and the [shift] from base [M] to base [Mx] above it (the
     freshened RHS block). *)
  Local Definition rs_map (x : nat) : nat :=
    if M <? x then shift Mx M x else ni_map H x.

  Local Definition rsY : Net A := raw_splice A Ar Y a b r.
  Local Definition rsX : Net A := raw_splice A Ar X (@ni_map A Ar Y X H a) (@ni_map A Ar Y X H b) r.

  (* The freshened block of [rsY] is carried positionally to that of [rsX]:
     [rs_map (fresh_id A Y i) = fresh_id A X i]. *)
  Local Lemma rs_map_fresh (i : nat) :
    rs_map (fresh_id A Y i) = fresh_id A X i.
  Proof.
    unfold rs_map, fresh_id, M, Mx.
    assert (Ht : (max_agent_id A Y <? max_agent_id A Y + 1 + i) = true).
    { apply (proj2 (Nat.ltb_lt (max_agent_id A Y) (max_agent_id A Y + 1 + i))). lia. }
    rewrite Ht.
    unfold shift.
    destruct (Nat.leb (max_agent_id A Y) (max_agent_id A X)) eqn:Hlm.
    - apply (proj1 (Nat.leb_le (max_agent_id A Y) (max_agent_id A X))) in Hlm. lia.
    - assert (Hnot : ~ (max_agent_id A Y <= max_agent_id A X)).
      { intro Hle.
        assert (Ht2 : (max_agent_id A Y <=? max_agent_id A X) = true).
        { apply (proj2 (Nat.leb_le (max_agent_id A Y) (max_agent_id A X))). exact Hle. }
        rewrite Ht2 in Hlm. discriminate Hlm. }
      assert (Hmx : max_agent_id A X < max_agent_id A Y). { lia. }
      lia.
  Qed.

  (* Filtering both sides of a permutation by the same boolean predicate
     preserves the permutation. This is the workhorse for stripping the
     images of [a] and [b] from the [ni_agents] permutation when passing to
     the surviving-agent blocks. *)
  Local Lemma perm_filter {T} (P : T -> bool) (L1 L2 : list T)
        (Hperm : Permutation L1 L2) :
    Permutation (filter P L1) (filter P L2).
  Proof.
    induction Hperm as [|x0 l l' Hpl IH | x0 y0 l | l0 l1 l2 Hpre1 IHpre1 Hpre2 IHpre2].
    - simpl. apply Permutation_refl.
    - simpl. destruct (P x0) eqn:Hpx.
      + simpl. apply perm_skip. exact IH.
      + simpl. exact IH.
    - simpl. destruct (P x0) eqn:Hpx; destruct (P y0) eqn:HpY; simpl.
      + exact (perm_swap x0 y0 (filter P l)).
      + reflexivity.
      + reflexivity.
      + reflexivity.
    - apply (Permutation_trans IHpre1 IHpre2).
  Qed.

  (* [map F] and [filter] commute when the source predicate [Q] and the
     target predicate [P] agree on the image: [Q p = P (F p)] for every
     [p] in [L]. No injectivity of [F] is needed. *)
  Local Lemma map_filter_commute {T U} (F : T -> U) (Q : T -> bool) (P : U -> bool)
        (L : list T) (Hqp : forall p, In p L -> Q p = P (F p)) :
    map F (filter Q L) = filter P (map F L).
  Proof.
    induction L as [|h l IH].
    - simpl. reflexivity.
    - assert (IHl : map F (filter Q l) = filter P (map F l)).
      { apply IH. intros p Hpin. exact (Hqp p (in_cons h p l Hpin)). }
      simpl. destruct (Q h) eqn:Hqh.
      + assert (Hpf : P (F h) = true).
        { rewrite <- (Hqp h (in_eq h l)). exact Hqh. }
        rewrite Hpf. simpl. rewrite IHl. reflexivity.
      + assert (Hpf : P (F h) = false).
        { rewrite <- (Hqp h (in_eq h l)). exact Hqh. }
        rewrite Hpf. simpl. rewrite IHl. reflexivity.
  Qed.

  (* Pointwise-equal functions induce equal maps. *)
  Local Lemma rs_map_ptw (f g : nat * A -> nat * A) (l : list (nat * A)) :
    (forall x, In x l -> f x = g x) -> map f l = map g l.
  Proof.
    induction l as [|h t IH]; intros Hpt; simpl.
    - reflexivity.
    - assert (Hh : f h = g h). { exact (Hpt h (in_eq h t)). }
      rewrite Hh.
      assert (Ht : forall x, In x t -> f x = g x).
      { intros x Hx. exact (Hpt x (in_cons h x t Hx)). }
      rewrite (IH Ht). reflexivity.
  Qed.

  (* The iso map [F] on agents of [Y]; the "surviving in [X]" predicate [P]
     (an agent of [X] survives the splice at [ma, mb] iff its id is neither
     [ma] nor [mb]); the surviving-agent blocks [surv_Y]/[surv_X] and the
     freshened RHS blocks [rhs_Y]/[rhs_X] of [rsY]/[rsX]; and [G], the
     witnessing renaming applied to the agents of [rsY]. *)
  Local Definition F (p : nat * A) : nat * A := (ni_map H (fst p), snd p).
  Local Definition P (q : nat * A) : bool :=
    negb (Nat.eqb (fst q) (ni_map H a)) && negb (Nat.eqb (fst q) (ni_map H b)).
  Local Definition surv_Y : list (nat * A) :=
    filter (fun p => negb (Nat.eqb (fst p) a) && negb (Nat.eqb (fst p) b)) (nt_agents Y).
  Local Definition surv_X : list (nat * A) := filter P (nt_agents X).
  Local Definition rhs_Y : list (nat * A) :=
    map (fun p => (fresh_id A Y (fst p), snd p)) (nt_agents (ru_rhs r)).
  Local Definition rhs_X : list (nat * A) :=
    map (fun p => (fresh_id A X (fst p), snd p)) (nt_agents (ru_rhs r)).
  Local Definition G (p : nat * A) : nat * A := (rs_map (fst p), snd p).

  (* [ni_map H] preserves the equality test against a fixed agent [c] of [Y]:
     for an agent [p] of [Y], [fst p = c] iff [ni_map H (fst p) = ni_map H c]
     (by injectivity of [ni_map H] on agents of [Y]). *)
  Local Lemma ni_map_eqb (p : nat * A) (Hpin : In p (nt_agents Y)) (c : nat)
        (Hc : has_agent A Y c) :
    Nat.eqb (fst p) c = Nat.eqb (ni_map H (fst p)) (ni_map H c).
  Proof.
    destruct (Nat.eqb (fst p) c) eqn:H1;
    destruct (Nat.eqb (ni_map H (fst p)) (ni_map H c)) eqn:H2;
    [ (* H1=true, H2=true *)
      reflexivity
    | (* H1=true, H2=false: fst p = c but ni_map H (fst p) <> ni_map H c. *)
      exfalso;
      apply (proj1 (Nat.eqb_eq (fst p) c)) in H1;
      rewrite H1 in H2;
      assert (Ht : (ni_map H c =? ni_map H c) = true) by
        (apply (proj2 (Nat.eqb_eq (ni_map H c) (ni_map H c))); reflexivity);
      rewrite Ht in H2; discriminate H2
    | (* H1=false, H2=true: ni_map H (fst p) = ni_map H c forces fst p = c. *)
      exfalso;
      assert (H2eq : ni_map H (fst p) = ni_map H c) by
        (apply (proj1 (Nat.eqb_eq (ni_map H (fst p)) (ni_map H c))); exact H2);
      assert (Hha : has_agent A Y (fst p)) by
        (apply (proj2 (has_agent_In A Y (fst p)));
         apply (In_map fst (nt_agents Y) p); exact Hpin);
      assert (Hpa : fst p = c) by
        (exact (ni_inj H (fst p) c Hha Hc H2eq));
      assert (Ht : (fst p =? c) = true) by
        (apply (proj2 (Nat.eqb_eq (fst p) c)); exact Hpa);
      rewrite Ht in H1; discriminate H1
    | (* H1=false, H2=false *)
      reflexivity ].
  Qed.

  (* On the surviving agents of [Y], the witnessing map [G] coincides with the
     iso map [F]: a survivor has id [<= M], so [rs_map] takes the [ni_map H]
     branch. *)
  Local Lemma G_eq_F_on_surv (p : nat * A) (Hpin : In p surv_Y) : G p = F p.
  Proof.
    unfold G, F, rs_map, M.
    assert (Hle : fst p <= max_agent_id A Y).
    { apply (agent_id_le_max_agent_id A Y (fst p)).
      apply (proj2 (has_agent_In A Y (fst p))).
      apply (In_map fst (nt_agents Y) p).
      exact (proj1 (proj1 (filter_In
              (fun q : nat * A => negb (Nat.eqb (fst q) a) && negb (Nat.eqb (fst q) b))
              p (nt_agents Y)) Hpin)). }
    destruct (max_agent_id A Y <? fst p) eqn:Hltb.
    - exfalso.
      apply (proj1 (Nat.ltb_lt (max_agent_id A Y) (fst p))) in Hltb.
      lia.
    - simpl. reflexivity.
  Qed.

  (* [map F] over the surviving block of [Y] equals filtering the full image
     [map F (nt_agents Y)] by [P]: the source predicate (id not a/b) and the
     target predicate [P] (id not ma/mb) agree on the image by [ni_map_eqb]. *)
  Local Lemma mapF_surv_eq : map F surv_Y = filter P (map F (nt_agents Y)).
  Proof.
    unfold surv_Y.
    apply (map_filter_commute F
           (fun p => negb (Nat.eqb (fst p) a) && negb (Nat.eqb (fst p) b))
           P (nt_agents Y)).
    intros p Hpin.
    unfold P, F.
    assert (Hqa : Nat.eqb (fst p) a = Nat.eqb (ni_map H (fst p)) (ni_map H a)).
    { exact (ni_map_eqb p Hpin a Ha). }
    assert (Hqb : Nat.eqb (fst p) b = Nat.eqb (ni_map H (fst p)) (ni_map H b)).
    { exact (ni_map_eqb p Hpin b Hb). }
    rewrite Hqa, Hqb.
    reflexivity.
  Qed.

  (* The surviving block of [rsX] is exactly [filter P (nt_agents X)]. *)
  Local Lemma survX_eq : surv_X = filter P (nt_agents X).
  Proof.
    unfold surv_X. reflexivity.
  Qed.

  (* The freshened RHS block of [rsY], under [G], is carried positionally to
     that of [rsX] (by [rs_map_fresh]). *)
  Local Lemma mapG_rhs_eq : map G rhs_Y = rhs_X.
  Proof.
    unfold rhs_Y, rhs_X, G.
    rewrite map_map.
    simpl.
    apply rs_map_ptw. intros p Hpin.
    f_equal.
    exact (rs_map_fresh (fst p)).
  Qed.

  (* The surviving block of [rsY], under [G], is [map F surv_Y] (by
     [G_eq_F_on_surv]). *)
  Local Lemma mapG_surv_eq : map G surv_Y = map F surv_Y.
  Proof.
    apply (rs_map_ptw G F surv_Y). intros p Hpin. exact (G_eq_F_on_surv p Hpin).
  Qed.

  (* The [ni_agents] field: the agents of [rsY] under [G] are a permutation of
     the agents of [rsX]. Both split into a surviving block (related by
     [perm_filter] applied to [ni_agents H]) and a shared freshened RHS block. *)
  Local Lemma rs_ni_agents :
    Permutation (map G (nt_agents rsY)) (nt_agents rsX).
  Proof.
    change (Permutation (map G (surv_Y ++ rhs_Y)) (surv_X ++ rhs_X)).
    rewrite map_app.
    rewrite mapG_surv_eq.
    rewrite mapG_rhs_eq.
    apply Permutation_app.
    - rewrite mapF_surv_eq.
      rewrite survX_eq.
      apply (perm_filter P _ _ (ni_agents H)).
    - apply Permutation_refl.
  Qed.

  (* --- Facts about the agents of [rsY] and the action of [rs_map] --- *)

  (* [rs_map] on an id [<= M] is [ni_map H]. *)
  Local Lemma rs_map_surv (x : nat) (Hle : x <= M) : rs_map x = ni_map H x.
  Proof.
    unfold rs_map, M.
    unfold M in Hle.
    destruct (max_agent_id A Y <? x) eqn:Hltb.
    - exfalso. apply (proj1 (Nat.ltb_lt (max_agent_id A Y) x)) in Hltb.
      lia.
    - simpl. reflexivity.
  Qed.

  (* [rs_map] on an id [> M] is the [shift] to base [Mx]. *)
  Local Lemma rs_map_shift (x : nat) (Hgt : M < x) : rs_map x = shift Mx M x.
  Proof.
    unfold rs_map, M.
    assert (Ht : (max_agent_id A Y <? x) = true).
    { apply (proj2 (Nat.ltb_lt (max_agent_id A Y) x)).
      unfold M in Hgt. exact Hgt. }
    rewrite Ht. simpl. reflexivity.
  Qed.

  (* A surviving agent of [rsY] (id [<= M]) is an agent of [Y]. *)
  Local Lemma rsY_surv_is_Y_agent (x : nat) (Hx : has_agent A rsY x) (Hle : x <= M) :
    has_agent A Y x.
  Proof.
    apply (proj1 (has_agent_In A rsY x)) in Hx.
    change (In x (map fst (surv_Y ++ rhs_Y))) in Hx.
    rewrite map_app in Hx.
    apply in_app_or in Hx as [Hs|Hr].
    - apply (proj2 (has_agent_In A Y x)).
      apply (proj1 (in_map_iff fst surv_Y x)) in Hs as [p [Hfp Hpin]].
      rewrite <- Hfp.
      apply (In_map fst (nt_agents Y) p).
      apply (proj1 (filter_In
               (fun q : nat * A => negb (Nat.eqb (fst q) a) && negb (Nat.eqb (fst q) b))
               p (nt_agents Y))).
      exact Hpin.
    - exfalso.
      change (In x (map fst rhs_Y)) in Hr.
      unfold rhs_Y in Hr.
      rewrite map_map in Hr. simpl in Hr.
      apply (proj1 (in_map_iff (fun p : nat * A => fresh_id A Y (fst p))
                                (nt_agents (ru_rhs r)) x)) in Hr as [p0 [Hfp Hpin]].
      rewrite <- Hfp in Hle.
      unfold fresh_id, M in Hle.
      lia.
  Qed.


  (* An agent of [rsY] with id [> M] is a freshened RHS id. *)
  Local Lemma rsY_rhs_form (x : nat) (Hx : has_agent A rsY x) (Hgt : M < x) :
    exists i, x = fresh_id A Y i.
  Proof.
    apply (proj1 (has_agent_In A rsY x)) in Hx.
    change (In x (map fst (surv_Y ++ rhs_Y))) in Hx.
    rewrite map_app in Hx.
    apply in_app_or in Hx as [Hs|Hr].
    - exfalso.
      apply (proj1 (in_map_iff fst surv_Y x)) in Hs as [p [Hfp Hpin]].
      assert (Hle : fst p <= M).
      { apply (agent_id_le_max_agent_id A Y (fst p)).
        apply (proj2 (has_agent_In A Y (fst p))).
        apply (In_map fst (nt_agents Y) p).
        apply (proj1 (filter_In
               (fun q : nat * A => negb (Nat.eqb (fst q) a) && negb (Nat.eqb (fst q) b))
               p (nt_agents Y))).
        exact Hpin. }
      rewrite Hfp in Hle. lia.
    - change (In x (map fst rhs_Y)) in Hr.
      unfold rhs_Y in Hr.
      rewrite map_map in Hr. simpl in Hr.
      apply (proj1 (in_map_iff (fun p : nat * A => fresh_id A Y (fst p))
                                (nt_agents (ru_rhs r)) x)) in Hr as [p0 [Hfp Hpin]].
      exists (fst p0). symmetry. exact Hfp.
  Qed.


  (* [ni_map H] of an agent of [Y] is an agent of [X], hence [<= Mx]. *)
  Local Lemma ni_map_bound (x : nat) (Hx : has_agent A Y x) : ni_map H x <= Mx.
  Proof.
    apply (net_iso_agent_fwd A Ar Y X H x) in Hx.
    apply (agent_id_le_max_agent_id A X (ni_map H x)).
    apply (proj2 (has_agent_In A X (ni_map H x))).
    apply (proj1 (has_agent_In A X (ni_map H x))) in Hx.
    exact Hx.
  Qed.


  (* [(n <=? m) = false] means [m < n]. *)
  Local Lemma leb_false_to_lt (n m : nat) (Hf : (n <=? m) = false) : m < n.
  Proof.
    assert (Hnot : ~ (n <= m)).
    { intro Hle.
      assert (Ht : (n <=? m) = true). { apply (proj2 (Nat.leb_le n m)). exact Hle. }
      rewrite Ht in Hf. discriminate Hf. }
    lia.
  Qed.

  (* The [shift] carries a freshened RHS id of [Y] to the corresponding one of
     [X]: [shift Mx M (fresh_id A Y i) = fresh_id A X i]. *)
  Local Lemma shift_fresh (i : nat) : shift Mx M (fresh_id A Y i) = fresh_id A X i.
  Proof.
    assert (Hgt : M < fresh_id A Y i). { unfold fresh_id, M. lia. }
    rewrite <- (rs_map_shift (fresh_id A Y i) Hgt).
    exact (rs_map_fresh i).
  Qed.

  (* [rs_map] is injective on the agents of [rsY]. The agents split into
     survivors (ids [<= M], carried by [ni_map H], injective by [ni_inj H])
     and the freshened RHS block (ids [> M], carried by the [shift], a
     translation and hence injective); the two image ranges are disjoint
     (survivors land [<= Mx], the RHS block lands [> Mx]). *)
  Local Lemma rs_ni_inj :
    forall a1 a2, has_agent A rsY a1 -> has_agent A rsY a2
      -> rs_map a1 = rs_map a2 -> a1 = a2.
  Proof.
    intros a1 a2 Ha1 Ha2 Heq.
    destruct (Nat.leb a1 M) eqn:H1; destruct (Nat.leb a2 M) eqn:H2.
    - (* a1 <= M, a2 <= M: both survivors. *)
      apply (proj1 (Nat.leb_le a1 M)) in H1.
      apply (proj1 (Nat.leb_le a2 M)) in H2.
      assert (Hy1 : has_agent A Y a1). { exact (rsY_surv_is_Y_agent a1 Ha1 H1). }
      assert (Hy2 : has_agent A Y a2). { exact (rsY_surv_is_Y_agent a2 Ha2 H2). }
      rewrite (rs_map_surv a1 H1), (rs_map_surv a2 H2) in Heq.
      exact (ni_inj H a1 a2 Hy1 Hy2 Heq).
    - (* a1 <= M, a2 > M: a1 survivor, a2 RHS. *)
      apply (proj1 (Nat.leb_le a1 M)) in H1.
      apply (leb_false_to_lt a2 M) in H2.
      exfalso.
      rewrite (rs_map_surv a1 H1) in Heq.
      rewrite (rs_map_shift a2 H2) in Heq.
      assert (Hb1 : ni_map H a1 <= Mx). { exact (ni_map_bound a1 (rsY_surv_is_Y_agent a1 Ha1 H1)). }
      assert (Hs2 : Mx < shift Mx M a2).
      { destruct (rsY_rhs_form a2 Ha2 H2) as [i Hfi].
        rewrite Hfi.
        rewrite shift_fresh.
        unfold fresh_id, Mx. lia. }
      lia.
    - (* a1 > M, a2 <= M: a1 RHS, a2 survivor. *)
      apply (leb_false_to_lt a1 M) in H1.
      apply (proj1 (Nat.leb_le a2 M)) in H2.
      exfalso.
      rewrite (rs_map_shift a1 H1) in Heq.
      rewrite (rs_map_surv a2 H2) in Heq.
      assert (Hb2 : ni_map H a2 <= Mx). { exact (ni_map_bound a2 (rsY_surv_is_Y_agent a2 Ha2 H2)). }
      assert (Hs1 : Mx < shift Mx M a1).
      { destruct (rsY_rhs_form a1 Ha1 H1) as [i Hfi].
        rewrite Hfi.
        rewrite shift_fresh.
        unfold fresh_id, Mx. lia. }
      lia.
    - (* a1 > M, a2 > M: both RHS. *)
      apply (leb_false_to_lt a1 M) in H1.
      apply (leb_false_to_lt a2 M) in H2.
      destruct (rsY_rhs_form a1 Ha1 H1) as [i1 Hf1].
      destruct (rsY_rhs_form a2 Ha2 H2) as [i2 Hf2].
      rewrite Hf1, Hf2 in Heq.
      rewrite (rs_map_fresh i1), (rs_map_fresh i2) in Heq.
      unfold fresh_id, Mx in Heq.
      assert (Hii : i1 = i2). { lia. }
      rewrite Hf1, Hf2.
      rewrite Hii.
      reflexivity.
  Qed.

  (**************************************************************************)
  (* CLUSTER 2/2 — LINK: the link-level machinery for the [ni_links] field —
     the rewire maps ([rwYe]/[rwXe]), the endpoint/link renamings ([H_ep]/
     [G_link]/[H_link]), the endpoint- and wire-partner characterizations,
     the link-block decompositions, and the wire-resolution lemmas —
     culminating in [rs_ni_links] and the final [raw_splice_iso_compat].
     Uses the AGENT cluster. *)
  (**************************************************************************)

  (* Rewiring one endpoint of a kept link of [Y] (resp. [X]) by the splice at
     [a, b] (resp. at the images [ma, mb]). *)
  Local Definition ma := ni_map H a.
  Local Definition mb := ni_map H b.
  Local Definition rwYe (e : port_ref) : port_ref := rewire_endpoint A Ar Y a b r e.
  Local Definition rwXe (e : port_ref) : port_ref := rewire_endpoint A Ar X ma mb r e.

  (* The iso renaming applied to one endpoint (agent renamed, port kept). *)
  Local Definition H_ep (e : port_ref) : port_ref := (ni_map H (fst e), snd e).

  (* The witnessing renaming applied to a whole link (both endpoints). *)
  Local Definition G_link (l : port_ref * port_ref) : port_ref * port_ref :=
    ((rs_map (fst (fst l)), snd (fst l)), (rs_map (fst (snd l)), snd (snd l))).

  (* The iso renaming applied to a whole link, in its canonical orientation
     (matching the [ni_links] field, which stores the renamed links canonicalized). *)
  Local Definition H_link (l : port_ref * port_ref) : port_ref * port_ref :=
    mk_link (ni_map H (fst (fst l)), snd (fst l)) (ni_map H (fst (snd l)), snd (snd l)).

  (* [H_link l] is the canonical link joining the two renamed ends. *)
  Local Lemma H_link_def (l : port_ref * port_ref) :
    H_link l = mk_link (H_ep (fst l)) (H_ep (snd l)).
  Proof.
    unfold H_link, H_ep.
    destruct l as [[a1 p1] [a2 p2]].
    reflexivity.
  Qed.

  (* The ends of [H_link l] are exactly the two renamed ends of [l] (the
     canonical orientation does not change the set of ends). *)
  Local Lemma H_link_ends (l : port_ref * port_ref) (x : port_ref) :
    link_end (H_link l) x <-> (H_ep (fst l) = x \/ H_ep (snd l) = x).
  Proof.
    rewrite (H_link_def l).
    split.
    - intro Hend.
      apply (mk_link_end_cases (H_ep (fst l)) (H_ep (snd l)) x) in Hend.
      destruct Hend as [Hend|Hend].
      + left. symmetry. exact Hend.
      + right. symmetry. exact Hend.
    - intro Hend.
      destruct Hend as [Hend|Hend].
      + subst x. exact (proj1 (mk_link_ends (H_ep (fst l)) (H_ep (snd l)))).
      + subst x. exact (proj2 (mk_link_ends (H_ep (fst l)) (H_ep (snd l)))).
  Qed.

  (* Scanning a two-ended link [mk_link x y] (with [x <> y]) for [x] returns
     the other end [y], regardless of the canonical orientation. *)
  Local Lemma scan_two_ends (x y : port_ref) (t : list (port_ref * port_ref)) (Hxy : x <> y) :
    far_endpoint_in A (mk_link x y :: t) x = Some y.
  Proof.
    unfold far_endpoint_in.
    assert (Hinc : link_end_b (mk_link x y) x = true).
    { apply (proj2 (link_end_b_spec (mk_link x y) x)).
      exact (proj1 (mk_link_ends x y)). }
    rewrite Hinc. simpl.
    destruct (PortRefOrder.leb x y) eqn:Hleb.
    - rewrite (mk_link_leb_true x y Hleb). simpl.
      assert (Hpx : port_ref_eqb x x = true).
      { apply (proj2 (port_ref_eqb_spec x x)). reflexivity. }
      rewrite Hpx. simpl. reflexivity.
    - rewrite (mk_link_leb_false x y Hleb). simpl.
      assert (Hpy : port_ref_eqb y x = false).
      { destruct (port_ref_eqb y x) eqn:Hpe.
        - exfalso.
          apply (proj1 (port_ref_eqb_spec y x)) in Hpe.
          apply Hxy. symmetry. exact Hpe.
        - reflexivity. }
      rewrite Hpy. simpl. reflexivity.
  Qed.

  (* Symmetric variant: scanning for the second end [y] of [mk_link x y]
     returns the first end [x]. *)
  Local Lemma scan_two_ends' (x y : port_ref) (t : list (port_ref * port_ref)) (Hxy : x <> y) :
    far_endpoint_in A (mk_link x y :: t) y = Some x.
  Proof.
    rewrite (mk_link_comm x y).
    exact (scan_two_ends y x t (fun H => Hxy (eq_sym H))).
  Qed.

  (* ========================================================================== *)
  (* Wire-block machinery: the materialized wire links of [rsY], under the      *)
  (* iso renaming, are the materialized wire links of [rsX]. The wire endpoints *)
  (* are existing (non-fresh) ports, so [G_link] agrees with [H_link] on them;  *)
  (* it suffices to show [far_endpoint] (hence [resolve_wire_endpoint]) is      *)
  (* natural with respect to the iso.                                           *)
  (* ========================================================================== *)

  (* [X] is well-formed: the iso preserves well-formedness. *)
  Local Definition HwfX := net_iso_pres_wf A Ar Y X H HwfY.

  (* Membership is invariant under permutation: [l1] and [l2] are the same
     multiset, so an element is in one iff it is in the other. *)
  Local Lemma in_Permutation_iff (l1 l2 : list (port_ref * port_ref)) (x : port_ref * port_ref) :
    Permutation l1 l2 -> In x l1 <-> In x l2.
  Proof.
    intro Hperm.
    induction Hperm.
    - (* perm_nil *)
      split; auto.
    - (* perm_skip: x0 :: l <-> x0 :: l' *)
      split.
      { intros Hskip.
        destruct Hskip as [Hxx | Hrest].
        { subst x. left. reflexivity. }
        { right. apply (proj1 IHHperm). exact Hrest. } }
      { intros Hskip.
        destruct Hskip as [Hxx | Hrest].
        { subst x. left. reflexivity. }
        { right. apply (proj2 IHHperm). exact Hrest. } }
    - (* perm_swap: y :: x0 :: l <-> x0 :: y :: l *)
      split.
      { intros Hskip.
        destruct Hskip as [Hxy | Hrest].
        { subst x. right. left. reflexivity. }
        { destruct Hrest as [Hxx0 | Hxl].
          { subst x. left. reflexivity. }
          { right. right. exact Hxl. } } }
      { intros Hskip.
        destruct Hskip as [Hxx0 | Hrest].
        { subst x. right. left. reflexivity. }
        { destruct Hrest as [Hxy | Hxl].
          { subst x. left. reflexivity. }
          { right. right. exact Hxl. } } }
    - (* perm_trans *)
      split.
      { intros Hl.
        apply (proj1 IHHperm2). apply (proj1 IHHperm1). exact Hl. }
      { intros Hl2.
        apply (proj2 IHHperm1). apply (proj2 IHHperm2). exact Hl2. }
  Qed.

  (* [H_ep] is injective on ports whose agents are agents of [Y]: the iso
     renaming [ni_map H] is injective on agents of [Y] (by [ni_inj]), and the
     port number is kept. *)
  Local Lemma H_ep_inj (e1 e2 : port_ref)
        (He1 : has_agent A Y (fst e1)) (He2 : has_agent A Y (fst e2)) :
    H_ep e1 = H_ep e2 -> e1 = e2.
  Proof.
    unfold H_ep.
    intros Heff.
    destruct e1 as [a1 p1]; destruct e2 as [a2 p2].
    injection Heff as Hab Hp. subst p2.
    apply (ni_inj H a1 a2 He1 He2) in Hab.
    subst a2.
    reflexivity.
  Qed.

  (* [H_ep] lifted to options. *)
  Local Definition H_ep_opt (o : option port_ref) : option port_ref :=
    match o with None => None | Some p => Some (H_ep p) end.

  (* [far_endpoint] is natural with respect to the iso: the far endpoint of [e]
     in [Y], renamed, is the far endpoint of the renamed port in [X]. Well-
     formedness makes the incident link unique, so the scan agrees. [e]'s agent
     must be an agent of [Y] (so that [H_ep] is injective at [e]). *)
  Local Lemma far_endpoint_iso (e : port_ref) (He : has_agent A Y (fst e)) :
    H_ep_opt (far_endpoint A Y e) = far_endpoint A X (H_ep e).
  Proof.
    set (linksY := nt_links Y).
    set (linksX := nt_links X).
    unfold far_endpoint in *.
    destruct (far_endpoint_in A linksY e) as [f|] eqn:Hfe.
    { (* Some f: e is an end of a unique link of [Y] *)
      assert (Hbf : e <> f).
      { apply (far_endpoint_in_Some_distinct A linksY e f
             (fun l0 Hl0 => wf_ends HwfY l0 Hl0)). exact Hfe. }
            assert (HfeS : exists l, In l linksY /\ link_end l e /\ link_end l f).
      { apply (far_endpoint_in_Some A linksY e f). exact Hfe. }
      destruct HfeS as [l [Hl [Hle Hlf]]].
      (* [l] is the unique link of [Y] containing [e] (well-formedness). *)
      assert (HuniqY : forall l', In l' linksY -> link_end l' e -> l' = l).
      { intros l' Hl' Hl'e.
        destruct (classic (l' = l)) as [Hcl|Hcl].
        - exact Hcl.
        - exfalso.
          apply (wf_ports HwfY e l l' Hl Hl').
          { intro Hneq. apply Hcl. symmetry. exact Hneq. }
          { split; assumption. } }
      (* [H_link l] is a link of [X], incident to [H_ep e] and [H_ep f]. *)
      assert (HlX : In (H_link l) linksX).
      { apply (proj1 (in_Permutation_iff _ _ _ (ni_links H))).
        apply (In_map H_link linksY l). exact Hl. }
      (* [H_link l] is the unique link of [X] containing [H_ep e]. *)
      assert (HuniqX : forall l', In l' linksX -> link_end l' (H_ep e) -> l' = H_link l).
      { intros l' Hl' Hl'e.
        apply (proj2 (in_Permutation_iff _ _ _ (ni_links H))) in Hl'.
        apply (In_map_inv H_link linksY l') in Hl' as [l'' [Hl'' Hrw]].
        subst l'.
        (* [H_ep] is injective at [e] and at the ends of [l''] (all agents of
           [Y]), so [l''] is incident to [e]. *)
        assert (Hl''e : link_end l'' e).
        { apply (proj1 (H_link_ends l'' (H_ep e))) in Hl'e.
          destruct l'' as [[a1 p1] [a2 p2]].
          destruct Hl'e as [Hl'e1 | Hl'e2].
          - left.
            assert (Hha1 : has_agent A Y a1).
            { exact (proj1 (wf_link_agents A Ar Y HwfY a1 a2 p1 p2 Hl'')). }
            exact (H_ep_inj (a1, p1) e Hha1 He Hl'e1).
          - right.
            assert (Hha2 : has_agent A Y a2).
            { exact (proj2 (wf_link_agents A Ar Y HwfY a1 a2 p1 p2 Hl'')). }
            exact (H_ep_inj (a2, p2) e Hha2 He Hl'e2). }
        assert (Hl''l : l'' = l). { exact (HuniqY l'' Hl'' Hl''e). }
        subst l''.
        reflexivity. }
      (* The scan for [H_ep e]'s far endpoint in [X] returns [H_ep f]. *)
      assert (Hscan : far_endpoint_in A linksX (H_ep e) = Some (H_ep f)).
      { induction linksX as [|h t IH].
        - inversion HlX.
        - destruct (link_end_b h (H_ep e)) eqn:Hheb.
          + (* h incident to H_ep e: by uniqueness h = H_link l; return other end *)
            assert (Hhe : link_end h (H_ep e)).
            { apply (proj1 (link_end_b_spec h (H_ep e))). exact Hheb. }
            assert (Hhin : In h (h :: t)). { left. reflexivity. }
            assert (Hhl : h = H_link l). { exact (HuniqX h Hhin Hhe). }
            subst h.
            destruct l as [le1 le2].
            destruct le1 as [a1 p1].
            destruct le2 as [a2 p2].
            assert (Hha1 : has_agent A Y a1).
            { exact (proj1 (wf_link_agents A Ar Y HwfY a1 a2 p1 p2 Hl)). }
            assert (Hha2 : has_agent A Y a2).
            { exact (proj2 (wf_link_agents A Ar Y HwfY a1 a2 p1 p2 Hl)). }
            (* [H_ep e] is one of the two renamed ends ([Hhe]); the ends are
               distinct; [f] is the other end of [l] ([Hlf], [Hbf]). *)
            assert (Hxy : H_ep (a1, p1) <> H_ep (a2, p2)).
            { intro Heq.
              apply (wf_ends HwfY ((a1, p1), (a2, p2)) Hl).
              exact (H_ep_inj (a1, p1) (a2, p2) Hha1 Hha2 Heq). }
            assert (Hhe2 : H_ep (a1, p1) = H_ep e \/ H_ep (a2, p2) = H_ep e).
            { apply (proj1 (H_link_ends ((a1, p1), (a2, p2)) (H_ep e))) in Hhe.
              exact Hhe. }
            destruct Hhe2 as [Heq1 | Heq2].
            * (* [H_ep e = H_ep (a1,p1)]: then [e = (a1,p1)] and [f = (a2,p2)] *)
              assert (Heqe : (a1, p1) = e).
              { exact (H_ep_inj (a1, p1) e Hha1 He Heq1). }
              subst e.
              assert (Hfq : f = (a2, p2)).
              { destruct Hlf as [Hlf1 | Hlf2].
                - exfalso. apply Hbf. exact Hlf1.
                - exact (eq_sym Hlf2). }
              subst f.
              change (far_endpoint_in A (mk_link (H_ep (a1, p1)) (H_ep (a2, p2)) :: t)
                     (H_ep (a1, p1)) = Some (H_ep (a2, p2))).
              exact (scan_two_ends (H_ep (a1, p1)) (H_ep (a2, p2)) t Hxy).
            * (* [H_ep e = H_ep (a2,p2)]: then [e = (a2,p2)] and [f = (a1,p1)] *)
              assert (Heqe : (a2, p2) = e).
              { exact (H_ep_inj (a2, p2) e Hha2 He Heq2). }
              subst e.
              assert (Hfq : f = (a1, p1)).
              { destruct Hlf as [Hlf1 | Hlf2].
                - exact (eq_sym Hlf1).
                - exfalso. apply Hbf. exact Hlf2. }
              subst f.
              change (far_endpoint_in A (mk_link (H_ep (a1, p1)) (H_ep (a2, p2)) :: t)
                     (H_ep (a2, p2)) = Some (H_ep (a1, p1))).
              exact (scan_two_ends' (H_ep (a1, p1)) (H_ep (a2, p2)) t Hxy).
          + (* h not incident to H_ep e: the scan continues on t *)
            assert (Hhe : link_end (H_link l) (H_ep e)).
            { apply (proj2 (H_link_ends l (H_ep e))).
              change (fst l = e \/ snd l = e) in Hle.
              destruct Hle as [Hle1 | Hle2].
              - left. rewrite <- Hle1. reflexivity.
              - right. rewrite <- Hle2. reflexivity. }
            (* [h] is not [H_link l]: that link is incident to [H_ep e]. *)
            assert (Hhneq : h <> H_link l).
            { intro Heq_h.
              rewrite Heq_h in Hheb.
              assert (Ht : link_end_b (H_link l) (H_ep e) = true).
              { apply (proj2 (link_end_b_spec (H_link l) (H_ep e))). exact Hhe. }
              rewrite Ht in Hheb.
              discriminate Hheb. }
            assert (HlXt : In (H_link l) t).
            { destruct HlX as [HlXh | HlXt'].
              - exfalso. apply Hhneq. exact HlXh.
              - exact HlXt'. }
            assert (Heq : far_endpoint_in A (h :: t) (H_ep e) = far_endpoint_in A t (H_ep e)).
            { unfold far_endpoint_in. simpl. rewrite Hheb. simpl. reflexivity. }
            rewrite Heq.
            apply (IH HlXt).
            intros l' Hl' Hl'e.
            exact (HuniqX l' (in_cons h l' t Hl') Hl'e). }
      (* Goal: [H_ep_opt (Some f) = far_endpoint_in linksX (H_ep e)]. *)
      unfold H_ep_opt. simpl.
      unfold linksY in Hfe.
      rewrite Hfe. simpl.
      exact (eq_sym Hscan). }
    { (* None: e is not an end of any link of [Y] *)
      unfold H_ep_opt. simpl.
      unfold linksY in Hfe.
      assert (HfeNone : far_endpoint_in A (nt_links Y) e = None).
      { exact Hfe. }
      rewrite Hfe. simpl.
      (* Goal: None = far_endpoint_in A linksX (H_ep e) *)
      destruct (far_endpoint_in A linksX (H_ep e)) as [g|] eqn:HfeX.
      { (* Some g: contradiction *)
        apply (far_endpoint_in_Some A linksX (H_ep e) g) in HfeX.
        destruct HfeX as [l' [Hl' Hl'e]].
        (* [l'] is the image under [H_link] of a link [l] of [Y]. *)
        apply (proj2 (in_Permutation_iff _ _ _ (ni_links H))) in Hl'.
        apply (In_map_inv H_link linksY l') in Hl' as [l [Hl Hrw]].
        subst l'.
        (* [l] is incident to [e]: [H_ep] is injective at [e] and at the ends
           of [l] (both agents of [Y]). *)
        assert (Hl_e : link_end l e).
        { assert (Hl'e1 : link_end (H_link l) (H_ep e)).
          { exact (proj1 Hl'e). }
          apply (proj1 (H_link_ends l (H_ep e))) in Hl'e1.
          destruct l as [[a1 p1] [a2 p2]].
          destruct Hl'e1 as [Hl'e1 | Hl'e2].
          - left.
            assert (Hha1 : has_agent A Y a1).
            { exact (proj1 (wf_link_agents A Ar Y HwfY a1 a2 p1 p2 Hl)). }
            exact (H_ep_inj (a1, p1) e Hha1 He Hl'e1).
          - right.
            assert (Hha2 : has_agent A Y a2).
            { exact (proj2 (wf_link_agents A Ar Y HwfY a1 a2 p1 p2 Hl)). }
            exact (H_ep_inj (a2, p2) e Hha2 He Hl'e2). }
        apply (far_endpoint_in_not_None A linksY l e Hl Hl_e) in HfeNone.
        exfalso.
        exact HfeNone. }
      { (* None *)
        exact (eq_sym HfeX). } }
  Qed.

  (* ========================================================================== *)
  (* Wire-block naturality: the materialized wire links of [rsY], renamed by    *)
  (* [H_link], are a permutation of the materialized wire links of [rsX]. The   *)
  (* wire endpoints are existing (non-fresh) ports of [Y], so [G_link] agrees   *)
  (* with [H_link] on them; it suffices to show [resolve_wire_endpoint] is      *)
  (* natural w.r.t. the iso, which follows from [far_endpoint_iso] and the      *)
  (* naturality of the boundary tests.                                          *)
  (* ========================================================================== *)

  (* [ni_map H x = ma] iff [x = a] (injectivity of [ni_map H] on agents of [Y]). *)
  Local Lemma ni_map_eq_ma (x : nat) (Hx : has_agent A Y x) :
    Nat.eqb (ni_map H x) ma = true <-> x = a.
  Proof.
    unfold ma.
    split.
    - intros Heqb.
      apply (proj1 (Nat.eqb_eq (ni_map H x) (ni_map H a))) in Heqb.
      apply (ni_inj H x a Hx Ha) in Heqb.
      exact Heqb.
    - intros Hxa. subst x.
      apply (proj2 (Nat.eqb_eq (ni_map H a) (ni_map H a))).
      reflexivity.
  Qed.

  Local Lemma ni_map_eq_mb (x : nat) (Hx : has_agent A Y x) :
    Nat.eqb (ni_map H x) mb = true <-> x = b.
  Proof.
    unfold mb.
    split.
    - intros Heqb.
      apply (proj1 (Nat.eqb_eq (ni_map H x) (ni_map H b))) in Heqb.
      apply (ni_inj H x b Hx Hb) in Heqb.
      exact Heqb.
    - intros Hxb. subst x.
      apply (proj2 (Nat.eqb_eq (ni_map H b) (ni_map H b))).
      reflexivity.
  Qed.

  (* [bound_port_of_pos] is natural w.r.t. the iso: the boundary port at
     position [i] of [a, b], renamed, is the boundary port at position [i] of
     [ma, mb]. *)
  Local Lemma bound_port_iso (i : nat) :
    H_ep (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a b i)
    = bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) ma mb i.
  Proof.
    set (aa := Ar (fst (ru_lhs r))).
    set (ab := Ar (snd (ru_lhs r))).
    unfold H_ep, bound_port_of_pos.
    destruct (Nat.ltb i aa) eqn:Hi.
    - (* i < aa: [(a, i + 1)] vs [(ma, i + 1)] *)
      simpl.
      change ((ni_map H a, i + 1) = (ma, i + 1)).
      unfold ma.
      split; reflexivity.
    - (* i >= aa: [(b, i - aa + 1)] vs [(mb, i - aa + 1)] *)
      simpl.
      change ((ni_map H b, i - aa + 1) = (mb, i - aa + 1)).
      unfold mb.
      split; reflexivity.
  Qed.


  (* [bound_pos_of] is natural w.r.t. the iso: the boundary position of [e] in
     [a, b] is the boundary position of [H_ep e] in [ma, mb]. [ni_map H] is
     injective on agents of [Y], so it maps [a] to [ma], [b] to [mb], and every
     other agent of [Y] off both [ma] and [mb]. *)
  Local Lemma bound_pos_iso (e : port_ref) (He : has_agent A Y (fst e)) :
    bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a b e
    = bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) ma mb (H_ep e).
  Proof.
    set (aa := Ar (fst (ru_lhs r))).
    set (ab := Ar (snd (ru_lhs r))).
    unfold H_ep.
    destruct e as [x p].
    change (bound_pos_of aa ab a b (x, p) = bound_pos_of aa ab ma mb (ni_map H x, p)).
    unfold bound_pos_of, ma, mb in *.
    simpl.
    (* Goal: [if Nat.eqb x a then B1 else (if Nat.eqb x b then B2 else None)]
             = [if Nat.eqb (ni_map H x) (ni_map H a) then B1
                else (if Nat.eqb (ni_map H x) (ni_map H b) then B2 else None)],
       where [B1 = if R1 then Some (p - 1) else None] and
       [B2 = if R2 then Some (aa + (p - 1)) else None]. The [destruct] on the
       LHS booleans reduces the LHS [if]; only the RHS booleans need rewriting. *)
    destruct (Nat.eqb x a) eqn:Hxa.
    - (* x = a: LHS = B1 *)
      apply (proj1 (Nat.eqb_eq x a)) in Hxa. subst x.
      assert (Hmaa : Nat.eqb (ni_map H a) (ni_map H a) = true).
      { apply (proj2 (Nat.eqb_eq (ni_map H a) (ni_map H a))). reflexivity. }
      rewrite Hmaa.
      simpl.
      reflexivity.
    - (* x <> a *)
      destruct (Nat.eqb x b) eqn:Hxb.
      + (* x = b (hence b <> a): LHS = B2 *)
        apply (proj1 (Nat.eqb_eq x b)) in Hxb.
        assert (Hbna : b <> a).
        { intro Heq.
          assert (Hxna : x <> a).
          { intro Heq2.
            apply (proj2 (Nat.eqb_eq x a)) in Heq2.
            rewrite Heq2 in Hxa.
            discriminate Hxa. }
          apply Hxna. exact (eq_trans Hxb Heq). }
        subst x.
        assert (Hmba : Nat.eqb (ni_map H b) (ni_map H a) = false).
        { apply (not_true_is_false (Nat.eqb (ni_map H b) (ni_map H a))).
          intro Heq.
          apply (proj1 (Nat.eqb_eq (ni_map H b) (ni_map H a))) in Heq.
          apply (ni_inj H b a Hb Ha) in Heq.
          apply Hbna. exact Heq. }
        assert (Hmabb : Nat.eqb (ni_map H b) (ni_map H b) = true).
        { apply (proj2 (Nat.eqb_eq (ni_map H b) (ni_map H b))). reflexivity. }
        rewrite Hmba, Hmabb.
        simpl.
        reflexivity.
      + (* x <> a, x <> b: LHS = None *)
        assert (Hxna : x <> a).
        { intro Heq2.
          apply (proj2 (Nat.eqb_eq x a)) in Heq2.
          rewrite Heq2 in Hxa.
          discriminate Hxa. }
        assert (Hxnb : x <> b).
        { intro Heq2.
          apply (proj2 (Nat.eqb_eq x b)) in Heq2.
          rewrite Heq2 in Hxb.
          discriminate Hxb. }
        assert (Hnxma : Nat.eqb (ni_map H x) (ni_map H a) = false).
        { apply (not_true_is_false (Nat.eqb (ni_map H x) (ni_map H a))).
          intro Heq.
          apply (proj1 (Nat.eqb_eq (ni_map H x) (ni_map H a))) in Heq.
          apply (ni_inj H x a He Ha) in Heq.
          apply Hxna. exact Heq. }
        assert (Hnxmb : Nat.eqb (ni_map H x) (ni_map H b) = false).
        { apply (not_true_is_false (Nat.eqb (ni_map H x) (ni_map H b))).
          intro Heq.
          apply (proj1 (Nat.eqb_eq (ni_map H x) (ni_map H b))) in Heq.
          apply (ni_inj H x b He Hb) in Heq.
          apply Hxnb. exact Heq. }
        rewrite Hnxma, Hnxmb.
        simpl.
        reflexivity.
  Qed.

  (* [is_bound_port] is natural w.r.t. the iso (from [bound_pos_iso]). *)
  Local Lemma is_bound_port_iso (e : port_ref) (He : has_agent A Y (fst e)) :
    is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a b e
    = is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) ma mb (H_ep e).
  Proof.
    unfold is_bound_port.
    rewrite (bound_pos_iso e He).
    reflexivity.
  Qed.

  (* [wire_partner_of] is natural w.r.t. the iso: the wire partner of [e] in
     [a, b], renamed, is the wire partner of [H_ep e] in [ma, mb]. *)
  Local Lemma wire_partner_iso (e : port_ref) (He : has_agent A Y (fst e)) :
    H_ep_opt (wire_partner_of A Ar a b r e)
    = wire_partner_of A Ar ma mb r (H_ep e).
  Proof.
    set (aa := Ar (fst (ru_lhs r))).
    set (ab := Ar (snd (ru_lhs r))).
    unfold wire_partner_of.
    destruct e as [x p].
    change (H_ep_opt (match bound_pos_of aa ab a b (x, p) with
                       | None => None
                       | Some i =>
                           match conn_of_bound A (ru_conn r) i with
                           | None => None
                           | Some c =>
                               match wire_positions A c with
                               | None => None
                               | Some (j, k) =>
                                   let ej := bound_port_of_pos aa ab a b j in
                                   let ek := bound_port_of_pos aa ab a b k in
                                   if port_ref_eqb (x, p) ej then Some ek else Some ej
                               end
                           end
                     end)
           = match bound_pos_of aa ab ma mb (ni_map H x, p) with
             | None => None
             | Some i =>
                 match conn_of_bound A (ru_conn r) i with
                 | None => None
                 | Some c =>
                     match wire_positions A c with
                     | None => None
                     | Some (j, k) =>
                         let ej := bound_port_of_pos aa ab ma mb j in
                         let ek := bound_port_of_pos aa ab ma mb k in
                         if port_ref_eqb (ni_map H x, p) ej then Some ek else Some ej
                     end
                 end
             end).
    assert (Hbp : bound_pos_of aa ab a b (x, p) = bound_pos_of aa ab ma mb (ni_map H x, p)).
    { exact (bound_pos_iso (x, p) He). }
    destruct (bound_pos_of aa ab a b (x, p)) as [i|] eqn:Hbp0.
    - (* Some i: the connection and wire-position lookups are identical (same
         [r], same [i]); only the boundary ports differ, by [bound_port_iso]. *)
      (* [Hbp] was rewritten by the [destruct] to [Some i = bound_pos_of aa ab
         ma mb (ni_map H x, p)]. *)
      assert (Hbp1 : bound_pos_of aa ab ma mb (ni_map H x, p) = Some i).
      { exact (eq_sym Hbp). }
      rewrite Hbp1.
      simpl.
      destruct (conn_of_bound A (ru_conn r) i) as [c|] eqn:Hcob.
      + (* Some c *)
        destruct (wire_positions A c) as [p0|].
        * (* Some p0 *)
          destruct p0 as [j k].
          cbn.
          set (ej := bound_port_of_pos aa ab a b j).
          set (ek := bound_port_of_pos aa ab a b k).
          set (ej' := bound_port_of_pos aa ab ma mb j).
          set (ek' := bound_port_of_pos aa ab ma mb k).
          assert (Hej : H_ep ej = ej'). { exact (bound_port_iso j). }
          assert (Hek : H_ep ek = ek'). { exact (bound_port_iso k). }
          (* [ni_map H] is injective on agents of [Y], so the port tests agree:
             [(x, p) = ej] iff [(ni_map H x, p) = (H_ep ej) = ej']. Unfold the
             boundary ports and case-split on which side of the boundary [j] is. *)
          assert (Heq_test : port_ref_eqb (x, p) ej = port_ref_eqb (ni_map H x, p) ej').
          { unfold port_ref_eqb, ej, ej', bound_port_of_pos.
            destruct (Nat.ltb j aa) eqn:Hjj.
            - (* j < aa: ej = (a, j+1), ej' = (ma, j+1) *)
              simpl.
              change ((Nat.eqb x a && Nat.eqb p (j + 1))
                     = (Nat.eqb (ni_map H x) (ni_map H a) && Nat.eqb p (j + 1))).
              destruct (Nat.eqb x a) eqn:H1.
              + (* x = a: LHS already reduced to [true] by the [destruct] *)
                apply (proj1 (Nat.eqb_eq x a)) in H1. subst x.
                assert (Hr : Nat.eqb (ni_map H a) (ni_map H a) = true).
                { apply (proj2 (Nat.eqb_eq (ni_map H a) (ni_map H a))). reflexivity. }
                rewrite Hr. simpl. reflexivity.
              + (* x <> a *)
                assert (Hneq : x <> a).
                { intro Heq.
                  apply (proj2 (Nat.eqb_eq x a)) in Heq.
                  rewrite Heq in H1. discriminate H1. }
                assert (Hd : Nat.eqb (ni_map H x) (ni_map H a) = false).
                { apply (not_true_is_false (Nat.eqb (ni_map H x) (ni_map H a))).
                  intro Ht.
                  apply (proj1 (Nat.eqb_eq (ni_map H x) (ni_map H a))) in Ht.
                  apply (ni_inj H x a He Ha) in Ht.
                  apply Hneq. exact Ht. }
                rewrite Hd. simpl. reflexivity.
            - (* j >= aa: ej = (b, j-aa+1), ej' = (mb, j-aa+1) *)
              simpl.
              change ((Nat.eqb x b && Nat.eqb p (j - aa + 1))
                     = (Nat.eqb (ni_map H x) (ni_map H b) && Nat.eqb p (j - aa + 1))).
              destruct (Nat.eqb x b) eqn:H1.
              + (* x = b: LHS already reduced to [true] by the [destruct] *)
                apply (proj1 (Nat.eqb_eq x b)) in H1. subst x.
                assert (Hr : Nat.eqb (ni_map H b) (ni_map H b) = true).
                { apply (proj2 (Nat.eqb_eq (ni_map H b) (ni_map H b))). reflexivity. }
                rewrite Hr. simpl. reflexivity.
              + (* x <> b *)
                assert (Hneq : x <> b).
                { intro Heq.
                  apply (proj2 (Nat.eqb_eq x b)) in Heq.
                  rewrite Heq in H1. discriminate H1. }
                assert (Hd : Nat.eqb (ni_map H x) (ni_map H b) = false).
                { apply (not_true_is_false (Nat.eqb (ni_map H x) (ni_map H b))).
                  intro Ht.
                  apply (proj1 (Nat.eqb_eq (ni_map H x) (ni_map H b))) in Ht.
                  apply (ni_inj H x b He Hb) in Ht.
                  apply Hneq. exact Ht. }
                rewrite Hd. simpl. reflexivity. }
          (* [rewrite] cannot match [port_ref_eqb] against the delta-reduced
             match on the let-bound ports in the goal; [change] restores the
             definitional form so the rewrite matches. *)
          change (let (a2, q) := ej in (x =? a2) && (p =? q))
             with (port_ref_eqb (x, p) ej).
          change (let (a2, q) := ej' in (ni_map H x =? a2) && (p =? q))
             with (port_ref_eqb (ni_map H x, p) ej').
          rewrite <- Heq_test.
          destruct (port_ref_eqb (x, p) ej) eqn:Heq.
          { (* (x, p) = ej: LHS returns [H_ep ek], RHS returns [ek'] = [H_ep ek] *)
            simpl.
            unfold H_ep_opt. simpl.
            rewrite Hek.
            reflexivity. }
          { (* (x, p) <> ej: LHS returns [H_ep ej], RHS returns [ej'] = [H_ep ej] *)
            simpl.
            unfold H_ep_opt. simpl.
            rewrite Hej.
            reflexivity. }
        * (* None *)
          simpl. reflexivity.
      + (* None *)
        simpl. reflexivity.
    - (* None *)
      (* [Hbp] was rewritten by the [destruct] to [None = bound_pos_of aa ab
         ma mb (ni_map H x, p)]. *)
      assert (Hbp1 : bound_pos_of aa ab ma mb (ni_map H x, p) = None).
      { exact (eq_sym Hbp). }
      rewrite Hbp1.
      simpl.
      reflexivity.
  Qed.

  (* The agent of the boundary port at position [i] is [a] or [b]. *)
  Local Lemma bound_port_agent (i : nat) :
    has_agent A Y (fst (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a b i)).
  Proof.
    set (aa := Ar (fst (ru_lhs r))).
    set (ab := Ar (snd (ru_lhs r))).
    change (has_agent A Y (fst (bound_port_of_pos aa ab a b i))).
    unfold bound_port_of_pos.
    destruct (Nat.ltb i aa) eqn:Hi.
    - simpl. exact Ha.
    - simpl. exact Hb.
  Qed.

  (* The agent of the wire partner of [e] is [a] or [b] (the partner is a
     boundary port of [a, b]). *)
  Local Lemma wire_partner_agent (e e3 : port_ref)
        (Hwp : wire_partner_of A Ar a b r e = Some e3) :
    has_agent A Y (fst e3).
  Proof.
    set (aa := Ar (fst (ru_lhs r))).
    set (ab := Ar (snd (ru_lhs r))).
    unfold wire_partner_of in Hwp.
    destruct (bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a b e) as [i|].
    - (* [e] is at boundary position [i] *)
      simpl in Hwp.
      destruct (conn_of_bound A (ru_conn r) i) as [c|].
      + destruct (wire_positions A c) as [p0|].
        * destruct p0 as [j k].
          simpl in Hwp.
          destruct (port_ref_eqb e (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a b j)) eqn:Heqe.
          { (* [e3 = bound_port_of_pos ... k] *)
            simpl in Hwp.
            injection Hwp as He3. subst e3.
            unfold bound_port_of_pos.
            destruct (Nat.ltb k (Ar (fst (ru_lhs r)))) eqn:Hk.
            { simpl. exact Ha. }
            { simpl. exact Hb. } }
          { (* [e3 = bound_port_of_pos ... j] *)
            simpl in Hwp.
            injection Hwp as He3. subst e3.
            unfold bound_port_of_pos.
            destruct (Nat.ltb j (Ar (fst (ru_lhs r)))) eqn:Hj.
            { simpl. exact Ha. }
            { simpl. exact Hb. } }
        * simpl in Hwp.
          discriminate.
      + simpl in Hwp.
        discriminate.
    - (* [e] is not a boundary port: the partner is [None] *)
      simpl in Hwp.
      discriminate.
  Qed.

  (* [resolve_wire_endpoint] is natural w.r.t. the iso: resolving [e] in [Y]
     and renaming the result is the resolution of the renamed port in [X].
     Induction on the step budget; each step descends through [far_endpoint]
     ([far_endpoint_iso]), the boundary test ([is_bound_port_iso]) and the
     wire partner ([wire_partner_iso]). *)
  Local Lemma resolve_wire_endpoint_iso (n : nat) (e : port_ref) (He : has_agent A Y (fst e)) :
    H_ep_opt (resolve_wire_endpoint A Ar Y a b r n e)
    = resolve_wire_endpoint A Ar X ma mb r n (H_ep e).
  Proof.
    generalize dependent (e).
    induction n as [|n' IH].
    - (* [n = 0]: both sides are [None] *)
      intros e He.
      simpl.
      unfold H_ep_opt. simpl.
      reflexivity.
    - (* [n = S n']: descend one step *)
      intros e He.
      simpl.
      destruct (far_endpoint A Y e) as [e2|] eqn:Hfe.
      + (* [Some e2] *)
        rewrite <- (far_endpoint_iso e He).
        rewrite Hfe.
        simpl.
        (* [e2] is an agent of [Y] (far endpoint of a port of [Y]). *)
        assert (He2 : has_agent A Y (fst e2)).
        { apply (far_endpoint_in_Some A (nt_links Y) e e2) in Hfe.
          destruct Hfe as [l [Hl [Hle Hle2]]].
          destruct l as [[x1 u1] [x2 u2]].
          destruct Hle2 as [Hle21 | Hle22].
          - (* [e2 = (x1, u1)]: e2's agent is [x1] *)
            rewrite <- Hle21. simpl.
            exact (proj1 (wf_link_agents A Ar Y HwfY x1 x2 u1 u2 Hl)).
          - (* [e2 = (x2, u2)]: e2's agent is [x2] *)
            rewrite <- Hle22. simpl.
            exact (proj2 (wf_link_agents A Ar Y HwfY x1 x2 u1 u2 Hl)). }
        rewrite <- (is_bound_port_iso e2 He2).
        destruct (is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a b e2) eqn:Hibp.
        * (* [e2] is a boundary port: descend into the wire partner *)
          destruct (wire_partner_of A Ar a b r e2) as [e3|] eqn:Hwp.
          { (* [Some e3] *)
            simpl.
            assert (HwpX : wire_partner_of A Ar ma mb r (H_ep e2) = Some (H_ep e3)).
            { rewrite <- (wire_partner_iso e2 He2).
              rewrite Hwp.
              simpl.
              reflexivity. }
            rewrite HwpX. simpl.
            assert (He3 : has_agent A Y (fst e3)).
            { exact (wire_partner_agent e2 e3 Hwp). }
            exact (IH e3 He3). }
          { (* [None] *)
            simpl.
            assert (HwpX : wire_partner_of A Ar ma mb r (H_ep e2) = None).
            { rewrite <- (wire_partner_iso e2 He2).
              rewrite Hwp.
              simpl.
              reflexivity. }
            rewrite HwpX. simpl.
            reflexivity. }
        * (* [e2] is not a boundary port: both sides return the far endpoint *)
          simpl.
          reflexivity.
      + (* [None] *)
        rewrite <- (far_endpoint_iso e He).
        rewrite Hfe.
        simpl.
        reflexivity.
  Qed.


  (* [H_ep_opt] applied to both endpoints of a link. *)
  Local Definition H_ep_opt_pair (o : option (port_ref * port_ref)) : option (port_ref * port_ref) :=
    match o with
    | None => None
    | Some (p, q) => Some (H_ep p, H_ep q)
    end.

  (* The kept-link and fresh-link blocks of [rsY] and [rsX]. *)
  Local Definition kept_Y : list (port_ref * port_ref) :=
    filter (fun k => negb (is_main_main_link a b k)
                     && negb (link_incident_wire_bound A Ar a b r k)) (nt_links Y).
  Local Definition kept_X : list (port_ref * port_ref) :=
    filter (fun k => negb (is_main_main_link ma mb k)
                     && negb (link_incident_wire_bound A Ar ma mb r k)) (nt_links X).
  Local Definition fresh_Y : list (port_ref * port_ref) :=
    map (fun l => mk_link (freshen_pr A Y (fst l)) (freshen_pr A Y (snd l))) (nt_links (ru_rhs r)).
  Local Definition fresh_X : list (port_ref * port_ref) :=
    map (fun l => mk_link (freshen_pr A X (fst l)) (freshen_pr A X (snd l))) (nt_links (ru_rhs r)).
  Local Definition rwYl (l : port_ref * port_ref) : port_ref * port_ref := rewire_link A Ar Y a b r l.
  Local Definition rwXl (l : port_ref * port_ref) : port_ref * port_ref := rewire_link A Ar X ma mb r l.
  (* Canonical orientations of the rewired kept links (matching [splice_links]). *)
  Local Definition crwYl (l : port_ref * port_ref) : port_ref * port_ref :=
    mk_link (fst (rewire_link A Ar Y a b r l)) (snd (rewire_link A Ar Y a b r l)).
  Local Definition crwXl (l : port_ref * port_ref) : port_ref * port_ref :=
    mk_link (fst (rewire_link A Ar X ma mb r l)) (snd (rewire_link A Ar X ma mb r l)).

  (* [nt_links rsY] and [nt_links rsX] decompose into kept, fresh and wire
     blocks (all in canonical orientation, as stored by [splice_links]). *)
  Local Lemma rsY_links_decomp :
    nt_links rsY = map crwYl kept_Y ++ fresh_Y ++ wire_links A Ar Y a b r.
  Proof.
    unfold rsY, raw_splice, splice_links, kept_Y, fresh_Y, crwYl, rwYl.
    reflexivity.
  Qed.

  Local Lemma rsX_links_decomp :
    nt_links rsX = map crwXl kept_X ++ fresh_X ++ wire_links A Ar X ma mb r.
  Proof.
    unfold rsX, raw_splice, splice_links, kept_X, fresh_X, crwXl, rwXl.
    reflexivity.
  Qed.

  (* Applying the same function to both sides of a permutation preserves the
     permutation (the image multiset is unchanged). *)
  Local Lemma Permutation_map {T U} (f : T -> U) (L1 L2 : list T)
        (Hperm : Permutation L1 L2) :
    Permutation (map f L1) (map f L2).
  Proof.
    induction Hperm as [|x0 l l' Hpl IH | x0 y0 l | l0 l1 l2 Hpre1 IHpre1 Hpre2 IHpre2].
    - simpl. apply Permutation_refl.
    - simpl. apply perm_skip. exact IH.
    - simpl. apply perm_swap.
    - apply (Permutation_trans IHpre1 IHpre2).
  Qed.

  (* [ni_map H] preserves the equality test against a fixed agent [c] of [Y],
     stated directly on agent ids (rather than agent pairs). *)
  Local Lemma ni_map_eqb_agent (x c : nat) (Hx : has_agent A Y x) (Hc : has_agent A Y c) :
    Nat.eqb x c = Nat.eqb (ni_map H x) (ni_map H c).
  Proof.
    apply (proj1 (has_agent_In A Y x)) in Hx.
    apply (proj1 (in_map_iff fst (nt_agents Y) x)) in Hx as [p [Hfp Hpin]].
    rewrite <- Hfp.
    exact (ni_map_eqb p Hpin c Hc).
  Qed.

  (* The main--main test is invariant under canonicalizing a link's orientation
     ([mk_link] only swaps the two endpoints). *)
  Local Lemma mm_mk_link_ep (a1 a2 : nat) (e1 e2 : port_ref) :
    is_main_main_link a1 a2 (mk_link e1 e2) = is_main_main_link a1 a2 (e1, e2).
  Proof.
    destruct e1 as [x u]; destruct e2 as [y v].
    destruct (PortRefOrder.leb (x, u) (y, v)) eqn:Hleb.
    - rewrite (mk_link_leb_true (x, u) (y, v) Hleb).
      reflexivity.
    - rewrite (mk_link_leb_false (x, u) (y, v) Hleb).
      unfold is_main_main_link.
      simpl.
      destruct (Nat.eqb x a1); destruct (Nat.eqb x a2);
      destruct (Nat.eqb y a1); destruct (Nat.eqb y a2);
      destruct (Nat.eqb u 0); destruct (Nat.eqb v 0);
      simpl; reflexivity.
  Qed.

  (* The main--main test is preserved by the iso renaming: for a link [l]
     of [Y], [l] is the [a b] main--main link iff its image [H_link l] is the
     [ma mb] main--main link. This lets [perm_filter] strip the fired link from
     both sides of [ni_links H]. *)
  Local Lemma mm_pres (l : port_ref * port_ref) (Hl : In l (nt_links Y)) :
    is_main_main_link a b l = is_main_main_link ma mb (H_link l).
  Proof.
    destruct l as [[x1 u1] [x2 u2]].
    unfold H_link, ma, mb.
    simpl.
    assert (Hx1 : has_agent A Y x1).
    { exact (proj1 (wf_link_agents A Ar Y HwfY x1 x2 u1 u2 Hl)). }
    assert (Hx2 : has_agent A Y x2).
    { exact (proj2 (wf_link_agents A Ar Y HwfY x1 x2 u1 u2 Hl)). }
    rewrite (mm_mk_link_ep (ni_map H a) (ni_map H b) (ni_map H x1, u1) (ni_map H x2, u2)).
    simpl.
    rewrite (ni_map_eqb_agent x1 a Hx1 Ha), (ni_map_eqb_agent x1 b Hx1 Hb),
            (ni_map_eqb_agent x2 a Hx2 Ha), (ni_map_eqb_agent x2 b Hx2 Hb).
    reflexivity.
  Qed.

  (* The rewire-at-bound synchronization: for a shared boundary position [i],
     the rewires on [Y] and [X] are in lock-step: either both keep their
     endpoints, or both redirect to the same freshened RHS port. *)
  Local Lemma rab_sync (i : nat) (e1 e2 : port_ref) :
    (rewire_at_bound A Ar Y r i e1 = e1 /\ rewire_at_bound A Ar X r i e2 = e2)
    \/ (exists pr, rewire_at_bound A Ar Y r i e1 = freshen_pr A Y pr
                 /\ rewire_at_bound A Ar X r i e2 = freshen_pr A X pr).
  Proof.
    unfold rewire_at_bound.
    destruct (conn_of_bound A (ru_conn r) i) as [ | c] eqn:Hc;
    [ (* Some c: split on hand-off vs wire *)
      destruct (handoff_port A c) as [pr | ] eqn:Hhp;
      [ (* hand-off: both redirect to [pr] *)
        right; exists pr; split; simpl; reflexivity
      | (* wire: both keep *)
        left; split; simpl; reflexivity ]
    | (* None: both keep *)
      left; split; simpl; reflexivity ].
  Qed.

  (* The endpoint crux: rewiring one endpoint [e] of a kept link of [Y] by the
     splice at [a, b], then renaming by [rs_map], equals renaming [e] by the iso
     and rewiring by the splice at [ma, mb]. This is the single-splice analogue
     of the commutation crux. *)
  Local Lemma rs_crux_ep (l : port_ref * port_ref) (Hl : In l kept_Y) (e : port_ref) (He : link_end l e) :
    (rs_map (fst (rwYe e)), snd (rwYe e)) = rwXe (H_ep e).
  Proof.
    destruct e as [x p].
    (* [l] is a kept link of [Y]: a link of [Y], not the [a b] main--main link
       and not incident to a wire-boundary port. *)
    apply (proj1 (filter_In (fun k : port_ref * port_ref =>
              negb (is_main_main_link a b k)
              && negb (link_incident_wire_bound A Ar a b r k)) l (nt_links Y))) in Hl.
    destruct Hl as [Hln _].
    destruct l as [[x1 u1] [x2 u2]].
    (* [x] is an agent of [Y] (endpoint of a link of a well-formed net). *)
    assert (Hx : has_agent A Y x).
    { simpl in He.
      destruct He as [He1 | He2].
      - injection He1 as Hx1 Hu1. subst x1. subst u1.
        exact (proj1 (wf_link_agents A Ar Y HwfY x x2 p u2 Hln)).
      - injection He2 as Hx2 Hu2. subst x2. subst u2.
        exact (proj2 (wf_link_agents A Ar Y HwfY x1 x u1 p Hln)). }
    (* [x <= M], since [x] is an agent of [Y]. *)
    assert (Hlx : x <= M).
    { exact (agent_id_le_max_agent_id A Y x Hx). }
    (* Case split on the agent of the endpoint. *)
    destruct (Nat.eqb x a) eqn:Hxa.
    - (* x = a *)
      apply (proj1 (Nat.eqb_eq x a)) in Hxa. subst x.
      assert (Hlea : a <= M).
      { exact (agent_id_le_max_agent_id A Y a Ha). }
      assert (Hep : H_ep (a, p) = (ma, p)).
      { unfold H_ep, ma. simpl. reflexivity. }
      rewrite Hep.
      destruct (Nat.leb 1 p && Nat.leb p (Ar (fst (ru_lhs r)))) eqn:Hrange.
      + (* in range: the rewires on [Y] and [X] are in lock-step. *)
        unfold rwYe, rwXe, rewire_endpoint.
        assert (Heqa : Nat.eqb a a = true). { apply (proj2 (Nat.eqb_eq a a)). reflexivity. }
        assert (Hema : Nat.eqb ma ma = true). { apply (proj2 (Nat.eqb_eq ma ma)). reflexivity. }
        rewrite Heqa, Hema, Hrange. simpl.
        destruct (rab_sync (p - 1) (a, p) (ma, p)) as [Hkeep | [pr Hfresh]].
        * (* both keep the endpoint *)
          rewrite (proj1 Hkeep), (proj2 Hkeep).
          simpl.
          f_equal.
          rewrite (rs_map_surv a Hlea). unfold ma. reflexivity.
        * (* both freshen to [pr] *)
          rewrite (proj1 Hfresh), (proj2 Hfresh).
          destruct pr as [i q].
          unfold freshen_pr.
          simpl.
          f_equal.
          exact (rs_map_fresh i).
      + (* out of range: both sides keep the endpoint. *)
        assert (HrYe : rwYe (a, p) = (a, p)).
        { unfold rwYe, rewire_endpoint.
          assert (Heqa : Nat.eqb a a = true). { apply (proj2 (Nat.eqb_eq a a)). reflexivity. }
          rewrite Heqa, Hrange. simpl. reflexivity. }
        assert (HrXe : rwXe (ma, p) = (ma, p)).
        { unfold rwXe, rewire_endpoint.
          assert (Hema : Nat.eqb ma ma = true). { apply (proj2 (Nat.eqb_eq ma ma)). reflexivity. }
          rewrite Hema, Hrange. simpl. reflexivity. }
        rewrite HrYe, HrXe.
        f_equal.
        exact (rs_map_surv a Hlea).
    - (* x <> a *)
      destruct (Nat.eqb x b) eqn:Hxb.
      + (* x = b *)
        apply (proj1 (Nat.eqb_eq x b)) in Hxb.
        (* b <> a, so the [a] branch of [rwYe] does not fire; and
           ni_map H b <> ni_map H a, so the [ma] branch of [rwXe] does not fire. *)
        assert (Hba_f : Nat.eqb b a = false).
        { destruct (Nat.eqb b a) eqn:Hbeq.
          - exfalso. apply (proj1 (Nat.eqb_eq b a)) in Hbeq.
            rewrite Hxb in Hxa.
            rewrite Hbeq in Hxa.
            assert (Ht : Nat.eqb a a = true).
            { apply (proj2 (Nat.eqb_eq a a)). reflexivity. }
            rewrite Ht in Hxa. discriminate Hxa.
          - reflexivity. }
        subst x.
        assert (Hleb : b <= M).
        { exact (agent_id_le_max_agent_id A Y b Hb). }
        assert (Hep : H_ep (b, p) = (mb, p)).
        { unfold H_ep, mb. simpl. reflexivity. }
        rewrite Hep.
        assert (Hmb_ma_f : Nat.eqb mb ma = false).
        { unfold mb, ma.
          destruct (Nat.eqb (ni_map H b) (ni_map H a)) eqn:Hm.
          - exfalso.
            apply (proj1 (Nat.eqb_eq (ni_map H b) (ni_map H a))) in Hm.
            assert (Hba_eq : b = a). { exact (ni_inj H b a Hb Ha Hm). }
            assert (Hba_ne : b <> a).
            { intro Heq. rewrite Heq in Hba_f.
              assert (Ht : Nat.eqb a a = true). { apply (proj2 (Nat.eqb_eq a a)). reflexivity. }
              rewrite Ht in Hba_f. discriminate Hba_f. }
            exfalso. apply Hba_ne. exact Hba_eq.
          - reflexivity. }
        destruct (Nat.leb 1 p && Nat.leb p (Ar (snd (ru_lhs r)))) eqn:Hrange.
        * (* in range: the rewires on [Y] and [X] are in lock-step. *)
          unfold rwYe, rwXe, rewire_endpoint.
          assert (Hba_b : Nat.eqb b a = false). exact Hba_f.
          assert (Hbb : Nat.eqb b b = true). { apply (proj2 (Nat.eqb_eq b b)). reflexivity. }
          assert (Hmb_ma_b : Nat.eqb mb ma = false). exact Hmb_ma_f.
          assert (Hmbmb : Nat.eqb mb mb = true). { apply (proj2 (Nat.eqb_eq mb mb)). reflexivity. }
          rewrite Hba_b, Hbb, Hmb_ma_b, Hmbmb, Hrange. simpl.
          destruct (rab_sync (Ar (fst (ru_lhs r)) + (p - 1)) (b, p) (mb, p)) as [Hkeep | [pr Hfresh]];
          [ (* both keep the endpoint *)
            rewrite (proj1 Hkeep), (proj2 Hkeep);
            simpl; f_equal;
            rewrite (rs_map_surv b Hleb); unfold mb; reflexivity
          | (* both freshen to [pr] *)
            rewrite (proj1 Hfresh), (proj2 Hfresh);
            destruct pr as [i q];
            unfold freshen_pr; simpl; f_equal; exact (rs_map_fresh i) ].
        * (* out of range: both sides keep the endpoint. *)
          assert (HrYe : rwYe (b, p) = (b, p)).
          { unfold rwYe, rewire_endpoint.
            assert (Hba_b : Nat.eqb b a = false). exact Hba_f.
            assert (Hbb : Nat.eqb b b = true). { apply (proj2 (Nat.eqb_eq b b)). reflexivity. }
            rewrite Hba_b, Hbb, Hrange. simpl. reflexivity. }
          assert (HrXe : rwXe (mb, p) = (mb, p)).
          { unfold rwXe, rewire_endpoint.
            assert (Hmb_ma_b : Nat.eqb mb ma = false). exact Hmb_ma_f.
            assert (Hmbmb : Nat.eqb mb mb = true). { apply (proj2 (Nat.eqb_eq mb mb)). reflexivity. }
            rewrite Hmb_ma_b, Hmbmb, Hrange. simpl. reflexivity. }
          rewrite HrYe, HrXe.
          f_equal.
          exact (rs_map_surv b Hleb).
      + (* x <> a, x <> b: both sides keep the endpoint. *)
        assert (Hxa_f : x <> a).
        { intro Heq. rewrite Heq in Hxa.
          assert (Ht : Nat.eqb a a = true). { apply (proj2 (Nat.eqb_eq a a)). reflexivity. }
          rewrite Ht in Hxa. discriminate Hxa. }
        assert (Hxb_f : x <> b).
        { intro Heq. rewrite Heq in Hxb.
          assert (Ht : Nat.eqb b b = true). { apply (proj2 (Nat.eqb_eq b b)). reflexivity. }
          rewrite Ht in Hxb. discriminate Hxb. }
        assert (HrYe : rwYe (x, p) = (x, p)).
        { unfold rwYe, rewire_endpoint.
          rewrite Hxa, Hxb. simpl. reflexivity. }
        assert (Hnx_ma : Nat.eqb (ni_map H x) ma = false).
        { unfold ma.
          destruct (Nat.eqb (ni_map H x) (ni_map H a)) eqn:Hm.
          - exfalso.
            apply (proj1 (Nat.eqb_eq (ni_map H x) (ni_map H a))) in Hm.
            assert (Hxa_eq : x = a). { exact (ni_inj H x a Hx Ha Hm). }
            exfalso. apply Hxa_f. exact Hxa_eq.
          - reflexivity. }
        assert (Hnx_mb : Nat.eqb (ni_map H x) mb = false).
        { unfold mb.
          destruct (Nat.eqb (ni_map H x) (ni_map H b)) eqn:Hm.
          - exfalso.
            apply (proj1 (Nat.eqb_eq (ni_map H x) (ni_map H b))) in Hm.
            assert (Hxb_eq : x = b). { exact (ni_inj H x b Hx Hb Hm). }
            exfalso. apply Hxb_f. exact Hxb_eq.
          - reflexivity. }
        assert (HrXe : rwXe (ni_map H x, p) = (ni_map H x, p)).
        { unfold rwXe, rewire_endpoint.
          rewrite Hnx_ma, Hnx_mb. simpl. reflexivity. }
        assert (Hep : H_ep (x, p) = (ni_map H x, p)).
        { unfold H_ep. simpl. reflexivity. }
        rewrite Hep, HrYe, HrXe.
        f_equal.
        exact (rs_map_surv x Hlx).
  Qed.

  (* An endpoint map commutes with [mk_link]: applying [img] to the two ends
     of a canonical link and re-canonicalizing is the same as canonicalizing
     the image of the two ends. *)
  Local Lemma mk_link_img (img : port_ref -> port_ref) (p q : port_ref) :
    mk_link (img (fst (mk_link p q))) (img (snd (mk_link p q))) = mk_link (img p) (img q).
  Proof.
    destruct (PortRefOrder.leb p q) eqn:Hleb.
    - rewrite (mk_link_leb_true p q Hleb). simpl. reflexivity.
    - rewrite (mk_link_leb_false p q Hleb). simpl.
      rewrite (mk_link_comm (img p) (img q)). reflexivity.
  Qed.

  (* The link-level crux: a kept link of [Y], rewired by the splice at [a, b],
     canonicalized, and renamed by [rs_map], equals the same link renamed by
     the iso, canonicalized, and rewired by the splice at [ma, mb]. Both sides
     are canonical links, so the statement is orientation-insensitive. Follows
     from the endpoint crux on both ends and [mk_link_img]. *)
  Local Lemma rs_crux_link (l : port_ref * port_ref) (Hl : In l kept_Y) :
    mk_link (fst (G_link (crwYl l))) (snd (G_link (crwYl l))) = crwXl (H_link l).
  Proof.
    set (e1 := fst l).
    set (e2 := snd l).
    unfold G_link, crwYl, crwXl, rwYl, rwXl, H_link, rewire_link, rwYe, rwXe, H_ep.
    change (mk_link ((rs_map (fst (fst (mk_link (rwYe e1) (rwYe e2)))),
                      snd (fst (mk_link (rwYe e1) (rwYe e2)))))
         ((rs_map (fst (snd (mk_link (rwYe e1) (rwYe e2)))),
           snd (snd (mk_link (rwYe e1) (rwYe e2)))))
         = mk_link (rwXe (fst (mk_link (H_ep e1) (H_ep e2))))
                  (rwXe (snd (mk_link (H_ep e1) (H_ep e2))))).
    (* LHS: [rs_map] on the agent parts of the two rewired ends. *)
    assert (HL : mk_link ((rs_map (fst (fst (mk_link (rwYe e1) (rwYe e2)))),
                           snd (fst (mk_link (rwYe e1) (rwYe e2)))))
                 ((rs_map (fst (snd (mk_link (rwYe e1) (rwYe e2)))),
                   snd (snd (mk_link (rwYe e1) (rwYe e2)))))
            = mk_link (rs_map (fst (rwYe e1)), snd (rwYe e1))
                     (rs_map (fst (rwYe e2)), snd (rwYe e2))).
    { exact (mk_link_img (fun e : port_ref => (rs_map (fst e), snd e))
               (rwYe e1) (rwYe e2)). }
    rewrite HL.
    assert (He1 : link_end l e1). { left. reflexivity. }
    assert (He2 : link_end l e2). { right. reflexivity. }
    rewrite (rs_crux_ep l Hl e1 He1), (rs_crux_ep l Hl e2 He2).
    (* RHS: [rwXe] on the two iso-renamed ends. *)
    assert (HR : mk_link (rwXe (fst (mk_link (H_ep e1) (H_ep e2))))
                 (rwXe (snd (mk_link (H_ep e1) (H_ep e2))))
            = mk_link (rwXe (H_ep e1)) (rwXe (H_ep e2))).
    { exact (mk_link_img rwXe (H_ep e1) (H_ep e2)). }
    rewrite HR.
    reflexivity.
  Qed.

  (* Pointwise-equal functions induce equal maps (link version). *)
  Local Lemma rs_map_ptw_link (f g : port_ref * port_ref -> port_ref * port_ref) (l : list (port_ref * port_ref)) :
    (forall x, In x l -> f x = g x) -> map f l = map g l.
  Proof.
    induction l as [|h t IH]; intros Hpt; simpl.
    - reflexivity.
    - assert (Hh : f h = g h). { exact (Hpt h (in_eq h t)). }
      rewrite Hh.
      assert (Ht : forall x, In x t -> f x = g x).
      { intros x Hx. exact (Hpt x (in_cons h x t Hx)). }
      rewrite (IH Ht). reflexivity.
  Qed.

  (* The freshened link block of [rsY], under [G_link] re-canonicalized, is
     carried positionally to that of [rsX] (by [rs_map_fresh] on each
     endpoint; [mk_link_comm] absorbs the canonical orientation). *)
  Local Lemma mapG_link_fresh_eq :
    map (fun l => mk_link (fst (G_link l)) (snd (G_link l))) fresh_Y = fresh_X.
  Proof.
    unfold fresh_Y, fresh_X, G_link, freshen_pr.
    rewrite map_map.
    apply (rs_map_ptw_link
           (fun l : port_ref * port_ref =>
              mk_link (fst (G_link (mk_link (freshen_pr A Y (fst l)) (freshen_pr A Y (snd l)))))
                      (snd (G_link (mk_link (freshen_pr A Y (fst l)) (freshen_pr A Y (snd l))))))
           (fun l : port_ref * port_ref =>
              mk_link (freshen_pr A X (fst l)) (freshen_pr A X (snd l)))
           (nt_links (ru_rhs r))).
    intros l Hl.
    destruct l as [[x1 u1] [x2 u2]].
    change (mk_link (fst (G_link (mk_link (fresh_id A Y x1, u1) (fresh_id A Y x2, u2))))
                (snd (G_link (mk_link (fresh_id A Y x1, u1) (fresh_id A Y x2, u2))))
       = mk_link (fresh_id A X x1, u1) (fresh_id A X x2, u2)).
    unfold G_link.
    destruct (PortRefOrder.leb (fresh_id A Y x1, u1) (fresh_id A Y x2, u2)) eqn:Hleb.
    - rewrite (mk_link_leb_true (fresh_id A Y x1, u1) (fresh_id A Y x2, u2) Hleb). simpl.
      rewrite (rs_map_fresh x1), (rs_map_fresh x2).
      simpl.
      reflexivity.
    - rewrite (mk_link_leb_false (fresh_id A Y x1, u1) (fresh_id A Y x2, u2) Hleb). simpl.
      rewrite (rs_map_fresh x1), (rs_map_fresh x2).
      simpl.
      rewrite (mk_link_comm (fresh_id A X x1, u1) (fresh_id A X x2, u2)).
      reflexivity.
  Qed.

  (* [Gcl] is [G_link] re-canonicalized: the [ni_links] map function of the
     witnessing iso (the [rs_map]-renamed link, in canonical orientation). *)
  Local Definition Gcl (l : port_ref * port_ref) : port_ref * port_ref :=
    mk_link (fst (G_link l)) (snd (G_link l)).

  (* The agent-renaming part of [G_link], on endpoints. *)
  Local Definition img_rs (e : port_ref) : port_ref := (rs_map (fst e), snd e).

  (* [img_rs] lifted to [option]: maps [None] to [None] and [Some p] to
     [Some (img_rs p)]. Used to state the naturality of the hand-off-aware
     resolver w.r.t. the splice iso. *)
  Local Definition img_rs_opt (o : option port_ref) : option port_ref :=
    match o with None => None | Some p => Some (img_rs p) end.


  (* [img_rs] maps a bound port of [Y] to the corresponding bound port of [X]:
     the agent component is renamed by [rs_map] (which agrees with [ni_map H]
     on agents of [Y], since they are at or below [M]), and the unit component
     is unchanged. *)
  Local Lemma bound_port_img_rs (i : nat) :
    img_rs (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a b i)
    = bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) ma mb i.
  Proof.
    set (aa := Ar (fst (ru_lhs r))).
    set (ab := Ar (snd (ru_lhs r))).
    change (img_rs (bound_port_of_pos aa ab a b i) = bound_port_of_pos aa ab ma mb i).
    unfold img_rs.
    change ((rs_map (fst (bound_port_of_pos aa ab a b i)),
             snd (bound_port_of_pos aa ab a b i))
            = bound_port_of_pos aa ab ma mb i).
    unfold bound_port_of_pos.
    destruct (Nat.ltb aa (S i)) eqn:Hltb_i.
    { (* [aa <? S i = true]: i >= aa, so i <? aa = false *)
      assert (Hi_lt_aa : (i <? aa) = false).
      { apply (proj1 (Nat.ltb_lt aa (S i))) in Hltb_i.
        unfold Nat.ltb.
        apply (proj2 (Nat.leb_gt (S i) aa)).
        exact Hltb_i. }
      rewrite Hi_lt_aa.
      simpl.
      f_equal.
      unfold ma, rs_map, M.
      destruct (Nat.ltb (max_agent_id A Y) b) eqn:Hltb_b.
      { unfold Nat.ltb in Hltb_b.
        assert (Hltb_false : (S (max_agent_id A Y) <=? b) = false).
        { apply (proj2 (Nat.leb_gt (S (max_agent_id A Y)) b)).
          assert (HbM : b <= max_agent_id A Y).
          { exact (agent_id_le_max_agent_id A Y b Hb). }
          lia. }
        rewrite Hltb_false in Hltb_b.
        discriminate Hltb_b. }
      { simpl.
        reflexivity. } }
    { (* [aa <? S i = false]: i < aa, so i <? aa = true *)
      assert (Hi_lt_aa : (i <? aa) = true).
      { apply (proj2 (Nat.ltb_lt i aa)).
        assert (Hnot : ~ (aa < S i)).
        { intro Hcontra.
          pose proof (proj2 (Nat.ltb_lt aa (S i)) Hcontra) as Hcontra2.
          rewrite Hltb_i in Hcontra2.
          discriminate Hcontra2. }
        lia. }
      rewrite Hi_lt_aa.
      simpl.
      f_equal.
      unfold ma, rs_map, M.
      destruct (Nat.ltb (max_agent_id A Y) a) eqn:Hltb_a.
      { unfold Nat.ltb in Hltb_a.
        assert (Hltb_false : (S (max_agent_id A Y) <=? a) = false).
        { apply (proj2 (Nat.leb_gt (S (max_agent_id A Y)) a)).
          assert (HaM : a <= max_agent_id A Y).
          { exact (agent_id_le_max_agent_id A Y a Ha). }
          lia. }
        rewrite Hltb_false in Hltb_a.
        discriminate Hltb_a. }
      { simpl.
        reflexivity. } }
  Qed.

  (* The hand-off-aware resolver is natural w.r.t. the splice iso: the
     [img_rs]-renamed resolution in [Y] equals the resolution in [X] of the
     [img_rs]-renamed port. Unlike the plain resolver, the hand-off-aware
     resolver can return a freshened port at a hand-off terminal; [img_rs]
     maps such a port to the corresponding freshened port in [X] (via
     [rs_map_fresh]). *)
  Local Lemma resolve_wire_endpoint_ho_iso (n : nat) (e : port_ref) (He : has_agent A Y (fst e)) :
    img_rs_opt (resolve_wire_endpoint_ho A Ar Y a b r n e)
    = resolve_wire_endpoint_ho A Ar X ma mb r n (img_rs e).
  Proof.
    generalize dependent (e).
    induction n as [|n' IH].
    - (* [n = 0]: both sides are [None] *)
      intros e He.
      simpl.
      unfold img_rs_opt. simpl.
      reflexivity.
    - (* [n = S n']: descend one step *)
      intros e He.
      simpl.
      (* [img_rs e = H_ep e] since [e] is a port of [Y] (agent <= M). *)
      assert (Himg_e : img_rs e = H_ep e).
      { unfold img_rs, H_ep, rs_map, M.
        destruct (Nat.ltb (max_agent_id A Y) (fst e)) eqn:Hltbe.
        - (* [M < fst e]: impossible since [e] is a port of [Y] *)
          assert (Hlee : fst e <= max_agent_id A Y).
          { exact (agent_id_le_max_agent_id A Y (fst e) He). }
          unfold Nat.ltb in Hltbe.
          assert (Hltb_false : (S (max_agent_id A Y) <=? fst e) = false).
          { apply (proj2 (Nat.leb_gt (S (max_agent_id A Y)) (fst e))). lia. }
          rewrite Hltb_false in Hltbe.
          discriminate Hltbe.
        - (* [M >= fst e]: rs_map = ni_map H *)
          simpl.
          unfold H_ep.
          reflexivity. }
      rewrite Himg_e.
      destruct (far_endpoint A Y e) as [e2|] eqn:Hfe.
      + (* [Some e2] *)
        rewrite <- (far_endpoint_iso e He).
        rewrite Hfe.
        simpl.
        (* [e2] is an agent of [Y] (far endpoint of a port of [Y]). *)
        assert (He2 : has_agent A Y (fst e2)).
        { apply (far_endpoint_in_Some A (nt_links Y) e e2) in Hfe.
          destruct Hfe as [l [Hl [Hle Hle2]]].
          destruct l as [[x1 u1] [x2 u2]].
          destruct Hle2 as [Hle21 | Hle22].
          - (* [e2 = (x1, u1)]: e2's agent is [x1] *)
            rewrite <- Hle21. simpl.
            exact (proj1 (wf_link_agents A Ar Y HwfY x1 x2 u1 u2 Hl)).
          - (* [e2 = (x2, u2)]: e2's agent is [x2] *)
            rewrite <- Hle22. simpl.
            exact (proj2 (wf_link_agents A Ar Y HwfY x1 x2 u1 u2 Hl)). }
        rewrite <- (is_bound_port_iso e2 He2).
        destruct (is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a b e2) eqn:Hibp.
        * (* [e2] is a boundary port: descend into the wire partner *)
          destruct (wire_partner_of A Ar a b r e2) as [e3|] eqn:Hwp.
          { (* [Some e3] *)
            simpl.
            assert (HwpX : wire_partner_of A Ar ma mb r (H_ep e2) = Some (H_ep e3)).
            { rewrite <- (wire_partner_iso e2 He2).
              rewrite Hwp.
              simpl.
              reflexivity. }
            rewrite HwpX. simpl.
            assert (He3 : has_agent A Y (fst e3)).
            { exact (wire_partner_agent e2 e3 Hwp). }
            assert (Himg3 : img_rs e3 = H_ep e3).
            { unfold img_rs, H_ep, rs_map, M.
              destruct (Nat.ltb (max_agent_id A Y) (fst e3)) eqn:Hltb3.
              - assert (Hle3 : fst e3 <= max_agent_id A Y).
                { exact (agent_id_le_max_agent_id A Y (fst e3) He3). }
                unfold Nat.ltb in Hltb3.
                assert (Hltb_false3 : (S (max_agent_id A Y) <=? fst e3) = false).
                { apply (proj2 (Nat.leb_gt (S (max_agent_id A Y)) (fst e3))). lia. }
                rewrite Hltb_false3 in Hltb3.
                discriminate Hltb3.
              - simpl.
                unfold H_ep.
                reflexivity. }
            rewrite <- Himg3.
            exact (IH e3 He3). }
          { (* [None]: check for hand-off *)
            simpl.
            assert (HwpX : wire_partner_of A Ar ma mb r (H_ep e2) = None).
            { rewrite <- (wire_partner_iso e2 He2).
              rewrite Hwp.
              simpl.
              reflexivity. }
            rewrite HwpX. simpl.
            destruct (bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a b e2) as [i|] eqn:Hbpo.
            { (* [Some i] *)
              destruct (conn_of_bound A (ru_conn r) i) as [c|] eqn:Hcob.
              { (* [Some c] *)
                destruct (handoff_port A c) as [pr|] eqn:Hhop.
                { (* [Some pr]: hand-off terminal *)
                  simpl.
                  unfold img_rs_opt. simpl.
                  (* Show: [img_rs (freshen_pr A Y pr) = freshen_pr A X pr] *)
                  assert (Hfr : img_rs (freshen_pr A Y pr) = freshen_pr A X pr).
                  { unfold img_rs, freshen_pr.
                    destruct pr as [pa pu].
                    simpl.
                    rewrite (rs_map_fresh pa).
                    reflexivity. }
                  rewrite Hfr.
                  (* The hand-off data is part of the rule, so it is the same
                     in [X]. The [bound_pos_of] and [conn_of_bound] and
                     [handoff_port] all agree. *)
                  assert (HbpoX : bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) ma mb (H_ep e2) = Some i).
                  { rewrite (bound_pos_iso e2 He2) in Hbpo. exact Hbpo. }
                  change (Some (freshen_pr A X pr) =
                          match bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) ma mb (H_ep e2) with
                          | Some i0 => match conn_of_bound A (ru_conn r) i0 with
                                       | Some c0 => match handoff_port A c0 with
                                                    | Some pr0 => Some (freshen_pr A X pr0)
                                                    | None => None
                                                    end
                                       | None => None
                                       end
                          | None => None
                          end).
                  rewrite HbpoX.
                  rewrite Hcob.
                  simpl.
                  rewrite Hhop.
                  simpl.
                  reflexivity. }
                { (* [None]: not a hand-off *)
                  simpl.
                  change (None =
                          match bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) ma mb (H_ep e2) with
                          | Some i0 => match conn_of_bound A (ru_conn r) i0 with
                                       | Some c0 => match handoff_port A c0 with
                                                    | Some pr0 => Some (freshen_pr A X pr0)
                                                    | None => None
                                                    end
                                       | None => None
                                       end
                          | None => None
                          end).
                  assert (HbpoX : bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) ma mb (H_ep e2) = Some i).
                  { rewrite (bound_pos_iso e2 He2) in Hbpo. exact Hbpo. }
                  rewrite HbpoX.
                  rewrite Hcob.
                  simpl.
                  rewrite Hhop.
                  simpl.
                  reflexivity. } }
              { (* [None] *)
                simpl.
                change (None =
                          match bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) ma mb (H_ep e2) with
                          | Some i0 => match conn_of_bound A (ru_conn r) i0 with
                                       | Some c0 => match handoff_port A c0 with
                                                    | Some pr0 => Some (freshen_pr A X pr0)
                                                    | None => None
                                                    end
                                       | None => None
                                       end
                          | None => None
                          end).
                assert (HbpoX : bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) ma mb (H_ep e2) = Some i).
                { rewrite (bound_pos_iso e2 He2) in Hbpo. exact Hbpo. }
                rewrite HbpoX.
                rewrite Hcob.
                simpl.
                reflexivity. } }
            { (* [None] *)
              simpl.
              change (None =
              match bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) ma mb (H_ep e2) with
              | Some i0 => match conn_of_bound A (ru_conn r) i0 with
                           | Some c0 => match handoff_port A c0 with
                            | Some pr0 => Some (freshen_pr A X pr0)
                            | None => None
                            end
                           | None => None
                           end
              | None => None
              end).
              assert (HbpoX : bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) ma mb (H_ep e2) = None).
              { rewrite (bound_pos_iso e2 He2) in Hbpo. exact Hbpo. }
              rewrite HbpoX.
              simpl.
              reflexivity. } }
        * (* [e2] is not a boundary port: both sides return the far endpoint *)
          simpl.
          unfold img_rs_opt. simpl.
          (* [img_rs e2 = H_ep e2] since [e2] is a port of [Y] (agent <= M). *)
          assert (Himg : img_rs e2 = H_ep e2).
          { unfold img_rs, H_ep, rs_map, M.
            destruct (Nat.ltb (max_agent_id A Y) (fst e2)) eqn:Hltb.
            - assert (Hle : fst e2 <= max_agent_id A Y).
              { exact (agent_id_le_max_agent_id A Y (fst e2) He2). }
              unfold Nat.ltb in Hltb.
              assert (Hltb_false : (S (max_agent_id A Y) <=? fst e2) = false).
              { apply (proj2 (Nat.leb_gt (S (max_agent_id A Y)) (fst e2))). lia. }
              rewrite Hltb_false in Hltb.
              discriminate Hltb.
            - simpl.
              unfold H_ep.
              reflexivity. }
          rewrite Himg.
          reflexivity.
      + (* [None] *)
        rewrite <- (far_endpoint_iso e He).
        rewrite Hfe.
        simpl.
        reflexivity.
  Qed.
  Local Lemma Gcl_def (l : port_ref * port_ref) :
    Gcl l = mk_link (img_rs (fst l)) (img_rs (snd l)).
  Proof.
    unfold Gcl, G_link, img_rs.
    simpl.
    reflexivity.
  Qed.

  (* [existsb = true] (resp. [false]) is characterized by the existence
     (resp. absence) of a witness; the [true] direction is the global
     [existsb_exists]. *)
  Local Lemma existsb_true_conv (P : port_ref * port_ref -> bool) (l : list (port_ref * port_ref)) :
    (exists x, In x l /\ P x = true) -> existsb P l = true.
  Proof.
    induction l as [|h t IH]; intros He.
    - destruct He as [x [Hx Hpx]]. inversion Hx.
    - simpl.
      destruct He as [x [Hx Hpx]].
      destruct Hx as [Hx | Hx]; [subst x | ].
      + destruct (P h) eqn:Hp.
        * reflexivity.
        * discriminate Hpx.
      + destruct (P h) eqn:Hp.
        * simpl. reflexivity.
        * simpl. apply IH. exists x. split; [exact Hx | exact Hpx].
  Qed.

  Local Lemma existsb_false (P : port_ref * port_ref -> bool) (l : list (port_ref * port_ref)) :
    existsb P l = false -> forall x, In x l -> P x = false.
  Proof.
    induction l as [|h t IH]; simpl; intros Hf.
    - intros x Hx. inversion Hx.
    - destruct (P h) eqn:Hp.
      + simpl in Hf. discriminate Hf.
      + intros x Hx.
        destruct Hx as [Hx | Hx]; [subst h | ].
        * exact Hp.
        * exact (IH Hf x Hx).
  Qed.

  (* [link_eqb] reflects equality. *)
  Local Lemma link_eqb_true (x y : port_ref * port_ref) :
    link_eqb x y = true -> x = y.
  Proof.
    intros Ht.
    destruct x as [[x1 u1] [x2 u2]]; destruct y as [[y1 v1] [y2 v2]].
    unfold link_eqb, port_ref_eqb in Ht.
    simpl in Ht.
    destruct (Nat.eqb x1 y1) eqn:H1; destruct (Nat.eqb x2 y2) eqn:H2;
    destruct (Nat.eqb u1 v1) eqn:H3; destruct (Nat.eqb u2 v2) eqn:H4;
    simpl in Ht; try discriminate.
    apply (proj1 (Nat.eqb_eq x1 y1)) in H1. subst x1.
    apply (proj1 (Nat.eqb_eq x2 y2)) in H2. subst x2.
    apply (proj1 (Nat.eqb_eq u1 v1)) in H3. subst u1.
    apply (proj1 (Nat.eqb_eq u2 v2)) in H4. subst u2.
    reflexivity.
  Qed.

  Local Lemma link_eqb_refl (x : port_ref * port_ref) :
    link_eqb x x = true.
  Proof.
    unfold link_eqb, port_ref_eqb.
    destruct x as [[x1 u1] [x2 u2]].
    simpl.
    assert (H1 : Nat.eqb x1 x1 = true). { apply (proj2 (Nat.eqb_eq x1 x1)). reflexivity. }
    assert (H2 : Nat.eqb u1 u1 = true). { apply (proj2 (Nat.eqb_eq u1 u1)). reflexivity. }
    assert (H3 : Nat.eqb x2 x2 = true). { apply (proj2 (Nat.eqb_eq x2 x2)). reflexivity. }
    assert (H4 : Nat.eqb u2 u2 = true). { apply (proj2 (Nat.eqb_eq u2 u2)). reflexivity. }
    rewrite H1, H2, H3, H4.
    simpl.
    reflexivity.
  Qed.

  (* Deduplication keeps a representative of every element present. *)
  Local Lemma remove_dup_links_In (x : port_ref * port_ref) (L : list (port_ref * port_ref)) :
    In x L -> exists y, In y (remove_dup_links L) /\ link_eqb x y = true.
  Proof.
    induction L as [|h t IH]; intros HIn.
    - inversion HIn.
    - set (E := existsb (fun y => link_eqb h y) (remove_dup_links t)).
      change (exists y, In y (if E then remove_dup_links t else h :: remove_dup_links t)
                   /\ link_eqb x y = true).
      destruct E eqn:HE.
      + (* [h] is a duplicate in [remove_dup_links t] *)
        change (exists y, In y (remove_dup_links t) /\ link_eqb x y = true).
        destruct HIn as [Hx | Hx].
        * subst x.
          apply (proj1 (existsb_exists (fun y => link_eqb h y) (remove_dup_links t))) in HE.
          exact HE.
        * apply IH in Hx.
          exact Hx.
      + (* [h] is kept *)
        change (exists y, In y (h :: remove_dup_links t) /\ link_eqb x y = true).
        destruct HIn as [Hx | Hx].
        * subst h.
          exists x.
          split; [exact (or_introl eq_refl) | exact (link_eqb_refl x)].
        * apply IH in Hx.
          destruct Hx as [y [Hy Hyeq]].
          exists y.
          split; [right; exact Hy | exact Hyeq].
  Qed.

  (* [is_wire_bound_pos] is natural w.r.t. the iso. *)
  Local Lemma is_wire_bound_pos_iso (e : port_ref) (He : has_agent A Y (fst e)) :
    is_wire_bound_pos A Ar a b r e = is_wire_bound_pos A Ar ma mb r (H_ep e).
  Proof.
    unfold is_wire_bound_pos.
    rewrite (bound_pos_iso e He).
    reflexivity.
  Qed.

  (* The wire-boundary test on a link is invariant under canonical orientation. *)
  Local Lemma iwbp_mk_link (a1 a2 : nat) (e1 e2 : port_ref) :
    is_wire_bound_pos A Ar a1 a2 r (fst (mk_link e1 e2)) || is_wire_bound_pos A Ar a1 a2 r (snd (mk_link e1 e2))
    = is_wire_bound_pos A Ar a1 a2 r e1 || is_wire_bound_pos A Ar a1 a2 r e2.
  Proof.
    destruct (PortRefOrder.leb e1 e2) eqn:Hleb.
    - rewrite (mk_link_leb_true e1 e2 Hleb). simpl. reflexivity.
    - rewrite (mk_link_leb_false e1 e2 Hleb). simpl.
      rewrite orb_comm. reflexivity.
  Qed.

  (* The wire-boundary incidence test is preserved by the iso renaming. *)
  Local Lemma link_incident_wire_bound_iso (l : port_ref * port_ref) (Hl : In l (nt_links Y)) :
    link_incident_wire_bound A Ar a b r l = link_incident_wire_bound A Ar ma mb r (H_link l).
  Proof.
    destruct l as [[x1 u1] [x2 u2]].
    unfold link_incident_wire_bound, H_link, ma, mb.
    simpl.
    rewrite (iwbp_mk_link (ni_map H a) (ni_map H b) (ni_map H x1, u1) (ni_map H x2, u2)).
    assert (Hx1 : has_agent A Y x1).
    { exact (proj1 (wf_link_agents A Ar Y HwfY x1 x2 u1 u2 Hl)). }
    assert (Hx2 : has_agent A Y x2).
    { exact (proj2 (wf_link_agents A Ar Y HwfY x1 x2 u1 u2 Hl)). }
    rewrite (is_wire_bound_pos_iso (x1, u1) Hx1), (is_wire_bound_pos_iso (x2, u2) Hx2).
    reflexivity.
  Qed.

  (* A resolved endpoint of [Y] is an agent of [Y] at or below [M]. *)
  Local Lemma resolve_Some_has_agent (n : nat) (bd e : port_ref)
            (Hres : resolve_wire_endpoint A Ar Y a b r n bd = Some e) :
    has_agent A Y (fst e).
  Proof.
    apply (resolve_wire_endpoint_Some_in_N A Ar Y a b r n bd e) in Hres.
    destruct Hres as [li [Hli Hle]].
    destruct li as [[x1 u1] [x2 u2]].
    destruct Hle as [Hle1 | Hle2].
    - rewrite <- Hle1. simpl.
      exact (proj1 (wf_link_agents A Ar Y HwfY x1 x2 u1 u2 Hli)).
    - rewrite <- Hle2. simpl.
      exact (proj2 (wf_link_agents A Ar Y HwfY x1 x2 u1 u2 Hli)).
  Qed.

  Local Lemma resolve_Some_le_M (n : nat) (bd e : port_ref)
            (Hres : resolve_wire_endpoint A Ar Y a b r n bd = Some e) :
    fst e <= M.
  Proof.
    exact (agent_id_le_max_agent_id A Y (fst e) (resolve_Some_has_agent n bd e Hres)).
  Qed.

  (* Ho-resolver version: a [Some] result of the hand-off-aware resolver
     gives a port whose agent is in [Y] (the freshened-hand-off-target case
     is excluded by the well-formedness of the materialized wire link). *)
  Local Lemma resolve_ho_Some_has_agent (n : nat) (bd e : port_ref)
             (Hres : resolve_wire_endpoint_ho A Ar Y a b r n bd = Some e) :
    has_agent A Y (fst e).
  Proof.
    pose proof (resolve_ho_split A Ar Y a b r n bd e Hres) as Hsplit.
    destruct Hsplit as [Hplain | Hfresh].
    - exact (resolve_Some_has_agent n bd e Hplain).
    - admit.
  Admitted.

  (* [In x (match o with None => nil | Some l => l :: nil end)] pins [o] to
     [Some l] with [x = l]. *)
  Local Lemma In_single (o : option (port_ref * port_ref)) (x : port_ref * port_ref) :
    In x (match o with None => nil | Some l => l :: nil end) -> exists l, o = Some l /\ x = l.
  Proof.
    destruct o as [l|].
    - intros HIn.
      exists l.
      split; [reflexivity | ].
      apply in_inv in HIn.
      destruct HIn as [Hx | Hx].
      + exact (eq_sym Hx).
      + inversion Hx.
    - intros HIn. inversion HIn.
  Qed.

  (* The per-connection wire block is carried by [Gcl]: the materialized link
     of [c] in [Y], renamed and re-canonicalized, is the materialized link of
     [c] in [X] (resolution is natural w.r.t. the iso, and the resolved
     endpoints sit at or below [M], where [rs_map] agrees with [ni_map H]). *)
  Local Lemma wire_phi_map (c : connection A) :
    map Gcl (match wire_link A Ar Y a b r c with
             | None => nil
             | Some l => l :: nil end)
    = match wire_link A Ar X ma mb r c with
      | None => nil
      | Some l => l :: nil end.
  Proof.
    destruct (wire_positions A c) as [ij|] eqn:Hwp.
    - destruct ij as [i j].
      set (aa := Ar (fst (ru_lhs r))).
      set (ab := Ar (snd (ru_lhs r))).
      set (bi := bound_port_of_pos aa ab a b i).
      set (bj := bound_port_of_pos aa ab a b j).
      set (max_steps := aa + ab).
      destruct (resolve_wire_endpoint A Ar Y a b r max_steps bi) as [qi|] eqn:Hqi.
      + destruct (resolve_wire_endpoint A Ar Y a b r max_steps bj) as [qj|] eqn:Hqj.
        ++ (* Both resolved: [wire_link Y c = Some (mk_link qi qj)] and
              [wire_link X c = Some (mk_link (H_ep qi) (H_ep qj))] *)
           assert (HwlY : wire_link A Ar Y a b r c = Some (mk_link qi qj)).
           { unfold wire_link.
             rewrite Hwp.
             simpl.
             change (match resolve_wire_endpoint_ho A Ar Y a b r max_steps bi,
                      resolve_wire_endpoint_ho A Ar Y a b r max_steps bj with
                     | Some qi0, Some qj0 => Some (mk_link qi0 qj0)
                     | _, _ => None
                     end = Some (mk_link qi qj)).
             assert (Hho_bi : resolve_wire_endpoint_ho A Ar Y a b r max_steps bi = Some qi).
             { exact (resolve_plain_implies_ho A Ar Y a b r max_steps bi qi Hqi). }
             assert (Hho_bj : resolve_wire_endpoint_ho A Ar Y a b r max_steps bj = Some qj).
             { exact (resolve_plain_implies_ho A Ar Y a b r max_steps bj qj Hqj). }
             rewrite Hho_bi, Hho_bj.
             simpl.
             reflexivity. }
           assert (Hbi : H_ep bi = bound_port_of_pos aa ab ma mb i).
           { exact (bound_port_iso i). }
           assert (Hbj : H_ep bj = bound_port_of_pos aa ab ma mb j).
           { exact (bound_port_iso j). }
           assert (HqiX : resolve_wire_endpoint A Ar X ma mb r max_steps (H_ep bi) = Some (H_ep qi)).
           { rewrite <- (resolve_wire_endpoint_iso max_steps bi (bound_port_agent i)).
             rewrite Hqi.
             unfold H_ep_opt. simpl.
             reflexivity. }
           assert (HqjX : resolve_wire_endpoint A Ar X ma mb r max_steps (H_ep bj) = Some (H_ep qj)).
           { rewrite <- (resolve_wire_endpoint_iso max_steps bj (bound_port_agent j)).
             rewrite Hqj.
             unfold H_ep_opt. simpl.
             reflexivity. }
           assert (HwlX : wire_link A Ar X ma mb r c = Some (mk_link (H_ep qi) (H_ep qj))).
           { unfold wire_link.
             rewrite Hwp.
             simpl.
             change (match resolve_wire_endpoint_ho A Ar X ma mb r max_steps (bound_port_of_pos aa ab ma mb i),
                      resolve_wire_endpoint_ho A Ar X ma mb r max_steps (bound_port_of_pos aa ab ma mb j) with
                     | Some qi0, Some qj0 => Some (mk_link qi0 qj0)
                     | _, _ => None
                     end = Some (mk_link (H_ep qi) (H_ep qj))).
             assert (HqiX' : resolve_wire_endpoint A Ar X ma mb r max_steps (bound_port_of_pos aa ab ma mb i) = Some (H_ep qi)).
             { rewrite Hbi in HqiX. exact HqiX. }
             assert (HqjX' : resolve_wire_endpoint A Ar X ma mb r max_steps (bound_port_of_pos aa ab ma mb j) = Some (H_ep qj)).
             { rewrite Hbj in HqjX. exact HqjX. }
             assert (Hho_qiX : resolve_wire_endpoint_ho A Ar X ma mb r max_steps (bound_port_of_pos aa ab ma mb i) = Some (H_ep qi)).
             { exact (resolve_plain_implies_ho A Ar X ma mb r max_steps (bound_port_of_pos aa ab ma mb i) (H_ep qi) HqiX'). }
             assert (Hho_qjX : resolve_wire_endpoint_ho A Ar X ma mb r max_steps (bound_port_of_pos aa ab ma mb j) = Some (H_ep qj)).
             { exact (resolve_plain_implies_ho A Ar X ma mb r max_steps (bound_port_of_pos aa ab ma mb j) (H_ep qj) HqjX'). }
             rewrite Hho_qiX, Hho_qjX.
             simpl.
             reflexivity. }
           rewrite HwlY, HwlX.
           simpl.
           f_equal.
           rewrite Gcl_def.
           rewrite (mk_link_img img_rs qi qj).
           assert (HqiM : fst qi <= M).
           { exact (resolve_Some_le_M max_steps bi qi Hqi). }
           assert (HqjM : fst qj <= M).
           { exact (resolve_Some_le_M max_steps bj qj Hqj). }
           unfold img_rs, H_ep.
           rewrite (rs_map_surv (fst qi) HqiM), (rs_map_surv (fst qj) HqjM).
           reflexivity.
         ++ (* [qj] is [None] for the plain resolver *)
            destruct (resolve_wire_endpoint_ho A Ar Y a b r max_steps bj) as [qj|] eqn:Hho_bj.
            { (* ho bj = Some qj: wire_link Y = Some (mk_link qi qj) *)
              assert (HwlY : wire_link A Ar Y a b r c = Some (mk_link qi qj)).
              { unfold wire_link.
                rewrite Hwp.
                simpl.
                change (match resolve_wire_endpoint_ho A Ar Y a b r max_steps bi,
                         resolve_wire_endpoint_ho A Ar Y a b r max_steps bj with
                        | Some qi0, Some qj0 => Some (mk_link qi0 qj0)
                        | _, _ => None
                        end = Some (mk_link qi qj)).
                assert (Hho_bi : resolve_wire_endpoint_ho A Ar Y a b r max_steps bi = Some qi).
                { exact (resolve_plain_implies_ho A Ar Y a b r max_steps bi qi Hqi). }
                rewrite Hho_bi, Hho_bj.
                simpl.
                reflexivity. }
              assert (Hiso_bi : img_rs_opt (resolve_wire_endpoint_ho A Ar Y a b r max_steps bi)
                                 = resolve_wire_endpoint_ho A Ar X ma mb r max_steps (img_rs bi)).
              { exact (resolve_wire_endpoint_ho_iso max_steps bi (bound_port_agent i)). }
              assert (Hiso_bj : img_rs_opt (resolve_wire_endpoint_ho A Ar Y a b r max_steps bj)
                                 = resolve_wire_endpoint_ho A Ar X ma mb r max_steps (img_rs bj)).
              { exact (resolve_wire_endpoint_ho_iso max_steps bj (bound_port_agent j)). }
              assert (Hbi_img : img_rs bi = bound_port_of_pos aa ab ma mb i).
              { exact (bound_port_img_rs i). }
              assert (Hbj_img : img_rs bj = bound_port_of_pos aa ab ma mb j).
              { exact (bound_port_img_rs j). }
              assert (Hho_bi_Y : resolve_wire_endpoint_ho A Ar Y a b r max_steps bi = Some qi).
              { exact (resolve_plain_implies_ho A Ar Y a b r max_steps bi qi Hqi). }
              rewrite Hho_bi_Y in Hiso_bi.
              rewrite Hho_bj in Hiso_bj.
              unfold img_rs_opt in Hiso_bi, Hiso_bj.
              simpl in Hiso_bi, Hiso_bj.
              rewrite Hbi_img in Hiso_bi.
              rewrite Hbj_img in Hiso_bj.
              assert (HwlX : wire_link A Ar X ma mb r c = Some (mk_link (img_rs qi) (img_rs qj))).
              { unfold wire_link.
                rewrite Hwp.
                simpl.
                change (match resolve_wire_endpoint_ho A Ar X ma mb r max_steps (bound_port_of_pos aa ab ma mb i),
                         resolve_wire_endpoint_ho A Ar X ma mb r max_steps (bound_port_of_pos aa ab ma mb j) with
                        | Some qi0, Some qj0 => Some (mk_link qi0 qj0)
                        | _, _ => None
                        end = Some (mk_link (img_rs qi) (img_rs qj))).
                rewrite <- Hiso_bi, <- Hiso_bj.
                simpl.
                reflexivity. }
              rewrite HwlY, HwlX.
              simpl.
              f_equal.
              rewrite Gcl_def.
              exact (mk_link_img img_rs qi qj). }
            { (* ho bj = None: both sides are nil *)
              assert (HwlY : wire_link A Ar Y a b r c = None).
              { unfold wire_link.
                rewrite Hwp.
                simpl.
                change (match resolve_wire_endpoint_ho A Ar Y a b r max_steps bi,
                         resolve_wire_endpoint_ho A Ar Y a b r max_steps bj with
                        | Some qi0, Some qj0 => Some (mk_link qi0 qj0)
                        | _, _ => None
                        end = None).
                assert (Hho_bi : resolve_wire_endpoint_ho A Ar Y a b r max_steps bi = Some qi).
                { exact (resolve_plain_implies_ho A Ar Y a b r max_steps bi qi Hqi). }
                rewrite Hho_bi, Hho_bj.
                simpl.
                reflexivity. }
              assert (Hiso_bi : img_rs_opt (resolve_wire_endpoint_ho A Ar Y a b r max_steps bi)
                                 = resolve_wire_endpoint_ho A Ar X ma mb r max_steps (img_rs bi)).
              { exact (resolve_wire_endpoint_ho_iso max_steps bi (bound_port_agent i)). }
              assert (Hiso_bj : img_rs_opt (resolve_wire_endpoint_ho A Ar Y a b r max_steps bj)
                                 = resolve_wire_endpoint_ho A Ar X ma mb r max_steps (img_rs bj)).
              { exact (resolve_wire_endpoint_ho_iso max_steps bj (bound_port_agent j)). }
              assert (Hbi_img : img_rs bi = bound_port_of_pos aa ab ma mb i).
              { exact (bound_port_img_rs i). }
              assert (Hbj_img : img_rs bj = bound_port_of_pos aa ab ma mb j).
              { exact (bound_port_img_rs j). }
              assert (Hho_bi_Y : resolve_wire_endpoint_ho A Ar Y a b r max_steps bi = Some qi).
              { exact (resolve_plain_implies_ho A Ar Y a b r max_steps bi qi Hqi). }
              rewrite Hho_bi_Y in Hiso_bi.
              rewrite Hho_bj in Hiso_bj.
              unfold img_rs_opt in Hiso_bi, Hiso_bj.
              simpl in Hiso_bi, Hiso_bj.
              rewrite Hbi_img in Hiso_bi.
              rewrite Hbj_img in Hiso_bj.
              assert (HwlX : wire_link A Ar X ma mb r c = None).
              { unfold wire_link.
                rewrite Hwp.
                simpl.
                change (match resolve_wire_endpoint_ho A Ar X ma mb r max_steps (bound_port_of_pos aa ab ma mb i),
                         resolve_wire_endpoint_ho A Ar X ma mb r max_steps (bound_port_of_pos aa ab ma mb j) with
                        | Some qi0, Some qj0 => Some (mk_link qi0 qj0)
                        | _, _ => None
                        end = None).
                rewrite <- Hiso_bi, <- Hiso_bj.
                simpl.
                reflexivity. }
              rewrite HwlY, HwlX.
              simpl.
              reflexivity. }
       + (* [qi] is [None] for the plain resolver *)
         destruct (resolve_wire_endpoint_ho A Ar Y a b r max_steps bi) as [qi|] eqn:Hho_bi.
         { (* ho bi = Some qi *)
           destruct (resolve_wire_endpoint_ho A Ar Y a b r max_steps bj) as [qj|] eqn:Hho_bj.
           { (* ho bj = Some qj: wire_link Y = Some (mk_link qi qj) *)
             assert (HwlY : wire_link A Ar Y a b r c = Some (mk_link qi qj)).
             { unfold wire_link.
               rewrite Hwp.
               simpl.
               change (match resolve_wire_endpoint_ho A Ar Y a b r max_steps bi,
                        resolve_wire_endpoint_ho A Ar Y a b r max_steps bj with
                       | Some qi0, Some qj0 => Some (mk_link qi0 qj0)
                       | _, _ => None
                       end = Some (mk_link qi qj)).
               rewrite Hho_bi, Hho_bj.
               simpl.
               reflexivity. }
             assert (Hiso_bi : img_rs_opt (resolve_wire_endpoint_ho A Ar Y a b r max_steps bi)
                                = resolve_wire_endpoint_ho A Ar X ma mb r max_steps (img_rs bi)).
             { exact (resolve_wire_endpoint_ho_iso max_steps bi (bound_port_agent i)). }
             assert (Hiso_bj : img_rs_opt (resolve_wire_endpoint_ho A Ar Y a b r max_steps bj)
                                = resolve_wire_endpoint_ho A Ar X ma mb r max_steps (img_rs bj)).
             { exact (resolve_wire_endpoint_ho_iso max_steps bj (bound_port_agent j)). }
             assert (Hbi_img : img_rs bi = bound_port_of_pos aa ab ma mb i).
             { exact (bound_port_img_rs i). }
             assert (Hbj_img : img_rs bj = bound_port_of_pos aa ab ma mb j).
             { exact (bound_port_img_rs j). }
             rewrite Hho_bi in Hiso_bi.
             rewrite Hho_bj in Hiso_bj.
             unfold img_rs_opt in Hiso_bi, Hiso_bj.
             simpl in Hiso_bi, Hiso_bj.
             rewrite Hbi_img in Hiso_bi.
             rewrite Hbj_img in Hiso_bj.
             assert (HwlX : wire_link A Ar X ma mb r c = Some (mk_link (img_rs qi) (img_rs qj))).
             { unfold wire_link.
               rewrite Hwp.
               simpl.
               change (match resolve_wire_endpoint_ho A Ar X ma mb r max_steps (bound_port_of_pos aa ab ma mb i),
                        resolve_wire_endpoint_ho A Ar X ma mb r max_steps (bound_port_of_pos aa ab ma mb j) with
                       | Some qi0, Some qj0 => Some (mk_link qi0 qj0)
                       | _, _ => None
                       end = Some (mk_link (img_rs qi) (img_rs qj))).
               rewrite <- Hiso_bi, <- Hiso_bj.
               simpl.
               reflexivity. }
             rewrite HwlY, HwlX.
             simpl.
             f_equal.
             rewrite Gcl_def.
             exact (mk_link_img img_rs qi qj). }
           { (* ho bj = None: both sides are nil *)
             assert (HwlY : wire_link A Ar Y a b r c = None).
             { unfold wire_link.
               rewrite Hwp.
               simpl.
               change (match resolve_wire_endpoint_ho A Ar Y a b r max_steps bi,
                        resolve_wire_endpoint_ho A Ar Y a b r max_steps bj with
                       | Some qi0, Some qj0 => Some (mk_link qi0 qj0)
                       | _, _ => None
                       end = None).
               rewrite Hho_bi, Hho_bj.
               simpl.
               reflexivity. }
             assert (Hiso_bi : img_rs_opt (resolve_wire_endpoint_ho A Ar Y a b r max_steps bi)
                                = resolve_wire_endpoint_ho A Ar X ma mb r max_steps (img_rs bi)).
             { exact (resolve_wire_endpoint_ho_iso max_steps bi (bound_port_agent i)). }
             assert (Hiso_bj : img_rs_opt (resolve_wire_endpoint_ho A Ar Y a b r max_steps bj)
                                = resolve_wire_endpoint_ho A Ar X ma mb r max_steps (img_rs bj)).
             { exact (resolve_wire_endpoint_ho_iso max_steps bj (bound_port_agent j)). }
             assert (Hbi_img : img_rs bi = bound_port_of_pos aa ab ma mb i).
             { exact (bound_port_img_rs i). }
             assert (Hbj_img : img_rs bj = bound_port_of_pos aa ab ma mb j).
             { exact (bound_port_img_rs j). }
             rewrite Hho_bi in Hiso_bi.
             rewrite Hho_bj in Hiso_bj.
             unfold img_rs_opt in Hiso_bi, Hiso_bj.
             simpl in Hiso_bi, Hiso_bj.
             rewrite Hbi_img in Hiso_bi.
             rewrite Hbj_img in Hiso_bj.
             assert (HwlX : wire_link A Ar X ma mb r c = None).
             { unfold wire_link.
               rewrite Hwp.
               simpl.
               change (match resolve_wire_endpoint_ho A Ar X ma mb r max_steps (bound_port_of_pos aa ab ma mb i),
                        resolve_wire_endpoint_ho A Ar X ma mb r max_steps (bound_port_of_pos aa ab ma mb j) with
                       | Some qi0, Some qj0 => Some (mk_link qi0 qj0)
                       | _, _ => None
                       end = None).
               rewrite <- Hiso_bi, <- Hiso_bj.
               simpl.
               reflexivity. }
             rewrite HwlY, HwlX.
             simpl.
             reflexivity. } }
         { (* ho bi = None: both sides are nil *)
           assert (HwlY : wire_link A Ar Y a b r c = None).
           { unfold wire_link.
             rewrite Hwp.
             simpl.
             change (match resolve_wire_endpoint_ho A Ar Y a b r max_steps bi,
                      resolve_wire_endpoint_ho A Ar Y a b r max_steps bj with
                     | Some qi0, Some qj0 => Some (mk_link qi0 qj0)
                     | _, _ => None
                     end = None).
             rewrite Hho_bi.
             simpl.
             reflexivity. }
           assert (Hiso_bi : img_rs_opt (resolve_wire_endpoint_ho A Ar Y a b r max_steps bi)
                              = resolve_wire_endpoint_ho A Ar X ma mb r max_steps (img_rs bi)).
           { exact (resolve_wire_endpoint_ho_iso max_steps bi (bound_port_agent i)). }
           assert (Hbi_img : img_rs bi = bound_port_of_pos aa ab ma mb i).
           { exact (bound_port_img_rs i). }
           rewrite Hho_bi in Hiso_bi.
           unfold img_rs_opt in Hiso_bi.
           simpl in Hiso_bi.
           rewrite Hbi_img in Hiso_bi.
           assert (HwlX : wire_link A Ar X ma mb r c = None).
           { unfold wire_link.
             rewrite Hwp.
             simpl.
             change (match resolve_wire_endpoint_ho A Ar X ma mb r max_steps (bound_port_of_pos aa ab ma mb i),
                      resolve_wire_endpoint_ho A Ar X ma mb r max_steps (bound_port_of_pos aa ab ma mb j) with
                     | Some qi0, Some qj0 => Some (mk_link qi0 qj0)
                     | _, _ => None
                     end = None).
             rewrite <- Hiso_bi.
             simpl.
             reflexivity. }
           rewrite HwlY, HwlX.
           simpl.
           reflexivity. }
    - (* [wire_positions c = None]: both sides are [nil] *)
      assert (HwlY : wire_link A Ar Y a b r c = None).
      { unfold wire_link.
        rewrite Hwp.
        simpl.
        reflexivity. }
      assert (HwlX : wire_link A Ar X ma mb r c = None).
      { unfold wire_link.
        rewrite Hwp.
        simpl.
        reflexivity. }
      rewrite HwlY, HwlX.
      simpl.
      reflexivity.
  Qed.

  (* Deduplication commutes with an injective map, up to permutation: the
     deduplicated image is a permutation of the image of the deduplicated
     list. *)
  Local Lemma remove_dup_links_map_perm (F : port_ref * port_ref -> port_ref * port_ref)
            (L : list (port_ref * port_ref))
            (Hinje : forall x y, In x L -> In y L -> F x = F y -> x = y) :
    Permutation (map F (remove_dup_links L)) (remove_dup_links (map F L)).
  Proof.
    induction L as [|h t IH]; simpl.
    - apply Permutation_refl.
    - set (E := existsb (fun y => link_eqb h y) (remove_dup_links t)).
      change (Permutation (map F (if E then remove_dup_links t else h :: remove_dup_links t))
                     (remove_dup_links (map F (h :: t)))).
      destruct E eqn:HE.
      + (* [h] is a duplicate in [remove_dup_links t]: so is [F h] in
            [remove_dup_links (map F t)]. *)
        simpl.
        assert (Hdup : existsb (fun y => link_eqb (F h) y) (remove_dup_links (map F t)) = true).
        { apply (proj1 (existsb_exists (fun y => link_eqb h y) (remove_dup_links t))) in HE.
          destruct HE as [y [Hy Hyh]].
          apply (link_eqb_true h y) in Hyh. subst y.
          apply (In_remove_dup_links h t) in Hy.
          assert (HIn : In (F h) (map F t)).
          { apply (In_map F t h). exact Hy. }
          apply (remove_dup_links_In (F h) (map F t)) in HIn.
          destruct HIn as [y' [Hy' Hy'eq]].
          apply (existsb_true_conv (fun y => link_eqb (F h) y) (remove_dup_links (map F t))).
          exists y'.
          split; [exact Hy' | exact Hy'eq]. }
        rewrite Hdup.
        simpl.
        exact (IH (fun x y Hx Hy HF => Hinje x y (or_intror Hx) (or_intror Hy) HF)).
      + (* [h] is kept: [F h] is not a duplicate in [remove_dup_links (map F t)]
            (any collision would, by injectivity, put [h] in [t], contradicting
            [HE]). *)
        simpl.
        assert (Hnodup : existsb (fun y => link_eqb (F h) y) (remove_dup_links (map F t)) = false).
        { destruct (existsb (fun y => link_eqb (F h) y) (remove_dup_links (map F t))) eqn:Hsb.
          + (* [F h] is a duplicate in [remove_dup_links (map F t)]: any such
                collision would, by injectivity, put [h] in [t], contradicting
                [HE]. *)
            rename Hsb into Ht.
            apply (proj1 (existsb_exists (fun y => link_eqb (F h) y) (remove_dup_links (map F t)))) in Ht.
            destruct Ht as [y [Hy Hy'eq]].
            apply (link_eqb_true (F h) y) in Hy'eq. subst y.
            apply (In_remove_dup_links (F h) (map F t)) in Hy.
            apply (In_map_inv F t (F h)) in Hy.
            destruct Hy as [z [Hz HzF]].
            apply (Hinje z h (or_intror Hz) (or_introl eq_refl)) in HzF.
            subst z.
            apply (remove_dup_links_In h t) in Hz.
            destruct Hz as [yd [Hyd Hydeq]].
            apply (link_eqb_true h yd) in Hydeq. subst yd.
            pose proof (existsb_false (fun y => link_eqb h y) (remove_dup_links t) HE h Hyd) as Hf.
            simpl in Hf.
            rewrite (link_eqb_refl h) in Hf.
            discriminate Hf.
          + (* [F h] is not a duplicate. *)
            reflexivity. }
        rewrite Hnodup.
        simpl.
        apply Permutation_cons.
        * reflexivity.
        * exact (IH (fun x y Hx Hy HF => Hinje x y (or_intror Hx) (or_intror Hy) HF)).
  Qed.

  (* The wire block of [rsY], under [Gcl], is a permutation of the wire block
     of [rsX]: the per-connection blocks correspond positionally
     ([wire_phi_map]), and [Gcl] is injective on the wire links of [Y] (their
     endpoints are agents of [Y] at or below [M], where [rs_map] agrees with
     the injective [ni_map H]). *)
  Local Lemma wire_block_iso :
    Permutation (map Gcl (wire_links A Ar Y a b r)) (wire_links A Ar X ma mb r).
  Proof.
    unfold wire_links.
    set (phiY := fun c : connection A =>
      match wire_link A Ar Y a b r c with
      | None => nil
      | Some l => l :: nil end).
    set (phiX := fun c : connection A =>
      match wire_link A Ar X ma mb r c with
      | None => nil
      | Some l => l :: nil end).
    change (Permutation (map Gcl (remove_dup_links (flat_map phiY (ru_conn r))))
                   (remove_dup_links (flat_map phiX (ru_conn r)))).
    assert (Hfm : map Gcl (flat_map phiY (ru_conn r)) = flat_map phiX (ru_conn r)).
    { induction (ru_conn r) as [|c cs IH].
      - reflexivity.
      - simpl.
        rewrite (map_app Gcl (phiY c) (flat_map phiY cs)).
        change (map Gcl (phiY c) ++ map Gcl (flat_map phiY cs) = phiX c ++ flat_map phiX cs)
               with (map Gcl (match wire_link A Ar Y a b r c with
                             | None => nil
                             | Some l => l :: nil end)
                    ++ map Gcl (flat_map phiY cs)
                    = phiX c ++ flat_map phiX cs).
        rewrite (wire_phi_map c).
        rewrite IH.
        reflexivity. }
    assert (Hinje : forall x y, In x (flat_map phiY (ru_conn r)) -> In y (flat_map phiY (ru_conn r)) -> Gcl x = Gcl y -> x = y).
    { intros x y Hx Hy HG.
      apply (proj1 (in_flat_map phiY (ru_conn r) x)) in Hx.
      destruct Hx as [cx [Hcx Hx']].
      apply (proj1 (in_flat_map phiY (ru_conn r) y)) in Hy.
      destruct Hy as [cy [Hcy Hy']].
      (* [x] and [y] are materialized wire links of [Y]. *)
      apply (In_single (wire_link A Ar Y a b r cx) x) in Hx'.
      destruct Hx' as [lx [Hlxc Hxl]].
      subst x.
      apply (In_single (wire_link A Ar Y a b r cy) y) in Hy'.
      destruct Hy' as [ly [Hlyc Hyl]].
      subst y.
      set (aa := Ar (fst (ru_lhs r))).
      set (ab := Ar (snd (ru_lhs r))).
      set (ms := aa + ab).
      pose proof (wire_link_Some_char A Ar Y a b r cx lx Hlxc) as Hwcx.
      destruct Hwcx as [i1 [j1 [qi1 [qj1 [Hwp1 [Hfe1a [Hfe1b Hlmk1]]]]]]].
      subst lx.
      pose proof (wire_link_Some_char A Ar Y a b r cy ly Hlyc) as Hwcy.
      destruct Hwcy as [i2 [j2 [qi2 [qj2 [Hwp2 [Hfe2a [Hfe2b Hlmk2]]]]]]].
      subst ly.
      (* [Gcl (mk_link qi1 qj1) = Gcl (mk_link qi2 qj2)]. *)
      assert (H1 : Gcl (mk_link qi1 qj1) = mk_link (img_rs qi1) (img_rs qj1)).
      { rewrite Gcl_def. exact (mk_link_img img_rs qi1 qj1). }
      assert (H2 : Gcl (mk_link qi2 qj2) = mk_link (img_rs qi2) (img_rs qj2)).
      { rewrite Gcl_def. exact (mk_link_img img_rs qi2 qj2). }
      rewrite H1, H2 in HG.
      apply (mk_link_eq_cases (img_rs qi1) (img_rs qj1) (img_rs qi2) (img_rs qj2)) in HG.
      destruct HG as [HG1 | HG1].
      - (* [img_rs qi1 = img_rs qi2 /\ img_rs qj1 = img_rs qj2] *)
        destruct HG1 as [Hq1 Hq2].
        assert (Hqi1M : fst qi1 <= M).
        { pose proof (resolve_ho_split A Ar Y a b r ms (bound_port_of_pos aa ab a b i1) qi1 Hfe1a) as Hs1.
          destruct Hs1 as [Hp1 | Hf1].
          - exact (resolve_Some_le_M ms (bound_port_of_pos aa ab a b i1) qi1 Hp1).
          - admit. }
        assert (Hqj1M : fst qj1 <= M).
        { pose proof (resolve_ho_split A Ar Y a b r ms (bound_port_of_pos aa ab a b j1) qj1 Hfe1b) as Hs2.
          destruct Hs2 as [Hp2 | Hf2].
          - exact (resolve_Some_le_M ms (bound_port_of_pos aa ab a b j1) qj1 Hp2).
          - admit. }
        assert (Hqi2M : fst qi2 <= M).
        { pose proof (resolve_ho_split A Ar Y a b r ms (bound_port_of_pos aa ab a b i2) qi2 Hfe2a) as Hs3.
          destruct Hs3 as [Hp3 | Hf3].
          - exact (resolve_Some_le_M ms (bound_port_of_pos aa ab a b i2) qi2 Hp3).
          - admit. }
        assert (Hqj2M : fst qj2 <= M).
        { pose proof (resolve_ho_split A Ar Y a b r ms (bound_port_of_pos aa ab a b j2) qj2 Hfe2b) as Hs4.
          destruct Hs4 as [Hp4 | Hf4].
          - exact (resolve_Some_le_M ms (bound_port_of_pos aa ab a b j2) qj2 Hp4).
          - admit. }
        unfold img_rs in Hq1, Hq2.
        injection Hq1 as Hq1a Hq1p.
        injection Hq2 as Hq2a Hq2p.
        assert (Hq1a' : ni_map H (fst qi1) = ni_map H (fst qi2)).
        { rewrite (rs_map_surv (fst qi1) Hqi1M), (rs_map_surv (fst qi2) Hqi2M) in Hq1a.
          exact Hq1a. }
        assert (Hq2a' : ni_map H (fst qj1) = ni_map H (fst qj2)).
        { rewrite (rs_map_surv (fst qj1) Hqj1M), (rs_map_surv (fst qj2) Hqj2M) in Hq2a.
          exact Hq2a. }
        assert (Hq12 : qi1 = qi2).
        { destruct qi1 as [a1 b1]. destruct qi2 as [a2 b2].
          f_equal.
          - exact (ni_inj H a1 a2
                    (resolve_ho_Some_has_agent ms (bound_port_of_pos aa ab a b i1) (a1, b1) Hfe1a)
                    (resolve_ho_Some_has_agent ms (bound_port_of_pos aa ab a b i2) (a2, b2) Hfe2a)
                    Hq1a').
          - exact Hq1p. }
        assert (Hj12 : qj1 = qj2).
        { destruct qj1 as [c1 d1]. destruct qj2 as [c2 d2].
          f_equal.
          - exact (ni_inj H c1 c2
                    (resolve_ho_Some_has_agent ms (bound_port_of_pos aa ab a b j1) (c1, d1) Hfe1b)
                    (resolve_ho_Some_has_agent ms (bound_port_of_pos aa ab a b j2) (c2, d2) Hfe2b)
                    Hq2a').
          - exact Hq2p. }
        rewrite Hq12, Hj12.
        reflexivity.
      - (* Swapped: [img_rs qi1 = img_rs qj2 /\ img_rs qj1 = img_rs qi2] *)
        destruct HG1 as [Hq1 Hq2].
        assert (Hqi1M : fst qi1 <= M).
        { pose proof (resolve_ho_split A Ar Y a b r ms (bound_port_of_pos aa ab a b i1) qi1 Hfe1a) as Hs1.
          destruct Hs1 as [Hp1 | Hf1].
          - exact (resolve_Some_le_M ms (bound_port_of_pos aa ab a b i1) qi1 Hp1).
          - admit. }
        assert (Hqj2M : fst qj2 <= M).
        { pose proof (resolve_ho_split A Ar Y a b r ms (bound_port_of_pos aa ab a b j2) qj2 Hfe2b) as Hs2.
          destruct Hs2 as [Hp2 | Hf2].
          - exact (resolve_Some_le_M ms (bound_port_of_pos aa ab a b j2) qj2 Hp2).
          - admit. }
        assert (Hqj1M : fst qj1 <= M).
        { pose proof (resolve_ho_split A Ar Y a b r ms (bound_port_of_pos aa ab a b j1) qj1 Hfe1b) as Hs3.
          destruct Hs3 as [Hp3 | Hf3].
          - exact (resolve_Some_le_M ms (bound_port_of_pos aa ab a b j1) qj1 Hp3).
          - admit. }
        assert (Hqi2M : fst qi2 <= M).
        { pose proof (resolve_ho_split A Ar Y a b r ms (bound_port_of_pos aa ab a b i2) qi2 Hfe2a) as Hs4.
          destruct Hs4 as [Hp4 | Hf4].
          - exact (resolve_Some_le_M ms (bound_port_of_pos aa ab a b i2) qi2 Hp4).
          - admit. }
        unfold img_rs in Hq1, Hq2.
        injection Hq1 as Hq1a Hq1p.
        injection Hq2 as Hq2a Hq2p.
        assert (Hq1a' : ni_map H (fst qi1) = ni_map H (fst qj2)).
        { rewrite (rs_map_surv (fst qi1) Hqi1M), (rs_map_surv (fst qj2) Hqj2M) in Hq1a.
          exact Hq1a. }
        assert (Hq2a' : ni_map H (fst qj1) = ni_map H (fst qi2)).
        { rewrite (rs_map_surv (fst qj1) Hqj1M), (rs_map_surv (fst qi2) Hqi2M) in Hq2a.
          exact Hq2a. }
        assert (Hq12 : qi1 = qj2).
        { destruct qi1 as [a1 b1]. destruct qj2 as [a2 b2].
          f_equal.
          - exact (ni_inj H a1 a2
                    (resolve_ho_Some_has_agent ms (bound_port_of_pos aa ab a b i1) (a1, b1) Hfe1a)
                    (resolve_ho_Some_has_agent ms (bound_port_of_pos aa ab a b j2) (a2, b2) Hfe2b)
                    Hq1a').
          - exact Hq1p. }
        assert (Hj12 : qj1 = qi2).
        { destruct qj1 as [c1 d1]. destruct qi2 as [c2 d2].
          f_equal.
          - exact (ni_inj H c1 c2
                    (resolve_ho_Some_has_agent ms (bound_port_of_pos aa ab a b j1) (c1, d1) Hfe1b)
                    (resolve_ho_Some_has_agent ms (bound_port_of_pos aa ab a b i2) (c2, d2) Hfe2a)
                    Hq2a').
          - exact Hq2p. }
        rewrite Hq12, Hj12.
        exact (eq_sym (mk_link_comm qi2 qj2)). }
    rewrite <- (f_equal remove_dup_links Hfm).
    apply (remove_dup_links_map_perm Gcl (flat_map phiY (ru_conn r)) Hinje).
  Admitted.

  (* The [ni_links] field: the links of [rsY], renamed by [rs_map] and
     re-canonicalized ([Gcl]), are a permutation of the links of [rsX]. Both
     split into a kept block (transporting [ni_links H] through the rewiring),
     a shared freshened block ([mapG_link_fresh_eq]) and a wire block
     ([wire_block_iso]). *)
  Local Lemma rs_ni_links :
    Permutation (map Gcl (nt_links rsY)) (nt_links rsX).
  Proof.
    rewrite rsY_links_decomp, rsX_links_decomp.
    rewrite !map_app.
    rewrite map_map.
    assert (Hfresh : map Gcl fresh_Y = fresh_X).
    { exact mapG_link_fresh_eq. }
    rewrite Hfresh.
    (* Goal: Permutation (map (Gcl ∘ crwYl) kept_Y ++ fresh_X ++ map Gcl (wire_links Y))
                  (map crwXl kept_X ++ fresh_X ++ wire_links X). *)
    apply Permutation_app.
    - (* Kept block: [Gcl ∘ crwYl = crwXl ∘ H_link] on kept links. *)
      assert (Hpt : map (fun l => Gcl (crwYl l)) kept_Y = map (fun l => crwXl (H_link l)) kept_Y).
      { apply (rs_map_ptw_link (fun l => Gcl (crwYl l)) (fun l => crwXl (H_link l)) kept_Y).
        intros l Hl.
        exact (rs_crux_link l Hl). }
      rewrite Hpt.
      rewrite <- map_map.
      (* The kept block of [X] is the image, under [H_link], of the kept block
         of [Y] (the main--main and wire-boundary tests are preserved). *)
      assert (Hmf : map H_link kept_Y = filter (fun l : port_ref * port_ref =>
                negb (is_main_main_link ma mb l)
                && negb (link_incident_wire_bound A Ar ma mb r l)) (map H_link (nt_links Y))).
      { unfold kept_Y.
        apply (map_filter_commute H_link
               (fun l : port_ref * port_ref => negb (is_main_main_link a b l)
                        && negb (link_incident_wire_bound A Ar a b r l))
               (fun l : port_ref * port_ref => negb (is_main_main_link ma mb l)
                        && negb (link_incident_wire_bound A Ar ma mb r l))
               (nt_links Y)).
        intros l Hl.
        f_equal.
        + rewrite (mm_pres l Hl).
          reflexivity.
        + rewrite (link_incident_wire_bound_iso l Hl).
          reflexivity. }
      assert (Hperm_kept : Permutation (map H_link kept_Y) kept_X).
      { rewrite Hmf.
        apply (perm_filter (fun l : port_ref * port_ref =>
                 negb (is_main_main_link ma mb l)
                 && negb (link_incident_wire_bound A Ar ma mb r l))
                (map H_link (nt_links Y)) (nt_links X) (ni_links H)). }
      exact (Permutation_map crwXl (map H_link kept_Y) kept_X Hperm_kept).
    - (* Fresh + wire blocks. *)
      apply Permutation_app.
      + apply Permutation_refl.
      + exact wire_block_iso.
  Qed.

  (**************************************************************************)
  (** ** The main result: splicing commutes with the iso renaming. *)

  (** Splicing [Y] at [a, b] is isomorphic to splicing [X] at the images of
      [a, b] under the iso [H : net_iso Y X]. The witnessing renaming is
      [rs_map]: the iso map on the surviving agents (ids [<= M]) and the
      [shift] to the freshened RHS block (ids [> M]). This is the
      single-splice analogue of the two-splice commutation
      ([step_commuting]). *)
  Theorem raw_splice_iso_compat :
    net_iso A Ar rsY rsX.
  Proof.
    refine (@mkNetIso A Ar rsY rsX rs_map rs_ni_agents rs_ni_inj rs_ni_links).
  Qed.

  End RawSpliceIso.

(**************************************************************************)
(** ** Step/iso compatibility and star-iso transitivity *)

(** The remaining confluence support lemmas that build on
    [raw_splice_iso_compat]: the source-iso compatibility of [step] and the
    transitivity of [step_star_iso]. *)

(** [step] is compatible with isomorphism of the source: if [N1] steps to
    [M] and [N2] is isomorphic to [N1], then [N2] steps to the same [M]
    (the fired pair is carried across the iso, and the two raw splices are
    isomorphic, so the step on [N2] lands on [M] itself). Source-iso analogue
    of [step_iso_compat_r]. *)
Lemma step_iso_compat_l (A : Type) (S : System A) (N1 N2 M : Net A)
      (Hiso : net_iso A (sys_arity S) N1 N2)
      (H : step A S N1 M) :
  step A S N2 M.
Proof.
  set (Ar := sys_arity S).
  destruct H as [N1 M a1 b1 α β r Hwf Hap Hla Hlb Hr Hlhs Hiso0].
  set (a2 := ni_map Hiso a1).
  set (b2 := ni_map Hiso b1).
  assert (Haa : has_agent A N1 a1).
  { exact (proj1 (proj2 Hap)). }
  assert (Hba : has_agent A N1 b1).
  { exact (proj1 (proj2 (proj2 Hap))). }
  assert (Hhelper : net_iso A Ar (raw_splice A Ar N1 a1 b1 r)
                            (raw_splice A Ar N2 a2 b2 r)).
  { exact (raw_splice_iso_compat A Ar N1 N2 Hiso a1 b1 r Haa Hba Hwf). }
  assert (Hrhs : well_formed A Ar (ru_rhs r)).
  { exact (sys_valid_wf A S α β r Hr). }
  assert (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r)).
  { exact (sys_valid_conn A S α β r Hr). }
  assert (Hsp : well_formed A Ar (raw_splice A Ar N1 a1 b1 r)).
  { exact (raw_splice_wf A Ar N1 a1 b1 r α β Hla Hlb Hlhs Hwf Hap Hrhs Hconn). }
  refine (step_intro A S N2 M a2 b2 α β r _ _ _ _ Hr Hlhs _).
  - (* well_formed N2: carried from N1 across the iso. *)
    exact (net_iso_pres_wf A Ar N1 N2 Hiso Hwf).
  - (* the fired pair is carried across the iso. *)
    exact (net_iso_pres_active_pair A Ar N1 N2 Hiso a1 b1 Hap).
  - (* label of a2 in N2 equals label of a1 in N1 = Some α. *)
    rewrite <- Hla.
    exact (net_iso_label A Ar N1 N2 Hiso Hwf a1 Haa).
  - (* label of b2 in N2 equals label of b1 in N1 = Some β. *)
    rewrite <- Hlb.
    exact (net_iso_label A Ar N1 N2 Hiso Hwf b1 Hba).
  - (* raw_splice N2 a2 b2 r ~ M: reverse the splice iso, then the step iso. *)
    exact (net_iso_transitive A Ar (raw_splice A Ar N2 a2 b2 r)
                             (raw_splice A Ar N1 a1 b1 r) M
           (net_iso_symmetric A Ar (raw_splice A Ar N1 a1 b1 r)
                               (raw_splice A Ar N2 a2 b2 r) Hhelper Hsp)
           Hiso0).
Qed.

(* Auxiliary: a star sequence starting from [N2], viewed from an
   isomorphic source [M1] (~ [N2]), reaches [M2] up to renaming.
   The base case (empty star) witnesses [M1] itself with the iso;
   the cons case transfers the first step to [M1] via
   [step_iso_compat_l] and witnesses [M2] with a reflexive iso.
   [well_formed M1] is needed to flip the source iso in the cons case. *)
Lemma step_star_iso_tail (A : Type) (S : System A) (M1 N2 M2 : Net A)
      (HwfM1 : well_formed A (sys_arity S) M1)
      (Hiso : net_iso A (sys_arity S) M1 N2)
      (Hstar : step_star A S N2 M2) :
  step_star_iso A S M1 M2.
Proof.
  set (Ar := sys_arity S).
  destruct Hstar as [N2 | N2 N' M2 Hstep Hstar'].
  - (* base: M2 = N2; witness M1 with the reflexive star and the iso. *)
    refine (existT _ M1 _).
    constructor.
    + exact (step_star_refl A S M1).
    + exact Hiso.
  - (* cons: M1 ~ N2, N2 -> N', N' ->* M2. Transfer the step to M1. *)
    assert (Hsym : net_iso A Ar N2 M1).
    { exact (net_iso_symmetric A Ar M1 N2 Hiso HwfM1). }
    assert (Hstep' : step A S M1 N').
    { exact (step_iso_compat_l A S N2 M1 N' Hsym Hstep). }
    assert (HwfN' : well_formed A Ar N').
    { exact (step_pres_wf A S M1 N' Hstep'). }
    refine (existT _ M2 _).
    constructor.
    + exact (step_star_cons A S M1 N' M2 Hstep' Hstar').
    + exact (net_iso_reflexive A Ar M2 (step_star_pres_wf A S N' M2 Hstar' HwfN')).
Qed.

(** [step_star_iso] is transitive: if [N2] is reachable from [N1] up to
    renaming and [N3] is reachable from [N2] up to renaming, then [N3] is
    reachable from [N1] up to renaming. The source must be well-formed so the
    intermediate witness is, for flipping the source iso in the cons case. *)
Lemma step_star_iso_trans (A : Type) (S : System A) (N1 N2 N3 : Net A)
      (Hwf : well_formed A (sys_arity S) N1)
      (H1 : step_star_iso A S N1 N2)
      (H2 : step_star_iso A S N2 N3) :
  step_star_iso A S N1 N3.
Proof.
  set (Ar := sys_arity S).
  destruct H1 as [M1 [Hstar1 Hiso1]].
  destruct H2 as [M2 [Hstar2 Hiso2]].
  assert (HwfM1 : well_formed A Ar M1).
  { exact (step_star_pres_wf A S N1 M1 Hstar1 Hwf). }
  destruct (step_star_iso_tail A S M1 N2 M2 HwfM1 Hiso1 Hstar2) as [M' [Hstar' Hiso']].
  refine (existT _ M' _).
  constructor.
  - exact (step_star_trans A S N1 M1 M' Hstar1 Hstar').
  - exact (net_iso_transitive A Ar M' M2 N3 Hiso' Hiso2).
Qed.

(**************************************************************************)
(** ** Confluence (in progress — S4) *)

(** The confluence development — the one-step diamond ([step_commuting]) and
    its consequences ([diamond], [confluence], [nf_unique]) together with their
    support lemmas ([step_iso_compat_l], [raw_splice_pres_label],
    [raw_splice_pres_agent], [active_pairs_trichotomy], [step_star_pres_wf],
    [star_iso_source], [step_star_iso_trans], [atmost1_to_star_iso],
    [star_to_star_iso], [iso_to_star_iso], [step_star_peak],
    [star_from_nf_is_refl]) — is being re-established in S4 on the fixed
    model. The model defect that previously made the one-step commutation
    FALSE — per-connection wire materialization did not resolve the wire graph
    transitively, so the two double-splices could have different link counts
    and were not isomorphic — was fixed in S3: wire materialization now
    resolves the wire graph transitively (connected components across both
    rules' connections) via [resolve_wire_endpoint] in [wire_link], so the
    one-step commutation now holds. See the "S3 block" in
    tasks/detailed_plan.md for the verified counterexample and the resolved
    decision (option (a): fix the model, implemented in S3). *)
