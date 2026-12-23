(**
 * ResolveWalk — the [t_chain] resolution-walk machinery.
 *
 * The property section describing the resolution walk as a concrete
 * sequence of boundary ports: [t_step] (one identification step), [t_chain]
 * (the walk from a starting port), [t_last] and [drop_last] (tail
 * operations), [t_nodup] (the walk visits no port twice) and [pos_of] (the
 * position of a port in the walk), together with the ~50 walk-descent
 * lemmas ([t_chain_*], [wire_partner_*], [mirror_other_ends_equal(_ho)],
 * [resolve_step_mono(_ho)], ...).
 *
 * The [t_chain] machinery is the concrete resolution-walk that Phase 4's
 * wire-partner congruence builds on: the commutation proof walks both sides
 * of a splice with [t_chain] and compares the walks step by step.
 *
 * This module sits at the [Splice] level in the {@ docs/design.md} layout: it
 * depends on [WireSeparation], [WireResolveProps], [Net], [Freshen], [Agent],
 * [Boundary], [WireResolve], [RewireValid] and [RewireInj] and is depended on
 * by [Splice].
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Logic.Classical.
Require Import Stdlib.micromega.Lia.
Require Import Net.
Require Import Freshen.
Require Import LamaGraph.INet.Agent.
Require Import Boundary.
Require Import WireResolve.
Require Import RewireValid.
Require Import RewireInj.
Require Import WireResolveProps.
Require Import WireSeparation.

(* [Net] opens [type_scope] globally, and that opens transitively here. An
   open [type_scope] makes the infix [+] resolve to a type-level operator
   rather than [Nat.add], which would break the freshening arithmetic below.
   Opening [nat_scope] afterwards restores [+] to [Nat.add] (later-opened
   scopes win). *)
Open Scope nat_scope.
(**************************************************************************)
(** ** Resolution-walk descent *)

(** The identification step of the resolution walk: [t_step b] is the next
    boundary port after [b] — the wire partner of the far endpoint of [b] —
    or [None] when the walk terminates at [b] (the far endpoint is absent, is
    not a boundary port, or has no wire partner). *)
Definition t_step (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
       (aa ab : nat) (b : port_ref) : option port_ref :=
  match far_endpoint A N b with
  | None => None
  | Some f =>
      if is_bound_port aa ab a1 a2 f then
        wire_partner_of A Ar a1 a2 r f
      else None
  end.

(** [t_chain b tl] holds when [tl = b :: ... ] is a chain of boundary ports
    with first element [b] and each next element the [t_step] of the previous:
    the sequence of boundary ports visited by the resolution walk from [b]. *)
Inductive t_chain (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
       (aa ab : nat) (b : port_ref) : list port_ref -> Prop :=
| tc_base : t_chain A Ar N a1 a2 r aa ab b (b :: nil)
| tc_cons : forall (b' : port_ref) (tl : list port_ref),
    t_step A Ar N a1 a2 r aa ab b = Some b' ->
    t_chain A Ar N a1 a2 r aa ab b' (b' :: tl) ->
    t_chain A Ar N a1 a2 r aa ab b (b :: b' :: tl).

(** The far endpoint of a port is distinct from the port itself (no self-link),
    in a well-formed net. *)
Lemma t_far_distinct (A : Type) (Ar : A -> nat) (N : Net A) (Hwf : well_formed A Ar N)
       (b f : port_ref) :
  far_endpoint A N b = Some f -> b <> f.
Proof.
  intro Hfe.
  apply (far_endpoint_in_Some_distinct A (nt_links N) b f).
  { intros l Hl. exact (wf_ends Hwf l Hl). }
  change (far_endpoint_in A (nt_links N) b = Some f) in Hfe.
  exact Hfe.
Qed.

(** Two ports with the same far endpoint are equal: a port has a unique
    incident link in a well-formed net, so the two links carrying the common
    far endpoint coincide, and their other ends coincide. *)
Lemma far_endpoint_same_far_eq (A : Type) (Ar : A -> nat) (N : Net A) (Hwf : well_formed A Ar N)
      (a b q : port_ref) :
  far_endpoint A N a = Some q -> far_endpoint A N b = Some q -> a = b.
Proof.
  intros Haq Hbq.
  change (far_endpoint_in A (nt_links N) a = Some q) in Haq.
  change (far_endpoint_in A (nt_links N) b = Some q) in Hbq.
  destruct (far_endpoint_in_Some A (nt_links N) a q Haq) as [la [Hla [Hla_a Hla_q]]].
  destruct (far_endpoint_in_Some A (nt_links N) b q Hbq) as [lb [Hlb [Hlb_b Hlb_q]]].
  assert (Hsame : la = lb).
  { destruct (classic (la = lb)) as [H|H].
    - exact H.
    - exfalso.
      apply (wf_ports Hwf q la lb Hla Hlb H).
      split. { exact Hla_q. } { exact Hlb_q. } }
  subst lb.
  assert (Haq' : a <> q).
  { apply (t_far_distinct A Ar N Hwf a q). exact Haq. }
  assert (Hbq' : b <> q).
  { apply (t_far_distinct A Ar N Hwf b q). exact Hbq. }
  assert (Hab : b = a \/ b = q).
  { apply (link_end_is_one_of_two A la a q b Hla_a Hla_q Haq'). exact Hlb_b. }
  destruct Hab as [Hba|Hbq''].
  - symmetry. exact Hba.
  - exfalso. apply Hbq'. exact Hbq''.
Qed.

(** The last element of a list (the resolution walk's terminal boundary port). *)
Fixpoint t_last (l : list port_ref) : option port_ref :=
  match l with
  | nil => None
  | x :: nil => Some x
  | _ :: xs => t_last xs
  end.

(** Consing onto a non-empty list does not change its last element. *)
Lemma t_last_cons (x : port_ref) (tl : list port_ref) (Hne : tl <> nil) :
  t_last (x :: tl) = t_last tl.
Proof.
  destruct tl as [|h t].
  - exfalso. apply Hne. reflexivity.
  - simpl. reflexivity.
Qed.

(** A cons is never the empty list. Kept as a one-line wrapper: Stdlib only
    ships the opposite direction ([nil_cons : nil <> x :: l]), and the forward
    direction is what [t_last_cons] and [comb_walk_head] consume as a term
    argument at dozens of call sites. *)
Lemma cons_ne_nil (x : port_ref) (tl : list port_ref) : x :: tl <> nil.
Proof.
  intro H.
  exact (@nil_cons _ x tl (eq_sym H)).
Qed.

(** The list without its last element (empty when the input has at most one
    element). *)
Fixpoint drop_last (l : list port_ref) : list port_ref :=
  match l with
  | nil => nil
  | _ :: nil => nil
  | x :: xs => x :: drop_last xs
  end.

(** The wire partner is unique: two boundary ports sharing the same wire
    partner are equal (the connections form a matching). *)
Lemma wire_partner_inj (A : Type) (Ar : A -> nat) (a1 a2 : nat) (r : Rule A)
      (Hneq : a1 <> a2)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (x y1 y2 : port_ref) :
  wire_partner_of A Ar a1 a2 r y1 = Some x ->
  wire_partner_of A Ar a1 a2 r y2 = Some x ->
  y1 = y2.
Proof.
  intros H1 H2.
  assert (H1s : wire_partner_of A Ar a1 a2 r x = Some y1).
  { exact (wire_partner_sym A Ar a1 a2 r Hneq Hconn y1 x H1). }
  assert (H2s : wire_partner_of A Ar a1 a2 r x = Some y2).
  { exact (wire_partner_sym A Ar a1 a2 r Hneq Hconn y2 x H2). }
  assert (Heq : Some y1 = Some y2).
  { exact (eq_trans (eq_sym H1s) H2s). }
  injection Heq as Hyy. exact Hyy.
Qed.

(** The resolution walk has a unique predecessor: two boundary ports whose
    [t_step] is the same successor are equal. Both are net-linked to the same
    boundary port (the wire partner of the successor is unique), so their
    incident links coincide and, having only two ends, the ports coincide. *)
Lemma t_step_pre_unique (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (aa ab : nat) (Hneq : a1 <> a2) (Hwf : well_formed A Ar N)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (x y z : port_ref) :
  t_step A Ar N a1 a2 r aa ab x = Some z ->
  t_step A Ar N a1 a2 r aa ab y = Some z ->
  x = y.
Proof.
  intros Hx Hy.
  assert (Hfx : exists f, far_endpoint A N x = Some f
                        /\ is_bound_port aa ab a1 a2 f = true
                        /\ wire_partner_of A Ar a1 a2 r f = Some z).
  { destruct (far_endpoint A N x) as [g|] eqn:Hfe.
    - destruct (is_bound_port aa ab a1 a2 g) eqn:Hib.
      + assert (Hfar : far_endpoint A N x = Some g). { exact Hfe. }
        assert (Hisb : is_bound_port aa ab a1 a2 g = true). { exact Hib. }
        unfold t_step in Hx.
        rewrite Hfar in Hx.
        simpl in Hx.
        rewrite Hisb in Hx.
        simpl in Hx.
        exists g.
        split; [reflexivity | split; [exact Hisb | exact Hx]].
      + exfalso.
        assert (Hfar : far_endpoint A N x = Some g). { exact Hfe. }
        assert (Hisb : is_bound_port aa ab a1 a2 g = false). { exact Hib. }
        unfold t_step in Hx.
        rewrite Hfar in Hx.
        simpl in Hx.
        rewrite Hisb in Hx.
        simpl in Hx. discriminate Hx.
    - exfalso.
      assert (Hfar : far_endpoint A N x = None). { exact Hfe. }
      unfold t_step in Hx.
      rewrite Hfar in Hx.
      simpl in Hx. discriminate Hx. }
  assert (Hfy : exists f', far_endpoint A N y = Some f'
                         /\ is_bound_port aa ab a1 a2 f' = true
                         /\ wire_partner_of A Ar a1 a2 r f' = Some z).
  { destruct (far_endpoint A N y) as [g'|] eqn:Hfe'.
    - destruct (is_bound_port aa ab a1 a2 g') eqn:Hib'.
      + assert (Hfar' : far_endpoint A N y = Some g'). { exact Hfe'. }
        assert (Hisb' : is_bound_port aa ab a1 a2 g' = true). { exact Hib'. }
        unfold t_step in Hy.
        rewrite Hfar' in Hy.
        simpl in Hy.
        rewrite Hisb' in Hy.
        simpl in Hy.
        exists g'.
        split; [reflexivity | split; [exact Hisb' | exact Hy]].
      + exfalso.
        assert (Hfar' : far_endpoint A N y = Some g'). { exact Hfe'. }
        assert (Hisb' : is_bound_port aa ab a1 a2 g' = false). { exact Hib'. }
        unfold t_step in Hy.
        rewrite Hfar' in Hy.
        simpl in Hy.
        rewrite Hisb' in Hy.
        simpl in Hy. discriminate Hy.
    - exfalso.
      assert (Hfar' : far_endpoint A N y = None). { exact Hfe'. }
      unfold t_step in Hy.
      rewrite Hfar' in Hy.
      simpl in Hy. discriminate Hy. }
  destruct Hfx as [f [Hxfe [Hxfb Hxfz]]].
  destruct Hfy as [f' [Hyfe [Hyfb Hyfz]]].
  assert (Hff : f = f').
  { exact (wire_partner_inj A Ar a1 a2 r Hneq Hconn z f f' Hxfz Hyfz). }
  subst f'.
  assert (Hxf : x <> f).
  { apply (t_far_distinct A Ar N Hwf x f). exact Hxfe. }
  assert (Hyf : y <> f).
  { apply (t_far_distinct A Ar N Hwf y f). exact Hyfe. }
  change (far_endpoint_in A (nt_links N) x = Some f) in Hxfe.
  change (far_endpoint_in A (nt_links N) y = Some f) in Hyfe.
  destruct (far_endpoint_in_Some A (nt_links N) x f Hxfe) as [lx [Hlx [Hlx_x Hlx_f]]].
  destruct (far_endpoint_in_Some A (nt_links N) y f Hyfe) as [ly [Hly [Hly_y Hly_f]]].
  assert (Hsame : lx = ly).
  { destruct (classic (lx = ly)) as [H|H].
    - exact H.
    - exfalso.
      apply (wf_ports Hwf f lx ly Hlx Hly H).
      split. { exact Hlx_f. } { exact Hly_f. } }
  subst ly.
  assert (Hxy : y = x \/ y = f).
  { apply (link_end_is_one_of_two A lx x f y Hlx_x Hlx_f Hxf). exact Hly_y. }
  destruct Hxy as [Hyx|Hyf'].
  - symmetry. exact Hyx.
  - exfalso. apply Hyf. exact Hyf'.
Qed.

(** A successful resolution from [b] to [q] traces a [t_chain] of boundary
    ports from [b] to a terminal boundary port [bterm] whose far endpoint is the
    external port [q]. *)
Lemma resolve_gives_t_chain (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (n : nat) (b q : port_ref)
      (Hres : resolve_wire_endpoint A Ar N a1 a2 r n b = Some q) :
  exists (tl : list port_ref) (bterm : port_ref),
    t_chain A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) b (b :: tl)
    /\ t_last (b :: tl) = Some bterm
    /\ far_endpoint A N bterm = Some q
    /\ is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 q = false.
Proof.
  intros.
  generalize dependent q.
  generalize dependent b.
  induction n as [|n IH].
  - intros b q Hres.
    unfold resolve_wire_endpoint in Hres. simpl in Hres.
    discriminate Hres.
  - intros b q Hres.
    unfold resolve_wire_endpoint in Hres. simpl in Hres.
    destruct (far_endpoint A N b) as [f|] eqn:Hfe.
    + simpl in Hres.
      destruct (is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 f) eqn:Hib.
      * { (* far endpoint is a boundary port: follow its wire partner *)
          destruct (wire_partner_of A Ar a1 a2 r f) as [f'|] eqn:Hwp.
          - { (* Some f': continue the walk *)
              simpl in Hres.
              change (resolve_wire_endpoint A Ar N a1 a2 r n f' = Some q) in Hres.
              apply IH in Hres.
              destruct Hres as [tl [bterm [Htl [Hlast [Hfe_t Hnbterm]]]]].
              exists (f' :: tl), bterm.
              split.
              - apply (tc_cons A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) b f' tl).
                + unfold t_step. simpl.
                  replace (far_endpoint A N b) with (Some f).
                  simpl.
                  rewrite Hib, Hwp.
                  simpl. reflexivity.
                + exact Htl.
              - split.
                + assert (Hne : (f' :: tl) <> nil). { intro H. discriminate H. }
                  rewrite (t_last_cons b (f' :: tl) Hne).
                  exact Hlast.
                + split.
                  * exact Hfe_t.
                  * exact Hnbterm. }
          - { (* no wire partner: the walk dangles *)
              simpl in Hres. discriminate Hres. } }
      * { (* far endpoint is not a boundary port: the walk terminates at b *)
          simpl in Hres.
          change (Some f = Some q) in Hres.
          injection Hres as Hqq. subst q.
          exists nil, b.
          split.
          - exact (tc_base A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) b).
          - split.
            + reflexivity.
            + split.
              * exact Hfe.
              * exact Hib. }
    + simpl in Hres. discriminate Hres.
Qed.

(** The hand-off-aware resolution walk from [b] to [q] is a [t_chain] from
    [b] ending at a terminal port [bterm]. Either [bterm]'s far endpoint is
    [q] itself (a non-bound port — the plain case), or [bterm]'s far endpoint
    is a hand-off terminal [f] (a bound port with no wire partner) and [q] is
    the freshened hand-off target of [f]. *)
Lemma resolve_ho_gives_t_chain (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (n : nat) (b q : port_ref)
      (Hres : resolve_wire_endpoint_ho A Ar N a1 a2 r n b = Some q) :
  exists (tl : list port_ref) (bterm : port_ref),
    t_chain A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) b (b :: tl)
    /\ t_last (b :: tl) = Some bterm
    /\ ((far_endpoint A N bterm = Some q /\ is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 q = false) \/
        (exists f i c p, far_endpoint A N bterm = Some f
                  /\ is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 f = true
                  /\ wire_partner_of A Ar a1 a2 r f = None
                  /\ bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 f = Some i
                  /\ conn_of_bound A (ru_conn r) i = Some c
                  /\ In c (ru_conn r)
                  /\ handoff_port A c = Some p
                  /\ q = freshen_pr A N p)).
Proof.
  intros.
  generalize dependent q.
  generalize dependent b.
  induction n as [|n IH].
  - intros b q Hres.
    unfold resolve_wire_endpoint_ho in Hres. simpl in Hres.
    discriminate Hres.
  - intros b q Hres.
    unfold resolve_wire_endpoint_ho in Hres. simpl in Hres.
    destruct (far_endpoint A N b) as [f|] eqn:Hfe.
    + simpl in Hres.
      destruct (is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 f) eqn:Hib.
      * { (* far endpoint is a boundary port: follow its wire partner *)
          destruct (wire_partner_of A Ar a1 a2 r f) as [f'|] eqn:Hwp.
          - { (* Some f': continue the walk *)
              simpl in Hres.
              change (resolve_wire_endpoint_ho A Ar N a1 a2 r n f' = Some q) in Hres.
              apply IH in Hres.
              destruct Hres as [tl [bterm [Htl [Hlast Hfe_or]]]].
              exists (f' :: tl), bterm.
              split.
              - apply (tc_cons A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) b f' tl).
                + unfold t_step. simpl.
                  replace (far_endpoint A N b) with (Some f).
                  simpl.
                  rewrite Hib, Hwp.
                  simpl. reflexivity.
                + exact Htl.
              - split.
                + assert (Hne : (f' :: tl) <> nil). { intro H. discriminate H. }
                  rewrite (t_last_cons b (f' :: tl) Hne).
                  exact Hlast.
                + exact Hfe_or. }
          - (* no wire partner: hand-off terminal: the walk terminates at b *)
            destruct (bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 f) as [i|] eqn:Hbp.
            { (* Some i *)
              simpl in Hres.
              assert (Hrange : i < Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))).
              { exact (bound_pos_of_Some_range (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 f i Hbp). }
              destruct (conn_of_bound_Some A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn i Hrange) as [c [Hc Hcin]].
              rewrite Hc in Hres. simpl in Hres.
              destruct (handoff_port A c) as [pr|] eqn:Hho.
              { (* Some pr: the resolution is Some (freshen_pr A N pr) *)
                simpl in Hres.
                injection Hres as Hqq. subst q.
                exists nil, b.
                split.
                { exact (tc_base A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) b). }
                { split.
                  { reflexivity. }
                  { right.
                    exists f. exists i. exists c. exists pr.
                    split. { exact Hfe. }
                    split. { exact Hib. }
                    split. { exact Hwp. }
                    split. { exact Hbp. }
                    split. { exact Hc. }
                    split. { exact Hcin. }
                    split. { exact Hho. }
                    { reflexivity. } } } }
              { (* None: the resolution is None *)
                simpl in Hres. discriminate Hres. } }
            { (* None: the resolution is None *)
              simpl in Hres. discriminate Hres. } }
      * { (* far endpoint is not a boundary port: the walk terminates at b *)
          simpl in Hres.
          change (Some f = Some q) in Hres.
          injection Hres as Hqq. subst q.
          exists nil, b.
          split.
          - exact (tc_base A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) b).
          - split.
            + reflexivity.
            + left.
              split. { exact Hfe. }
              { exact Hib. } }
    + simpl in Hres. discriminate Hres.
Qed.


(** The wire partner of the boundary port at position [i] of the wire
    connection [(EpBound i, EpBound j)] is the boundary port at position [j]:
    the lookup finds the unique connection carrying [i] (which is the wire
    itself, by the boundary-coverage matching) and returns the other end. *)
Lemma wire_partner_of_bound_pos (A : Type) (Ar : A -> nat) (a1 a2 : nat) (r : Rule A)
      (Hneq : a1 <> a2)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (c : connection A) (Hc : In c (ru_conn r))
      (i j : nat) (Hwp : wire_positions A c = Some (i, j))
      (Hi : i < Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))) :
  wire_partner_of A Ar a1 a2 r (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 i)
    = Some (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 j).
Proof.
  set (aa := Ar (fst (ru_lhs r))).
  set (ab := Ar (snd (ru_lhs r))).
  change (i < aa + ab) in Hi.
  set (bi := bound_port_of_pos aa ab a1 a2 i).
  set (bj := bound_port_of_pos aa ab a1 a2 j).
  change (wire_partner_of A Ar a1 a2 r bi = Some bj).
  unfold wire_partner_of.
  (* Reduce the nested match by rewriting each scrutinee to a constructor.
     The goal's scrutinees use the full [Ar (fst (ru_lhs r))] expressions, so
     state the hypotheses with those exact expressions (bridging the [aa]/[ab]
     aliases by [change]) to keep [rewrite] matching exact. *)
  assert (Hbpi_i : bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 bi = Some i).
  { change (bound_pos_of aa ab a1 a2 bi = Some i).
    exact (bound_pos_of_bound_port_of_pos aa ab a1 a2 Hneq i Hi). }
  rewrite Hbpi_i.
  simpl.
  destruct (conn_of_bound A (ru_conn r) i) as [c0|] eqn:Hcob.
  + (* c0 carries position i; it is the wire c itself *)
    assert (Hc0c : c0 = c).
    { unfold conn_of_bound in Hcob.
      assert (Hc0in : In c0 (ru_conn r)).
      { apply (proj1 (find_some _ _ Hcob)). }
      assert (Hc0cb : conn_contains_bound A c0 i = true).
      { apply (proj2 (find_some _ _ Hcob)). }
      exact (conn_bound_seg_share_implies_eq A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn c0 c
             Hc0in Hc i
             (conn_contains_bound_In_seg A c0 i Hc0cb)
             (conn_contains_bound_In_seg A c i (proj1 (wire_positions_contains A c i j Hwp)))). }
    subst c0.
    rewrite Hwp.
    simpl.
    assert (Heq : port_ref_eqb bi (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 i) = true).
    { change (port_ref_eqb bi bi = true).
      apply (proj2 (port_ref_eqb_spec bi bi)). reflexivity. }
    rewrite Heq.
    simpl.
    change (Some (bound_port_of_pos aa ab a1 a2 j) = Some bj).
    reflexivity.
  + (* None branch: contradicts the boundary-coverage guarantee *)
    destruct (conn_of_bound_Some A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn i Hi)
      as [c' [Hc'eq _]].
    rewrite Hcob in Hc'eq.
    discriminate Hc'eq.
Qed.

(** Unpacking a non-base [t_chain]: the first step and the tail chain. *)
Lemma t_chain_cons_decomp (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (aa ab : nat) (b b1 : port_ref) (tl' : list port_ref) :
  t_chain A Ar N a1 a2 r aa ab b (b :: b1 :: tl') ->
  t_step A Ar N a1 a2 r aa ab b = Some b1 /\
  t_chain A Ar N a1 a2 r aa ab b1 (b1 :: tl').
Proof.
  inversion 1. subst b1 tl'. split; assumption.
Qed.

(** A [t_chain] list is never empty (it always starts with its head port). *)
Lemma t_chain_nonempty (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (aa ab : nat) (b : port_ref) (l : list port_ref) :
  t_chain A Ar N a1 a2 r aa ab b l -> l <> nil.
Proof.
  intro Hchain.
  destruct l as [|h t].
  - inversion Hchain.
  - intro Heq. inversion Heq.
Qed.

(** Prepending a valid first step to a [t_chain] yields a [t_chain] from the
    new head. *)
Lemma t_chain_extend_front (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (aa ab : nat) (b b' : port_ref) (l' : list port_ref) :
  t_step A Ar N a1 a2 r aa ab b = Some b' ->
  t_chain A Ar N a1 a2 r aa ab b' l' ->
  t_chain A Ar N a1 a2 r aa ab b (b :: l').
Proof.
  intros Hstep Hchain.
  inversion Hchain as [Hsub | b_next tl Hstep'' Htail''].
  - subst l'. exact (tc_cons A Ar N a1 a2 r aa ab b b' nil Hstep (tc_base A Ar N a1 a2 r aa ab b')).
  - subst l'. exact (tc_cons A Ar N a1 a2 r aa ab b b' (b_next :: tl) Hstep
                      (tc_cons A Ar N a1 a2 r aa ab b' b_next tl Hstep'' Htail'')).
Qed.

(** Peeling the last element of a [t_chain] of length at least two: the last
    step, the penultimate port, and the shortened chain (whose last element is
    the penultimate port). *)
Lemma t_chain_peel_last (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (aa ab : nat) (b : port_ref) (l : list port_ref) :
  t_chain A Ar N a1 a2 r aa ab b l ->
  1 < length l ->
  exists (prev last : port_ref) (l_mid : list port_ref),
    t_last l = Some last /\
    t_last l_mid = Some prev /\
    t_step A Ar N a1 a2 r aa ab prev = Some last /\
    t_chain A Ar N a1 a2 r aa ab b l_mid /\
    l = l_mid ++ last :: nil.
Proof.
  induction 1 as [| hd nxt rest Hstep Htail].
  - (* tc_base: l = hd :: nil, length = 1, contradicts 1 < 1 *)
    intros Hlen. exfalso. simpl in Hlen. lia.
  - (* tc_cons: l = hd :: nxt :: rest *)
    intros Hlen.
    destruct rest as [|b2 rest''].
    + (* rest = nil: l = [hd, nxt]; last = nxt, prev = hd, l_mid = [hd] *)
      exists hd, nxt, (hd :: nil).
      split. { simpl. reflexivity. }
      split. { simpl. reflexivity. }
      split. { exact Hstep. }
      split. { exact (tc_base A Ar N a1 a2 r aa ab hd). }
      simpl. reflexivity.
    + (* rest = b2 :: rest'': peel the tail chain by IH *)
      assert (Hrest_len : 1 < length (nxt :: b2 :: rest'')).
      { simpl. lia. }
      destruct (IHHtail Hrest_len) as [prev' [last' [l_mid' Hconj]]].
      destruct Hconj as [Hlast' [Hprev' [Hstep' [Hchain' Hdecomp']]]].
      exists prev', last', (hd :: l_mid').
      split.
      { rewrite (t_last_cons hd (nxt :: b2 :: rest'') (cons_ne_nil nxt (b2 :: rest''))). exact Hlast'. }
      split.
      { rewrite (t_last_cons hd l_mid' (t_chain_nonempty A Ar N a1 a2 r aa ab nxt l_mid' Hchain')). exact Hprev'. }
      split. { exact Hstep'. }
      split. { exact (t_chain_extend_front A Ar N a1 a2 r aa ab hd nxt l_mid' Hstep Hchain'). }
      change (hd :: nxt :: b2 :: rest'' = hd :: (l_mid' ++ last' :: nil)).
      f_equal. exact Hdecomp'.
Qed.

(** Characterizing a successful [t_step]: the far endpoint is a boundary port
    and the step lands on its wire partner. *)
Lemma t_step_Some_char (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (aa ab : nat) (b b1 : port_ref) :
  t_step A Ar N a1 a2 r aa ab b = Some b1 ->
  exists f, far_endpoint A N b = Some f /\
            is_bound_port aa ab a1 a2 f = true /\
            wire_partner_of A Ar a1 a2 r f = Some b1.
Proof.
  intro H.
  unfold t_step in H.
  destruct (far_endpoint A N b) as [f|] eqn:Hfe.
  - destruct (is_bound_port aa ab a1 a2 f) eqn:Hibp.
    + destruct (wire_partner_of A Ar a1 a2 r f) as [w|] eqn:Hwp.
      * injection H as Hw. subst w.
        exists f. repeat split; auto.
      * discriminate H.
    + discriminate H.
  - discriminate H.
Qed.

(** A port is never its own wire partner: the two boundary positions of a wire
    connection are distinct (irreflexivity), and distinct positions give
    distinct boundary ports. *)
Lemma wire_partner_distinct (A : Type) (Ar : A -> nat) (a1 a2 : nat) (r : Rule A)
      (Hneq : a1 <> a2)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (x y : port_ref) :
  wire_partner_of A Ar a1 a2 r x = Some y -> x <> y.
Proof.
  intro Hwp.
  set (aa := Ar (fst (ru_lhs r))).
  set (ab := Ar (snd (ru_lhs r))).
  unfold wire_partner_of in Hwp.
  change (match bound_pos_of aa ab a1 a2 x with
          | None => None
          | Some i => match conn_of_bound A (ru_conn r) i with
                      | None => None
                      | Some c => match wire_positions A c with
                                  | None => None
                                  | Some (j, k) =>
                                      if port_ref_eqb x (bound_port_of_pos aa ab a1 a2 j)
                                      then Some (bound_port_of_pos aa ab a1 a2 k)
                                      else Some (bound_port_of_pos aa ab a1 a2 j)
                                  end
                      end
          end = Some y) in Hwp.
  destruct (bound_pos_of aa ab a1 a2 x) as [i|] eqn:Hbpx.
  - (* x is a boundary port at position i *)
    destruct (conn_of_bound A (ru_conn r) i) as [c|] eqn:Hcob.
    + destruct (wire_positions A c) as [[j k]|] eqn:Hwpc.
      * (* c is the wire (j, k); y is the boundary port at the other position *)
        assert (Hcin : In c (ru_conn r)).
        { unfold conn_of_bound in Hcob. apply (proj1 (find_some _ _ Hcob)). }
        assert (Hci : conn_contains_bound A c i = true).
        { unfold conn_of_bound in Hcob. apply (proj2 (find_some _ _ Hcob)). }
        assert (Hi : i < aa + ab).
        { exact (conn_pos_in_range A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn c Hcin i Hci). }
        assert (Hxi : x = bound_port_of_pos aa ab a1 a2 i).
        { exact (bound_pos_of_Some_inv aa ab a1 a2 Hneq x i Hi Hbpx). }
        (* the wire (j, k) is irreflexive: j <> k *)
        assert (Hjk : j <> k).
        { intro Heq.
          subst k.
          assert (Hirr : match c with (e1, e2) => e1 <> e2 end).
          { apply (conn_valid_irreflexive A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn c Hcin). }
          destruct c as [e1 e2].
          change (e1 <> e2) in Hirr.
          destruct e1 as [i1|p1]; destruct e2 as [i2|p2];
            simpl in Hwpc; try discriminate Hwpc.
          injection Hwpc as Hi1 Hi2. subst i1 i2.
          exfalso. apply Hirr. reflexivity. }
        (* the wire (j, k) contains i, so i = j or i = k *)
        assert (Hik : i = j \/ i = k).
        { unfold conn_contains_bound in Hci.
          destruct c as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2];
            simpl in Hci, Hwpc; try discriminate Hwpc.
          injection Hwpc as Hj1 Hk1. subst j k.
          apply (proj1 (orb_true_iff (Nat.eqb i1 i) (Nat.eqb i2 i))) in Hci.
          destruct Hci as [Hci|Hci].
          - apply (proj1 (Nat.eqb_eq i1 i)) in Hci. left. exact (eq_sym Hci).
          - apply (proj1 (Nat.eqb_eq i2 i)) in Hci. right. exact (eq_sym Hci). }
        destruct Hik as [Hij|Hik'].
        -- (* i = j: y = bound_port_of_pos k, and i <> k *)
          subst j.
          assert (Hik_neq : i <> k).
          { intro Heq. apply Hjk. exact Heq. }
          destruct (port_ref_eqb x (bound_port_of_pos aa ab a1 a2 i)) eqn:Heqj.
          *** (* condition true: y = bound_port_of_pos k *)
              injection Hwp as Hy. subst y.
              intro Hxy.
              apply Hik_neq.
              apply (bound_port_of_pos_inj aa ab a1 a2 Hneq i k Hi
                     (conn_pos_in_range A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn c Hcin k
                       (proj2 (wire_positions_contains A c i k Hwpc)))).
              subst x. exact Hxy.
          *** (* condition false: impossible since x = bound_port_of_pos i *)
              exfalso.
              rewrite Hxi in Heqj.
              assert (Ht : port_ref_eqb (bound_port_of_pos aa ab a1 a2 i) (bound_port_of_pos aa ab a1 a2 i) = true).
              { apply (proj2 (port_ref_eqb_spec _ _)). reflexivity. }
              rewrite Ht in Heqj. discriminate Heqj.
        -- (* i = k: y = bound_port_of_pos j, and i <> j *)
          subst k.
          assert (Hij_neq : i <> j).
          { intro Heq. apply Hjk. symmetry. exact Heq. }
          destruct (port_ref_eqb x (bound_port_of_pos aa ab a1 a2 j)) eqn:Heqj.
          *** (* condition true: impossible since x = bound_port_of_pos i <> bound_port_of_pos j *)
              exfalso.
              rewrite Hxi in Heqj.
              assert (Ht : port_ref_eqb (bound_port_of_pos aa ab a1 a2 i) (bound_port_of_pos aa ab a1 a2 j) = false).
              { destruct (port_ref_eqb (bound_port_of_pos aa ab a1 a2 i) (bound_port_of_pos aa ab a1 a2 j)) eqn:Hb.
                - exfalso.
                  apply (proj1 (port_ref_eqb_spec _ _)) in Hb.
                  apply (bound_port_of_pos_inj aa ab a1 a2 Hneq i j Hi
                         (conn_pos_in_range A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn c Hcin j
                           (proj1 (wire_positions_contains A c j i Hwpc)))) in Hb.
                  apply Hij_neq. exact Hb.
                - reflexivity. }
              rewrite Ht in Heqj. discriminate Heqj.
          *** (* condition false: y = bound_port_of_pos j *)
              injection Hwp as Hy. subst y.
              intro Hxy.
              apply Hij_neq.
              apply (bound_port_of_pos_inj aa ab a1 a2 Hneq i j Hi
                     (conn_pos_in_range A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn c Hcin j
                       (proj1 (wire_positions_contains A c j i Hwpc)))).
              subst x. exact Hxy.
      * inversion Hwp.
    + inversion Hwp.
  - inversion Hwp.
Qed.

(** A resolution walk that returns to its start through a wire partner is
    impossible: peeling both ends of the walk preserves the wire-closure and
    shortens it, descending to a self-partner or a self-far-endpoint. *)
Lemma w_closed_impossible (A : Type) (Ar : A -> nat) (N : Net A) (Hwf : well_formed A Ar N)
      (a1 a2 : nat) (Hneq : a1 <> a2) (r : Rule A)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (aa ab : nat) :
  forall (l : list port_ref) (b : port_ref) (last : port_ref),
    t_chain A Ar N a1 a2 r aa ab b l ->
    t_last l = Some last ->
    wire_partner_of A Ar a1 a2 r last = Some b ->
    False.
Proof.
  set (P := fun (n : nat) => forall (l' : list port_ref) (b : port_ref) (last : port_ref),
       length l' = n ->
       t_chain A Ar N a1 a2 r aa ab b l' ->
       t_last l' = Some last ->
       wire_partner_of A Ar a1 a2 r last = Some b -> False).
  intros l b last Hchain Hlast Hwp.
  refine (well_founded_induction (Nat.lt_wf 0) P _ (length l) l b last eq_refl Hchain Hlast Hwp).
  (* induction step *)
  intros n Hn l' b' last' Hlen' Hchain' Hlast' Hwp'.
  destruct l' as [| b0 rest].
  - (* l' = nil: a t_chain is never empty *)
    inversion Hchain'.
  - (* l' = b0 :: rest *)
    inversion Hchain' as [Hsub | b1 tl Hstep1 Htail1].
    + (* tc_base: b0 :: rest = b' :: nil, so l' = [b'], last' = b' *)
      subst b0 rest.
      simpl in Hlast'. injection Hlast' as Hbb. subst last'.
      apply (wire_partner_distinct A Ar a1 a2 r Hneq Hconn b' b' Hwp'). reflexivity.
    + (* tc_cons: b0 :: rest = b' :: b1 :: tl *)
      subst b0 rest.
      destruct tl as [| b2 tl''].
      * (* tl = nil: l' = [b', b1], last' = b1 *)
        simpl in Hlast'. injection Hlast' as Hb1. subst last'.
        destruct (t_step_Some_char A Ar N a1 a2 r aa ab b' b1 Hstep1) as [f [Hfe [Hibp Hwpf]]].
        assert (Hf_eq : f = b').
        { assert (Hsym : wire_partner_of A Ar a1 a2 r b1 = Some f).
          { exact (wire_partner_sym A Ar a1 a2 r Hneq Hconn f b1 Hwpf). }
          injection (eq_trans (eq_sym Hsym) Hwp') as Hfb. exact Hfb. }
        subst f.
        apply (t_far_distinct A Ar N Hwf b' b' Hfe). reflexivity.
      * (* tl = b2 :: tl'': the main descent step. Peel the head b' and the
         last element last': the walk from b1 to the penultimate port prev is
         closed, because the step prev -> last' resolves through b' (both f2
         and b' are last''s wire partner), so far(prev) = b' = far(f1), giving
         prev = f1 and wp(prev) = wp(f1) = b1. *)
        assert (Hrest_len : 1 < length (b1 :: b2 :: tl'')).
        { simpl. lia. }
        destruct (t_chain_peel_last A Ar N a1 a2 r aa ab b1 (b1 :: b2 :: tl'') Htail1 Hrest_len)
          as [prev [last'' [l_mid [Hlast_rest [Hlast_mid [Hstep_prev [Hchain_mid Hdecomp]]]]]]].
        assert (Hlast'' : last'' = last').
        { rewrite (t_last_cons b' (b1 :: b2 :: tl'') (cons_ne_nil b1 (b2 :: tl''))) in Hlast'.
          rewrite Hlast_rest in Hlast'.
          injection Hlast' as Hll. exact Hll. }
        subst last''.
        destruct (t_step_Some_char A Ar N a1 a2 r aa ab b' b1 Hstep1) as [f1 [Hfe1 [Hib1 Hwpf1]]].
        destruct (t_step_Some_char A Ar N a1 a2 r aa ab prev last' Hstep_prev) as [f2 [Hfe2 [Hib2 Hwpf2]]].
        assert (Hwpb : wire_partner_of A Ar a1 a2 r b' = Some last').
        { exact (wire_partner_sym A Ar a1 a2 r Hneq Hconn last' b' Hwp'). }
        assert (Hf2 : f2 = b').
        { apply (wire_partner_inj A Ar a1 a2 r Hneq Hconn last' f2 b' Hwpf2 Hwpb). }
        subst f2.
        assert (Hfar_f1 : far_endpoint A N f1 = Some b').
        { exact (far_endpoint_sym A Ar N Hwf b' f1 Hfe1). }
        assert (Hprev : prev = f1).
        { apply (far_endpoint_same_far_eq A Ar N Hwf prev f1 b').
          exact Hfe2. exact Hfar_f1. }
        subst prev.
        assert (Hbound : 0 <= length l_mid < n).
        { rewrite Hdecomp in Hlen'.
          simpl in Hlen'.
          rewrite (length_app l_mid (last' :: nil)) in Hlen'.
          simpl in Hlen'. lia. }
        apply (Hn (length l_mid) Hbound l_mid b1 f1 eq_refl Hchain_mid Hlast_mid Hwpf1).
Qed.


(** A [t_chain] of length one is exactly its head port. *)
Lemma t_chain_len1 (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (aa ab : nat) (b : port_ref) (l : list port_ref) :
  t_chain A Ar N a1 a2 r aa ab b l -> length l = 1 -> l = b :: nil.
Proof.
  intros Hchain Hlen.
  inversion Hchain.
  - subst l. reflexivity.
  - subst l. exfalso. simpl in Hlen. lia.
Qed.

(** Decomposing a [t_chain] of length at least two into its first step and the
    remaining chain. *)
Lemma t_chain_head2 (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (aa ab : nat) (b : port_ref) (l : list port_ref) :
  t_chain A Ar N a1 a2 r aa ab b l -> 1 < length l ->
  exists (b1 : port_ref) (tl : list port_ref),
    l = b :: b1 :: tl /\
    t_step A Ar N a1 a2 r aa ab b = Some b1 /\
    t_chain A Ar N a1 a2 r aa ab b1 (b1 :: tl).
Proof.
  intros Hchain Hlen.
  inversion Hchain as [Hsub | b1 tl Hstep Htail].
  - subst l. exfalso. simpl in Hlen. lia.
  - subst l. exists b1, tl. split; auto.
Qed.

(** The resolution chains of two wire partners never meet: if both reached the
    same boundary port, peeling the last step of each chain (or observing the
    self-link when one chain has length two) yields a shorter pair of wire
    partners with the same property, descending to a self-partner or a
    self-link. The measure is [k + m + max k m] on the two chain lengths. *)
Lemma wire_partner_chains_disjoint (A : Type) (Ar : A -> nat) (N : Net A)
      (Hwf : well_formed A Ar N)
      (a1 a2 : nat) (Hneq : a1 <> a2) (r : Rule A)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r)) :
  forall (u v : port_ref) (Huv : wire_partner_of A Ar a1 a2 r u = Some v)
         (k m : nat),
    ~ exists (t : port_ref) (lu lv : list port_ref),
        t_chain A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) u lu /\ t_last lu = Some t /\ length lu = S k /\
        t_chain A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) v lv /\ t_last lv = Some t /\ length lv = S m.
Proof.
  set (M := fun (k m : nat) => k + m + max k m).
  set (P := fun (mm : nat) => forall (k m : nat), M k m = mm ->
        forall (u v : port_ref) (Huv : wire_partner_of A Ar a1 a2 r u = Some v),
        ~ exists (t : port_ref) (lu lv : list port_ref),
            t_chain A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) u lu /\ t_last lu = Some t /\ length lu = S k /\
            t_chain A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) v lv /\ t_last lv = Some t /\ length lv = S m).
  intros u v Huv k m Hexists.
  refine (well_founded_induction (Nat.lt_wf 0) P _ (M k m) k m eq_refl u v Huv Hexists).
  (* induction step: a strictly smaller measure cannot host such a pair *)
  intros mm Hlt k' m' Hk'm' u' v' Huv'.
  intro Hexists'.
  destruct Hexists' as [t [lu [lv [Hlu [Hlulu [Hlenlu [Hlv [Hlvlv Hlenlv]]]]]]]].
  assert (Hwpv : wire_partner_of A Ar a1 a2 r v' = Some u').
  { exact (wire_partner_sym A Ar a1 a2 r Hneq Hconn u' v' Huv'). }
  destruct k' as [| [|k2'']].
  { (* ===== k' = 0: lu = [u'], so t = u' ===== *)
    assert (Hlu1 : lu = u' :: nil).
    { apply (t_chain_len1 A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) u' lu Hlu).
      change (length lu = 1) in Hlenlu. exact Hlenlu. }
    subst lu.
    simpl in Hlulu. injection Hlulu as Htu. subst t.
    destruct m' as [|m1'].
    { (* ---- m' = 0: lv = [v'], t = v' = u': a self-partner ---- *)
      assert (Hlv1 : lv = v' :: nil).
      { apply (t_chain_len1 A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) v' lv Hlv).
        change (length lv = 1) in Hlenlv. exact Hlenlv. }
      subst lv.
      simpl in Hlvlv. injection Hlvlv as Htv. subst v'.
      apply (wire_partner_distinct A Ar a1 a2 r Hneq Hconn u' u' Huv'). reflexivity. }
    { (* ---- m' >= 1 ---- *)
      destruct m1' as [|m3'].
      { (* m' = 1: lv = [v', u']; the step v' -> u' resolves through v' itself *)
        assert (Hlv_len : 1 < length lv).
        { change (length lv = 2) in Hlenlv. lia. }
        destruct (t_chain_head2 A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) v' lv Hlv Hlv_len)
          as [s1 [rest5 [Hlv_shape [Hstep_v Hchain_s1]]]].
        subst lv.
        destruct rest5 as [|x rest6].
        { (* rest5 = nil: lv = v' :: s1 :: nil, length 2 *)
          simpl in Hlvlv. injection Hlvlv as Hs1u. subst s1.
          destruct (t_step_Some_char A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) v' u' Hstep_v)
            as [f [Hfe [Hib Hwpf]]].
          assert (Hfv : f = v').
          { apply (wire_partner_inj A Ar a1 a2 r Hneq Hconn u' f v' Hwpf Hwpv). }
          subst f.
          apply (t_far_distinct A Ar N Hwf v' v' Hfe). reflexivity. }
        { (* rest5 = x :: rest6: length >= 3 contradicts length 2 *)
          exfalso. simpl in Hlenlv. lia. } }
      { (* m' >= 2: descend to (S m3', 1) *)
        assert (Hlv_len : 1 < length lv).
        { change (length lv = S (S (S m3'))) in Hlenlv. lia. }
        destruct (t_chain_peel_last A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) v' lv Hlv Hlv_len)
          as [prev [last [lmid [Hlast_lv [Hlast_lmid [Hstep_prev [Hchain_lmid Hdecomp]]]]]]].
        assert (Hlast_u : last = u').
        { pose proof (eq_trans (eq_sym Hlast_lv) Hlvlv) as Hsu.
          injection Hsu as Hll. exact Hll. }
        subst last.
        destruct (t_step_Some_char A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) prev u' Hstep_prev)
          as [g [Hfe_g [Hib_g Hwp_g]]].
        assert (Hg : g = v').
        { apply (wire_partner_inj A Ar a1 a2 r Hneq Hconn u' g v' Hwp_g Hwpv). }
        subst g.
        destruct (t_chain_head2 A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) v' lv Hlv Hlv_len)
          as [s1 [rest5 [Hlv_shape [Hstep_v Hchain_s1]]]].
        rewrite Hlv_shape in Hlvlv.
        rewrite Hlv_shape in Hlenlv.
        destruct (t_step_Some_char A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) v' s1 Hstep_v)
          as [f [Hfe_f [Hib_f Hwp_f]]].
        assert (Hprev_f : prev = f).
        { apply (far_endpoint_same_far_eq A Ar N Hwf prev f v').
          exact Hfe_g. exact (far_endpoint_sym A Ar N Hwf v' f Hfe_f). }
        subst prev.
        assert (Hwp_s1 : wire_partner_of A Ar a1 a2 r s1 = Some f).
        { exact (wire_partner_sym A Ar a1 a2 r Hneq Hconn f s1 Hwp_f). }
        assert (Htstep_f : t_step A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) f = Some u').
        { unfold t_step. simpl.
          assert (Hfe_fv : far_endpoint A N f = Some v').
          { exact (far_endpoint_sym A Ar N Hwf v' f Hfe_f). }
          rewrite Hfe_fv.
          assert (Hib_v : is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 v' = true).
          { exact (wire_partner_Some_is_bound A Ar a1 a2 r Hneq Hconn u' v' Huv'). }
          rewrite Hib_v.
          rewrite Hwpv.
          simpl. reflexivity. }
        assert (Hchain_f : t_chain A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) f (f :: u' :: nil)).
        { exact (tc_cons A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) f u' nil Htstep_f
                        (tc_base A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) u')). }
        assert (Hbound : 0 <= M (S m3') 1 < mm).
        { rewrite <- Hk'm'. cbn. lia. }
        apply (Hlt (M (S m3') 1) Hbound (S m3') 1 eq_refl s1 f Hwp_s1).
        exists u', (s1 :: rest5), (f :: u' :: nil).
        split. { exact Hchain_s1. }
        split.
        { rewrite <- (t_last_cons v' (s1 :: rest5) (cons_ne_nil s1 rest5)).
          exact Hlvlv. }
        split.
        { simpl in Hlenlv. injection Hlenlv as Hll.
          simpl. rewrite Hll. reflexivity. }
        split. { exact Hchain_f. }
        split. { simpl. reflexivity. }
        { simpl. reflexivity. } } } }
  { (* ===== k' = 1: lu = [u', p1], so t = p1 ===== *)
    assert (Hlu_len : 1 < length lu).
    { change (length lu = 2) in Hlenlu. lia. }
    destruct (t_chain_head2 A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) u' lu Hlu Hlu_len)
      as [p1 [rest1 [Hlu_shape [Hstep_u Hchain_p1]]]].
    subst lu.
    destruct rest1 as [|x rest2].
    { (* rest1 = nil: lu = u' :: p1 :: nil, length 2 *)
      simpl in Hlulu. injection Hlulu as Hp1t. subst t.
      destruct m' as [|m1'].
      { (* m' = 0: lv = [v'], t = v' = p1; step u' -> v' resolves through u' *)
        assert (Hlv1 : lv = v' :: nil).
        { apply (t_chain_len1 A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) v' lv Hlv).
          change (length lv = 1) in Hlenlv. exact Hlenlv. }
        subst lv.
        simpl in Hlvlv. injection Hlvlv as Hvp1. subst v'.
        destruct (t_step_Some_char A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) u' p1 Hstep_u)
          as [f [Hfe [Hib Hwpf]]].
        assert (Hfu : f = u').
        { apply (wire_partner_inj A Ar a1 a2 r Hneq Hconn p1 f u' Hwpf Huv'). }
        subst f.
        apply (t_far_distinct A Ar N Hwf u' u' Hfe). reflexivity. }
      { (* m' >= 1: peel the last step of lv; it lands on p1, so (u', v') descends to (0, m1') *)
        assert (Hlv_len : 1 < length lv).
        { change (length lv = S (S m1')) in Hlenlv. lia. }
        destruct (t_chain_peel_last A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) v' lv Hlv Hlv_len)
          as [prev [last [lmid [Hlast_lv [Hlast_lmid [Hstep_prev [Hchain_lmid Hdecomp]]]]]]].
        assert (Hlast_p1 : last = p1).
        { rewrite Hlast_lv in Hlvlv. injection Hlvlv as Hll. exact Hll. }
        subst last.
        assert (Hprev_u : prev = u').
        { exact (eq_sym (t_step_pre_unique A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) Hneq Hwf Hconn u' prev p1 Hstep_u Hstep_prev)). }
        subst prev.
        assert (Hbound : 0 <= M 0 m1' < mm).
        { rewrite <- Hk'm'. cbn. lia. }
        apply (Hlt (M 0 m1') Hbound 0 m1' eq_refl u' v' Huv').
        exists u', (u' :: nil), lmid.
        split. { exact (tc_base A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) u'). }
        split. { simpl. reflexivity. }
        split. { simpl. reflexivity. }
        split. { exact Hchain_lmid. }
        split. { exact Hlast_lmid. }
        { change (length lmid = S m1').
          rewrite Hdecomp in Hlenlv.
          simpl in Hlenlv.
          rewrite (length_app lmid (p1 :: nil)) in Hlenlv.
          simpl in Hlenlv. lia. } } }
    { (* rest1 = x :: rest2: length >= 3 contradicts length 2 *)
      exfalso. simpl in Hlenlu. lia. } }
  { (* ===== k' >= 2 ===== *)
    assert (Hlu_len : 1 < length lu).
    { change (length lu = S (S (S k2''))) in Hlenlu. lia. }
    destruct (t_chain_peel_last A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) u' lu Hlu Hlu_len)
      as [pu [lu_last [lmid_u [Hlast_lu [Hlast_lmid_u [Hstep_pu [Hchain_lmid_u Hdecomp_u]]]]]]].
    destruct m' as [|m1'].
    { (* m' = 0: lv = [v'], t = v'; peel gives (p1, f) descending to (S k2'', 1) *)
      assert (Hlv1 : lv = v' :: nil).
      { apply (t_chain_len1 A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) v' lv Hlv).
        change (length lv = 1) in Hlenlv. exact Hlenlv. }
      subst lv.
      simpl in Hlvlv. injection Hlvlv as Hvt. subst t.
      assert (Hlu_last_v : lu_last = v').
      { pose proof (eq_trans (eq_sym Hlast_lu) Hlulu) as Hsu. injection Hsu as Hll. exact Hll. }
      subst lu_last.
      destruct (t_step_Some_char A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) pu v' Hstep_pu)
        as [g [Hfe_g [Hib_g Hwp_g]]].
      assert (Hg : g = u').
      { apply (wire_partner_inj A Ar a1 a2 r Hneq Hconn v' g u' Hwp_g Huv'). }
      subst g.
      destruct (t_chain_head2 A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) u' lu Hlu Hlu_len)
        as [p1 [rest1 [Hlu_shape [Hstep_u Hchain_p1]]]].
      rewrite Hlu_shape in Hlulu.
      rewrite Hlu_shape in Hlenlu.
      subst lu.
      destruct (t_step_Some_char A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) u' p1 Hstep_u)
        as [f [Hfe_f [Hib_f Hwp_f]]].
      assert (Hpu_f : pu = f).
      { apply (far_endpoint_same_far_eq A Ar N Hwf pu f u').
        exact Hfe_g.
        exact (far_endpoint_sym A Ar N Hwf u' f Hfe_f). }
      subst pu.
      assert (Hwp_p1 : wire_partner_of A Ar a1 a2 r p1 = Some f).
      { exact (wire_partner_sym A Ar a1 a2 r Hneq Hconn f p1 Hwp_f). }
      assert (Htstep_f : t_step A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) f = Some v').
      { unfold t_step. simpl.
        assert (Hfe_fu : far_endpoint A N f = Some u').
        { exact (far_endpoint_sym A Ar N Hwf u' f Hfe_f). }
        rewrite Hfe_fu.
        assert (Hib_u : is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 u' = true).
        { exact (wire_partner_Some_is_bound A Ar a1 a2 r Hneq Hconn v' u' Hwpv). }
        rewrite Hib_u.
        rewrite Huv'.
        simpl. reflexivity. }
      assert (Hchain_f : t_chain A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) f (f :: v' :: nil)).
      { exact (tc_cons A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) f v' nil Htstep_f
                      (tc_base A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) v')). }
      assert (Hbound : 0 <= M (S k2'') 1 < mm).
      { rewrite <- Hk'm'. cbn. lia. }
      apply (Hlt (M (S k2'') 1) Hbound (S k2'') 1 eq_refl p1 f Hwp_p1).
      exists v', (p1 :: rest1), (f :: v' :: nil).
      split. { exact Hchain_p1. }
      split.
      { rewrite <- (t_last_cons u' (p1 :: rest1) (cons_ne_nil p1 rest1)).
        exact Hlulu. }
      split.
      { change (length (p1 :: rest1) = S (S k2'')).
        simpl in Hlenlu. injection Hlenlu as Hll.
        simpl. rewrite Hll. reflexivity. }
      split. { exact Hchain_f. }
      split. { simpl. reflexivity. }
      { simpl. reflexivity. } }
    { (* m' >= 1: peel the last step of both; they land on the same port, (u', v') descends *)
      assert (Hlv_len : 1 < length lv).
      { change (length lv = S (S m1')) in Hlenlv. lia. }
      destruct (t_chain_peel_last A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) v' lv Hlv Hlv_len)
        as [pv [lv_last [lmid_v [Hlast_lv [Hlast_lmid_v [Hstep_pv [Hchain_lmid_v Hdecomp_v]]]]]]].
      assert (Hlu_last_eq : lu_last = lv_last).
      { rewrite Hlast_lu in Hlulu. rewrite Hlast_lv in Hlvlv.
        injection Hlulu as Hll. subst lu_last.
        injection Hlvlv as Hll2. exact (eq_sym Hll2). }
      subst lv_last.
      assert (Hpu_pv : pu = pv).
      { apply (t_step_pre_unique A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) Hneq Hwf Hconn pu pv lu_last Hstep_pu Hstep_pv). }
      subst pv.
      assert (Hbound : 0 <= M (S k2'') m1' < mm).
      { rewrite <- Hk'm'.
        change (0 <= S k2'' + m1' + max (S k2'') m1' < S (S k2'') + S m1' + max (S (S k2'')) (S m1')).
        lia. }
      apply (Hlt (M (S k2'') m1') Hbound (S k2'') m1' eq_refl u' v' Huv').
      exists pu, lmid_u, lmid_v.
      split. { exact Hchain_lmid_u. }
      split. { exact Hlast_lmid_u. }
      split.
      { change (length lmid_u = S (S k2'')).
        rewrite Hdecomp_u in Hlenlu.
        simpl in Hlenlu.
        rewrite (length_app lmid_u (lu_last :: nil)) in Hlenlu.
        simpl in Hlenlu. lia. }
      split. { exact Hchain_lmid_v. }
      split. { exact Hlast_lmid_v. }
      { change (length lmid_v = S m1').
        rewrite Hdecomp_v in Hlenlv.
        simpl in Hlenlv.
        rewrite (length_app lmid_v (lu_last :: nil)) in Hlenlv.
        simpl in Hlenlv. lia. } } }
Qed.

(** The two ends of a materialized wire link are distinct. If they coincided,
    the two resolution chains — one from each of the wire's boundary positions,
    which are wire partners — would both terminate at a port whose far endpoint
    is that common end. By [far_endpoint_same_far_eq] the two terminal ports
    coincide, so the two wire partners' [t_chain]s meet, contradicting
    [wire_partner_chains_disjoint]. *)
Lemma wire_link_ends_distinct (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (Hneq : a1 <> a2)
      (Hwf : well_formed A Ar N)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (Hrhs : well_formed A Ar (ru_rhs r))
      (c : connection A) (Hc : In c (ru_conn r))
      (l : port_ref * port_ref) (Hl : wire_link A Ar N a1 a2 r c = Some l) :
  fst l <> snd l.
Proof.
  intro Heq.
  pose proof (wire_link_Some_char A Ar N a1 a2 r c l Hl) as Hwc.
  destruct Hwc as [i [j [qi [qj [Hwp [Hfe1 [Hfe2 Hlmk]]]]]]].
  set (aa := Ar (fst (ru_lhs r))).
  set (ab := Ar (snd (ru_lhs r))).
  set (bi := bound_port_of_pos aa ab a1 a2 i).
  set (bj := bound_port_of_pos aa ab a1 a2 j).
  assert (Hqiqj : qi = qj).
  { rewrite Hlmk in Heq.
    unfold mk_link in Heq.
    destruct (PortRefOrder.leb qi qj) eqn:Hleb.
    { simpl in Heq. exact Heq. }
    { simpl in Heq. exact (eq_sym Heq). } }
  subst qj.
  (* bi and bj are wire partners. *)
  assert (Hi : i < aa + ab).
  { exact (conn_pos_in_range A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn c Hc i
           (proj1 (wire_positions_contains A c i j Hwp))). }
  assert (Hwpb : wire_partner_of A Ar a1 a2 r bi = Some bj).
  { exact (wire_partner_of_bound_pos A Ar a1 a2 r Hneq Hconn c Hc i j Hwp Hi). }
  (* Each _ho resolution is either plain or a fresh hand-off target. *)
  pose proof (resolve_ho_split A Ar N a1 a2 r (aa + ab) bi qi Hfe1) as Hsplit_i.
  pose proof (resolve_ho_split A Ar N a1 a2 r (aa + ab) bj qi Hfe2) as Hsplit_j.
  destruct Hsplit_i as [Hfe1p|Hho_i].
  - (* bi resolves plainly to qi *)
    destruct Hsplit_j as [Hfe2p|Hho_j].
    + (* both plain: existing chain-disjointness argument *)
      pose proof (resolve_gives_t_chain A Ar N a1 a2 r (aa + ab) bi qi Hfe1p) as Hch_i.
      destruct Hch_i as [tl_i [t_i [Hchain_i [Hlast_i [Hfe_t_i Hnb_i]]]]].
      pose proof (resolve_gives_t_chain A Ar N a1 a2 r (aa + ab) bj qi Hfe2p) as Hch_j.
      destruct Hch_j as [tl_j [t_j [Hchain_j [Hlast_j [Hfe_t_j Hnb_j]]]]].
      assert (Htt : t_i = t_j).
      { apply (far_endpoint_same_far_eq A Ar N Hwf t_i t_j qi).
        exact Hfe_t_i. exact Hfe_t_j. }
      subst t_j.
      exfalso.
      apply (wire_partner_chains_disjoint A Ar N Hwf a1 a2 Hneq r Hconn bi bj Hwpb
             (length tl_i) (length tl_j)).
      exists t_i, (bi :: tl_i), (bj :: tl_j).
      split. { exact Hchain_i. }
      split. { exact Hlast_i. }
      split. { simpl. reflexivity. }
      split. { exact Hchain_j. }
      split. { exact Hlast_j. }
      { simpl. reflexivity. }
    + (* bj resolves to a fresh hand-off target: qi is freshened,
         but also a far endpoint in N (from the plain resolution of bi) *)
      destruct Hho_j as [prj [Hhj Heq_pho_j]].
      pose proof (resolve_gives_t_chain A Ar N a1 a2 r (aa + ab) bi qi Hfe1p) as Hch_i.
      destruct Hch_i as [tl_i [t_i [Hchain_i [Hlast_i [Hfe_t_i Hnb_i]]]]].
      pose proof (far_endpoint_in_Some A (nt_links N) t_i qi Hfe_t_i) as Hlink.
      destruct Hlink as [ll [Hll [Hle_t Hle_qi]]].
      destruct qi as [y q].
      pose proof (link_end_agent_present A Ar N Hwf ll Hll (y, q) Hle_qi) as Hhasa.
      exfalso.
      symmetry in Heq_pho_j.
      exact (freshen_pr_not_agent_of_N A N prj y q Heq_pho_j Hhasa).
  - (* bi resolves to a fresh hand-off target *)
    destruct Hsplit_j as [Hfe2p|Hho_j].
    + (* symmetric: qi is freshened (from bi) but a far endpoint in N (from bj) *)
      destruct Hho_i as [pri [Hhi Heq_pho_i]].
      pose proof (resolve_gives_t_chain A Ar N a1 a2 r (aa + ab) bj qi Hfe2p) as Hch_j.
      destruct Hch_j as [tl_j [t_j [Hchain_j [Hlast_j [Hfe_t_j Hnb_j]]]]].
      pose proof (far_endpoint_in_Some A (nt_links N) t_j qi Hfe_t_j) as Hlink.
      destruct Hlink as [ll [Hll [Hle_t Hle_qi]]].
      destruct qi as [y q].
      pose proof (link_end_agent_present A Ar N Hwf ll Hll (y, q) Hle_qi) as Hhasa.
      exfalso.
      symmetry in Heq_pho_i.
      exact (freshen_pr_not_agent_of_N A N pri y q Heq_pho_i Hhasa).
    + (* both hand-off: both resolutions reach hand-off terminals producing qi;
          the two t-chains (from wire partners bi and bj) would end at the same
          port, contradicting chain disjointness *)
      pose proof (resolve_ho_gives_t_chain A Ar N a1 a2 r Hconn (aa + ab) bi qi Hfe1) as Hch_i.
      destruct Hch_i as [tl_i [t_i [Hchain_i [Hlast_i Hdisj_i]]]].
      pose proof (resolve_ho_gives_t_chain A Ar N a1 a2 r Hconn (aa + ab) bj qi Hfe2) as Hch_j.
      destruct Hch_j as [tl_j [t_j [Hchain_j [Hlast_j Hdisj_j]]]].
      destruct Hdisj_i as [Hpi | Hho_i'].
      { (* bi's chain ends plainly at qi: qi is a far endpoint in N, but freshened *)
        destruct Hpi as [Hfe_t_i Hnb_i].
        destruct Hho_i as [pri [Hhi Heq_pho_i]].
        pose proof (far_endpoint_in_Some A (nt_links N) t_i qi Hfe_t_i) as Hlink.
        destruct Hlink as [ll [Hll [Hle_t Hle_qi]]].
        destruct qi as [y q].
        pose proof (link_end_agent_present A Ar N Hwf ll Hll (y, q) Hle_qi) as Hhasa.
        exfalso.
        symmetry in Heq_pho_i.
        exact (freshen_pr_not_agent_of_N A N pri y q Heq_pho_i Hhasa). }
      { (* bi's chain ends at a hand-off terminal f1 *)
        destruct Hho_i' as [f1 [i1 [c1 [p1 [Hfe1_t [Hib1 [Hwp1 [Hbp1 [Hcb1 [Hcin1 [Hhop1 Heq1]]]]]]]]]]].
        destruct Hdisj_j as [Hpj | Hho_j'].
        { (* bj's chain ends plainly at qi: symmetric contradiction *)
          destruct Hpj as [Hfe_t_j Hnb_j].
          destruct Hho_j as [prj [Hhj Heq_pho_j]].
          pose proof (far_endpoint_in_Some A (nt_links N) t_j qi Hfe_t_j) as Hlink.
          destruct Hlink as [ll [Hll [Hle_t Hle_qi]]].
          destruct qi as [y q].
          pose proof (link_end_agent_present A Ar N Hwf ll Hll (y, q) Hle_qi) as Hhasa.
          exfalso.
          symmetry in Heq_pho_j.
          exact (freshen_pr_not_agent_of_N A N prj y q Heq_pho_j Hhasa). }
        { (* both chains end at hand-off terminals f1, f2 *)
          destruct Hho_j' as [f2 [i2 [c2 [p2 [Hfe2_t [Hib2 [Hwp2 [Hbp2 [Hcb2 [Hcin2 [Hhop2 Heq2]]]]]]]]]]].
          (* qi = freshen_pr A N p1 = freshen_pr A N p2: p1 = p2 *)
          rewrite Heq1 in Heq2.
          apply (freshen_pr_inj A N p1 p2) in Heq2. subst p2.
          (* same hand-off port at positions i1, i2: i1 = i2 *)
          assert (Hii : i1 = i2).
          { exact (handoff_ports_distinct_positions A Ar r Hconn Hrhs i1 i2 c1 c2
                   Hcb1 Hcb2 Hcin1 Hcin2 p1 p1 Hhop1 Hhop2 eq_refl). }
          subst i2.
          (* f1 = f2 = bound_port_of_pos i1 *)
          assert (Hi1 : i1 < aa + ab).
          { exact (bound_pos_of_Some_range aa ab a1 a2 f1 i1 Hbp1). }
          assert (Hf1 : f1 = bound_port_of_pos aa ab a1 a2 i1).
          { exact (bound_pos_of_Some_inv aa ab a1 a2 Hneq f1 i1 Hi1 Hbp1). }
          assert (Hf2 : f2 = bound_port_of_pos aa ab a1 a2 i1).
          { exact (bound_pos_of_Some_inv aa ab a1 a2 Hneq f2 i1 Hi1 Hbp2). }
          subst f1 f2.
          (* both chains end at the same port *)
          assert (Htt : t_i = t_j).
          { apply (far_endpoint_same_far_eq A Ar N Hwf t_i t_j
                   (bound_port_of_pos aa ab a1 a2 i1)).
            exact Hfe1_t. exact Hfe2_t. }
          subst t_j.
          exfalso.
          apply (wire_partner_chains_disjoint A Ar N Hwf a1 a2 Hneq r Hconn bi bj Hwpb
                 (length tl_i) (length tl_j)).
          exists t_i, (bi :: tl_i), (bj :: tl_j).
          split. { exact Hchain_i. }
          split. { exact Hlast_i. }
          split. { simpl. reflexivity. }
          split. { exact Hchain_j. }
          split. { exact Hlast_j. }
          { simpl. reflexivity. } } }
Qed.


(** Mirror step: if t_step p = Some q and p is a boundary port, then there is
   f with wire_partner_of q = Some f and t_step f = wire_partner_of p. *)
Lemma t_step_mirror (A : Type) (Ar : A -> nat) (N : Net A)
      (a1 a2 : nat) (r : Rule A) (aa ab : nat)
      (Hneq : a1 <> a2) (Hwf : well_formed A Ar N)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (p q : port_ref)
      (Hstep : t_step A Ar N a1 a2 r aa ab p = Some q)
      (Hpbound : is_bound_port aa ab a1 a2 p = true) :
  exists f, wire_partner_of A Ar a1 a2 r q = Some f /\
            t_step A Ar N a1 a2 r aa ab f = wire_partner_of A Ar a1 a2 r p.
Proof.
  destruct (t_step_Some_char A Ar N a1 a2 r aa ab p q Hstep) as [f [Hfe [Hbound Hwp]]].
  exists f.
  split.
  - exact (wire_partner_sym A Ar a1 a2 r Hneq Hconn f q Hwp).
  - assert (Hfesym : far_endpoint A N f = Some p).
    { exact (far_endpoint_sym A Ar N Hwf p f Hfe). }
    change (t_step A Ar N a1 a2 r aa ab f = wire_partner_of A Ar a1 a2 r p).
    unfold t_step.
    rewrite Hfesym.
    cbn.
    rewrite Hpbound.
    reflexivity.
Qed.

(** The last element of a list is an element of the list. *)
Lemma t_last_In (l : list port_ref) (x : port_ref) : t_last l = Some x -> In x l.
Proof.
  induction l as [|h tl IH].
  - intro H. inversion H.
  - intro H. destruct tl as [|x' tl'].
    + simpl in H. injection H as Hh. subst h. left. reflexivity.
    + simpl in H. apply IH in H. right. exact H.
Qed.

(* A t_chain is a non-empty list. *)
(** Two t_chains ending at the same terminal port are comparable: one start
   lies in the other's chain. *)
Lemma t_chain_common_terminal (A : Type) (Ar : A -> nat) (N : Net A)
      (a1 a2 : nat) (r : Rule A) (aa ab : nat)
      (Hneq : a1 <> a2) (Hwf : well_formed A Ar N)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (b1 b2 : port_ref) (l1 l2 : list port_ref)
      (Hc1 : t_chain A Ar N a1 a2 r aa ab b1 l1)
      (Hc2 : t_chain A Ar N a1 a2 r aa ab b2 l2)
      (t : port_ref) (Ht1 : t_last l1 = Some t) (Ht2 : t_last l2 = Some t) :
  (exists l, t_chain A Ar N a1 a2 r aa ab b1 l /\ In b2 l)
  \/ (exists l, t_chain A Ar N a1 a2 r aa ab b2 l /\ In b1 l).
Proof.
  set (P := fun (mm : nat) => forall (b1 b2 : port_ref) (l1 l2 : list port_ref)
        (Hc1 : t_chain A Ar N a1 a2 r aa ab b1 l1)
        (Hc2 : t_chain A Ar N a1 a2 r aa ab b2 l2)
        (t : port_ref) (Ht1 : t_last l1 = Some t) (Ht2 : t_last l2 = Some t),
        length l1 + length l2 = mm ->
        (exists l, t_chain A Ar N a1 a2 r aa ab b1 l /\ In b2 l)
        \/ (exists l, t_chain A Ar N a1 a2 r aa ab b2 l /\ In b1 l)).
  refine (well_founded_induction (Nat.lt_wf 0) P _ (length l1 + length l2)
           b1 b2 l1 l2 Hc1 Hc2 t Ht1 Ht2 eq_refl).
  intros mm Hlt b1' b2' l1' l2' Hc1' Hc2' t' Ht1' Ht2' Hsum.
  destruct (classic (exists l, t_chain A Ar N a1 a2 r aa ab b1' l /\ In b2' l)) as [Hfwd|Hnfwd].
  { left. exact Hfwd. }
  destruct (classic (exists l, t_chain A Ar N a1 a2 r aa ab b2' l /\ In b1' l)) as [Hrev|Hnrev].
  { right. exact Hrev. }
  assert (Hlen1 : 1 < length l1').
  { assert (Hne1 : l1' <> nil).
    { exact (t_chain_nonempty A Ar N a1 a2 r aa ab b1' l1' Hc1'). }
    assert (Hge1 : 1 <= length l1').
    { destruct l1' as [|h ht].
      { exfalso. apply Hne1. reflexivity. }
      simpl. lia. }
    assert (Hneq1 : length l1' <> 1).
    { intro Heq.
      assert (Hl1 : l1' = b1' :: nil).
      { apply (t_chain_len1 A Ar N a1 a2 r aa ab b1' l1' Hc1'). exact Heq. }
      subst l1'.
      simpl in Ht1'. injection Ht1' as Htb. subst t'.
      apply Hnrev.
      exists l2'. split. { exact Hc2'. }
      { exact (t_last_In l2' b1' Ht2'). } }
    lia. }
  assert (Hlen2 : 1 < length l2').
  { assert (Hne2 : l2' <> nil).
    { exact (t_chain_nonempty A Ar N a1 a2 r aa ab b2' l2' Hc2'). }
    assert (Hge2 : 1 <= length l2').
    { destruct l2' as [|h ht].
      { exfalso. apply Hne2. reflexivity. }
      simpl. lia. }
    assert (Hneq2 : length l2' <> 1).
    { intro Heq.
      assert (Hl2 : l2' = b2' :: nil).
      { apply (t_chain_len1 A Ar N a1 a2 r aa ab b2' l2' Hc2'). exact Heq. }
      subst l2'.
      simpl in Ht2'. injection Ht2' as Htb. subst t'.
      apply Hnfwd.
      exists l1'. split. { exact Hc1'. }
      { exact (t_last_In l1' b2' Ht1'). } }
    lia. }
  destruct (t_chain_peel_last A Ar N a1 a2 r aa ab b1' l1' Hc1' Hlen1)
    as [p1 [last1 [lmid1 [Hlast_l1 [Hlast_mid1 [Hstep_p1 [Hchain_mid1 Hdecomp1]]]]]]].
  destruct (t_chain_peel_last A Ar N a1 a2 r aa ab b2' l2' Hc2' Hlen2)
    as [p2 [last2 [lmid2 [Hlast_l2 [Hlast_mid2 [Hstep_p2 [Hchain_mid2 Hdecomp2]]]]]]].
  assert (Hlast1t : last1 = t').
  { pose proof (eq_trans (eq_sym Hlast_l1) Ht1') as Hs. injection Hs as Hll. exact Hll. }
  assert (Hlast2t : last2 = t').
  { pose proof (eq_trans (eq_sym Hlast_l2) Ht2') as Hs. injection Hs as Hll. exact Hll. }
  subst last1 last2.
  assert (Hp : p1 = p2).
  { apply (t_step_pre_unique A Ar N a1 a2 r aa ab Hneq Hwf Hconn p1 p2 t').
    exact Hstep_p1. exact Hstep_p2. }
  subst p2.
  assert (Hbound : 0 <= length lmid1 + length lmid2 < mm).
  { rewrite Hdecomp1 in Hsum. rewrite Hdecomp2 in Hsum.
    rewrite (length_app lmid1 (t' :: nil)) in Hsum.
    rewrite (length_app lmid2 (t' :: nil)) in Hsum.
    simpl in Hsum. lia. }
  apply (Hlt (length lmid1 + length lmid2) Hbound b1' b2' lmid1 lmid2
         Hchain_mid1 Hchain_mid2 p1 Hlast_mid1 Hlast_mid2 eq_refl).
Qed.

(** If f lies in a t_chain l from b and t_step f = Some g, then either g is
   already in l, or f is the last element of l. *)
Lemma t_chain_step_in_or_last (A : Type) (Ar : A -> nat) (N : Net A)
      (a1 a2 : nat) (r : Rule A) (aa ab : nat) (b : port_ref) (l : list port_ref)
      (Hchain : t_chain A Ar N a1 a2 r aa ab b l)
      (f g : port_ref) (Hf : In f l) (Hstep : t_step A Ar N a1 a2 r aa ab f = Some g) :
  In g l \/ t_last l = Some f.
Proof.
  induction Hchain.
  - simpl.
    destruct Hf as [Hfb|Hftl].
    + subst f. right. reflexivity.
    + inversion Hftl.
  - destruct Hf as [Hfb|Hftl].
    + subst f.
      pose proof (eq_trans (eq_sym H) Hstep) as Hgg.
      injection Hgg as Hgb. subst g.
      left. right. left. reflexivity.
    + pose proof (IHHchain Hftl) as Hih.
      destruct Hih as [Hgin|Hflast].
      * left. right. exact Hgin.
      * right.
        rewrite (t_last_cons b (b' :: tl) (cons_ne_nil b' tl)).
        exact Hflast.
Qed.

(** If f lies in a t_chain l from b, g = t_step f, and g is NOT in l, then f
   is the last element of l. *)
Lemma t_chain_last_of_not_in (A : Type) (Ar : A -> nat) (N : Net A)
      (a1 a2 : nat) (r : Rule A) (aa ab : nat) (b : port_ref) (l : list port_ref)
      (Hchain : t_chain A Ar N a1 a2 r aa ab b l)
      (f g : port_ref) (Hf : In f l) (Hstep : t_step A Ar N a1 a2 r aa ab f = Some g)
      (Hng : ~ In g l) :
  t_last l = Some f.
Proof.
  pose proof (t_chain_step_in_or_last A Ar N a1 a2 r aa ab b l Hchain f g Hf Hstep) as Hdisj.
  destruct Hdisj as [Hgin|Hflast].
  - exfalso. apply Hng. exact Hgin.
  - exact Hflast.
Qed.

(** If x is in a t_chain from b and t_step x = Some y, then there is a t_chain
   from b containing y. (We can "extend through" x to reach y.) *)
Lemma t_chain_extend_through (A : Type) (Ar : A -> nat) (N : Net A)
      (a1 a2 : nat) (r : Rule A) (aa ab : nat)
      (b : port_ref) (l : list port_ref) (x y : port_ref)
      (Hchain : t_chain A Ar N a1 a2 r aa ab b l)
      (Hx : In x l)
      (Hstep : t_step A Ar N a1 a2 r aa ab x = Some y) :
  exists l', t_chain A Ar N a1 a2 r aa ab b l' /\ In y l'.
Proof.
  induction Hchain.
  - (* tc_base: l = b :: nil *)
    simpl in Hx.
    destruct Hx as [Hxb|Hxnil].
    { subst x.
      exists (b :: y :: nil).
      split.
      { apply tc_cons. { exact Hstep. } { apply tc_base. } }
      { right. left. reflexivity. } }
    { exfalso. exact Hxnil. }
  - (* tc_cons: l = b :: b' :: tl; H : t_step b = Some b'; Hchain : t_chain b' (b' :: tl) *)
    simpl in Hx.
    destruct Hx as [Hxb|Hxtl].
    + (* x = b *)
      subst x.
      exists (b :: y :: nil).
      split.
      { apply tc_cons. { exact Hstep. } { apply tc_base. } }
      { right. left. reflexivity. }
    + (* x is in b' :: tl *)
      pose proof (IHHchain Hxtl) as Hih.
      destruct Hih as [l' [Hchain' Hyn]].
      exists (b :: l').
      split.
      { (* Need: t_chain b (b :: l'). From H : t_step b = Some b' and Hchain' : t_chain b' l'. *)
        inversion Hchain'.
        { subst l'. refine (tc_cons _ _ _ _ _ _ _ _ _ _ _ H Hchain'). }
        { subst l'. refine (tc_cons _ _ _ _ _ _ _ _ _ _ _ H Hchain'). } }
      { right. exact Hyn. }
Qed.

(** Mirror reachability: if v is in a t_chain from u, and all elements of the
   t_chain are boundary ports, then the partner of u is in a t_chain from the
   partner of v. (The mirror of a t_step path is a t_step path, reversed.) *)
Lemma t_step_mirror_reach (A : Type) (Ar : A -> nat) (N : Net A)
      (a1 a2 : nat) (r : Rule A) (aa ab : nat)
      (Hneq : a1 <> a2) (Hwf : well_formed A Ar N)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (u v : port_ref) (l : list port_ref)
      (Hchain : t_chain A Ar N a1 a2 r aa ab u l)
      (Hvin : In v l)
      (Hbound : forall x, In x l -> is_bound_port aa ab a1 a2 x = true)
      (Hwire : forall x, In x l -> wire_partner_of A Ar a1 a2 r x <> None) :
  exists pu pv l',
    wire_partner_of A Ar a1 a2 r u = Some pu /\
    wire_partner_of A Ar a1 a2 r v = Some pv /\
    t_chain A Ar N a1 a2 r aa ab pv l' /\ In pu l'.
Proof.
  induction Hchain.
  - (* tc_base: l = b :: nil *)
    simpl in Hvin.
    destruct Hvin as [Hvb|Hvnil].
    { subst v.
      destruct (wire_partner_of A Ar a1 a2 r b) as [pu|] eqn:Hwpu.
      { exists pu, pu, (pu :: nil).
        refine (conj _ (conj _ (conj _ _))).
        { reflexivity. }
        { reflexivity. }
        { apply tc_base. }
        { left. reflexivity. } }
      { exfalso.
        assert (Hin : In b (b :: nil)). { left. reflexivity. }
        exact (Hwire b Hin Hwpu). } }
    { exfalso. exact Hvnil. }
  - (* tc_cons: l = b :: b' :: tl; H : t_step b = Some b'; Hchain : t_chain b' (b' :: tl) *)
    simpl in Hvin.
    destruct Hvin as [Hvb|Hvtl].
    + (* v = b *)
      subst v.
      destruct (wire_partner_of A Ar a1 a2 r b) as [pu|] eqn:Hwpu.
      { exists pu, pu, (pu :: nil).
        refine (conj _ (conj _ (conj _ _))).
        { reflexivity. }
        { reflexivity. }
        { apply tc_base. }
        { left. reflexivity. } }
      { exfalso.
        assert (Hin : In b (b :: b' :: tl)). { left. reflexivity. }
        exact (Hwire b Hin Hwpu). }
    + (* v is in b' :: tl *)
      assert (Hbound_tl : forall z, In z (b' :: tl) -> is_bound_port aa ab a1 a2 z = true).
      { intros z Hz. apply (Hbound z). right. exact Hz. }
      assert (Hwire_tl : forall z, In z (b' :: tl) -> wire_partner_of A Ar a1 a2 r z <> None).
      { intros z Hz. apply (Hwire z). right. exact Hz. }
      pose proof (IHHchain Hvtl Hbound_tl Hwire_tl) as Hih.
      destruct Hih as [px [pv [l' [Hwpx [Hwpv [Hchain' Hpxin]]]]]].
      (* Hwpx : wire_partner_of b' = Some px *)
      (* Hwpv : wire_partner_of v = Some pv *)
      (* Hchain' : t_chain pv l' *)
      (* Hpxin : In px l' *)
      destruct (wire_partner_of A Ar a1 a2 r b) as [pu|] eqn:Hwpu.
      { assert (Hbin : In b (b :: b' :: tl)). { left. reflexivity. }
        pose proof (t_step_mirror A Ar N a1 a2 r aa ab Hneq Hwf Hconn b b' H
            (Hbound b Hbin)) as Hmirror.
        destruct Hmirror as [f [Hwpf Hstep_f]].
        rewrite Hwpf in Hwpx.
        injection Hwpx as Hfpx. subst f.
        rewrite Hwpu in Hstep_f.
        pose proof (t_chain_extend_through A Ar N a1 a2 r aa ab pv l' px pu Hchain' Hpxin Hstep_f) as Hext.
        destruct Hext as [l'' [Hc Hy]].
        exists pu, pv, l''.
        refine (conj _ (conj _ (conj _ _))).
        { reflexivity. }
        { exact Hwpv. }
        { exact Hc. }
        { exact Hy. } }
      { exfalso.
        assert (Hbin : In b (b :: b' :: tl)). { left. reflexivity. }
        exact (Hwire b Hbin Hwpu). }
Qed.

(** If t_step b = None, the only t_chain from b is b :: nil. *)
Lemma t_chain_stop (A : Type) (Ar : A -> nat) (N : Net A)
      (a1 a2 : nat) (r : Rule A) (aa ab : nat)
      (b : port_ref) (l : list port_ref)
      (Hchain : t_chain A Ar N a1 a2 r aa ab b l)
      (Hstep : t_step A Ar N a1 a2 r aa ab b = None) :
  l = b :: nil.
Proof.
  induction Hchain.
  - reflexivity.
  - exfalso.
    change (t_step A Ar N a1 a2 r aa ab b = Some b') in H.
    rewrite Hstep in H.
    discriminate.
Qed.

(** Two t_chains from the same start, both ending at terminals, end at the
   same terminal. (The t_step path is deterministic and has a unique end.) *)
Lemma t_chain_terminal_unique (A : Type) (Ar : A -> nat) (N : Net A)
      (a1 a2 : nat) (r : Rule A) (aa ab : nat)
      (b : port_ref) (l1 l2 : list port_ref) (t1 t2 : port_ref)
      (Hc1 : t_chain A Ar N a1 a2 r aa ab b l1)
      (Hc2 : t_chain A Ar N a1 a2 r aa ab b l2)
      (Hlast1 : t_last l1 = Some t1)
      (Hstep1 : t_step A Ar N a1 a2 r aa ab t1 = None)
      (Hlast2 : t_last l2 = Some t2)
      (Hstep2 : t_step A Ar N a1 a2 r aa ab t2 = None) :
  t1 = t2.
Proof.
  generalize dependent Hstep2.
  generalize dependent Hlast2.
  generalize dependent t2.
  generalize dependent Hc2.
  generalize dependent l2.
  induction Hc1.
  - (* l1 = b :: nil *)
    intros l2 Hc2 t2 Hlast2 Hstep2.
    assert (Ht1b : t1 = b).
    { unfold t_last in Hlast1. simpl in Hlast1.
      destruct t1 as [ta tp]. destruct b as [ba bp].
      inversion Hlast1. subst ta tp. reflexivity. }
    subst t1.
    assert (Hl2 : l2 = b :: nil).
    { apply (t_chain_stop A Ar N a1 a2 r aa ab b l2 Hc2). exact Hstep1. }
    subst l2.
    assert (Ht2b : t2 = b).
    { unfold t_last in Hlast2. simpl in Hlast2.
      destruct t2 as [u v]. destruct b as [ba bp].
      inversion Hlast2. subst u v. reflexivity. }
    subst t2.
    reflexivity.
  - intros l2 Hc2 t2 Hlast2 Hstep2.
    assert (Hlast1' : t_last (b' :: tl) = Some t1).
    { rewrite (t_last_cons b (b' :: tl) (cons_ne_nil b' tl)) in Hlast1. exact Hlast1. }
    destruct l2 as [|h2 tl2].
    { exfalso. inversion Hc2. }
    { destruct tl2 as [|b'' tl'].
      { (* l2 = h2 :: nil *)
        inversion Hc2.
        subst h2.
        assert (Ht2b : t2 = b).
        { unfold t_last in Hlast2. simpl in Hlast2.
          destruct t2 as [u v]. destruct b as [ba bp].
          inversion Hlast2. subst u v. reflexivity. }
        subst t2.
        rewrite H in Hstep2. discriminate. }
      { (* l2 = h2 :: b'' :: tl' *)
        inversion Hc2.
        subst h2.
        subst b'0.
        assert (Hbb : b'' = b').
        { pose proof (eq_trans (eq_sym H2) H) as Htmp.
          destruct b'' as [bxa bxp]. destruct b' as [bpa bpb].
          inversion Htmp. subst bxa bxp. reflexivity. }
        subst b''.
        assert (Hlast2' : t_last (b' :: tl') = Some t2).
        { rewrite (t_last_cons b (b' :: tl') (cons_ne_nil b' tl')) in Hlast2.
          exact Hlast2. }
        apply (IHHc1 Hlast1' (b' :: tl') H4 t2 Hlast2' Hstep2). } }
Qed.

(** If b2 lies on a t_chain from b1 that ends at terminal bterm1, then any
   t_chain from b2 ending at a terminal bterm2 has bterm2 = bterm1. (The path
   from b2 is a suffix of the path from b1.) *)
Lemma t_chain_suffix_terminal (A : Type) (Ar : A -> nat) (N : Net A)
      (a1 a2 : nat) (r : Rule A) (aa ab : nat)
      (b1 b2 : port_ref) (l l' : list port_ref) (bterm1 bterm2 : port_ref)
      (Hchain : t_chain A Ar N a1 a2 r aa ab b1 l)
      (Hlast : t_last l = Some bterm1)
      (Hstep1 : t_step A Ar N a1 a2 r aa ab bterm1 = None)
      (Hvin : In b2 l)
      (Hc2 : t_chain A Ar N a1 a2 r aa ab b2 l')
      (Hlast2 : t_last l' = Some bterm2)
      (Hstep2 : t_step A Ar N a1 a2 r aa ab bterm2 = None) :
  bterm1 = bterm2.
Proof.
  generalize dependent Hstep2.
  generalize dependent Hlast2.
  generalize dependent bterm2.
  generalize dependent Hc2.
  generalize dependent l'.
  generalize dependent Hvin.
  generalize dependent b2.
  induction Hchain.
  - intros b2 Hvin l' Hc2 bterm2 Hlast2 Hstep2.
    assert (Ht1b : bterm1 = b).
    { unfold t_last in Hlast. simpl in Hlast.
      destruct bterm1 as [ta tp]. destruct b as [ba bp].
      inversion Hlast. subst ta tp. reflexivity. }
    subst bterm1.
    destruct Hvin as [Hvb|Hvnil].
    { subst b2.
      assert (Hlp : l' = b :: nil).
      { apply (t_chain_stop A Ar N a1 a2 r aa ab b l' Hc2). exact Hstep1. }
      subst l'.
      assert (Ht2b : bterm2 = b).
      { unfold t_last in Hlast2. simpl in Hlast2.
        destruct bterm2 as [u v]. destruct b as [ba bp].
        inversion Hlast2. subst u v. reflexivity. }
      subst bterm2.
      reflexivity. }
    { exfalso. inversion Hvnil. }
  - intros b2 Hvin l' Hc2 bterm2 Hlast2 Hstep2.
    assert (Hlast' : t_last (b' :: tl) = Some bterm1).
    { rewrite (t_last_cons b (b' :: tl) (cons_ne_nil b' tl)) in Hlast. exact Hlast. }
    destruct Hvin as [Hvb|Hvtl].
    { (* b2 = b *)
      subst b2.
      assert (Hchain_full : t_chain A Ar N a1 a2 r aa ab b (b :: b' :: tl)).
      { refine (tc_cons _ _ _ _ _ _ _ _ _ _ _ H Hchain). }
      apply (t_chain_terminal_unique A Ar N a1 a2 r aa ab b (b :: b' :: tl) l'
             bterm1 bterm2 Hchain_full Hc2 Hlast Hstep1 Hlast2 Hstep2). }
    { (* In b2 (b' :: tl) *)
      apply (IHHchain Hlast' b2 Hvtl l' Hc2 bterm2 Hlast2 Hstep2). }
Qed.

(** If l1 is a t_chain from b1 ending at a terminal, then any element of any
   t_chain from b1 is also in l1. (l1 is the full t_step path from b1.) *)
Lemma t_chain_absorb (A : Type) (Ar : A -> nat) (N : Net A)
      (a1 a2 : nat) (r : Rule A) (aa ab : nat)
      (b1 b2 : port_ref) (l l1 : list port_ref) (bterm1 : port_ref)
      (Hc1 : t_chain A Ar N a1 a2 r aa ab b1 l1)
      (Hlast1 : t_last l1 = Some bterm1)
      (Hstep1 : t_step A Ar N a1 a2 r aa ab bterm1 = None)
      (Hchain : t_chain A Ar N a1 a2 r aa ab b1 l)
      (Hvin : In b2 l) :
  In b2 l1.
Proof.
  generalize dependent Hstep1.
  generalize dependent Hlast1.
  generalize dependent bterm1.
  generalize dependent Hc1.
  generalize dependent l1.
  generalize dependent Hvin.
  generalize dependent b2.
  induction Hchain.
  - intros b2 Hvin l1 Hc1 bterm1 Hlast1 Hstep1.
    destruct Hvin as [Hvb|Hvnil].
    { subst b2.
      destruct l1 as [|h1 tl1].
      { exfalso. inversion Hc1. }
      { inversion Hc1.
        { left. reflexivity. }
        { left. reflexivity. } } }
    { exfalso. inversion Hvnil. }
  - intros b2 Hvin l1 Hc1 bterm1 Hlast1 Hstep1.
    destruct Hvin as [Hvb|Hvtl].
    { (* b2 = b *)
      subst b2.
      destruct l1 as [|h1 tl1].
      { exfalso. inversion Hc1. }
      { inversion Hc1.
        { left. reflexivity. }
        { left. reflexivity. } } }
    { (* In b2 (b' :: tl) *)
      destruct l1 as [|h1 tl1].
      { exfalso. inversion Hc1. }
      { destruct tl1 as [|b'' tl1'].
        { (* l1 = h1 :: nil *)
          inversion Hc1.
          subst h1.
          assert (Ht1b : bterm1 = b).
          { unfold t_last in Hlast1. simpl in Hlast1.
            destruct bterm1 as [ta tp]. destruct b as [ba bp].
            inversion Hlast1. subst ta tp. reflexivity. }
          subst bterm1.
          rewrite H in Hstep1. discriminate. }
        { (* l1 = h1 :: b'' :: tl1' *)
          inversion Hc1.
          subst h1.
          subst b'0.
          assert (Hbb : b'' = b').
          { pose proof (eq_trans (eq_sym H2) H) as Htmp.
            destruct b'' as [bxa bxp]. destruct b' as [bpa bpb].
            inversion Htmp. subst bxa bxp. reflexivity. }
          subst b''.
          assert (Hlast1' : t_last (b' :: tl1') = Some bterm1).
          { rewrite (t_last_cons b (b' :: tl1') (cons_ne_nil b' tl1')) in Hlast1.
            exact Hlast1. }
          assert (Hih : In b2 (b' :: tl1')).
          { apply (IHHchain b2 Hvtl (b' :: tl1') H4 bterm1 Hlast1' Hstep1). }
          right. exact Hih. } } }
Qed.

(** If b2 lies on a t_chain from b1, then resolve b1 = resolve b2 (both walk
   the same deterministic t_step path to the same terminal, hence the same
   far endpoint). *)
Lemma t_chain_same_resolve (A : Type) (Ar : A -> nat) (N : Net A)
      (a1 a2 : nat) (r : Rule A) (n : nat)
      (b1 b2 : port_ref) (l : list port_ref) (q1 q2 : port_ref)
      (Hchain : t_chain A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) b1 l)
      (Hvin : In b2 l)
      (Hres1 : resolve_wire_endpoint A Ar N a1 a2 r n b1 = Some q1)
      (Hres2 : resolve_wire_endpoint A Ar N a1 a2 r n b2 = Some q2) :
  q1 = q2.
Proof.
  destruct (resolve_gives_t_chain A Ar N a1 a2 r n b1 q1 Hres1)
    as [tl1 [bterm1 [Hc1 [Hlast1 [Hfe1 Hnb1]]]]].
  destruct (resolve_gives_t_chain A Ar N a1 a2 r n b2 q2 Hres2)
    as [tl2 [bterm2 [Hc2 [Hlast2 [Hfe2 Hnb2]]]]].
  assert (Hstep1 : t_step A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) bterm1 = None).
  { unfold t_step. rewrite Hfe1. cbn. rewrite Hnb1. reflexivity. }
  assert (Hstep2 : t_step A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) bterm2 = None).
  { unfold t_step. rewrite Hfe2. cbn. rewrite Hnb2. reflexivity. }
  assert (Hvin1 : In b2 (b1 :: tl1)).
  { apply (t_chain_absorb A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r)))
         b1 b2 l (b1 :: tl1) bterm1 Hc1 Hlast1 Hstep1 Hchain Hvin). }
  assert (Hterm : bterm1 = bterm2).
  { apply (t_chain_suffix_terminal A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r)))
         b1 b2 (b1 :: tl1) (b2 :: tl2) bterm1 bterm2
         Hc1 Hlast1 Hstep1 Hvin1 Hc2 Hlast2 Hstep2). }
  subst bterm2.
  pose proof (eq_trans (eq_sym Hfe1) Hfe2) as Hqq.
  destruct q1 as [qa qp]. destruct q2 as [ra rp].
  inversion Hqq. subst ra rp. reflexivity.
Qed.

(** A wire-boundary position has a wire partner. *)
Lemma wire_bound_pos_has_partner (A : Type) (Ar : A -> nat) (a1 a2 : nat) (r : Rule A)
      (e : port_ref) :
  is_wire_bound_pos A Ar a1 a2 r e = true ->
  wire_partner_of A Ar a1 a2 r e <> None.
Proof.
  intro Hwb.
  unfold is_wire_bound_pos in Hwb.
  destruct (bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 e) as [i|] eqn:Hbp.
  { destruct (conn_of_bound A (ru_conn r) i) as [c|] eqn:Hcob.
    { destruct (is_wire_conn A c) eqn:Hwic.
      { intro Hnone.
        unfold wire_partner_of in Hnone.
        destruct (wire_positions A c) as [[j k]|] eqn:Hwpc.
        { rewrite Hbp in Hnone. rewrite Hcob in Hnone. rewrite Hwpc in Hnone.
          destruct (port_ref_eqb e (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 j)) eqn:Heq.
          { discriminate Hnone. }
          { discriminate Hnone. } }
        { destruct c as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2];
            simpl in Hwic; try inversion Hwic.
          simpl in Hwpc. discriminate Hwpc. } }
      { inversion Hwb. } }
    { inversion Hwb. } }
  { inversion Hwb. }
Qed.

(** All elements of a t_chain from a wire-boundary position are wire-boundary
   positions. (t_step only advances to wire partners of wire-boundary ports.) *)
Lemma t_chain_elems_wire_bound (A : Type) (Ar : A -> nat) (N : Net A)
      (a1 a2 : nat) (r : Rule A) (aa ab : nat)
      (Hneq : a1 <> a2)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (b : port_ref) (l : list port_ref)
      (Hchain : t_chain A Ar N a1 a2 r aa ab b l)
      (Hwb : is_wire_bound_pos A Ar a1 a2 r b = true) :
  forall x, In x l -> is_wire_bound_pos A Ar a1 a2 r x = true.
Proof.
  induction Hchain.
  - intros x Hx. destruct Hx as [Hxb|Hxtl].
    { subst x. exact Hwb. }
    { inversion Hxtl. }
  - intros x Hx. destruct Hx as [Hxb|Hxtl].
    { subst x. exact Hwb. }
    { destruct (t_step_Some_char A Ar N a1 a2 r aa ab b b' H) as [f [Hfe [Hbound Hwp]]].
      assert (Hwbf : is_wire_bound_pos A Ar a1 a2 r f = true).
      { exact (wire_partner_Some_is_wire_bound A Ar a1 a2 r f b' Hwp). }
      assert (Hwbb : is_wire_bound_pos A Ar a1 a2 r b' = true).
      { exact (wire_partner_preserves_wire_bound A Ar a1 a2 r Hneq Hconn f b' Hwbf Hwp). }
      apply (IHHchain Hwbb). exact Hxtl. }
Qed.

(** A wire-boundary position is in particular a boundary position. *)
Lemma wire_bound_implies_bound (A : Type) (Ar : A -> nat) (a1 a2 : nat) (r : Rule A)
      (e : port_ref) :
  is_wire_bound_pos A Ar a1 a2 r e = true ->
  is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 e = true.
Proof.
  intro H.
  unfold is_wire_bound_pos in H.
  unfold is_bound_port.
  destruct (bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 e) as [i|].
  { reflexivity. }
  { inversion H. }
Qed.

(** Mirror argument: if wire-boundary ports [bx] and [cy] (positions of two
   wire connections) both resolve to the same external endpoint [pr], then
   their wire partners [bxp] and [cyp] also resolve to the same endpoint.
   The t_step walk from [bx] through [cy] mirrors to the t_step walk from
   [cyp] through [bxp]. *)
Lemma mirror_other_ends_equal (A : Type) (Ar : A -> nat) (N : Net A)
      (a1 a2 : nat) (r : Rule A) (n : nat)
      (Hneq : a1 <> a2)
      (Hwf : well_formed A Ar N)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (bx bxp cy cyp : port_ref) (pr qxp qyp : port_ref)
      (Hwpb : wire_partner_of A Ar a1 a2 r bx = Some bxp)
      (Hwpc : wire_partner_of A Ar a1 a2 r cy = Some cyp)
      (Hwbx : is_wire_bound_pos A Ar a1 a2 r bx = true)
      (Hwcy : is_wire_bound_pos A Ar a1 a2 r cy = true)
      (Hresx : resolve_wire_endpoint A Ar N a1 a2 r n bx = Some pr)
      (Hresc : resolve_wire_endpoint A Ar N a1 a2 r n cy = Some pr)
      (Hresxp : resolve_wire_endpoint A Ar N a1 a2 r n bxp = Some qxp)
      (Hresyp : resolve_wire_endpoint A Ar N a1 a2 r n cyp = Some qyp) :
  qxp = qyp.
Proof.
  set (aa := Ar (fst (ru_lhs r))).
  set (ab := Ar (snd (ru_lhs r))).
  destruct (resolve_gives_t_chain A Ar N a1 a2 r n bx pr Hresx)
    as [tl1 [bterm1 [Hc1 [Hlast1 [Hfe1 Hnb1]]]]].
  destruct (resolve_gives_t_chain A Ar N a1 a2 r n cy pr Hresc)
    as [tl2 [bterm2 [Hc2 [Hlast2 [Hfe2 Hnb2]]]]].
  assert (Hterm : bterm1 = bterm2).
  { apply (far_endpoint_same_far_eq A Ar N Hwf bterm1 bterm2 pr Hfe1 Hfe2). }
  subst bterm2.
  destruct (t_chain_common_terminal A Ar N a1 a2 r aa ab Hneq Hwf Hconn
           bx cy (bx :: tl1) (cy :: tl2) Hc1 Hc2 bterm1 Hlast1 Hlast2)
    as [Hfwd|Hrev].
  - (* cy lies on a t_chain from bx *)
    destruct Hfwd as [l [Hcl Hcyin]].
    assert (Hwb_all : forall x, In x l -> is_wire_bound_pos A Ar a1 a2 r x = true).
    { apply (t_chain_elems_wire_bound A Ar N a1 a2 r aa ab Hneq Hconn bx l Hcl Hwbx). }
    assert (Hbound : forall x, In x l -> is_bound_port aa ab a1 a2 x = true).
    { intros x Hx. apply (wire_bound_implies_bound A Ar a1 a2 r x).
      apply Hwb_all. exact Hx. }
    assert (Hwire : forall x, In x l -> wire_partner_of A Ar a1 a2 r x <> None).
    { intros x Hx. apply (wire_bound_pos_has_partner A Ar a1 a2 r x).
      apply Hwb_all. exact Hx. }
    destruct (t_step_mirror_reach A Ar N a1 a2 r aa ab Hneq Hwf Hconn
               bx cy l Hcl Hcyin Hbound Hwire)
      as [pu [pv [l' [Hwpu [Hwpv [Hcl' Hpuin]]]]]].
    rewrite Hwpb in Hwpu. injection Hwpu as Hbpu. subst pu.
    rewrite Hwpc in Hwpv. injection Hwpv as Hcvp. subst pv.
    symmetry.
    apply (t_chain_same_resolve A Ar N a1 a2 r n cyp bxp l' qyp qxp
           Hcl' Hpuin Hresyp Hresxp).
  - (* bx lies on a t_chain from cy *)
    destruct Hrev as [l [Hcl Hbxin]].
    assert (Hwb_all : forall x, In x l -> is_wire_bound_pos A Ar a1 a2 r x = true).
    { apply (t_chain_elems_wire_bound A Ar N a1 a2 r aa ab Hneq Hconn cy l Hcl Hwcy). }
    assert (Hbound : forall x, In x l -> is_bound_port aa ab a1 a2 x = true).
    { intros x Hx. apply (wire_bound_implies_bound A Ar a1 a2 r x).
      apply Hwb_all. exact Hx. }
    assert (Hwire : forall x, In x l -> wire_partner_of A Ar a1 a2 r x <> None).
    { intros x Hx. apply (wire_bound_pos_has_partner A Ar a1 a2 r x).
      apply Hwb_all. exact Hx. }
    destruct (t_step_mirror_reach A Ar N a1 a2 r aa ab Hneq Hwf Hconn
               cy bx l Hcl Hbxin Hbound Hwire)
      as [pu [pv [l' [Hwpu [Hwpv [Hcl' Hpuin]]]]]].
    rewrite Hwpc in Hwpu. injection Hwpu as Hcpu. subst pu.
    rewrite Hwpb in Hwpv. injection Hwpv as Hcbv. subst pv.
    apply (t_chain_same_resolve A Ar N a1 a2 r n bxp cyp l' qxp qyp
           Hcl' Hpuin Hresxp Hresyp).
Qed.

(** Monotonicity of the resolution walk in the step budget: if [bp] resolves
    to [qp] within [n] steps, then it also resolves to [qp] within [S n]
    steps. (Granting an extra step cannot lose a resolution.) *)
Lemma resolve_step_mono (A : Type) (Ar : A -> nat) (N : Net A)
      (a1 a2 : nat) (r : Rule A) (n : nat) (bp qp : port_ref)
      (Hres : resolve_wire_endpoint A Ar N a1 a2 r n bp = Some qp) :
  resolve_wire_endpoint A Ar N a1 a2 r (S n) bp = Some qp.
Proof.
  generalize dependent qp.
  generalize dependent bp.
  induction n as [|n IH]; intros bp qp Hres.
  - unfold resolve_wire_endpoint in Hres. simpl in Hres. discriminate Hres.
  - unfold resolve_wire_endpoint in Hres. simpl in Hres.
    unfold resolve_wire_endpoint. simpl.
    destruct (far_endpoint A N bp) as [f|] eqn:Hfe.
    + simpl. simpl in Hres.
      destruct (is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 f) eqn:Hib.
      * { simpl. simpl in Hres.
          destruct (wire_partner_of A Ar a1 a2 r f) as [f'|] eqn:Hwp.
          { simpl. simpl in Hres. exact (IH f' qp Hres). }
          { simpl. simpl in Hres. discriminate Hres. } }
      * { simpl. simpl in Hres. exact Hres. }
    + simpl in Hres. discriminate Hres.
Qed.

(** Monotonicity of the hand-off-aware resolution walk in the step budget:
    if [bp] resolves to [qp] within [n] steps, then it also resolves to [qp]
    within [S n] steps. (Granting an extra step cannot lose a resolution.) *)
Lemma resolve_step_mono_ho (A : Type) (Ar : A -> nat) (N : Net A)
      (a1 a2 : nat) (r : Rule A) (n : nat) (bp qp : port_ref)
      (Hres : resolve_wire_endpoint_ho A Ar N a1 a2 r n bp = Some qp) :
  resolve_wire_endpoint_ho A Ar N a1 a2 r (S n) bp = Some qp.
Proof.
  generalize dependent qp.
  generalize dependent bp.
  induction n as [|n IH]; intros bp qp Hres.
  - unfold resolve_wire_endpoint_ho in Hres. simpl in Hres. discriminate Hres.
  - unfold resolve_wire_endpoint_ho in Hres. simpl in Hres.
    unfold resolve_wire_endpoint_ho. simpl.
    destruct (far_endpoint A N bp) as [f|] eqn:Hfe.
    + simpl. simpl in Hres.
      destruct (is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 f) eqn:Hib.
      * { simpl. simpl in Hres.
          destruct (wire_partner_of A Ar a1 a2 r f) as [f'|] eqn:Hwp.
          { simpl. simpl in Hres. exact (IH f' qp Hres). }
          { simpl. simpl in Hres. exact Hres. } }
      * { simpl. simpl in Hres. exact Hres. }
    + simpl in Hres. discriminate Hres.
Qed.

(** Every boundary port on the [t_chain] from [y] resolves to the same
    endpoint as [y]: the chain follows the resolution walk, so a port reached
    after [m] chain steps needs at most [n - m] further steps to reach the
    same terminal that [y] reaches in [n] steps. *)
Lemma t_chain_on_resolves (A : Type) (Ar : A -> nat) (N : Net A)
      (a1 a2 : nat) (r : Rule A) (n : nat)
      (y x q : port_ref) (l : list port_ref)
      (Hchain : t_chain A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) y l)
      (Hvin : In x l)
      (Hres : resolve_wire_endpoint A Ar N a1 a2 r n y = Some q) :
  resolve_wire_endpoint A Ar N a1 a2 r n x = Some q.
Proof.
  generalize dependent Hres.
  generalize dependent Hvin.
  generalize dependent Hchain.
  generalize dependent l.
  generalize dependent y.
  induction n as [|k IHn]; intros y l Hchain Hvin Hres.
  - (* n = 0: resolve 0 y = None *)
    unfold resolve_wire_endpoint in Hres. simpl in Hres. discriminate Hres.
  - (* n = S k: one resolution step from y, then the chain continues *)
    unfold resolve_wire_endpoint in Hres. simpl in Hres.
    assert (HresS : resolve_wire_endpoint A Ar N a1 a2 r (S k) y = Some q).
    { exact Hres. }
    unfold resolve_wire_endpoint. simpl.
    destruct (far_endpoint A N y) as [f|] eqn:Hfe.
    + destruct (is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 f) eqn:Hib.
      * { (* f bound: the walk follows the wire partner *)
          destruct (wire_partner_of A Ar a1 a2 r f) as [f'|] eqn:Hwp.
          { (* Some f': the walk continues at f' *)
            simpl in Hres.
            (* Hres : resolve k f' = Some q *)
            assert (Hstep : t_step A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) y = Some f').
            { unfold t_step. rewrite Hfe. simpl. rewrite Hib, Hwp. reflexivity. }
            destruct Hchain.
            { (* tc_base: l = y :: nil *)
              destruct Hvin as [Hxy|Hnil].
              { subst x. exact HresS. }
              { exfalso. inversion Hnil. } }
            { (* tc_cons: l = y :: b' :: tl, H : t_step y = Some b',
                 Hchain : t_chain b' (b' :: tl) *)
              rewrite Hstep in H.
              injection H as Hbf.
              subst b'.
              destruct Hvin as [Hxy|Hvtl].
              { subst x. exact HresS. }
              { assert (Hresx : resolve_wire_endpoint A Ar N a1 a2 r k x = Some q).
                { apply (IHn f' (f' :: tl) Hchain Hvtl Hres). }
                apply (resolve_step_mono A Ar N a1 a2 r k x q Hresx). } } }
          { (* None: resolve (S k) y = None *)
            simpl in Hres. discriminate Hres. } }
      * { (* f unbound: y is a terminal, resolve (S k) y = Some f *)
          simpl in Hres.
          change (Some f = Some q) in Hres.
          injection Hres as Hfq. subst q.
          assert (Hstep : t_step A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) y = None).
          { unfold t_step. rewrite Hfe. simpl. rewrite Hib. reflexivity. }
          assert (Hl : l = y :: nil).
          { apply (t_chain_stop A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) y l Hchain). exact Hstep. }
          subst l.
          destruct Hvin as [Hxy|Hnil].
          { subst x. exact HresS. }
          { exfalso. inversion Hnil. } }
    + { (* far_endpoint y = None: resolve (S k) y = None *)
        simpl in Hres. discriminate Hres. }
Qed.

(** Every boundary port on the [t_chain] from [y] resolves to the same
    endpoint as [y] under the hand-off-aware resolver: the chain follows the
    resolution walk, so a port reached after [m] chain steps needs at most
    [n - m] further steps to reach the same terminal that [y] reaches in
    [n] steps. *)
Lemma t_chain_on_resolves_ho (A : Type) (Ar : A -> nat) (N : Net A)
      (a1 a2 : nat) (r : Rule A) (n : nat)
      (y x q : port_ref) (l : list port_ref)
      (Hchain : t_chain A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) y l)
      (Hvin : In x l)
      (Hres : resolve_wire_endpoint_ho A Ar N a1 a2 r n y = Some q) :
  resolve_wire_endpoint_ho A Ar N a1 a2 r n x = Some q.
Proof.
  generalize dependent Hres.
  generalize dependent Hvin.
  generalize dependent Hchain.
  generalize dependent l.
  generalize dependent y.
  induction n as [|k IHn]; intros y l Hchain Hvin Hres.
  - (* n = 0: resolve_ho 0 y = None *)
    unfold resolve_wire_endpoint_ho in Hres. simpl in Hres. discriminate Hres.
  - (* n = S k: one resolution step from y, then the chain continues *)
    unfold resolve_wire_endpoint_ho in Hres. simpl in Hres.
    assert (HresS : resolve_wire_endpoint_ho A Ar N a1 a2 r (S k) y = Some q).
    { exact Hres. }
    unfold resolve_wire_endpoint_ho. simpl.
    destruct (far_endpoint A N y) as [f|] eqn:Hfe.
    + destruct (is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 f) eqn:Hib.
      * { (* f bound: the walk follows the wire partner *)
          destruct (wire_partner_of A Ar a1 a2 r f) as [f'|] eqn:Hwp.
          { (* Some f': the walk continues at f' *)
            simpl in Hres.
            (* Hres : resolve_ho k f' = Some q *)
            assert (Hstep : t_step A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) y = Some f').
            { unfold t_step. rewrite Hfe. simpl. rewrite Hib, Hwp. reflexivity. }
            destruct Hchain.
            { (* tc_base: l = y :: nil *)
              destruct Hvin as [Hxy|Hnil].
              { subst x. exact HresS. }
              { exfalso. inversion Hnil. } }
            { (* tc_cons: l = y :: b' :: tl, H : t_step y = Some b',
                 Hchain : t_chain b' (b' :: tl) *)
              rewrite Hstep in H.
              injection H as Hbf.
              subst b'.
              destruct Hvin as [Hxy|Hvtl].
              { subst x. exact HresS. }
              { assert (Hresx : resolve_wire_endpoint_ho A Ar N a1 a2 r k x = Some q).
                { apply (IHn f' (f' :: tl) Hchain Hvtl Hres). }
                apply (resolve_step_mono_ho A Ar N a1 a2 r k x q Hresx). } } }
          { (* None: hand-off terminal: y is a terminal of the walk *)
            assert (Hstep : t_step A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) y = None).
            { unfold t_step. rewrite Hfe. simpl. rewrite Hib, Hwp. reflexivity. }
            assert (Hl : l = y :: nil).
            { apply (t_chain_stop A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) y l Hchain). exact Hstep. }
            subst l.
            destruct Hvin as [Hxy|Hnil].
            { subst x. exact HresS. }
            { exfalso. inversion Hnil. } } }
      * { (* f unbound: y is a terminal, resolve_ho (S k) y = Some f *)
          simpl in Hres.
          change (Some f = Some q) in Hres.
          injection Hres as Hfq. subst q.
          assert (Hstep : t_step A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) y = None).
          { unfold t_step. rewrite Hfe. simpl. rewrite Hib. reflexivity. }
          assert (Hl : l = y :: nil).
          { apply (t_chain_stop A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) y l Hchain). exact Hstep. }
          subst l.
          destruct Hvin as [Hxy|Hnil].
          { subst x. exact HresS. }
          { exfalso. inversion Hnil. } }
    + { (* far_endpoint y = None: resolve_ho (S k) y = None *)
        simpl in Hres. discriminate Hres. }
Qed.

(** Hand-off-aware version of [mirror_other_ends_equal]: if two wire
    partners [bx] and [cy] both resolve (under the hand-off-aware resolver)
    to the same port [pr], then their other partners [bxp] and [cyp] resolve
    to the same endpoint. The proof mirrors the plain version, using
    [resolve_ho_gives_t_chain] to obtain the resolution walks and
    [t_chain_on_resolves_ho] to compare the other endpoints. *)
Lemma mirror_other_ends_equal_ho (A : Type) (Ar : A -> nat) (N : Net A)
      (a1 a2 : nat) (r : Rule A) (n : nat)
      (Hneq : a1 <> a2)
      (Hwf : well_formed A Ar N)
      (Hrhs : well_formed A Ar (ru_rhs r))
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (bx bxp cy cyp : port_ref) (pr qxp qyp : port_ref)
      (Hwpb : wire_partner_of A Ar a1 a2 r bx = Some bxp)
      (Hwpc : wire_partner_of A Ar a1 a2 r cy = Some cyp)
      (Hwbx : is_wire_bound_pos A Ar a1 a2 r bx = true)
      (Hwcy : is_wire_bound_pos A Ar a1 a2 r cy = true)
      (Hresx : resolve_wire_endpoint_ho A Ar N a1 a2 r n bx = Some pr)
      (Hresc : resolve_wire_endpoint_ho A Ar N a1 a2 r n cy = Some pr)
      (Hresxp : resolve_wire_endpoint_ho A Ar N a1 a2 r n bxp = Some qxp)
      (Hresyp : resolve_wire_endpoint_ho A Ar N a1 a2 r n cyp = Some qyp) :
  qxp = qyp.
Proof.
  set (aa := Ar (fst (ru_lhs r))).
  set (ab := Ar (snd (ru_lhs r))).
  destruct (resolve_ho_gives_t_chain A Ar N a1 a2 r Hconn n bx pr Hresx)
    as [tl1 [bterm1 [Hc1 [Hlast1 Hfe1_or]]]].
  destruct (resolve_ho_gives_t_chain A Ar N a1 a2 r Hconn n cy pr Hresc)
    as [tl2 [bterm2 [Hc2 [Hlast2 Hfe2_or]]]].
  destruct Hfe1_or as [Hfe1|Hho1].
  - (* bx plain *)
    destruct Hfe2_or as [Hfe2|Hho2].
    { (* both plain: the existing chain-disjointness argument *)
    assert (Hterm : bterm1 = bterm2).
    { apply (far_endpoint_same_far_eq A Ar N Hwf bterm1 bterm2 pr (proj1 Hfe1) (proj1 Hfe2)). }
    subst bterm2.
    destruct (t_chain_common_terminal A Ar N a1 a2 r aa ab Hneq Hwf Hconn
             bx cy (bx :: tl1) (cy :: tl2) Hc1 Hc2 bterm1 Hlast1 Hlast2)
      as [Hfwd|Hrev].
    { (* cy lies on a t_chain from bx *)
      destruct Hfwd as [l [Hcl Hcyin]].
      assert (Hwb_all : forall x, In x l -> is_wire_bound_pos A Ar a1 a2 r x = true).
      { apply (t_chain_elems_wire_bound A Ar N a1 a2 r aa ab Hneq Hconn bx l Hcl Hwbx). }
      assert (Hbound : forall x, In x l -> is_bound_port aa ab a1 a2 x = true).
      { intros x Hx. apply (wire_bound_implies_bound A Ar a1 a2 r x).
        apply Hwb_all. exact Hx. }
      assert (Hwire : forall x, In x l -> wire_partner_of A Ar a1 a2 r x <> None).
      { intros x Hx. apply (wire_bound_pos_has_partner A Ar a1 a2 r x).
        apply Hwb_all. exact Hx. }
      destruct (t_step_mirror_reach A Ar N a1 a2 r aa ab Hneq Hwf Hconn
                 bx cy l Hcl Hcyin Hbound Hwire)
        as [pu [pv [l' [Hwpu [Hwpv [Hcl' Hpuin]]]]]].
      rewrite Hwpb in Hwpu. injection Hwpu as Hbpu. subst pu.
      rewrite Hwpc in Hwpv. injection Hwpv as Hcvp. subst pv.
      assert (Hresxp' : resolve_wire_endpoint_ho A Ar N a1 a2 r n bxp = Some qyp).
      { apply (t_chain_on_resolves_ho A Ar N a1 a2 r n cyp bxp qyp l' Hcl' Hpuin Hresyp). }
      rewrite Hresxp in Hresxp'.
      injection Hresxp' as Hqq.
      exact Hqq. }
    { (* bx lies on a t_chain from cy *)
      destruct Hrev as [l [Hcl Hbxin]].
      assert (Hwb_all : forall x, In x l -> is_wire_bound_pos A Ar a1 a2 r x = true).
      { apply (t_chain_elems_wire_bound A Ar N a1 a2 r aa ab Hneq Hconn cy l Hcl Hwcy). }
      assert (Hbound : forall x, In x l -> is_bound_port aa ab a1 a2 x = true).
      { intros x Hx. apply (wire_bound_implies_bound A Ar a1 a2 r x).
        apply Hwb_all. exact Hx. }
      assert (Hwire : forall x, In x l -> wire_partner_of A Ar a1 a2 r x <> None).
      { intros x Hx. apply (wire_bound_pos_has_partner A Ar a1 a2 r x).
        apply Hwb_all. exact Hx. }
      destruct (t_step_mirror_reach A Ar N a1 a2 r aa ab Hneq Hwf Hconn
                 cy bx l Hcl Hbxin Hbound Hwire)
        as [pu [pv [l' [Hwpu [Hwpv [Hcl' Hpuin]]]]]].
      rewrite Hwpc in Hwpu. injection Hwpu as Hcpu. subst pu.
      rewrite Hwpb in Hwpv. injection Hwpv as Hcbv. subst pv.
      assert (Hresyp' : resolve_wire_endpoint_ho A Ar N a1 a2 r n cyp = Some qxp).
      { apply (t_chain_on_resolves_ho A Ar N a1 a2 r n bxp cyp qxp l' Hcl' Hpuin Hresxp). }
      rewrite Hresyp' in Hresyp.
      injection Hresyp as Hqq.
      exact Hqq. }
    }
    { (* bx plain, cy hand-off: pr is both a far endpoint in N and a freshened port *)
    destruct Hho2 as [f2 [i2 [c2 [p2 [Hfe2f [Hib2 [Hwp2 [Hbp2 [Hcb2 [Hcin2 [Hho2p Hq2]]]]]]]]]]].
    pose proof (far_endpoint_in_Some A (nt_links N) bterm1 pr (proj1 Hfe1)) as Hlink.
    destruct Hlink as [ll [Hll [Hle_t Hle_pr]]].
    destruct pr as [y q].
    pose proof (link_end_agent_present A Ar N Hwf ll Hll (y, q) Hle_pr) as Hhasa.
    exfalso.
    symmetry in Hq2.
    exact (freshen_pr_not_agent_of_N A N p2 y q Hq2 Hhasa).
    }
  - (* bx hand-off *)
    destruct Hfe2_or as [Hfe2|Hho2].
    { (* bx hand-off, cy plain: symmetric *)
    destruct Hho1 as [f1 [i1 [c1 [p1 [Hfe1f [Hib1 [Hwp1 [Hbp1 [Hcb1 [Hcin1 [Hho1p Hq1]]]]]]]]]]].
    pose proof (far_endpoint_in_Some A (nt_links N) bterm2 pr (proj1 Hfe2)) as Hlink.
    destruct Hlink as [ll [Hll [Hle_t Hle_pr]]].
    destruct pr as [y q].
    pose proof (link_end_agent_present A Ar N Hwf ll Hll (y, q) Hle_pr) as Hhasa.
    exfalso.
    symmetry in Hq1.
    exact (freshen_pr_not_agent_of_N A N p1 y q Hq1 Hhasa).
    }
    { (* both hand-off: both resolutions reach hand-off terminals producing pr *)
    destruct Hho1 as [f1 [i1 [c1 [p1 [Hfe1f [Hib1 [Hwp1 [Hbp1 [Hcb1 [Hcin1 [Hho1p Hq1]]]]]]]]]]].
    destruct Hho2 as [f2 [i2 [c2 [p2 [Hfe2f [Hib2 [Hwp2 [Hbp2 [Hcb2 [Hcin2 [Hho2p Hq2]]]]]]]]]]].
    (* Both resolutions reach hand-off terminals f1 and f2 producing the same
       freshened port pr. The hand-off terminal is determined by the hand-off
       port (same port -> same connection -> same bound position -> same port),
       so f1 = f2. *)
    assert (Hff : f1 = f2).
    {
      assert (Hpij : p1 = p2).
      { apply (freshen_pr_inj A N p1 p2).
        rewrite Hq1 in Hq2. exact Hq2. }
      subst p2.
      assert (Hiij : i1 = i2).
      { exact (handoff_ports_distinct_positions A Ar r Hconn Hrhs i1 i2 c1 c2
               Hcb1 Hcb2 Hcin1 Hcin2 p1 p1 Hho1p Hho2p eq_refl). }
      subst i2.
      assert (Hf1 : f1 = bound_port_of_pos aa ab a1 a2 i1).
      { exact (bound_pos_of_Some_inv aa ab a1 a2 Hneq f1 i1
               (bound_pos_of_Some_range aa ab a1 a2 f1 i1 Hbp1) Hbp1). }
      assert (Hf2 : f2 = bound_port_of_pos aa ab a1 a2 i1).
      { exact (bound_pos_of_Some_inv aa ab a1 a2 Hneq f2 i1
               (bound_pos_of_Some_range aa ab a1 a2 f2 i1 Hbp2) Hbp2). }
      rewrite Hf1, Hf2. reflexivity.
    }
    subst f2.
    assert (Hterm : bterm1 = bterm2).
    { apply (far_endpoint_same_far_eq A Ar N Hwf bterm1 bterm2 f1 Hfe1f Hfe2f). }
    subst bterm2.
    destruct (t_chain_common_terminal A Ar N a1 a2 r aa ab Hneq Hwf Hconn
             bx cy (bx :: tl1) (cy :: tl2) Hc1 Hc2 bterm1 Hlast1 Hlast2)
      as [Hfwd|Hrev].
    { (* cy lies on a t_chain from bx *)
      destruct Hfwd as [l [Hcl Hcyin]].
      assert (Hwb_all : forall x, In x l -> is_wire_bound_pos A Ar a1 a2 r x = true).
      { apply (t_chain_elems_wire_bound A Ar N a1 a2 r aa ab Hneq Hconn bx l Hcl Hwbx). }
      assert (Hbound : forall x, In x l -> is_bound_port aa ab a1 a2 x = true).
      { intros x Hx. apply (wire_bound_implies_bound A Ar a1 a2 r x).
        apply Hwb_all. exact Hx. }
      assert (Hwire : forall x, In x l -> wire_partner_of A Ar a1 a2 r x <> None).
      { intros x Hx. apply (wire_bound_pos_has_partner A Ar a1 a2 r x).
        apply Hwb_all. exact Hx. }
      destruct (t_step_mirror_reach A Ar N a1 a2 r aa ab Hneq Hwf Hconn
                 bx cy l Hcl Hcyin Hbound Hwire)
        as [pu [pv [l' [Hwpu [Hwpv [Hcl' Hpuin]]]]]].
      rewrite Hwpb in Hwpu. injection Hwpu as Hbpu. subst pu.
      rewrite Hwpc in Hwpv. injection Hwpv as Hcvp. subst pv.
      assert (Hresxp' : resolve_wire_endpoint_ho A Ar N a1 a2 r n bxp = Some qyp).
      { apply (t_chain_on_resolves_ho A Ar N a1 a2 r n cyp bxp qyp l' Hcl' Hpuin Hresyp). }
      rewrite Hresxp in Hresxp'.
      injection Hresxp' as Hqq.
      exact Hqq. }
    { (* bx lies on a t_chain from cy *)
      destruct Hrev as [l [Hcl Hbxin]].
      assert (Hwb_all : forall x, In x l -> is_wire_bound_pos A Ar a1 a2 r x = true).
      { apply (t_chain_elems_wire_bound A Ar N a1 a2 r aa ab Hneq Hconn cy l Hcl Hwcy). }
      assert (Hbound : forall x, In x l -> is_bound_port aa ab a1 a2 x = true).
      { intros x Hx. apply (wire_bound_implies_bound A Ar a1 a2 r x).
        apply Hwb_all. exact Hx. }
      assert (Hwire : forall x, In x l -> wire_partner_of A Ar a1 a2 r x <> None).
      { intros x Hx. apply (wire_bound_pos_has_partner A Ar a1 a2 r x).
        apply Hwb_all. exact Hx. }
      destruct (t_step_mirror_reach A Ar N a1 a2 r aa ab Hneq Hwf Hconn
                 cy bx l Hcl Hbxin Hbound Hwire)
        as [pu [pv [l' [Hwpu [Hwpv [Hcl' Hpuin]]]]]].
      rewrite Hwpc in Hwpu. injection Hwpu as Hcpu. subst pu.
      rewrite Hwpb in Hwpv. injection Hwpv as Hcbv. subst pv.
      assert (Hresyp' : resolve_wire_endpoint_ho A Ar N a1 a2 r n cyp = Some qxp).
      { apply (t_chain_on_resolves_ho A Ar N a1 a2 r n bxp cyp qxp l' Hcl' Hpuin Hresxp). }
      rewrite Hresyp' in Hresyp.
      injection Hresyp as Hqq.
      exact Hqq. }
    }
Qed.

(** No-duplicates predicate on a list, built without assuming decidable
    equality on the element type. [tn_cons] requires the new head to be absent
    from the tail, so every element of the list is pairwise distinct. Polymorphic
    in the element type so it can be reused for counting arguments over lists of
    boundary positions ([nat]). *)
Inductive t_nodup {A : Type} : list A -> Prop :=
| tn_nil : t_nodup nil
| tn_cons : forall (x : A) (l : list A),
    ~ In x l -> t_nodup l -> t_nodup (x :: l).

(* ============ t_nodup over appends ============ *)

(** [t_nodup] is preserved under append of disjoint lists. *)
Lemma t_nodup_app {A : Type} (l1 l2 : list A) :
  t_nodup l1 -> t_nodup l2 -> (forall x, In x l1 -> ~ In x l2) -> t_nodup (l1 ++ l2).
Proof.
  induction l1 as [|h tl1 IHl1]; intros Htl1 Hl2 Hdisj.
  - simpl. exact Hl2.
  - inversion Htl1. subst x l.
    rename H1 into Hnh. rename H2 into Htl1'.
    apply (tn_cons h (tl1 ++ l2)).
    { (* ~ In h (tl1 ++ l2) *)
      intro Hh.
      pose proof (in_app_or tl1 l2 h Hh) as Hhapp.
      destruct Hhapp as [Hh1|Hh2].
      { exact (Hnh Hh1). }
      { apply (Hdisj h).
        { simpl. left. reflexivity. }
        { exact Hh2. } } }
    { apply (IHl1 Htl1' Hl2).
      { intros x Hx. apply Hdisj. apply in_cons. exact Hx. } }
Qed.

(** [t_nodup] over an append implies [t_nodup] on both halves and disjointness. *)
Lemma t_nodup_app_inv {A : Type} (l1 l2 : list A) :
  t_nodup (l1 ++ l2) -> t_nodup l1 /\ t_nodup l2 /\ (forall x, In x l1 -> ~ In x l2).
Proof.
  induction l1 as [|h tl1 IHl1]; intros Htn.
  - simpl in Htn.
    split.
    { apply tn_nil. }
    { split.
      { exact Htn. }
      { intros x Hx. inversion Hx. } }
  - inversion Htn. subst x l.
    rename H1 into Hnh. rename H2 into Hrest.
    pose proof (IHl1 Hrest) as HIH.
    destruct HIH as [Htl1 [Hl2 Hdisj]].
    split.
    { (* t_nodup (h :: tl1) *)
      apply (tn_cons h tl1).
      { (* ~ In h tl1 *)
        intro Hh.
        apply Hnh.
        apply in_or_app. left.
        exact Hh. }
      { exact Htl1. } }
    { split.
      { exact Hl2. }
      { (* forall x, In x (h :: tl1) -> ~ In x l2 *)
        intros x Hx.
        destruct Hx as [Hxh|Hxtl1].
        { (* x = h *)
          subst x.
          intro Hh.
          apply Hnh.
          apply in_or_app. right.
          exact Hh. }
        { (* In x tl1 *)
          intro Hx2.
          apply (Hdisj x Hxtl1).
          exact Hx2. } } }
Qed.

(** Removing one element from a [t_nodup] list preserves [t_nodup] and the
    removed element is absent from the remainder. *)
Lemma t_nodup_split_rem {A : Type} (a : A) (tl : list A) (Htn : t_nodup tl) :
  forall (tl1 tl2 : list A), tl = tl1 ++ a :: tl2 ->
    t_nodup (tl1 ++ tl2) /\ ~ In a (tl1 ++ tl2).
Proof.
  intros tl1 tl2 Hsplit.
  rewrite Hsplit in Htn.
  pose proof (t_nodup_app_inv tl1 (a :: tl2) Htn) as Hinv.
  destruct Hinv as [Htl1 [Hta Hdisj]].
  inversion Hta. subst x l.
  rename H1 into Hna. rename H2 into Htl2.
  split.
  - apply (t_nodup_app tl1 tl2 Htl1 Htl2).
    { intros y Hy.
      intro Hyx.
      apply (Hdisj y Hy).
      apply in_cons.
      exact Hyx. }
  - intro Ha.
    pose proof (in_app_or tl1 tl2 a Ha) as Haapp.
    destruct Haapp as [Ha1|Ha2].
    { apply (Hdisj a Ha1).
      simpl. left. reflexivity. }
    { apply Hna. exact Ha2. }
Qed.

(* ============ counting ============ *)

(** A [t_nodup] list of naturals all strictly below [n] has length at most
    [n]: its elements are distinct members of the [n]-element range
    [0 .. n-1]. Induct on [n]; when the head is not [n-1] but [n-1] occurs in
    the tail, swap the two (the swapped list is again [t_nodup], still bounded
    by [n-1], and has the same length as the tail). *)
Lemma t_nodup_range_len (n : nat) (l : list nat)
      (Htn : t_nodup l)
      (Hrange : forall x, In x l -> x < n) :
  length l <= n.
Proof.
  generalize dependent l.
  induction n as [|m IHm]; intros l Htn Hrange.
  - (* n = 0: no element can be < 0, so l is empty *)
    destruct l as [|h tl].
    { simpl. lia. }
    { assert (Hhlt0 : h < 0).
      { apply (Hrange h). left. reflexivity. }
      lia. }
  - (* n = S m *)
    destruct l as [|h tl].
    { simpl. lia. }
    { inversion Htn. subst x l.
      rename H1 into Hnh. rename H2 into Htl.
      destruct (Nat.eqb h m) eqn:Hhm.
      - (* h = m: the tail is bounded by m *)
        apply (proj1 (Nat.eqb_eq h m)) in Hhm. subst h.
        assert (Hrange' : forall x, In x tl -> x < m).
        { intros x Hx.
          assert (HxSm : x < S m).
          { apply (Hrange x). apply in_cons. exact Hx. }
          assert (Hxm : x <> m).
          { intro H. subst x. apply Hnh. exact Hx. }
          lia. }
        assert (Hlen : length tl <= m).
        { exact (IHm tl Htl Hrange'). }
        simpl. lia.
      - (* h <> m, hence h < m *)
        apply (proj1 (Nat.eqb_neq h m)) in Hhm.
        assert (Hhlt : h < m).
        { assert (HhSm : h < S m).
          { apply (Hrange h). left. reflexivity. }
          lia. }
        destruct (In_dec Nat.eq_dec m tl) as [Hmin|Hmnot].
        + (* m in tl: swap h and m *)
          apply in_split in Hmin.
          destruct Hmin as [tl1 [tl2 Hsplit]].
          (* tl = tl1 ++ m :: tl2 *)
          pose proof (t_nodup_split_rem m tl Htl tl1 tl2 Hsplit) as Hrem.
          destruct Hrem as [Hremtn Hremnotin].
          (* m' = h :: tl1 ++ tl2: t_nodup, all elements < m, length = length tl *)
          assert (Hmtn : t_nodup (h :: tl1 ++ tl2)).
          { apply (tn_cons h (tl1 ++ tl2)).
            { (* ~ In h (tl1 ++ tl2) *)
              intro Hh.
              apply Hnh.
              rewrite Hsplit.
              pose proof (in_app_or tl1 tl2 h Hh) as Hhapp.
              destruct Hhapp as [Hh1|Hh2].
              { apply in_or_app. left. exact Hh1. }
              { apply in_or_app. right. apply in_cons. exact Hh2. } }
            { exact Hremtn. } }
          assert (Hmrange : forall x, In x (h :: tl1 ++ tl2) -> x < m).
          { intros x Hx.
            destruct Hx as [Hxh|Hxrest].
            { subst x. exact Hhlt. }
            { assert (Hxltl : In x tl).
              { rewrite Hsplit.
                pose proof (in_app_or tl1 tl2 x Hxrest) as Hxapp.
                destruct Hxapp as [Hx1|Hx2].
                { apply in_or_app. left. exact Hx1. }
                { apply in_or_app. right. apply in_cons. exact Hx2. } }
              assert (HxSm : x < S m).
              { apply (Hrange x). apply in_cons. exact Hxltl. }
              assert (Hxm : x <> m).
              { intro H. subst x. apply Hremnotin. exact Hxrest. }
              lia. } }
          pose proof (IHm (h :: tl1 ++ tl2) Hmtn Hmrange) as Hlen.
          (* Hlen : length (h :: tl1 ++ tl2) <= m *)
          assert (Hlenm : length (h :: tl1 ++ tl2) = length tl).
          { rewrite Hsplit.
            simpl.
            rewrite (List.length_app tl1 (m :: tl2)).
            rewrite (List.length_cons tl2 m).
            rewrite (List.length_app tl1 tl2).
            lia. }
          rewrite Hlenm in Hlen.
          simpl. lia.
        + (* m not in tl: the tail is bounded by m *)
          assert (Hrange' : forall x, In x tl -> x < m).
          { intros x Hx.
            assert (HxSm : x < S m).
            { apply (Hrange x). apply in_cons. exact Hx. }
            assert (Hxm : x <> m).
            { intro H. subst x. apply Hmnot. exact Hx. }
            lia. }
          assert (Hlen : length tl <= m).
          { exact (IHm tl Htl Hrange'). }
          simpl. lia. }
Qed.

(** A terminating resolution walk is deterministic. If two [t_chain] walks
    from the same start port both end at the same terminal port [t] at which
    the walk stops ([t_step t = None]), the walks are identical lists.
    Induct on the first walk: the base forces the second walk to stop
    immediately ([t_chain_stop]); the step case peels one step off both walks
    (the second walk's head must equal the first's, by the step equation) and
    applies the induction hypothesis to the tails. *)
Lemma t_chain_terminating_unique (A : Type) (Ar : A -> nat) (N : Net A)
      (a1 a2 : nat) (r : Rule A) (aa ab : nat)
      (b : port_ref) (l1 l2 : list port_ref) (t : port_ref)
      (Hc1 : t_chain A Ar N a1 a2 r aa ab b l1)
      (Hlast1 : t_last l1 = Some t)
      (Hstep : t_step A Ar N a1 a2 r aa ab t = None)
      (Hc2 : t_chain A Ar N a1 a2 r aa ab b l2)
      (Hlast2 : t_last l2 = Some t) :
  l1 = l2.
Proof.
  generalize dependent Hlast2.
  generalize dependent Hc2.
  generalize dependent l2.
  induction Hc1.
  - (* l1 = b :: nil *)
    intros l2 Hc2 Hlast2.
    assert (Ht : t = b).
    { unfold t_last in Hlast1. simpl in Hlast1.
      destruct t as [ta tp]. destruct b as [ba bp].
      inversion Hlast1. subst ta tp. reflexivity. }
    subst t.
    assert (Hl2 : l2 = b :: nil).
    { apply (t_chain_stop A Ar N a1 a2 r aa ab b l2 Hc2). exact Hstep. }
    subst l2.
    reflexivity.
  - (* l1 = b :: b' :: tl *)
    intros l2 Hc2 Hlast2.
    assert (Hlast' : t_last (b' :: tl) = Some t).
    { rewrite (t_last_cons b (b' :: tl) (cons_ne_nil b' tl)) in Hlast1. exact Hlast1. }
    destruct l2 as [|h2 tl2].
    { exfalso. inversion Hc2. }
    { destruct tl2 as [|b'' tl'].
      { (* l2 = h2 :: nil *)
        inversion Hc2.
        subst h2.
        assert (Ht : t = b).
        { unfold t_last in Hlast2. simpl in Hlast2.
          destruct t as [u v]. destruct b as [ba bp].
          inversion Hlast2. subst u v. reflexivity. }
        subst t.
        rewrite H in Hstep. discriminate. }
      { (* l2 = h2 :: b'' :: tl' *)
        inversion Hc2.
        subst h2.
        subst b'0.
        assert (Hbb : b'' = b').
        { pose proof (eq_trans (eq_sym H2) H) as Htmp.
          destruct b'' as [bxa bxp]. destruct b' as [bpa bpb].
          inversion Htmp. subst bxa bxp. reflexivity. }
        subst b''.
        assert (Hlast2' : t_last (b' :: tl') = Some t).
        { rewrite (t_last_cons b (b' :: tl') (cons_ne_nil b' tl')) in Hlast2.
          exact Hlast2. }
        apply (f_equal (fun x => b :: x)).
        apply (IHHc1 Hlast' (b' :: tl') H4 Hlast2'). } }
Qed.

(** Suffix extraction from a terminating walk. If [x] lies anywhere on a
    [t_chain] walk from [b1] that terminates at [t] (where the walk stops,
    [t_step t = None]), then the walk from [x] to [t] is itself a valid
    [t_chain] ending at [t], no longer than the original walk. Induct on the
    walk: if [x] is the head, the suffix is the whole walk; otherwise [x] is
    in the tail and the induction hypothesis extracts the suffix from the
    tail walk. *)
Lemma t_chain_suffix (A : Type) (Ar : A -> nat) (N : Net A)
      (a1 a2 : nat) (r : Rule A) (aa ab : nat)
      (x : port_ref) (t : port_ref) :
  forall (b1 : port_ref) (l : list port_ref),
  t_chain A Ar N a1 a2 r aa ab b1 l ->
  t_last l = Some t ->
  t_step A Ar N a1 a2 r aa ab t = None ->
  In x l ->
  exists l', t_chain A Ar N a1 a2 r aa ab x l' /\
             t_last l' = Some t /\
             length l' <= length l.
Proof.
  intros b1 l Hc Hlast Hstep Hx.
  induction Hc.
  - (* tc_base: l = b :: nil *)
    destruct Hx as [Hxb|Hxnil].
    { subst x.
      exists (b :: nil).
      split.
      { apply tc_base. }
      { split. { exact Hlast. } { reflexivity. } } }
    { inversion Hxnil. }
  - (* tc_cons: l = b :: b' :: tl *)
    assert (Hlast' : t_last (b' :: tl) = Some t).
    { rewrite (t_last_cons b (b' :: tl) (cons_ne_nil b' tl)) in Hlast. exact Hlast. }
    destruct Hx as [Hxb|Hxtl].
    { (* x = b: suffix is the whole chain *)
      subst x.
      exists (b :: b' :: tl).
      split.
      { apply tc_cons. { exact H. } { exact Hc. } }
      { split. { exact Hlast. } { reflexivity. } } }
    { (* x in tail: use IH on the tail chain *)
      pose proof (IHHc Hlast' Hxtl) as Hih.
      destruct Hih as [l' [Hc' [Hlast'2 Hlen]]].
      exists l'.
      split.
      { exact Hc'. }
      { split.
        { exact Hlast'2. }
        { apply (Nat.le_trans _ _ _ Hlen).
          constructor. reflexivity. } } }
Qed.

(** A terminating resolution walk visits each port at most once. If the head
    [b] of a step appeared again in the tail, the suffix walk from that later
    occurrence to the terminal [t] would be a second terminating walk from
    [b] to [t], contradicting [t_chain_terminating_unique] (the two walks
    would be equal, but the suffix is strictly shorter). Induct on the walk,
    peeling the head off at each step. *)
Lemma t_chain_terminating_distinct (A : Type) (Ar : A -> nat) (N : Net A)
      (a1 a2 : nat) (r : Rule A) (aa ab : nat)
      (b : port_ref) (l : list port_ref) (t : port_ref)
      (Hchain : t_chain A Ar N a1 a2 r aa ab b l)
      (Hlast : t_last l = Some t)
      (Hstep : t_step A Ar N a1 a2 r aa ab t = None) :
  t_nodup l.
Proof.
  induction Hchain.
  - (* l = b :: nil *)
    apply (tn_cons b nil).
    { intro H. inversion H. }
    { apply tn_nil. }
  - (* l = b :: b' :: tl *)
    assert (Hlast' : t_last (b' :: tl) = Some t).
    { rewrite (t_last_cons b (b' :: tl) (cons_ne_nil b' tl)) in Hlast. exact Hlast. }
    apply (tn_cons b (b' :: tl)).
    { (* ~ In b (b' :: tl) *)
      intro Hin.
      pose proof (t_chain_suffix A Ar N a1 a2 r aa ab b t b' (b' :: tl)
                   Hchain Hlast' Hstep Hin) as Hsuf.
      destruct Hsuf as [lsuf [Hcsuf [Hlastsuf Hlensuf]]].
      pose proof (t_chain_terminating_unique A Ar N a1 a2 r aa ab b
                   (b :: b' :: tl) lsuf t
                   (tc_cons A Ar N a1 a2 r aa ab b b' tl H Hchain)
                   Hlast Hstep Hcsuf Hlastsuf) as Heq.
      subst lsuf.
      simpl in Hlensuf.
      lia. }
    { (* t_nodup (b' :: tl) *)
      apply (IHHchain Hlast'). }
Qed.


(* ============ position map ============ *)

(** The boundary position of [e], or [0] if [e] is not a boundary port. *)
Definition pos_of (aa ab : nat) (a1 a2 : nat) (e : port_ref) : nat :=
  match bound_pos_of aa ab a1 a2 e with
  | None => 0
  | Some i => i
  end.


(** An injective-on-[l] map preserves [t_nodup]. *)
Lemma map_inj_nodup {A B : Type} (f : A -> B) (l : list A) (Htn : t_nodup l)
      (Hinj : forall x y, In x l -> In y l -> x <> y -> f x <> f y) :
  t_nodup (map f l).
Proof.
  induction l as [|h tl IHl]; simpl.
  - apply tn_nil.
  - inversion Htn. subst x l.
    rename H1 into Hnh. rename H2 into Htl.
    apply (tn_cons (f h) (map f tl)).
    { (* ~ In (f h) (map f tl) *)
      intro Hfh.
      apply (proj1 (in_map_iff f tl (f h))) in Hfh.
      destruct Hfh as [y [Hyf Hy]].
      assert (Hyh : y <> h).
      { intro H. subst y. apply Hnh. exact Hy. }
      assert (Hyin : In y (h :: tl)). { right. exact Hy. }
      assert (Hhin : In h (h :: tl)). { left. reflexivity. }
      pose proof (Hinj y h Hyin Hhin Hyh) as Hfneq.
      exact (Hfneq Hyf). }
    { apply (IHl Htl).
      { intros x y Hx Hy Hxy.
        assert (Hxin : In x (h :: tl)). { right. exact Hx. }
        assert (Hyin : In y (h :: tl)). { right. exact Hy. }
        exact (Hinj x y Hxin Hyin Hxy). } }
Qed.

(* ============ the length bound ============ *)

(** A terminating resolution walk from a wire-boundary position visits at most
    one port per boundary position: every element of the walk is a
    wire-boundary port (hence a boundary port with a position in
    [0 .. aa'-1 + ab'-1]), the walk is [t_nodup], and distinct boundary ports
    have distinct positions. Counting positions gives the bound. *)
Lemma t_chain_terminating_len_bound (A : Type) (Ar : A -> nat) (N : Net A)
      (a1 a2 : nat) (r : Rule A) (aa ab : nat)
      (Hneq : a1 <> a2)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (b : port_ref) (l : list port_ref) (t : port_ref)
      (Hchain : t_chain A Ar N a1 a2 r aa ab b l)
      (Hlast : t_last l = Some t)
      (Hstep : t_step A Ar N a1 a2 r aa ab t = None)
      (Hwb : is_wire_bound_pos A Ar a1 a2 r b = true) :
  length l <= Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r)).
Proof.
  set (aa' := Ar (fst (ru_lhs r))).
  set (ab' := Ar (snd (ru_lhs r))).
  pose proof (t_chain_terminating_distinct A Ar N a1 a2 r aa ab b l t Hchain Hlast Hstep) as Hnodup.
  (* Hnodup : t_nodup l *)
  pose proof (t_chain_elems_wire_bound A Ar N a1 a2 r aa ab Hneq Hconn b l Hchain Hwb) as Hwbelems.
  (* Hwbelems : forall x, In x l -> is_wire_bound_pos A Ar a1 a2 r x = true *)
  (* Every element is a boundary port with an in-range position. *)
  assert (Hpos : forall x, In x l -> exists i, bound_pos_of aa' ab' a1 a2 x = Some i /\ i < aa' + ab').
  { intros x Hx.
    pose proof (wire_bound_implies_bound A Ar a1 a2 r x (Hwbelems x Hx)) as Hbound.
    unfold is_bound_port in Hbound.
    destruct (bound_pos_of aa' ab' a1 a2 x) as [i|] eqn:Hposx.
    { exists i. split.
      { reflexivity. }
      { exact (bound_pos_of_Some_range aa' ab' a1 a2 x i Hposx). } }
    { exfalso. unfold aa' in Hposx. unfold ab' in Hposx.
      rewrite Hposx in Hbound. simpl in Hbound. inversion Hbound. } }
  (* Distinct elements of the walk have distinct positions. *)
  assert (Hposinj : forall x y, In x l -> In y l -> x <> y ->
    pos_of aa' ab' a1 a2 x <> pos_of aa' ab' a1 a2 y).
  { intros x y Hx Hy Hxy.
    destruct (Hpos x Hx) as [ix [Hpx Hix]].
    destruct (Hpos y Hy) as [iy [Hpy Hiy]].
    intro Hpeq.
    unfold pos_of in Hpeq.
    rewrite Hpx in Hpeq.
    rewrite Hpy in Hpeq.
    simpl in Hpeq.
    subst iy.
    pose proof (bound_pos_of_Some_inv aa' ab' a1 a2 Hneq x ix Hix Hpx) as Hxport.
    pose proof (bound_pos_of_Some_inv aa' ab' a1 a2 Hneq y ix Hiy Hpy) as Hyport.
    apply Hxy.
    rewrite Hxport.
    rewrite <- Hyport.
    reflexivity. }
  (* The position list is t_nodup and bounded by aa' + ab'. *)
  pose proof (map_inj_nodup (pos_of aa' ab' a1 a2) l Hnodup Hposinj) as Hmapnodup.
  assert (Hmaprange : forall x, In x (map (pos_of aa' ab' a1 a2) l) -> x < aa' + ab').
  { intros x Hx.
    apply (proj1 (in_map_iff (pos_of aa' ab' a1 a2) l x)) in Hx.
    destruct Hx as [y [Hyf Hy]].
    destruct (Hpos y Hy) as [iy [Hpy Hiy]].
    rewrite <- Hyf.
    unfold pos_of.
    rewrite Hpy.
    simpl.
    exact Hiy. }
  pose proof (t_nodup_range_len (aa' + ab') (map (pos_of aa' ab' a1 a2) l) Hmapnodup Hmaprange) as Hlen.
  rewrite (List.length_map (pos_of aa' ab' a1 a2) l) in Hlen.
  exact Hlen.
Qed.

(** A terminating t_chain from [b] of length at most [n] whose terminal [t]
    has unbound far endpoint [q] resolves to [q] within fuel [n]: the walk
    makes [length l - 1] jumps and one final check, totalling [length l] fuel
    units, which is at most [n]. *)
Lemma t_chain_terminating_resolves (A : Type) (Ar : A -> nat) (N : Net A)
      (a1 a2 : nat) (r : Rule A) (n : nat)
      (b t : port_ref) (l : list port_ref) (q : port_ref)
      (Hc : t_chain A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) b l)
      (Hlast : t_last l = Some t)
      (Hstep : t_step A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) t = None)
      (Hfe : far_endpoint A N t = Some q)
      (Hnb : is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 q = false)
      (Hlen : length l <= n) :
  resolve_wire_endpoint A Ar N a1 a2 r n b = Some q.
Proof.
  generalize dependent Hlast.
  generalize dependent Hlen.
  generalize dependent n.
  induction Hc as [|b1 l1 Hs Hc1 IH1]; intros n Hlen Hlast.
  - (* l = b :: nil; t = b; need n >= 1 *)
    assert (Hn : n <> 0). { intro Hn0. subst n. simpl in Hlen. lia. }
    destruct n as [|n0].
    { exfalso. apply Hn. reflexivity. }
    simpl.
    assert (Htb : t = b).
    { unfold t_last in Hlast. simpl in Hlast.
      destruct t as [ta tp]. destruct b as [ba bp].
      inversion Hlast. subst ta tp. reflexivity. }
    subst t.
    rewrite Hfe. simpl. rewrite Hnb. simpl. reflexivity.
  - (* l = b1 :: l1 :: Hs; IH is IHIH1 (auto-named) *)
    assert (Hlast' : t_last (l1 :: Hs) = Some t).
    { rewrite (t_last_cons b1 (l1 :: Hs) (cons_ne_nil l1 Hs)) in Hlast. exact Hlast. }
    assert (HnS : exists n0, n = S n0 /\ length (l1 :: Hs) <= n0).
    { destruct n as [|n0].
      { exfalso. simpl in Hlen. lia. }
      { exists n0. split. { reflexivity. } { simpl. simpl in Hlen. lia. } } }
    destruct HnS as [n0 [Hn Hlen']]. subst n.
    simpl.
    pose proof (t_step_Some_char A Ar N a1 a2 r
               (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) b1 l1 Hc1) as Hchar.
    destruct Hchar as [e [Hfeb [Hib Hwp]]].
    rewrite Hfeb. simpl.
    rewrite Hib. simpl.
    rewrite Hwp. simpl.
    exact (IHIH1 n0 Hlen' Hlast').
Qed.

Lemma t_chain_terminating_resolves_ho (A : Type) (Ar : A -> nat) (N : Net A)
      (a1 a2 : nat) (r : Rule A) (n : nat)
      (b t : port_ref) (l : list port_ref) (q : port_ref)
      (Hc : t_chain A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) b l)
      (Hlast : t_last l = Some t)
      (Hstep : t_step A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) t = None)
      (Hfe : far_endpoint A N t = Some q)
      (Hnb : is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 q = false)
      (Hlen : length l <= n) :
  resolve_wire_endpoint_ho A Ar N a1 a2 r n b = Some q.
Proof.
  generalize dependent Hlast.
  generalize dependent Hlen.
  generalize dependent n.
  induction Hc as [|b1 l1 Hs Hc1 IH1]; intros n Hlen Hlast.
  - (* l = b :: nil; t = b; need n >= 1 *)
    assert (Hn : n <> 0). { intro Hn0. subst n. simpl in Hlen. lia. }
    destruct n as [|n0].
    { exfalso. apply Hn. reflexivity. }
    simpl.
    assert (Htb : t = b).
    { unfold t_last in Hlast. simpl in Hlast.
      destruct t as [ta tp]. destruct b as [ba bp].
      inversion Hlast. subst ta tp. reflexivity. }
    subst t.
    rewrite Hfe. simpl. rewrite Hnb. simpl. reflexivity.
  - (* l = b1 :: l1 :: Hs; IH is IHIH1 (auto-named) *)
    assert (Hlast' : t_last (l1 :: Hs) = Some t).
    { rewrite (t_last_cons b1 (l1 :: Hs) (cons_ne_nil l1 Hs)) in Hlast. exact Hlast. }
    assert (HnS : exists n0, n = S n0 /\ length (l1 :: Hs) <= n0).
    { destruct n as [|n0].
      { exfalso. simpl in Hlen. lia. }
      { exists n0. split. { reflexivity. } { simpl. simpl in Hlen. lia. } } }
    destruct HnS as [n0 [Hn Hlen']]. subst n.
    simpl.
    pose proof (t_step_Some_char A Ar N a1 a2 r
               (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) b1 l1 Hc1) as Hchar.
    destruct Hchar as [e [Hfeb [Hib Hwp]]].
    rewrite Hfeb. simpl.
    rewrite Hib. simpl.
    rewrite Hwp. simpl.
    exact (IHIH1 n0 Hlen' Hlast').
Qed.

(** A hand-off-aware resolution walk from a port [b] that terminates at a
    HAND-OFF terminal [t] (far endpoint [f] bound, no wire partner, hand-off
    port [p]) and fits in [n] steps computes to [Some (freshen_pr A N p)].
    Mirror of [t_chain_terminating_resolves_ho] for the hand-off terminal kind. *)
Lemma t_chain_terminating_resolves_ho_handoff (A : Type) (Ar : A -> nat) (N : Net A)
      (a1 a2 : nat) (r : Rule A) (n : nat)
      (b t : port_ref) (l : list port_ref)
      (f : port_ref) (i : nat) (c : connection A) (p : port_ref)
      (Hc : t_chain A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) b l)
      (Hlast : t_last l = Some t)
      (Hstep : t_step A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) t = None)
      (Hfe : far_endpoint A N t = Some f)
      (Hib : is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 f = true)
      (Hwp : wire_partner_of A Ar a1 a2 r f = None)
      (Hbp : bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 f = Some i)
      (Hcb : conn_of_bound A (ru_conn r) i = Some c)
      (Hcin : In c (ru_conn r))
      (Hho : handoff_port A c = Some p)
      (Hlen : length l <= n) :
  resolve_wire_endpoint_ho A Ar N a1 a2 r n b = Some (freshen_pr A N p).
Proof.
  generalize dependent Hlast.
  generalize dependent Hlen.
  generalize dependent n.
  induction Hc as [|b1 l1 Hs Hc1 IH1]; intros n Hlen Hlast.
  - (* l = b :: nil; t = b; need n >= 1 *)
    assert (Hn : n <> 0). { intro Hn0. subst n. simpl in Hlen. lia. }
    destruct n as [|n0].
    { exfalso. apply Hn. reflexivity. }
    simpl.
    assert (Htb : t = b).
    { unfold t_last in Hlast. simpl in Hlast.
      destruct t as [ta tp]. destruct b as [ba bp].
      inversion Hlast. subst ta tp. reflexivity. }
    subst t.
    rewrite Hfe. simpl.
    rewrite Hib. simpl.
    rewrite Hwp. simpl.
    rewrite Hbp. simpl.
    rewrite Hcb. simpl.
    rewrite Hho. simpl.
    reflexivity.
  - (* l = b1 :: l1 :: Hs; IH is IHIH1 (auto-named) *)
    assert (Hlast' : t_last (l1 :: Hs) = Some t).
    { rewrite (t_last_cons b1 (l1 :: Hs) (cons_ne_nil l1 Hs)) in Hlast. exact Hlast. }
    assert (HnS : exists n0, n = S n0 /\ length (l1 :: Hs) <= n0).
    { destruct n as [|n0].
      { exfalso. simpl in Hlen. lia. }
      { exists n0. split. { reflexivity. } { simpl. simpl in Hlen. lia. } } }
    destruct HnS as [n0 [Hn Hlen']]. subst n.
    simpl.
    pose proof (t_step_Some_char A Ar N a1 a2 r
               (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) b1 l1 Hc1) as Hchar.
    destruct Hchar as [e [Hfeb [Hib' Hwp']]].
    rewrite Hfeb. simpl.
    rewrite Hib'. simpl.
    rewrite Hwp'. simpl.
    exact (IHIH1 n0 Hlen' Hlast').
Qed.

(** If [b2] lies on a t_chain from [b1], and [b2] has a terminating t_chain
    ending at [t2], then [b1] has a terminating t_chain ending at the same
    [t2]: the walk from [b1] reaches [b2] and then follows the same
    deterministic [t_step] path as the walk from [b2]. *)
Lemma t_chain_reach_terminating (A : Type) (Ar : A -> nat) (N : Net A)
      (a1 a2 : nat) (r : Rule A) (aa ab : nat)
      (b1 b2 : port_ref) (l1 l2 : list port_ref) (t2 : port_ref)
      (Hc1 : t_chain A Ar N a1 a2 r aa ab b1 l1)
      (Hb2in : In b2 l1)
      (Hc2 : t_chain A Ar N a1 a2 r aa ab b2 l2)
      (Hlast2 : t_last l2 = Some t2)
      (Hstep2 : t_step A Ar N a1 a2 r aa ab t2 = None) :
  exists l, t_chain A Ar N a1 a2 r aa ab b1 l /\
            t_last l = Some t2 /\
            t_step A Ar N a1 a2 r aa ab t2 = None.
Proof.
  generalize dependent Hb2in.
  induction Hc1 as [|b1' tl1 H Hc1' IHc1']; intros Hb2in.
  - (* l1 = b1 :: nil; hence b2 = b1 *)
    simpl in Hb2in.
    destruct Hb2in as [Hb2b|Hb2nil].
    { subst b2.
      exists l2. split.
      { exact Hc2. }
      { split. { exact Hlast2. } { exact Hstep2. } } }
    { exfalso. exact Hb2nil. }
  - (* l1 = b1' :: tl1 :: H; IH is IHIHc1' (auto-named) *)
    simpl in Hb2in.
    destruct Hb2in as [Hb2b|Hb2rest].
    + (* b2 = b1': use the terminating chain from b2 = b1' directly *)
      subst b2.
      exists l2. split.
      { exact Hc2. }
      { split. { exact Hlast2. } { exact Hstep2. } }
    + (* b2 in tl1 :: H: prepend b1' to a terminating chain from tl1 *)
      destruct Hb2rest as [Hb2tl1|Hb2H].
      * (* b2 = tl1 *)
        subst b2.
        exists (b1' :: l2). split.
        { apply (t_chain_extend_front A Ar N a1 a2 r aa ab b1' tl1 l2).
          { exact Hc1'. }
          { exact Hc2. } }
        { split.
          { rewrite (t_last_cons b1' l2 (t_chain_nonempty A Ar N a1 a2 r aa ab tl1 l2 Hc2)).
            exact Hlast2. }
          { exact Hstep2. } }
      * (* b2 in H: use the IH chain from tl1 *)
        assert (Hb2in' : In b2 (tl1 :: H)). { right. exact Hb2H. }
        pose proof (IHIHc1' Hb2in') as Hih.
        destruct Hih as [l' [Hcl' [Hlastl' Hstepl']]].
        exists (b1' :: l'). split.
        { apply (t_chain_extend_front A Ar N a1 a2 r aa ab b1' tl1 l').
          { exact Hc1'. }
          { exact Hcl'. } }
        { split.
          { rewrite (t_last_cons b1' l' (t_chain_nonempty A Ar N a1 a2 r aa ab tl1 l' Hcl')).
            exact Hlastl'. }
          { exact Hstep2. } }
Qed.

(** Two distinct wire links do not share an endpoint. If [pr] were an end of
    both, one position of each connection would resolve to [pr]; the two
    resolution walks ([t_chain]) end at the same terminal port, so one start
    lies on the other's walk. Mirroring that walk across the wires puts the
    two wire partners on a single walk, which forces them to resolve to the
    same endpoint — the two links then have identical ends, contradicting
    [l1 <> l2]. *)
Lemma wire_links_disjoint_ends (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (Hneq : a1 <> a2)
      (Hwf : well_formed A Ar N)
      (Hrhs : well_formed A Ar (ru_rhs r))
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (c1 c2 : connection A) (Hc1 : In c1 (ru_conn r)) (Hc2 : In c2 (ru_conn r))
      (l1 l2 : port_ref * port_ref)
      (Hl1 : wire_link A Ar N a1 a2 r c1 = Some l1)
      (Hl2 : wire_link A Ar N a1 a2 r c2 = Some l2)
      (Hneql : l1 <> l2)
      (pr : port_ref) (Hend1 : link_end l1 pr) :
  ~ link_end l2 pr.
Proof.
  intro Hend2.
  pose proof (wire_link_Some_char A Ar N a1 a2 r c1 l1 Hl1) as Hwc1.
  destruct Hwc1 as [i1 [j1 [qi1 [qj1 [Hwp1 [Hfe1a [Hfe1b Hlmk1]]]]]]].
  pose proof (wire_link_Some_char A Ar N a1 a2 r c2 l2 Hl2) as Hwc2.
  destruct Hwc2 as [i2 [j2 [qi2 [qj2 [Hwp2 [Hfe2a [Hfe2b Hlmk2]]]]]]].
  set (aa := Ar (fst (ru_lhs r))).
  set (ab := Ar (snd (ru_lhs r))).
  set (bi1 := bound_port_of_pos aa ab a1 a2 i1).
  set (bj1 := bound_port_of_pos aa ab a1 a2 j1).
  set (bi2 := bound_port_of_pos aa ab a1 a2 i2).
  set (bj2 := bound_port_of_pos aa ab a1 a2 j2).
  (* [pr] is one of the two resolved endpoints of each link. *)
  assert (Hpr1 : pr = qi1 \/ pr = qj1).
  { apply mk_link_end_cases. rewrite Hlmk1 in Hend1. exact Hend1. }
  assert (Hpr2 : pr = qi2 \/ pr = qj2).
  { apply mk_link_end_cases. rewrite Hlmk2 in Hend2. exact Hend2. }
  (* Wire-partner and wire-bound facts for both connections. *)
  assert (Hi1 : i1 < aa + ab).
  { exact (conn_pos_in_range A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn c1 Hc1 i1
           (proj1 (wire_positions_contains A c1 i1 j1 Hwp1))). }
  assert (Hi2 : i2 < aa + ab).
  { exact (conn_pos_in_range A Ar (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn c2 Hc2 i2
           (proj1 (wire_positions_contains A c2 i2 j2 Hwp2))). }
  assert (Hwpb1 : wire_partner_of A Ar a1 a2 r bi1 = Some bj1).
  { exact (wire_partner_of_bound_pos A Ar a1 a2 r Hneq Hconn c1 Hc1 i1 j1 Hwp1 Hi1). }
  assert (Hwpb2 : wire_partner_of A Ar a1 a2 r bi2 = Some bj2).
  { exact (wire_partner_of_bound_pos A Ar a1 a2 r Hneq Hconn c2 Hc2 i2 j2 Hwp2 Hi2). }
  assert (Hwpbj1 : wire_partner_of A Ar a1 a2 r bj1 = Some bi1).
  { exact (wire_partner_sym A Ar a1 a2 r Hneq Hconn bi1 bj1 Hwpb1). }
  assert (Hwpbj2 : wire_partner_of A Ar a1 a2 r bj2 = Some bi2).
  { exact (wire_partner_sym A Ar a1 a2 r Hneq Hconn bi2 bj2 Hwpb2). }
  assert (Hwirec1 : is_wire_conn A c1 = true).
  { unfold wire_positions in Hwp1.
    destruct c1 as [e1 e2]; destruct e1 as [i1'|p1]; destruct e2 as [i2'|p2];
      simpl in Hwp1; try discriminate Hwp1.
    unfold is_wire_conn. simpl. reflexivity. }
  assert (Hwirec2 : is_wire_conn A c2 = true).
  { unfold wire_positions in Hwp2.
    destruct c2 as [e1 e2]; destruct e1 as [i1'|p1]; destruct e2 as [i2'|p2];
      simpl in Hwp2; try discriminate Hwp2.
    unfold is_wire_conn. simpl. reflexivity. }
  assert (Hwb1 : is_wire_bound_pos A Ar a1 a2 r bi1 = true).
  { exact (wire_bound_port_is_wire_bound A Ar a1 a2 r Hneq Hconn c1 Hc1 i1
           (proj1 (wire_positions_contains A c1 i1 j1 Hwp1)) Hwirec1). }
  assert (Hwb2 : is_wire_bound_pos A Ar a1 a2 r bi2 = true).
  { exact (wire_bound_port_is_wire_bound A Ar a1 a2 r Hneq Hconn c2 Hc2 i2
           (proj1 (wire_positions_contains A c2 i2 j2 Hwp2)) Hwirec2). }
  assert (Hwbj1 : is_wire_bound_pos A Ar a1 a2 r bj1 = true).
  { exact (wire_bound_port_is_wire_bound A Ar a1 a2 r Hneq Hconn c1 Hc1 j1
           (proj2 (wire_positions_contains A c1 i1 j1 Hwp1)) Hwirec1). }
  assert (Hwbj2 : is_wire_bound_pos A Ar a1 a2 r bj2 = true).
  { exact (wire_bound_port_is_wire_bound A Ar a1 a2 r Hneq Hconn c2 Hc2 j2
           (proj2 (wire_positions_contains A c2 i2 j2 Hwp2)) Hwirec2). }
  destruct Hpr1 as [Hpr1|Hpr1].
  - (* pr = qi1 *)
    subst qi1.
    destruct Hpr2 as [Hpr2|Hpr2].
    + (* pr = qi2: bi1 and bi2 both resolve to pr *)
      subst qi2.
      assert (Hqq : qj1 = qj2).
      { apply (mirror_other_ends_equal_ho A Ar N a1 a2 r (aa + ab) Hneq Hwf Hrhs Hconn
             bi1 bj1 bi2 bj2 pr qj1 qj2
             Hwpb1 Hwpb2 Hwb1 Hwb2 Hfe1a Hfe2a Hfe1b Hfe2b). }
      subst qj2.
      rewrite Hlmk1, Hlmk2 in Hneql.
      exfalso. apply Hneql. reflexivity.
    + (* pr = qj2: bi1 and bj2 both resolve to pr *)
      subst qj2.
      assert (Hqq : qj1 = qi2).
      { apply (mirror_other_ends_equal_ho A Ar N a1 a2 r (aa + ab) Hneq Hwf Hrhs Hconn
             bi1 bj1 bj2 bi2 pr qj1 qi2
             Hwpb1 Hwpbj2 Hwb1 Hwbj2 Hfe1a Hfe2b Hfe1b Hfe2a). }
      subst qi2.
      rewrite Hlmk1, Hlmk2 in Hneql.
      exfalso. apply Hneql.
      exact (mk_link_comm pr qj1).
  - (* pr = qj1 *)
    subst qj1.
    destruct Hpr2 as [Hpr2|Hpr2].
    + (* pr = qi2: bj1 and bi2 both resolve to pr *)
      subst qi2.
      assert (Hqq : qi1 = qj2).
      { apply (mirror_other_ends_equal_ho A Ar N a1 a2 r (aa + ab) Hneq Hwf Hrhs Hconn
             bj1 bi1 bi2 bj2 pr qi1 qj2
             Hwpbj1 Hwpb2 Hwbj1 Hwb2 Hfe1b Hfe2a Hfe1a Hfe2b). }
      subst qj2.
      rewrite Hlmk1, Hlmk2 in Hneql.
      exfalso. apply Hneql.
      exact (mk_link_comm qi1 pr).
    + (* pr = qj2: bj1 and bj2 both resolve to pr *)
      subst qj2.
      assert (Hqq : qi1 = qi2).
      { apply (mirror_other_ends_equal_ho A Ar N a1 a2 r (aa + ab) Hneq Hwf Hrhs Hconn
             bj1 bi1 bj2 bi2 pr qi1 qi2
             Hwpbj1 Hwpbj2 Hwbj1 Hwbj2 Hfe1b Hfe2b Hfe1a Hfe2a). }
      subst qi2.
      rewrite Hlmk1, Hlmk2 in Hneql.
      exfalso. apply Hneql. reflexivity.
Qed.

