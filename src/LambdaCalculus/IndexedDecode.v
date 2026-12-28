(*!
# IndexedDecode -- decoding indexed (IA, IE, ID) nets

The inverse reading of the indexed encoding of
`LamaGraph.LambdaCalculus.IndexedEncode`: [decode] reads a net over
the (IA, IE, ID) system of [LamaGraph.LambdaCalculus.IndexedAgents]
back into a lambda term, and [idx_roundtrip] proves
[decode (encode t) = t] for well-scoped [t].

**Scope.** The reading is proved correct only for nets in the image
of the indexed encoding (and ambient nets extending such a net, see
[idx_extends] and [idx_decode_aux]): no claim is made for arbitrary
reachable nets. The [decode] entry point falls back to [Ref 0] when
the interface is not a singleton, and [decode_port] falls back to
[Ref 0] when the fuelled reading returns [None]; both fallbacks are
unreachable on encoded nets.

**Reading rules.** A port is classified, in priority order: a
context port (read as a [Ref]), an [IA] result port [(a, 0)] (read
as an [Abs], recursing on the port linked to [(a, 1)] with [(a, 2)]
pushed), an [IA] input port [(a, 1)] (read as an [App], recursing
on the ports linked to [(a, 0)] and [(a, 2)]), and an [ID] output
[(d, 1)] or [(d, 2)] (transparent: follow the link from [(d, 0)]).
Fuel is the number of links of the net, decremented at every
recursive step.
*)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Lists.List.
Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.micromega.Lia.
Require Import LamaGraph.INet.Net.
Require Import LamaGraph.LambdaCalculus.Huet.Terms.
Require Import LamaGraph.LambdaCalculus.IndexedAgents.
Require Import LamaGraph.LambdaCalculus.IndexedEncode.

Open Scope type_scope.
Open Scope nat_scope.

Arguments mkNet {A} _ _.

(** Boolean equality on port references, from [Net]'s spec. *)
Lemma port_ref_eqb_true : forall p1 p2 : port_ref,
  port_ref_eqb p1 p2 = true -> p1 = p2.
Proof. intros p1 p2 H. apply (proj1 (port_ref_eqb_spec p1 p2)). exact H. Qed.

Lemma port_ref_eqb_refl : forall p : port_ref, port_ref_eqb p p = true.
Proof. intros p. apply (proj2 (port_ref_eqb_spec p p)). reflexivity. Qed.

Lemma port_ref_eqb_false_neq : forall p1 p2 : port_ref,
  port_ref_eqb p1 p2 = false -> p1 <> p2.
Proof.
  intros p1 p2 Hf Heq. subst p2.
  rewrite (port_ref_eqb_refl p1) in Hf. discriminate Hf.
Qed.

Inductive port_class :=
| PC_Ref : nat -> port_class
| PC_Abs : nat -> port_class
| PC_App : nat -> port_class
| PC_ID : nat -> port_class.

(** [link_partner N pr] is the port linked to [pr] in [N], or [None] if [pr]
    is free. In a well-formed net each port ends at most one link
    (port-injectivity), so the result is well-defined; the scan returns the
    unique such link's other end. *)
Fixpoint link_partner_rec (pr : port_ref) (ls : list (port_ref * port_ref))
    : option port_ref :=
  match ls with
  | nil => None
  | (x, y) :: rest =>
      if port_ref_eqb x pr then Some y
      else if port_ref_eqb y pr then Some x
      else link_partner_rec pr rest
  end.

Definition link_partner (N : Net idx_agent) (pr : port_ref) : option port_ref :=
  link_partner_rec pr (nt_links N).

(** [link_partner_rec] ignores a link that does not touch [pr]. *)
Lemma link_partner_rec_cons (pr x y : port_ref) (ls : list (port_ref * port_ref))
    (Hx : port_ref_eqb x pr = false)
    (Hy : port_ref_eqb y pr = false) :
  link_partner_rec pr ((x, y) :: ls) = link_partner_rec pr ls.
Proof.
  simpl.
  destruct (port_ref_eqb x pr) eqn:Hx'.
  { discriminate Hx. }
  destruct (port_ref_eqb y pr) eqn:Hy'.
  { discriminate Hy. }
  reflexivity.
Qed.

(** [index_of p ctx] is the index of [p] in the context list [ctx] (index [0]
    the head), or [None] if [p] is not a context port. *)
Fixpoint index_of (p : port_ref) (ctx : list port_ref) : option nat :=
  match ctx with
  | nil => None
  | q :: rest =>
      if port_ref_eqb q p then Some 0
      else match index_of p rest with
           | None => None
           | Some n => Some (S n)
           end
  end.

(** [index_of p ctx = Some n] implies [p] is in [ctx]. *)
Lemma index_of_some_In (p : port_ref) (ctx : list port_ref) (n : nat) :
  index_of p ctx = Some n -> In p ctx.
Proof.
  revert n.
  induction ctx as [|a ctx IHctx]; intros n H.
  { simpl in H. discriminate H. }
  { simpl in H.
    destruct (port_ref_eqb a p) eqn:Hb.
    { apply (port_ref_eqb_true a p) in Hb.
      injection H as Hnn. subst n.
      subst p.
      left. reflexivity. }
    { destruct (index_of p ctx) as [n' | ] eqn:Hio.
      { injection H as Hnn. subst n.
        right. apply (IHctx n'). reflexivity. }
      { discriminate H. } } }
Qed.


(** [classify N p ctx] classifies the port [p] for reading, against
    the context [ctx]. Context membership is checked first; then the
    agent label and port number select the abstraction / application
    / replicator case. Returns [None] for a port that is neither a
    context port nor a readable result/output port. *)
Definition classify (N : Net idx_agent) (p : port_ref) (ctx : list port_ref)
    : option port_class :=
  match index_of p ctx with
  | Some n => Some (PC_Ref n)
  | None =>
      match p with
      | (a, 0) => match agent_label idx_agent N a with
                  | Some IA => Some (PC_Abs a)
                  | _ => None
                  end
      | (a, 1) => match agent_label idx_agent N a with
                  | Some IA => Some (PC_App a)
                  | Some (ID _ _ _) => Some (PC_ID a)
                  | _ => None
                  end
      | (d, 2) => match agent_label idx_agent N d with
                  | Some (ID _ _ _) => Some (PC_ID d)
                  | _ => None
                  end
      | _ => None
      end
  end.

Lemma classify_Abs_of : forall (N : Net idx_agent) (ctx : list port_ref) (a : nat),
  index_of (a, 0) ctx = None -> agent_label idx_agent N a = Some IA ->
  classify N (a, 0) ctx = Some (PC_Abs a).
Proof. intros N ctx a Hio Hlab. unfold classify. rewrite Hio. simpl. rewrite Hlab. reflexivity. Qed.

Lemma classify_App_of : forall (N : Net idx_agent) (ctx : list port_ref) (a : nat),
  index_of (a, 1) ctx = None -> agent_label idx_agent N a = Some IA ->
  classify N (a, 1) ctx = Some (PC_App a).
Proof. intros N ctx a Hio Hlab. unfold classify. rewrite Hio. simpl. rewrite Hlab. reflexivity. Qed.

Lemma classify_ID_of : forall (N : Net idx_agent) (ctx : list port_ref) (d : nat)
  (l d1 d2 : Z),
  index_of (d, 1) ctx = None -> agent_label idx_agent N d = Some (ID l d1 d2) ->
  classify N (d, 1) ctx = Some (PC_ID d).
Proof. intros N ctx d l d1 d2 Hio Hlab. unfold classify. rewrite Hio. simpl. rewrite Hlab. reflexivity. Qed.

Lemma classify_ID_of_2 : forall (N : Net idx_agent) (ctx : list port_ref) (d : nat)
  (l d1 d2 : Z),
  index_of (d, 2) ctx = None -> agent_label idx_agent N d = Some (ID l d1 d2) ->
  classify N (d, 2) ctx = Some (PC_ID d).
Proof. intros N ctx d l d1 d2 Hio Hlab. unfold classify. rewrite Hio. simpl. rewrite Hlab. reflexivity. Qed.


Fixpoint decode_port_fuel (f : nat) (N : Net idx_agent) (p : port_ref)
    (ctx : list port_ref) : option lambda :=
  match classify N p ctx with
  | None => None
  | Some (PC_Ref n) => Some (Ref n)
  | Some (PC_Abs a) =>
      match f with
      | 0 => None
      | S f' =>
          match link_partner N (a, 1) with
          | None => None
          | Some pb =>
              match decode_port_fuel f' N pb ((a, 2) :: ctx) with
              | None => None
              | Some b => Some (Abs b)
              end
          end
      end
  | Some (PC_App a) =>
      match f with
      | 0 => None
      | S f' =>
          match link_partner N (a, 0) with
          | None => None
          | Some pf =>
              match link_partner N (a, 2) with
              | None => None
              | Some pa =>
                  match decode_port_fuel f' N pf ctx with
                  | None => None
                  | Some fu =>
                      match decode_port_fuel f' N pa ctx with
                      | None => None
                      | Some ar => Some (App fu ar)
                      end
                  end
              end
          end
      end
  | Some (PC_ID d) =>
      match f with
      | 0 => None
      | S f' =>
          match link_partner N (d, 0) with
          | None => None
          | Some pd => decode_port_fuel f' N pd ctx
          end
      end
  end.

(** Computation of the reading from the classification: given
    [classify N p ctx = opc], [decode_port_fuel f N p ctx] is the corresponding
    arm of the reading rules ([None] when [opc] is [None]). This is the
    workhorse for unfolding the reading at a known port. *)
Lemma decode_port_fuel_compute (f : nat) (N : Net idx_agent) (p : port_ref)
    (ctx : list port_ref) (opc : option port_class) :
  classify N p ctx = opc ->
  decode_port_fuel f N p ctx =
    match opc with
    | None => None
    | Some (PC_Ref n) => Some (Ref n)
    | Some (PC_Abs a) =>
        match f with
        | 0 => None
        | S f' =>
            match link_partner N (a, 1) with
            | None => None
            | Some pb =>
                match decode_port_fuel f' N pb ((a, 2) :: ctx) with
                | None => None
                | Some b => Some (Abs b)
                end
            end
        end
    | Some (PC_App a) =>
        match f with
        | 0 => None
        | S f' =>
            match link_partner N (a, 0) with
            | None => None
            | Some pf =>
                match link_partner N (a, 2) with
                | None => None
                | Some pa =>
                    match decode_port_fuel f' N pf ctx with
                    | None => None
                    | Some fu =>
                        match decode_port_fuel f' N pa ctx with
                        | None => None
                        | Some ar => Some (App fu ar)
                        end
                    end
                end
            end
        end
    | Some (PC_ID d) =>
        match f with
        | 0 => None
        | S f' =>
            match link_partner N (d, 0) with
            | None => None
            | Some pd => decode_port_fuel f' N pd ctx
            end
        end
    end.
Proof.
  intro Hcl.
  destruct f as [ | f'].
  - (* f = 0: the reading reduces to its fuel-0 arms *)
    cbn.
    destruct (classify N p ctx) as [pc | ] eqn:Hcl'.
    { (* classify = Some pc *)
      destruct pc as [n | a | a | d].
      { (* PC_Ref n *)
        destruct opc as [pc' | ].
        { destruct pc' as [n' | a' | a' | d'].
          { injection Hcl as Hnn. subst n'.
            reflexivity. }
          { discriminate Hcl. }
          { discriminate Hcl. }
          { discriminate Hcl. } }
        { discriminate Hcl. } }
      { (* PC_Abs a *)
        destruct opc as [pc' | ].
        { destruct pc' as [n' | a' | a' | d'].
          { discriminate Hcl. }
          { injection Hcl as Ha. subst a'.
            reflexivity. }
          { discriminate Hcl. }
          { discriminate Hcl. } }
        { discriminate Hcl. } }
      { (* PC_App a *)
        destruct opc as [pc' | ].
        { destruct pc' as [n' | a' | a' | d'].
          { discriminate Hcl. }
          { discriminate Hcl. }
          { injection Hcl as Ha. subst a'.
            reflexivity. }
          { discriminate Hcl. } }
        { discriminate Hcl. } }
      { (* PC_ID d *)
        destruct opc as [pc' | ].
        { destruct pc' as [n' | a' | a' | d'].
          { discriminate Hcl. }
          { discriminate Hcl. }
          { discriminate Hcl. }
          { injection Hcl as Hd. subst d'.
            reflexivity. } }
        { discriminate Hcl. } } }
    { (* classify = None *)
      destruct opc as [pc | ].
      { discriminate Hcl. }
      { reflexivity. } }
  - (* f = S f': the reading reduces to its fuel-S arms *)
    cbn.
    destruct (classify N p ctx) as [pc | ] eqn:Hcl'.
    { (* classify = Some pc *)
      destruct pc as [n | a | a | d].
      { (* PC_Ref n *)
        destruct opc as [pc' | ].
        { destruct pc' as [n' | a' | a' | d'].
          { injection Hcl as Hnn. subst n'.
            reflexivity. }
          { discriminate Hcl. }
          { discriminate Hcl. }
          { discriminate Hcl. } }
        { discriminate Hcl. } }
      { (* PC_Abs a *)
        destruct opc as [pc' | ].
        { destruct pc' as [n' | a' | a' | d'].
          { discriminate Hcl. }
          { injection Hcl as Ha. subst a'.
            reflexivity. }
          { discriminate Hcl. }
          { discriminate Hcl. } }
        { discriminate Hcl. } }
      { (* PC_App a *)
        destruct opc as [pc' | ].
        { destruct pc' as [n' | a' | a' | d'].
          { discriminate Hcl. }
          { discriminate Hcl. }
          { injection Hcl as Ha. subst a'.
            reflexivity. }
          { discriminate Hcl. } }
        { discriminate Hcl. } }
      { (* PC_ID d *)
        destruct opc as [pc' | ].
        { destruct pc' as [n' | a' | a' | d'].
          { discriminate Hcl. }
          { discriminate Hcl. }
          { discriminate Hcl. }
          { injection Hcl as Hd. subst d'.
            reflexivity. } }
        { discriminate Hcl. } } }
    { (* classify = None *)
      destruct opc as [pc | ].
      { discriminate Hcl. }
      { reflexivity. } }
Qed.

(** [decode_port N p ctx] reads the port [p] of [N] against [ctx]. It supplies
    fuel equal to the number of links of [N], which is sufficient on
    [encode_ok] nets (see [decode_port_fuel_some]); the [Ref 0] fallback is
    unreachable there and only keeps the function total on arbitrary inputs. *)
Definition decode_port (N : Net idx_agent) (p : port_ref) (ctx : list port_ref)
    : lambda :=
  match decode_port_fuel (length (nt_links N)) N p ctx with
  | Some t => t
  | None => Ref 0
  end.

(** [decode N] reads the closed net [N]: the net's unique free port (its
    interface, a singleton for a closed encoded net) is read against the empty
    context. The [Ref 0] fallback covers nets whose interface is not a
    singleton (not a closed encoded net). *)
Definition decode (N : Net idx_agent) : lambda :=
  match interface idx_agent idx_arity N with
  | p :: nil => decode_port N p nil
  | _ => Ref 0
  end.


(** [port_used_at_most_once N pr] holds when [pr] is an end of at most
    one link of [N]. *)
Definition port_used_at_most_once (N : Net idx_agent) (pr : port_ref) : Prop :=
  forall l1 l2, In l1 (nt_links N) -> In l2 (nt_links N)
    -> link_end l1 pr -> link_end l2 pr -> l1 = l2.

Lemma wf_ports_puamo (N : Net idx_agent) (H : well_formed idx_agent idx_arity N)
    (pr : port_ref) : port_used_at_most_once N pr.
Proof.
  intros l1 l2 Hl1 Hl2 Hl1e Hl2e.
  destruct (pr_pair_eq_dec l1 l2) as [Heq | Hne]; [exact Heq |].
  exfalso. exact (wf_ports H pr l1 l2 Hl1 Hl2 Hne (conj Hl1e Hl2e)).
Qed.

(** Soundness of the partner scan: if [link_partner_rec] returns [Some q],
    then some link of the list ends at [pr] and at [q]. *)
Lemma link_partner_rec_sound (pr : port_ref) (ls : list (port_ref * port_ref))
    (q : port_ref) :
  link_partner_rec pr ls = Some q ->
  exists l, In l ls /\ link_end l pr /\ (fst l = q \/ snd l = q).
Proof.
  intros Hres.
  revert q Hres.
  induction ls as [|l rest IH]; intros q Hres.
  - simpl in Hres. inversion Hres.
  - destruct l as [x y].
    change (match port_ref_eqb x pr with
            | true => Some y
            | false => match port_ref_eqb y pr with
                       | true => Some x
                       | false => link_partner_rec pr rest
                       end
            end = Some q) in Hres.
    destruct (port_ref_eqb x pr) eqn:Hx.
    { (* [x = pr]: the partner is [y] *)
      simpl in Hres.
      injection Hres as Heq. subst y.
      exists (x, q).
      split; [apply in_eq | ].
      split.
      - left. apply (port_ref_eqb_true x pr). exact Hx.
      - right. reflexivity. }
    destruct (port_ref_eqb y pr) eqn:Hy.
    { (* [y = pr]: the partner is [x] *)
      simpl in Hres.
      injection Hres as Heq. subst x.
      exists (q, y).
      split; [apply in_eq | ].
      split.
      - right. apply (port_ref_eqb_true y pr). exact Hy.
      - left. reflexivity. }
    { (* neither end is [pr]: recurse *)
      simpl in Hres.
      destruct (IH q Hres) as [l' [Hlin [Hlend Hother]]].
      exists l'.
      split; [right; exact Hlin | split; [exact Hlend | exact Hother]]. }
Qed.

(** [link_partner N pr = Some q] means [pr] and [q] are joined by a link of
    [N] (soundness direction; the converse needs port-injectivity for
    uniqueness of the partner). *)
Lemma link_partner_sound (N : Net idx_agent) (pr q : port_ref) :
  link_partner N pr = Some q ->
  exists l, In l (nt_links N) /\ link_end l pr /\ (fst l = q \/ snd l = q).
Proof.
  intro H.
  unfold link_partner in H.
  exact (link_partner_rec_sound pr (nt_links N) q H).
Qed.

(** Stronger soundness: the partner [q] is the *other* end of the link
    (not merely one of its ends). *)
Lemma link_partner_rec_sound_other (pr : port_ref)
    (ls : list (port_ref * port_ref)) (q : port_ref) :
  link_partner_rec pr ls = Some q ->
    exists l, In l ls /\
      ((fst l = pr /\ snd l = q) \/ (snd l = pr /\ fst l = q)).
Proof.
  intros Hres.
  revert q Hres.
  induction ls as [|l rest IH]; intros q Hres.
  - simpl in Hres. inversion Hres.
  - destruct l as [x y].
    change (match port_ref_eqb x pr with
            | true => Some y
            | false => match port_ref_eqb y pr with
                       | true => Some x
                       | false => link_partner_rec pr rest
                       end
            end = Some q) in Hres.
    destruct (port_ref_eqb x pr) eqn:Hx.
    { (* [x = pr]: the partner is [y] *)
      simpl in Hres.
      injection Hres as Heq. subst y.
      exists (x, q).
      split; [apply in_eq | ].
      left. split.
      - apply (port_ref_eqb_true x pr). exact Hx.
      - reflexivity. }
    destruct (port_ref_eqb y pr) eqn:Hy.
    { (* [y = pr]: the partner is [x] *)
      simpl in Hres.
      injection Hres as Heq. subst x.
      exists (q, y).
      split; [apply in_eq | ].
      right. split.
      - apply (port_ref_eqb_true y pr). exact Hy.
      - reflexivity. }
    { (* neither end is [pr]: recurse *)
      simpl in Hres.
      destruct (IH q Hres) as [l' [Hlin Hpair]].
      exists l'.
      split; [right; exact Hlin | exact Hpair]. }
Qed.

Lemma link_partner_sound_other (N : Net idx_agent) (pr q : port_ref) :
  link_partner N pr = Some q ->
    exists l, In l (nt_links N) /\
      ((fst l = pr /\ snd l = q) \/ (snd l = pr /\ fst l = q)).
Proof.
  intro H.
  unfold link_partner in H.
  exact (link_partner_rec_sound_other pr (nt_links N) q H).
Qed.

(** A port that is the end of no link has no partner. *)
Lemma link_partner_unused_None (N : Net idx_agent) (pr : port_ref)
    (H : ~ port_used idx_agent N pr) :
  link_partner N pr = None.
Proof.
  destruct (link_partner N pr) as [q | ] eqn:Hlp.
  { exfalso.
    apply H.
    apply (link_partner_sound N pr q) in Hlp.
    destruct Hlp as [l [Hlin [Hlend _]]].
    exists l. split.
    - exact Hlin.
    - exact Hlend. }
  { reflexivity. }
Qed.

(** Converse of the scan's soundness: if some link of the list ends at [pr],
    the scan cannot return [None] — it stops at the first such link and
    returns its other end. *)
Lemma link_partner_rec_not_None (pr : port_ref) (ls : list (port_ref * port_ref))
    (H : exists l, In l ls /\ link_end l pr) :
  link_partner_rec pr ls <> None.
Proof.
  intro Hnone.
  revert Hnone.
  induction ls as [|l rest IHls]; intros Hnone.
  - destruct H as [l' [Hlin _]].
    exact (in_nil Hlin).
  - destruct l as [x y].
    simpl in Hnone.
    destruct (port_ref_eqb x pr) eqn:Hx.
    { simpl in Hnone. discriminate Hnone. }
    { destruct (port_ref_eqb y pr) eqn:Hy.
      { simpl in Hnone. discriminate Hnone. }
      { (* neither end is [pr]: the scan continues on [rest] *)
        simpl in Hnone.
        destruct H as [l' [Hlin Hlend]].
        destruct Hlin as [Hlinl | Hlinrest].
        { (* [l' = l]: but neither end of [l] is [pr] *)
          subst l'.
          destruct Hlend as [Hf | Hs].
          { exact (port_ref_eqb_false_neq x pr Hx Hf). }
          { exact (port_ref_eqb_false_neq y pr Hy Hs). } }
        { (* [l'] is in [rest] *)
          assert (Hused' : exists l0, In l0 rest /\ link_end l0 pr).
          { exists l'. split; [exact Hlinrest | exact Hlend]. }
          exact (IHls Hused' Hnone). } } }
Qed.

(** Converse of [link_partner_unused_None]: a [None] partner means the port
    ends no link, hence is unused. *)
Lemma link_partner_None_unused (N : Net idx_agent) (pr : port_ref)
    (H : link_partner N pr = None) : ~ port_used idx_agent N pr.
Proof.
  intro Hused.
  unfold port_used in Hused.
  exfalso.
  unfold link_partner in H.
  apply (link_partner_rec_not_None pr (nt_links N) Hused).
  exact H.
Qed.

(** Completeness of the partner scan: if some link of the list ends at [pr]
    with other end [q] ([q <> pr]), and no port ends two distinct links
    (port-injectivity), then the scan returns [Some q]. *)
Lemma link_partner_rec_find (pr : port_ref) (ls : list (port_ref * port_ref))
    (q : port_ref) (Hneq : q <> pr)
    (Hlink : exists l, In l ls /\ link_end l pr /\ (fst l = q \/ snd l = q))
    (Hinj : forall l1 l2, In l1 ls -> In l2 ls
              -> link_end l1 pr -> link_end l2 pr -> l1 = l2) :
  link_partner_rec pr ls = Some q.
Proof.
  revert Hneq Hlink Hinj.
  induction ls as [|l rest IH]; intros Hneq Hlink Hinj.
  - destruct Hlink as [l0 H0]. destruct H0 as [H0a _]. inversion H0a.
  - destruct l as [x y].
    change (match port_ref_eqb x pr with
            | true => Some y
            | false => match port_ref_eqb y pr with
                       | true => Some x
                       | false => link_partner_rec pr rest
                       end
            end = Some q).
    destruct (port_ref_eqb x pr) eqn:Hx.
    { (* x = pr: the head link ends at [pr]; its other end is [y] *)
      destruct Hlink as [l' [Hlin [Hlend Hother]]].
      assert (Hll : l' = (x, y)).
      { apply Hinj.
        - exact Hlin.
        - apply in_eq.
        - exact Hlend.
        - left. apply (port_ref_eqb_true x pr). exact Hx. }
      subst l'.
      destruct Hother as [Hxq | Hyq].
      { exfalso. apply Hneq.
        apply (port_ref_eqb_true x pr) in Hx.
        subst x. symmetry in Hxq. exact Hxq. }
      { subst q. simpl. reflexivity. } }
    destruct (port_ref_eqb y pr) eqn:Hy.
    { (* y = pr: the head link ends at [pr]; its other end is [x] *)
      destruct Hlink as [l' [Hlin [Hlend Hother]]].
      assert (Hll : l' = (x, y)).
      { apply Hinj.
        - exact Hlin.
        - apply in_eq.
        - exact Hlend.
        - right. apply (port_ref_eqb_true y pr). exact Hy. }
      subst l'.
      destruct Hother as [Hxq | Hyq].
      { subst q. simpl. reflexivity. }
      { exfalso. apply Hneq.
        apply (port_ref_eqb_true y pr) in Hy.
        subst y. symmetry in Hyq. exact Hyq. } }
    { (* neither end is [pr]: the witnessing link lies in [rest] *)
      destruct Hlink as [l' [Hlin [Hlend Hother]]].
      assert (Hlinrest : In l' rest).
      { destruct Hlin as [Heq | Hinc].
        { (* Heq : (x, y) = l', the head; but the head does not end at [pr] *)
          exfalso.
          destruct Hlend as [Hxp | Hyp].
          { (* Hxp : fst l' = pr; with l' = (x, y) this is x = pr *)
            apply (port_ref_eqb_false_neq x pr) in Hx. apply Hx.
            transitivity (fst l').
            - refine (f_equal (fun (z : port_ref * port_ref) => fst z) Heq).
            - exact Hxp. }
          { (* Hyp : snd l' = pr; with l' = (x, y) this is y = pr *)
            apply (port_ref_eqb_false_neq y pr) in Hy. apply Hy.
            transitivity (snd l').
            - refine (f_equal (fun (z : port_ref * port_ref) => snd z) Heq).
            - exact Hyp. } }
        exact Hinc. }
      assert (Hlinkrest : exists l, In l rest /\ link_end l pr /\ (fst l = q \/ snd l = q)).
      { exists l'. split; [exact Hlinrest | split; [exact Hlend | exact Hother]]. }
      assert (Hinjrest : forall l1 l2, In l1 rest -> In l2 rest
                            -> link_end l1 pr -> link_end l2 pr -> l1 = l2).
      { intros a b Ha Hb Hla Hlb.
        apply Hinj.
        - right. exact Ha.
        - right. exact Hb.
        - exact Hla.
        - exact Hlb. }
      simpl.
      exact (IH Hneq Hlinkrest Hinjrest). }
Qed.

(** [link_partner N pr = Some q] when [pr] ends exactly one link of [N] whose
    other end is [q] (port-injectivity makes the partner unique). *)
Lemma link_partner_find (N : Net idx_agent) (pr q : port_ref) (Hneq : q <> pr)
    (Hlink : exists l, In l (nt_links N) /\ link_end l pr /\ (fst l = q \/ snd l = q))
    (Hinj : port_used_at_most_once N pr) :
  link_partner N pr = Some q.
Proof.
  unfold link_partner.
  exact (link_partner_rec_find pr (nt_links N) q Hneq Hlink Hinj).
Qed.

Lemma decode_port_fuel_mono (f g : nat) (N : Net idx_agent) (p : port_ref)
    (ctx : list port_ref)
    (H : decode_port_fuel f N p ctx <> None) :
  f <= g -> decode_port_fuel g N p ctx <> None.
Proof.
  revert p ctx g H.
  induction f as [| f IHf]; intros p ctx g H Hle.
  - (* f = 0 *)
    destruct Hle as [ | g' _].
    { (* g = 0 (substituted): goal is exactly H *)
      exact H. }
    { (* g = S g' *)
      destruct (classify N p ctx) as [pc | ] eqn:Hcl.
      { destruct pc as [n | a | a | d].
        { (* PC_Ref n *)
          assert (Hcomp : decode_port_fuel (S g') N p ctx = Some (Ref n)).
          { unfold decode_port_fuel. rewrite Hcl. simpl. reflexivity. }
          rewrite Hcomp. intros Hc. discriminate. }
        { (* PC_Abs a: no fuel -> None *)
          assert (H0 : decode_port_fuel 0 N p ctx = None).
          { unfold decode_port_fuel. rewrite Hcl. simpl. reflexivity. }
          rewrite H0 in H. exfalso. apply H. reflexivity. }
        { (* PC_App a *)
          assert (H0 : decode_port_fuel 0 N p ctx = None).
          { unfold decode_port_fuel. rewrite Hcl. simpl. reflexivity. }
          rewrite H0 in H. exfalso. apply H. reflexivity. }
        { (* PC_ID d *)
          assert (H0 : decode_port_fuel 0 N p ctx = None).
          { unfold decode_port_fuel. rewrite Hcl. simpl. reflexivity. }
          rewrite H0 in H. exfalso. apply H. reflexivity. } }
      { (* classify = None *)
        assert (H0 : decode_port_fuel 0 N p ctx = None).
        { unfold decode_port_fuel. rewrite Hcl. simpl. reflexivity. }
        rewrite H0 in H. exfalso. apply H. reflexivity. } }
  - (* f = S f *)
    destruct Hle as [ | g' Hle'].
    { (* g = S f (substituted): goal is exactly H *)
      exact H. }
    { (* g = S g', Hle' : S f <= g' *)
      destruct (classify N p ctx) as [pc | ] eqn:Hcl.
      { destruct pc as [n | a | a | d].
        { (* PC_Ref n: fuel-independent *)
          assert (Hcomp : decode_port_fuel (S g') N p ctx = Some (Ref n)).
          { unfold decode_port_fuel. rewrite Hcl. simpl. reflexivity. }
          rewrite Hcomp. intros Hc. discriminate. }
        { (* PC_Abs a *)
          assert (Hcomp : decode_port_fuel (S f) N p ctx
                     = match link_partner N (a, 1) with
                       | None => None
                       | Some pb =>
                           match decode_port_fuel f N pb ((a, 2) :: ctx)
                           with None => None | Some b => Some (Abs b) end
                       end).
          { unfold decode_port_fuel. rewrite Hcl. simpl. reflexivity. }
          destruct (link_partner N (a, 1)) as [pb | ] eqn:Hlp.
          { (* Some pb *)
            destruct (decode_port_fuel f N pb ((a, 2) :: ctx)) as [b | ] eqn:Hd.
            { (* Some b: H consistent (result = Some (Abs b)); use Hd for IH *)
              assert (Hgoal : decode_port_fuel (S g') N p ctx
                         = match decode_port_fuel g' N pb ((a, 2) :: ctx)
                           with None => None | Some b' => Some (Abs b') end).
              { unfold decode_port_fuel. rewrite Hcl. rewrite Hlp. simpl.
                reflexivity. }
              rewrite Hgoal.
              assert (Hfg' : f <= g'). { lia. }
              assert (Hrec : decode_port_fuel g' N pb ((a, 2) :: ctx) <> None).
              { apply (IHf pb ((a, 2) :: ctx) g').
                - rewrite Hd. intros Hc. discriminate.
                - exact Hfg'. }
              destruct (decode_port_fuel g' N pb ((a, 2) :: ctx))
                as [b' | ] eqn:Hd'.
              { simpl. intros Hc. discriminate. }
              { exfalso. apply Hrec. reflexivity. } }
            { (* None: decode_port_fuel (S f) N p ctx = None, contra H *)
              assert (Hnone : decode_port_fuel (S f) N p ctx = None).
              { firstorder. }
              rewrite Hnone in H. exfalso. apply H. reflexivity. } }
          { (* link_partner = None: decode_port_fuel (S f) N p ctx = None *)
            assert (Hnone : decode_port_fuel (S f) N p ctx = None).
            { firstorder. }
            rewrite Hnone in H. exfalso. apply H. reflexivity. } }
        { (* PC_App a *)
          assert (Hcomp : decode_port_fuel (S f) N p ctx
                     = match link_partner N (a, 0) with
                       | None => None
                       | Some pf =>
                           match link_partner N (a, 2) with
                             | None => None
                             | Some pa =>
                                 match decode_port_fuel f N pf ctx with
                                   | None => None
                                   | Some fu =>
                                       match decode_port_fuel f N pa ctx with
                                         | None => None
                                         | Some ar => Some (App fu ar)
                                       end
                                 end
                           end
                       end).
          { unfold decode_port_fuel. rewrite Hcl. simpl. reflexivity. }
          destruct (link_partner N (a, 0)) as [pf | ] eqn:Hlpf.
          { (* Some pf *)
            destruct (link_partner N (a, 2)) as [pa | ] eqn:Hlpa.
            { (* Some pa *)
              destruct (decode_port_fuel f N pf ctx) as [fu | ] eqn:Hdf.
              { (* Some fu *)
                destruct (decode_port_fuel f N pa ctx) as [ar | ] eqn:Hda.
                { (* Some ar: H consistent; use Hdf/Hda for IH *)
                  assert (Hgoal : decode_port_fuel (S g') N p ctx
                             = match decode_port_fuel g' N pf ctx with
                                 | None => None
                                 | Some fu' =>
                                     match decode_port_fuel g' N pa ctx with
                                       | None => None
                                       | Some ar' => Some (App fu' ar')
                                     end
                               end).
                  { unfold decode_port_fuel. rewrite Hcl. rewrite Hlpf.
                    rewrite Hlpa. simpl. reflexivity. }
                  rewrite Hgoal.
                  assert (Hfg' : f <= g'). { lia. }
                  assert (Hrecf : decode_port_fuel g' N pf ctx <> None).
                  { apply (IHf pf ctx g').
                    - rewrite Hdf. intros Hc. discriminate.
                    - exact Hfg'. }
                  assert (Hreca : decode_port_fuel g' N pa ctx <> None).
                  { apply (IHf pa ctx g').
                    - rewrite Hda. intros Hc. discriminate.
                    - exact Hfg'. }
                  destruct (decode_port_fuel g' N pf ctx) as [fu' | ] eqn:Hdf'.
                  { destruct (decode_port_fuel g' N pa ctx) as [ar' | ] eqn:Hda'.
                    { simpl. intros Hc. discriminate. }
                    { exfalso. apply Hreca. reflexivity. } }
                  { exfalso. apply Hrecf. reflexivity. } }
                { (* None for pa: decode_port_fuel (S f) N p ctx = None *)
                  assert (Hnone : decode_port_fuel (S f) N p ctx = None).
                  { firstorder. }
                  rewrite Hnone in H. exfalso. apply H. reflexivity. } }
              { (* None for pf: decode_port_fuel (S f) N p ctx = None *)
                assert (Hnone : decode_port_fuel (S f) N p ctx = None).
                { firstorder. }
                rewrite Hnone in H. exfalso. apply H. reflexivity. } }
            { (* link_partner (a,2) = None *)
              assert (Hnone : decode_port_fuel (S f) N p ctx = None).
              { firstorder. }
              rewrite Hnone in H. exfalso. apply H. reflexivity. } }
          { (* link_partner (a,0) = None *)
            assert (Hnone : decode_port_fuel (S f) N p ctx = None).
            { firstorder. }
            rewrite Hnone in H. exfalso. apply H. reflexivity. } }
        { (* PC_ID d *)
          assert (Hcomp : decode_port_fuel (S f) N p ctx
                     = match link_partner N (d, 0) with
                       | None => None
                       | Some pd => decode_port_fuel f N pd ctx
                       end).
          { unfold decode_port_fuel. rewrite Hcl. simpl. reflexivity. }
          destruct (link_partner N (d, 0)) as [pd | ] eqn:Hlpd.
          { (* Some pd *)
            destruct (decode_port_fuel f N pd ctx) as [bd | ] eqn:Hdd.
            { (* Some bd: H consistent; use Hdd for IH *)
              assert (Hgoal : decode_port_fuel (S g') N p ctx
                         = decode_port_fuel g' N pd ctx).
              { unfold decode_port_fuel. rewrite Hcl. rewrite Hlpd. simpl.
                reflexivity. }
              rewrite Hgoal.
              assert (Hfg' : f <= g'). { lia. }
              apply (IHf pd ctx g').
              - rewrite Hdd. intros Hc. discriminate.
              - exact Hfg'. }
            { (* None: decode_port_fuel (S f) N p ctx = None, contra H *)
              assert (Hnone : decode_port_fuel (S f) N p ctx = None).
              { firstorder. }
              rewrite Hnone in H. exfalso. apply H. reflexivity. } }
          { (* link_partner (d,0) = None *)
            assert (Hnone : decode_port_fuel (S f) N p ctx = None).
            { firstorder. }
            rewrite Hnone in H. exfalso. apply H. reflexivity. } } }
      { (* classify = None *)
        assert (H0 : decode_port_fuel (S f) N p ctx = None).
        { unfold decode_port_fuel. rewrite Hcl. simpl. reflexivity. }
        rewrite H0 in H. exfalso. apply H. reflexivity. } }
Qed.

(** A successful reading is independent of the exact fuel: if it succeeds
    with [f] units, any larger budget [g] yields the same term. Together with
    [decode_port_fuel_mono] this transfers the induction hypothesis (stated at
    the sub-net's own fuel) to the full net's larger fuel in the totality /
    round-trip proofs. *)
Lemma decode_port_fuel_stable (f g : nat) (N : Net idx_agent) (p : port_ref)
    (ctx : list port_ref)
    (H : decode_port_fuel f N p ctx <> None) :
  f <= g -> decode_port_fuel g N p ctx = decode_port_fuel f N p ctx.
Proof.
  revert p ctx g H.
  induction f as [| f IHf]; intros p ctx g H Hle.
  - (* f = 0 *)
    destruct Hle as [ | g' _].
    { (* g = 0 (substituted): trivial *)
      reflexivity. }
    { (* g = S g' *)
      destruct (classify N p ctx) as [pc | ] eqn:Hcl.
      { destruct pc as [n | a | a | d].
        { (* PC_Ref n: fuel-independent *)
          assert (Hlf : decode_port_fuel 0 N p ctx = Some (Ref n)).
          { unfold decode_port_fuel. rewrite Hcl. simpl. reflexivity. }
          assert (Hlg : decode_port_fuel (S g') N p ctx = Some (Ref n)).
          { unfold decode_port_fuel. rewrite Hcl. simpl. reflexivity. }
          rewrite Hlf. rewrite Hlg. reflexivity. }
        { (* PC_Abs a: no fuel -> None *)
          assert (H0 : decode_port_fuel 0 N p ctx = None).
          { unfold decode_port_fuel. rewrite Hcl. simpl. reflexivity. }
          rewrite H0 in H. exfalso. apply H. reflexivity. }
        { (* PC_App a *)
          assert (H0 : decode_port_fuel 0 N p ctx = None).
          { unfold decode_port_fuel. rewrite Hcl. simpl. reflexivity. }
          rewrite H0 in H. exfalso. apply H. reflexivity. }
        { (* PC_ID d *)
          assert (H0 : decode_port_fuel 0 N p ctx = None).
          { unfold decode_port_fuel. rewrite Hcl. simpl. reflexivity. }
          rewrite H0 in H. exfalso. apply H. reflexivity. } }
      { (* classify = None *)
        assert (H0 : decode_port_fuel 0 N p ctx = None).
        { unfold decode_port_fuel. rewrite Hcl. simpl. reflexivity. }
        rewrite H0 in H. exfalso. apply H. reflexivity. } }
  - (* f = S f *)
    destruct Hle as [ | g' Hle'].
    { (* g = S f (substituted): trivial *)
      reflexivity. }
    { (* g = S g', Hle' : S f <= g' *)
      destruct (classify N p ctx) as [pc | ] eqn:Hcl.
      { destruct pc as [n | a | a | d].
        { (* PC_Ref n: fuel-independent *)
          assert (Hlf : decode_port_fuel (S f) N p ctx = Some (Ref n)).
          { unfold decode_port_fuel. rewrite Hcl. simpl. reflexivity. }
          assert (Hlg : decode_port_fuel (S g') N p ctx = Some (Ref n)).
          { unfold decode_port_fuel. rewrite Hcl. simpl. reflexivity. }
          rewrite Hlf. rewrite Hlg. reflexivity. }
        { (* PC_Abs a *)
          assert (Hlf : decode_port_fuel (S f) N p ctx
                     = match link_partner N (a, 1) with
                       | None => None
                       | Some pb =>
                           match decode_port_fuel f N pb ((a, 2) :: ctx)
                           with None => None | Some b => Some (Abs b) end
                       end).
          { unfold decode_port_fuel. rewrite Hcl. simpl. reflexivity. }
          assert (Hlg : decode_port_fuel (S g') N p ctx
                     = match link_partner N (a, 1) with
                       | None => None
                       | Some pb =>
                           match decode_port_fuel g' N pb ((a, 2) :: ctx)
                           with None => None | Some b => Some (Abs b) end
                       end).
          { unfold decode_port_fuel. rewrite Hcl. simpl. reflexivity. }
          rewrite Hlf. rewrite Hlg.
          destruct (link_partner N (a, 1)) as [pb | ] eqn:Hlp.
          { (* Some pb *)
            simpl.
            destruct (decode_port_fuel f N pb ((a, 2) :: ctx)) as [b | ] eqn:Hd.
            { (* Some b: H consistent; use the IH *)
              assert (Hfg' : f <= g'). { lia. }
              assert (Hrec : decode_port_fuel g' N pb ((a, 2) :: ctx)
                         = decode_port_fuel f N pb ((a, 2) :: ctx)).
              { apply (IHf pb ((a, 2) :: ctx) g').
                - rewrite Hd. intros Hc. discriminate.
                - exact Hfg'. }
              rewrite Hrec. rewrite Hd. reflexivity. }
            { (* None: decode_port_fuel (S f) N p ctx = None, contra H *)
              assert (Hnone : decode_port_fuel (S f) N p ctx = None).
              { firstorder. }
              rewrite Hnone in H. exfalso. apply H. reflexivity. } }
          { (* link_partner = None: decode_port_fuel (S f) N p ctx = None *)
            assert (Hnone : decode_port_fuel (S f) N p ctx = None).
            { firstorder. }
            rewrite Hnone in H. exfalso. apply H. reflexivity. } }
        { (* PC_App a *)
          assert (Hlf : decode_port_fuel (S f) N p ctx
                     = match link_partner N (a, 0) with
                       | None => None
                       | Some pf =>
                           match link_partner N (a, 2) with
                             | None => None
                             | Some pa =>
                                 match decode_port_fuel f N pf ctx with
                                   | None => None
                                   | Some fu =>
                                       match decode_port_fuel f N pa ctx with
                                         | None => None
                                         | Some ar => Some (App fu ar)
                                       end
                                 end
                           end
                       end).
          { unfold decode_port_fuel. rewrite Hcl. simpl. reflexivity. }
          assert (Hlg : decode_port_fuel (S g') N p ctx
                     = match link_partner N (a, 0) with
                       | None => None
                       | Some pf =>
                           match link_partner N (a, 2) with
                             | None => None
                             | Some pa =>
                                 match decode_port_fuel g' N pf ctx with
                                   | None => None
                                   | Some fu =>
                                       match decode_port_fuel g' N pa ctx with
                                         | None => None
                                         | Some ar => Some (App fu ar)
                                       end
                                 end
                           end
                       end).
          { unfold decode_port_fuel. rewrite Hcl. simpl. reflexivity. }
          rewrite Hlf. rewrite Hlg.
          destruct (link_partner N (a, 0)) as [pf | ] eqn:Hlpf.
          { (* Some pf *)
            simpl.
            destruct (link_partner N (a, 2)) as [pa | ] eqn:Hlpa.
            { (* Some pa *)
              simpl.
              destruct (decode_port_fuel f N pf ctx) as [fu | ] eqn:Hdf.
              { (* Some fu *)
                simpl.
                destruct (decode_port_fuel f N pa ctx) as [ar | ] eqn:Hda.
                { (* Some ar: H consistent; use the IH *)
                  assert (Hfg' : f <= g'). { lia. }
                  assert (Hrecf : decode_port_fuel g' N pf ctx
                             = decode_port_fuel f N pf ctx).
                  { apply (IHf pf ctx g').
                    - rewrite Hdf. intros Hc. discriminate.
                    - exact Hfg'. }
                  assert (Hreca : decode_port_fuel g' N pa ctx
                             = decode_port_fuel f N pa ctx).
                  { apply (IHf pa ctx g').
                    - rewrite Hda. intros Hc. discriminate.
                    - exact Hfg'. }
                  rewrite Hrecf. rewrite Hdf. simpl.
                  rewrite Hreca. rewrite Hda. simpl.
                  reflexivity. }
                { (* None for pa: decode_port_fuel (S f) N p ctx = None *)
                  assert (Hnone : decode_port_fuel (S f) N p ctx = None).
                  { firstorder. }
                  rewrite Hnone in H. exfalso. apply H. reflexivity. } }
              { (* None for pf: decode_port_fuel (S f) N p ctx = None *)
                assert (Hnone : decode_port_fuel (S f) N p ctx = None).
                { firstorder. }
                rewrite Hnone in H. exfalso. apply H. reflexivity. } }
            { (* link_partner (a,2) = None *)
              assert (Hnone : decode_port_fuel (S f) N p ctx = None).
              { firstorder. }
              rewrite Hnone in H. exfalso. apply H. reflexivity. } }
          { (* link_partner (a,0) = None *)
            assert (Hnone : decode_port_fuel (S f) N p ctx = None).
            { firstorder. }
            rewrite Hnone in H. exfalso. apply H. reflexivity. } }
        { (* PC_ID d *)
          assert (Hlf : decode_port_fuel (S f) N p ctx
                     = match link_partner N (d, 0) with
                       | None => None
                       | Some pd => decode_port_fuel f N pd ctx
                       end).
          { unfold decode_port_fuel. rewrite Hcl. simpl. reflexivity. }
          assert (Hlg : decode_port_fuel (S g') N p ctx
                     = match link_partner N (d, 0) with
                       | None => None
                       | Some pd => decode_port_fuel g' N pd ctx
                       end).
          { unfold decode_port_fuel. rewrite Hcl. simpl. reflexivity. }
          rewrite Hlf. rewrite Hlg.
          destruct (link_partner N (d, 0)) as [pd | ] eqn:Hlpd.
          { (* Some pd *)
            simpl.
            destruct (decode_port_fuel f N pd ctx) as [t | ] eqn:Hd.
            { (* Some t: H consistent; use the IH *)
              assert (Hfg' : f <= g'). { lia. }
              assert (Hrec : decode_port_fuel g' N pd ctx
                         = decode_port_fuel f N pd ctx).
              { apply (IHf pd ctx g').
                - rewrite Hd. intros Hc. discriminate.
                - exact Hfg'. }
              rewrite Hrec. rewrite Hd. reflexivity. }
            { (* None: decode_port_fuel (S f) N p ctx = None, contra H *)
              assert (Hnone : decode_port_fuel (S f) N p ctx = None).
              { firstorder. }
              rewrite Hnone in H. exfalso. apply H. reflexivity. } }
          { (* link_partner (d,0) = None *)
            assert (Hnone : decode_port_fuel (S f) N p ctx = None).
            { firstorder. }
            rewrite Hnone in H. exfalso. apply H. reflexivity. } } }
      { (* classify = None *)
        assert (H0 : decode_port_fuel (S f) N p ctx = None).
        { unfold decode_port_fuel. rewrite Hcl. simpl. reflexivity. }
        rewrite H0 in H. exfalso. apply H. reflexivity. } }
Qed.


(** ** Classification facts *)

Lemma classify_Ref_facts (N : Net idx_agent) (q : port_ref)
    (ctx' : list port_ref) (n : nat) :
  classify N q ctx' = Some (PC_Ref n) -> index_of q ctx' = Some n.
Proof.
  intros H. destruct q as [d nq]. unfold classify in H.
  destruct (index_of (d, nq) ctx') as [n' | ] eqn:Hio.
  - simpl in H. injection H as Hnn. subst n'. reflexivity.
  - exfalso. simpl in H.
    destruct nq as [ | [ | [ | nq'']]]; simpl in H;
      destruct (agent_label idx_agent N d) as [la | ]; simpl in H;
      try discriminate H.
    all: (destruct la as [| | l d1 d2]; simpl in H; discriminate H).
Qed.

Lemma index_classify_ref (N : Net idx_agent) (q : port_ref)
    (ctx' : list port_ref) (n : nat) :
  index_of q ctx' = Some n -> classify N q ctx' = Some (PC_Ref n).
Proof. intros Hio. unfold classify. rewrite Hio. simpl. reflexivity. Qed.

Lemma classify_Abs_facts (N : Net idx_agent) (q : port_ref) (ctx' : list port_ref) (a : nat)
    (H : classify N q ctx' = Some (PC_Abs a)) :
  q = (a, 0) /\ agent_label idx_agent N a = Some IA.
Proof.
  unfold classify in H.
  destruct (index_of q ctx') as [n | ] eqn:Hio.
  { simpl in H. discriminate H. }
  { destruct q as [a' p']. simpl in H.
    destruct p' as [ | [ | [ | p''']]]; simpl in H;
      destruct (agent_label idx_agent N a') as [la | ] eqn:Hlab; simpl in H;
      try discriminate H.
    all: (destruct la as [| | l d1 d2]; simpl in H; try discriminate H).
    injection H as Hnn. subst a'. split; [reflexivity | exact Hlab]. }
Qed.

Lemma classify_App_facts (N : Net idx_agent) (q : port_ref) (ctx' : list port_ref) (a : nat)
    (H : classify N q ctx' = Some (PC_App a)) :
  q = (a, 1) /\ agent_label idx_agent N a = Some IA.
Proof.
  unfold classify in H.
  destruct (index_of q ctx') as [n | ] eqn:Hio.
  { simpl in H. discriminate H. }
  { destruct q as [a' p']. simpl in H.
    destruct p' as [ | [ | [ | p''']]]; simpl in H;
      destruct (agent_label idx_agent N a') as [la | ] eqn:Hlab; simpl in H;
      try discriminate H.
    all: (destruct la as [| | l d1 d2]; simpl in H; try discriminate H).
    injection H as Hnn. subst a'. split; [reflexivity | exact Hlab]. }
Qed.

Lemma classify_ID_facts (N : Net idx_agent) (q : port_ref) (ctx' : list port_ref) (d : nat)
    (H : classify N q ctx' = Some (PC_ID d)) :
  (q = (d, 1) \/ q = (d, 2)) /\ exists l d1 d2, agent_label idx_agent N d = Some (ID l d1 d2).
Proof.
  unfold classify in H.
  destruct (index_of q ctx') as [n | ] eqn:Hio.
  { simpl in H. discriminate H. }
  { destruct q as [a' p']. simpl in H.
    destruct p' as [ | [ | [ | p''']]]; simpl in H;
      destruct (agent_label idx_agent N a') as [la | ] eqn:Hlab; simpl in H;
      try discriminate H.
    all: (destruct la as [| | l d1 d2]; simpl in H; try discriminate H).
    - injection H as Hnn. subst a'.
      split. { left. reflexivity. } exists l, d1, d2. exact Hlab.
    - injection H as Hnn. subst a'.
      split. { right. reflexivity. } exists l, d1, d2. exact Hlab. }
Qed.

(** [index_of p lst = None] when [p] is not in [lst]. *)
Lemma index_of_not_In (p : port_ref) (lst : list port_ref)
    (H : ~ In p lst) : index_of p lst = None.
Proof.
  destruct (index_of p lst) as [n | ] eqn:Hio.
  { exfalso. apply H. apply (index_of_some_In p lst n). exact Hio. }
  { reflexivity. }
Qed.

(** [nth_port dctx i] is the [i]-th port of the flat context list. *)
Definition nth_port (dctx : list port_ref) (i : nat) : port_ref :=
  nth i dctx (0, 0).

Lemma index_of_nth (dctx : list port_ref) (i : nat) (Hnd : NoDup dctx)
    (Hi : i < length dctx) :
  index_of (nth_port dctx i) dctx = Some i.
Proof.
  revert i Hi. induction dctx as [|p rest IH]; intros i Hi.
  - exfalso. simpl in Hi. lia.
  - destruct i as [|i'].
    + change (nth_port (p :: rest) 0) with p.
      simpl. rewrite (port_ref_eqb_refl p). reflexivity.
    + change (nth_port (p :: rest) (S i')) with (nth_port rest i').
      assert (Hi' : i' < length rest) by (simpl in Hi; lia).
      assert (Hnd' : NoDup rest) by (apply (NoDup_cons_nodup _ _ _ Hnd)).
      assert (Hio : index_of (nth_port rest i') rest = Some i').
      { exact (IH Hnd' i' Hi'). }
      assert (Hneq : p <> nth_port rest i').
      { intro Heq.
        assert (Hin : In (nth_port rest i') rest).
        { apply (index_of_some_In (nth_port rest i') rest i'). exact Hio. }
        rewrite <- Heq in Hin.
        apply (NoDup_cons_notin _ _ _ Hnd) in Hin. exact Hin. }
      simpl.
      assert (Heqb : port_ref_eqb p (nth_port rest i') = false).
      { destruct (port_ref_eqb p (nth_port rest i')) eqn:Heb.
        { apply (port_ref_eqb_true p (nth_port rest i')) in Heb.
          exfalso. apply Hneq. exact Heb. }
        { reflexivity. } }
      rewrite Heqb. rewrite Hio. simpl. reflexivity.
Qed.


(**************************************************************************)
(** ** Ambient nets: extension *)

(** [idx_extends N M] says the ambient net [N] contains every agent and
    every link of the sub-net [M]. Decoding is proved in an ambient net
    extending the encoded sub-net, so that link partners and labels read
    in [N] agree with those of the sub-net (via well-formedness of [N]). *)
Definition idx_extends (N M : Net idx_agent) : Prop :=
  (forall a lbl, In (a, lbl) (nt_agents M) -> In (a, lbl) (nt_agents N)) /\
  (forall l, In l (nt_links M) -> In l (nt_links N)).

Lemma idx_extends_refl : forall N, idx_extends N N.
Proof. intros N. split; intros; exact H. Qed.

Lemma idx_extends_trans : forall N M P,
  idx_extends N M -> idx_extends M P -> idx_extends N P.
Proof.
  intros N M P [Ha Hl] [Ha' Hl']. split.
  - intros a lbl Hin. apply Ha. apply Ha'. exact Hin.
  - intros l Hin. apply Hl. apply Hl'. exact Hin.
Qed.

Lemma idx_extends_add_agent : forall N M a lbl,
  idx_extends N (idx_add_agent M a lbl) -> idx_extends N M.
Proof.
  intros N M a lbl [Ha Hl]. split.
  - intros x lx Hin. apply (Ha x lx). simpl. right. exact Hin.
  - intros l Hin. apply Hl. exact Hin.
Qed.

Lemma idx_extends_add_link : forall N M l,
  idx_extends N (idx_add_link M l) -> idx_extends N M.
Proof.
  intros N M l [Ha Hl]. split.
  - intros x lx Hin. apply Ha. exact Hin.
  - intros x Hin. apply Hl. simpl. right. exact Hin.
Qed.

Lemma idx_extends_join : forall N M1 M2,
  idx_extends N (idx_join M1 M2) -> idx_extends N M1 /\ idx_extends N M2.
Proof.
  intros N M1 M2 [Ha Hl]. split; split.
  - intros a lbl Hin. apply Ha. simpl. apply in_or_app. left. exact Hin.
  - intros l Hin. apply Hl. simpl. apply in_or_app. left. exact Hin.
  - intros a lbl Hin. apply Ha. simpl. apply in_or_app. right. exact Hin.
  - intros l Hin. apply Hl. simpl. apply in_or_app. right. exact Hin.
Qed.

Lemma idx_extends_agent_label : forall N M,
  well_formed idx_agent idx_arity N -> idx_extends N M ->
  forall a lbl, In (a, lbl) (nt_agents M) -> agent_label idx_agent N a = Some lbl.
Proof.
  intros N M Hwf [Ha _] a lbl Hin.
  apply (agent_label_In idx_agent idx_arity N Hwf a lbl).
  apply Ha. exact Hin.
Qed.

Lemma idx_extends_agent_label_lookup : forall N M,
  well_formed idx_agent idx_arity N -> idx_extends N M ->
  forall a lbl, agent_label idx_agent M a = Some lbl ->
  agent_label idx_agent N a = Some lbl.
Proof.
  intros N M Hwf Hext a lbl Hlab.
  apply (idx_extends_agent_label N M Hwf Hext a lbl).
  apply (agent_label_Some_In idx_agent M a lbl Hlab).
Qed.

Lemma idx_extends_link_partner : forall N M,
  well_formed idx_agent idx_arity N -> idx_extends N M ->
  forall pr q, q <> pr ->
  (exists l, In l (nt_links M) /\ link_end l pr /\ (fst l = q \/ snd l = q)) ->
  link_partner N pr = Some q.
Proof.
  intros N M Hwf [_ Hl] pr q Hneq [l [Hin [Hend Hother]]].
  apply (link_partner_find N pr q Hneq).
  - exists l. split; [apply Hl; exact Hin | split; [exact Hend | exact Hother]].
  - apply (wf_ports_puamo N Hwf pr).
Qed.

(** Partner of a canonical link present in the sub-net. *)
Lemma idx_link_partner_mk : forall N M pr q,
  well_formed idx_agent idx_arity N -> idx_extends N M ->
  In (mk_link pr q) (nt_links M) -> pr <> q ->
  link_partner N pr = Some q.
Proof.
  intros N M pr q Hwf Hext Hin Hne.
  apply (idx_extends_link_partner N M Hwf Hext pr q).
  - intro Heq. apply Hne. symmetry. exact Heq.
  - exists (mk_link pr q). split; [exact Hin | split].
    + exact (proj1 (mk_link_ends pr q)).
    + unfold mk_link. destruct (PortRefOrder.leb pr q); simpl; [right | left]; reflexivity.
Qed.

(** Flipped partner of a canonical link present in the sub-net. *)
Lemma idx_link_partner_mk_flip : forall N M pr q,
  well_formed idx_agent idx_arity N -> idx_extends N M ->
  In (mk_link pr q) (nt_links M) -> pr <> q ->
  link_partner N q = Some pr.
Proof.
  intros N M pr q Hwf Hext Hin Hne.
  apply (idx_extends_link_partner N M Hwf Hext q pr).
  - intro Heq. apply Hne. exact Heq.
  - exists (mk_link pr q). split; [exact Hin | split].
    + unfold mk_link. destruct (PortRefOrder.leb pr q); simpl; [right | left]; reflexivity.
    + unfold mk_link. destruct (PortRefOrder.leb pr q); simpl; [left | right]; reflexivity.
Qed.

Lemma idx_extends_Ref : forall n ctx k lvl N,
  idx_extends N (enc_net (encode_aux (Ref n) ctx k lvl)).
Proof.
  intros n ctx k lvl N. simpl. split; intros; inversion H.
Qed.

Lemma idx_extends_encode_aux_App : forall f a ctx k lvl N,
  idx_extends N (enc_net (encode_aux (App f a) ctx k lvl)) ->
  idx_extends N (enc_net (encode_aux f ctx k lvl)) /\
  idx_extends N (enc_net (encode_aux a (enc_ctx (encode_aux f ctx k lvl))
                                     (enc_k (encode_aux f ctx k lvl)) (S lvl))).
Proof.
  intros f a ctx k lvl N H.
  cbn [encode_aux] in H.
  destruct (encode_aux f ctx k lvl) as [netf outf ctxf kf] eqn:Hf.
  destruct (encode_aux a ctxf kf (S lvl)) as [neta outa ctxa ka] eqn:Ha.
  simpl in H.
  rewrite Ha in H. simpl in H.
  pose proof (idx_extends_add_link N _ _ H) as H1.
  pose proof (idx_extends_add_link N _ _ H1) as H2.
  pose proof (idx_extends_add_agent N _ _ _ H2) as H3.
  destruct (idx_extends_join N _ _ H3) as [Hleft Hright].
  simpl. rewrite Ha. simpl. split; assumption.
Qed.

Lemma idx_extends_encode_aux_Abs_body : forall body ctx k lvl N,
  idx_extends N (enc_net (encode_aux (Abs body) ctx k lvl)) ->
  exists ctx' k', idx_extends N (enc_net (encode_aux body ctx' k' lvl)).
Proof.
  intros body ctx k lvl N H.
  cbn [encode_aux] in H.
  destruct (length (occ_levels body 0 lvl)) as [|[|m]] eqn:Hlen; simpl in H.
  - destruct (encode_aux body (nil :: ctx) (S k) lvl) as [netb outb ctxb kb] eqn:Hb.
    simpl in H.
    exists (nil :: ctx), (S k).
    pose proof (idx_extends_add_link N _ _ H) as H1.
    pose proof (idx_extends_add_link N _ _ H1) as H2.
    pose proof (idx_extends_add_agent N _ _ _ H2) as H3.
    pose proof (idx_extends_add_agent N _ _ _ H3) as H4.
    rewrite Hb. simpl. exact H4.
  - destruct (encode_aux body (((k, 2) :: nil) :: ctx) (S k) lvl)
      as [netb outb ctxb kb] eqn:Hb.
    simpl in H.
    exists (((k, 2) :: nil) :: ctx), (S k).
    pose proof (idx_extends_add_link N _ _ H) as H1.
    pose proof (idx_extends_add_agent N _ _ _ H1) as H2.
    rewrite Hb. simpl. exact H2.
  - destruct (build_tree (occ_levels body 0 lvl) (S k) lvl) as
      [oo | tnet troot tports tk] eqn:Htree; simpl in H.
    + destruct (encode_aux body (((k, 2) :: nil) :: ctx) (S k) lvl)
        as [netb outb ctxb kb] eqn:Hb.
      simpl in H.
      exists (((k, 2) :: nil) :: ctx), (S k).
      pose proof (idx_extends_add_link N _ _ H) as H1.
      pose proof (idx_extends_add_agent N _ _ _ H1) as H2.
      rewrite Hb. simpl. exact H2.
    + destruct (encode_aux body (tports :: ctx) tk lvl)
        as [netb outb ctxb kb] eqn:Hb.
      simpl in H.
      exists (tports :: ctx), tk.
      pose proof (idx_extends_add_link N _ _ H) as H1.
      pose proof (idx_extends_add_link N _ _ H1) as H2.
      pose proof (idx_extends_add_agent N _ _ _ H2) as H3.
      destruct (idx_extends_join N _ _ H3) as [_ Hright].
      rewrite Hb. simpl. exact Hright.
Qed.

(**************************************************************************)
(** ** Duplication chains *)

(** [dup_chain_len N p q l] says [q] is reached from [p] by [l] steps
    through [ID] agents: each step starts at an [ID] output [(d, 1)]
    or [(d, 2)] and follows the link from [(d, 0)]. A chain of
    length [0] is the identity. *)
Inductive dup_chain_len (N : Net idx_agent) : port_ref -> port_ref -> nat -> Prop :=
| dcl_zero : forall p, dup_chain_len N p p 0
| dcl_step : forall (d : nat) (q' : port_ref) (l' : nat) (p q : port_ref),
    (p = (d, 1) \/ p = (d, 2)) ->
    (exists l d1 d2, agent_label idx_agent N d = Some (ID l d1 d2)) ->
    link_partner N (d, 0) = Some q' ->
    dup_chain_len N q' q l' ->
    dup_chain_len N p q (S l').

(** A chain whose endpoint is an [ID] output can be extended by one
    more [ID] step. *)
Lemma dup_chain_len_extend : forall (N : Net idx_agent) (p r : port_ref)
  (l : nat) (d : nat) (exit : port_ref),
  dup_chain_len N p r l ->
  (r = (d, 1) \/ r = (d, 2)) ->
  (exists l0 d1 d2, agent_label idx_agent N d = Some (ID l0 d1 d2)) ->
  link_partner N (d, 0) = Some exit ->
  dup_chain_len N p exit (S l).
Proof.
  intros N p r l d exit Hchain.
  revert d exit. induction Hchain as [p0 | d0 q' l' p q Hp Hlab Hlp Hsub IH]; intros d exit Hr Hlabd Hlpd.
  - apply (dcl_step N d exit 0 p0 exit).
    + exact Hr.
    + exact Hlabd.
    + exact Hlpd.
    + apply dcl_zero.
  - apply (dcl_step N d0 q' (S l') p exit).
    + exact Hp.
    + exact Hlab.
    + exact Hlp.
    + exact (IH d exit Hr Hlabd Hlpd).
Qed.

(** A duplication chain is transparent to decoding: reading from the
    start of the chain at fuel [f] is the same as reading from its
    end at fuel [f - l]. The side condition excludes [ID] ports from
    the context (context membership would take priority over the
    [ID] reading); the final port [q] may be a context port. *)
Lemma dup_chain_decode : forall (l : nat) (N : Net idx_agent)
  (p q : port_ref) (ctx : list port_ref) (f : nat),
  dup_chain_len N p q l -> l <= f ->
  (forall r, In r ctx -> forall l0 d1 d2,
     agent_label idx_agent N (fst r) = Some (ID l0 d1 d2) -> False) ->
  decode_port_fuel f N p ctx = decode_port_fuel (f - l) N q ctx.
Proof.
  intros l N p q ctx f Hchain. revert f.
  induction Hchain as [p0 | d q' l' p q Hp Hlab Hlp Hsub IH]; intros f Hle Hnotin.
  - rewrite Nat.sub_0_r. reflexivity.
  - destruct f as [| f'].
    + exfalso. lia.
    + assert (Hlabd : exists l0 d1 d2, agent_label idx_agent N d = Some (ID l0 d1 d2))
        by exact Hlab.
      destruct Hlabd as [l0 [d1 [d2 Hlabd]]].
      assert (Hio : index_of p ctx = None).
      { apply index_of_not_In. intro Hin.
        destruct Hp as [Hp | Hp]; subst p; simpl in *.
        - exact (Hnotin (d, 1) Hin l0 d1 d2 Hlabd).
        - exact (Hnotin (d, 2) Hin l0 d1 d2 Hlabd). }
      assert (Hcl : classify N p ctx = Some (PC_ID d)).
      { destruct Hp as [Hp | Hp]; subst p.
        - apply (classify_ID_of N ctx d l0 d1 d2 Hio Hlabd).
        - apply (classify_ID_of_2 N ctx d l0 d1 d2 Hio Hlabd). }
      rewrite (decode_port_fuel_compute (S f') N p ctx (Some (PC_ID d)) Hcl).
      simpl. rewrite Hlp.
      replace (S f' - S l') with (f' - l') by lia.
      apply (IH f'); try lia.
      intros r Hin l0' d1' d2' Hlabr.
      exact (Hnotin r Hin l0' d1' d2' Hlabr).
Qed.

(**************************************************************************)
(** ** Replicator trees *)

(** Every agent of a node tree is an [ID] agent. *)
Lemma idx_tree_agents_ID : forall fuel occs start lvl,
  1 <= length occs -> length occs <= fuel ->
  match build_tree_aux fuel occs start lvl with
  | LeafRes _ => True
  | NodeRes net root ports k =>
      forall a lbl, In (a, lbl) (nt_agents net) ->
      exists l d1 d2, lbl = ID l d1 d2
  end.
Proof.
  induction fuel as [| fuel' IH]; intros occs start lvl H1 Hle.
  - exfalso. lia.
  - destruct occs as [| o [| o2 rest]].
    + exfalso. simpl in H1. lia.
    + simpl. exact I.
    + assert (Hlen2 : 2 <= length (o :: o2 :: rest)) by (simpl; lia).
      destruct (split_half nat (o :: o2 :: rest)) as [lo hi] eqn:Hsplit.
      cbn [build_tree_aux]. rewrite Hsplit. cbn.
      assert (Hlo_len : length lo = length (o :: o2 :: rest) / 2).
      { pose proof (split_half_fst_length nat (o :: o2 :: rest)) as H.
        rewrite Hsplit in H. simpl in H. exact H. }
      assert (Hhi_len : length hi =
                        length (o :: o2 :: rest) - length (o :: o2 :: rest) / 2).
      { pose proof (split_half_snd_length nat (o :: o2 :: rest)) as H.
        rewrite Hsplit in H. simpl in H. exact H. }
      assert (Hlo1 : 1 <= length lo).
      { rewrite Hlo_len. apply div2_ge_1. exact Hlen2. }
      assert (Hhi1 : 1 <= length hi).
      { rewrite Hhi_len. pose proof (div2_ge_1 (length (o :: o2 :: rest)) Hlen2) as Hg.
        pose proof (Nat.div_mod_eq (length (o :: o2 :: rest)) 2) as Hdm.
        pose proof (Nat.mod_upper_bound (length (o :: o2 :: rest)) 2
                      ltac:(discriminate)) as Hb. lia. }
      assert (Hlo_fuel : length lo <= fuel').
      { pose proof (split_half_lt nat (o :: o2 :: rest) Hlen2) as Hlt.
        rewrite Hsplit in Hlt. simpl in Hlt. lia. }
      assert (Hhi_fuel : length hi <= fuel').
      { pose proof (split_half_lt nat (o :: o2 :: rest) Hlen2) as Hlt.
        rewrite Hsplit in Hlt. simpl in Hlt. lia. }
      pose proof (IH lo (S start) lvl Hlo1 Hlo_fuel) as HL.
      pose proof (IH hi (tree_res_next (build_tree_aux fuel' lo (S start) lvl) (S start))
                    lvl Hhi1 Hhi_fuel) as HR.
      destruct (build_tree_aux fuel' lo (S start) lvl) as
        [lo_occ | netL rootL portsL kL] eqn:Eleft.
      * destruct (build_tree_aux fuel' hi
                    (tree_res_next (LeafRes lo_occ) (S start)) lvl)
          as [hi_occ | netR rootR portsR kR] eqn:Eright.
        -- simpl. intros a lbl Hin. simpl in Hin.
           destruct Hin as [Heq | Hin].
           ++ injection Heq as _ Hlbl. subst lbl.
              exists (Z.of_nat (lvl + 1)), (tree_res_delta (LeafRes lo_occ) lvl),
                     (tree_res_delta (LeafRes hi_occ) lvl). reflexivity.
           ++ contradiction.
        -- simpl. intros a lbl Hin. simpl in Hin.
           destruct Hin as [Heq | Hin].
           ++ injection Heq as _ Hlbl. subst lbl.
              exists (Z.of_nat (lvl + 1)), (tree_res_delta (LeafRes lo_occ) lvl),
                     (tree_res_delta (NodeRes netR rootR portsR kR) lvl). reflexivity.
            ++ exact (HR a lbl Hin).
      * destruct (build_tree_aux fuel' hi
                    (tree_res_next (NodeRes netL rootL portsL kL) (S start)) lvl)
          as [hi_occ | netR rootR portsR kR] eqn:Eright.
        -- simpl. intros a lbl Hin. simpl in Hin.
           destruct Hin as [Heq | Hin].
           ++ injection Heq as _ Hlbl. subst lbl.
              exists (Z.of_nat (lvl + 1)), (tree_res_delta (NodeRes netL rootL portsL kL) lvl),
                     (tree_res_delta (LeafRes hi_occ) lvl). reflexivity.
           ++ apply in_app_or in Hin. destruct Hin as [Hin | Hin].
              ** exact (HL a lbl Hin).
              ** simpl in Hin. contradiction.
        -- simpl. intros a lbl Hin. simpl in Hin.
           destruct Hin as [Heq | Hin].
           ++ injection Heq as _ Hlbl. subst lbl.
              exists (Z.of_nat (lvl + 1)), (tree_res_delta (NodeRes netL rootL portsL kL) lvl),
                     (tree_res_delta (NodeRes netR rootR portsR kR) lvl). reflexivity.
           ++ apply in_app_or in Hin. destruct Hin as [Hin | Hin].
              ** exact (HL a lbl Hin).
              ** exact (HR a lbl Hin).
Qed.

(** Every node tree has an agent at its root id [start]. *)
Lemma idx_tree_root_agent : forall fuel occs start lvl,
  1 <= length occs -> length occs <= fuel ->
  match build_tree_aux fuel occs start lvl with
  | LeafRes _ => True
  | NodeRes net _ _ _ => exists lbl, In (start, lbl) (nt_agents net)
  end.
Proof.
  induction fuel as [| fuel' IH]; intros occs start lvl H1 Hle.
  - exfalso. lia.
  - destruct occs as [| o [| o2 rest]].
    + exfalso. simpl in H1. lia.
    + exact I.
    + assert (Hlen2 : 2 <= length (o :: o2 :: rest)) by (simpl; lia).
      destruct (split_half nat (o :: o2 :: rest)) as [lo hi] eqn:Hsplit.
      cbn [build_tree_aux]. rewrite Hsplit. cbn.
      exists (ID (Z.of_nat (lvl + 1))
                 (tree_res_delta (build_tree_aux fuel' lo (S start) lvl) lvl)
                 (tree_res_delta (build_tree_aux fuel' hi
                     (tree_res_next (build_tree_aux fuel' lo (S start) lvl)
                                    (S start)) lvl) lvl)).
      simpl. left. reflexivity.
Qed.

(** The root agent of a node tree is an [ID] agent in the ambient net. *)
Lemma idx_tree_child_ID_label : forall fuel occs start lvl N,
  well_formed idx_agent idx_arity N ->
  idx_extends N (tree_res_net (build_tree_aux fuel occs start lvl)) ->
  1 <= length occs -> length occs <= fuel ->
  match build_tree_aux fuel occs start lvl with
  | LeafRes _ => True
  | NodeRes _ _ _ _ => exists l0 d1 d2,
      agent_label idx_agent N start = Some (ID l0 d1 d2)
  end.
Proof.
  intros fuel occs start lvl N Hwf Hext H1 Hle.
  pose proof (idx_tree_root_agent fuel occs start lvl H1 Hle) as Hroot.
  pose proof (idx_tree_agents_ID fuel occs start lvl H1 Hle) as HID.
  destruct (build_tree_aux fuel occs start lvl) as [o | net root ports k] eqn:E.
  - exact I.
  - simpl in Hext.
    destruct Hroot as [lbl Hin].
    destruct (HID start lbl Hin) as [l0 [d1 [d2 Hlbl]]]. subst lbl.
    exists l0, d1, d2.
    apply (idx_extends_agent_label N net Hwf Hext). exact Hin.
Qed.

(** The root port of a node tree is [(start, 0)]. *)
Lemma idx_tree_child_root : forall fuel occs start lvl,
  1 <= length occs -> length occs <= fuel ->
  match build_tree_aux fuel occs start lvl with
  | LeafRes _ => True
  | NodeRes _ root _ _ => root = (start, 0)
  end.
Proof.
  intros fuel occs start lvl H1 Hle.
  pose proof (build_tree_aux_spec fuel occs start lvl H1 Hle) as Hspec.
  destruct (build_tree_aux fuel occs start lvl) as [o | net root ports k] eqn:E.
  - exact I.
  - destruct Hspec as [_ [_ [Hroot _]]]. exact Hroot.
Qed.

(** Tree ports reach the main ports of their node: every occurrence port
    [p] of a node tree is connected by a duplication chain to [(start, 1)]
    or [(start, 2)], with chain length bounded by the number of links in
    the tree plus one. This is the step-0 fact that [decode] uses to walk
    a replicator tree from a context port back to the abstraction's
    [(k, 2)] port. *)
Lemma idx_tree_main_linked : forall fuel occs start lvl N,
  well_formed idx_agent idx_arity N ->
  idx_extends N (tree_res_net (build_tree_aux fuel occs start lvl)) ->
  1 <= length occs -> length occs <= fuel ->
  match build_tree_aux fuel occs start lvl with
  | LeafRes _ => forall pp, dup_chain_len N pp pp 0
  | NodeRes _ _ ports _ => forall p, In p ports ->
      exists l, l <= length (nt_links (tree_res_net
                         (build_tree_aux fuel occs start lvl))) /\
        (dup_chain_len N p (start, 1) l \/ dup_chain_len N p (start, 2) l)
  end.
Proof.
  induction fuel as [| fuel' IH]; intros occs start lvl N Hwf Hext H1 Hle.
  - exfalso. lia.
  - destruct occs as [| o [| o2 rest]].
    + exfalso. simpl in H1. lia.
    + intro pp. apply dcl_zero.
    + assert (Hlen2 : 2 <= length (o :: o2 :: rest)) by (simpl; lia).
      destruct (split_half nat (o :: o2 :: rest)) as [lo hi] eqn:Hsplit.
      cbn [build_tree_aux] in Hext |- *. rewrite Hsplit in Hext |- *. cbn in Hext |- *.
      assert (Hlo_len : length lo = length (o :: o2 :: rest) / 2).
      { pose proof (split_half_fst_length nat (o :: o2 :: rest)) as H.
        rewrite Hsplit in H. simpl in H. exact H. }
      assert (Hhi_len : length hi =
                        length (o :: o2 :: rest) - length (o :: o2 :: rest) / 2).
      { pose proof (split_half_snd_length nat (o :: o2 :: rest)) as H.
        rewrite Hsplit in H. simpl in H. exact H. }
      assert (Hlo1 : 1 <= length lo).
      { rewrite Hlo_len. apply div2_ge_1. exact Hlen2. }
      assert (Hhi1 : 1 <= length hi).
      { rewrite Hhi_len. pose proof (div2_ge_1 (length (o :: o2 :: rest)) Hlen2) as Hg.
        pose proof (Nat.div_mod_eq (length (o :: o2 :: rest)) 2) as Hdm.
        pose proof (Nat.mod_upper_bound (length (o :: o2 :: rest)) 2
                      ltac:(discriminate)) as Hb. lia. }
      assert (Hlo_fuel : length lo <= fuel').
      { pose proof (split_half_lt nat (o :: o2 :: rest) Hlen2) as Hlt.
        rewrite Hsplit in Hlt. simpl in Hlt. lia. }
      assert (Hhi_fuel : length hi <= fuel').
      { pose proof (split_half_lt nat (o :: o2 :: rest) Hlen2) as Hlt.
        rewrite Hsplit in Hlt. simpl in Hlt. lia. }
      assert (HextL : idx_extends N
                        (tree_res_net (build_tree_aux fuel' lo (S start) lvl))).
      { destruct Hext as [Ha Hl]. split.
        - intros a lbl Hin. apply Ha. simpl. right.
          apply in_or_app. left. exact Hin.
        - intros l Hin. apply Hl. simpl.
          apply in_or_app. right. apply in_or_app. right.
          apply in_or_app. left. exact Hin. }
      assert (HextR : idx_extends N
                        (tree_res_net (build_tree_aux fuel' hi
                          (tree_res_next (build_tree_aux fuel' lo (S start) lvl)
                                         (S start)) lvl))).
      { destruct Hext as [Ha Hl]. split.
        - intros a lbl Hin. apply Ha. simpl. right.
          apply in_or_app. right. exact Hin.
        - intros l Hin. apply Hl. simpl.
          apply in_or_app. right. apply in_or_app. right.
          apply in_or_app. right. exact Hin. }
      pose proof (IH lo (S start) lvl N Hwf HextL Hlo1 Hlo_fuel) as HL.
      pose proof (IH hi (tree_res_next (build_tree_aux fuel' lo (S start) lvl)
                         (S start)) lvl N Hwf HextR Hhi1 Hhi_fuel) as HR.
      destruct (build_tree_aux fuel' lo (S start) lvl) as
        [lo_occ | netL rootL portsL kL] eqn:Eleft.
      * destruct (build_tree_aux fuel' hi
                    (tree_res_next (LeafRes lo_occ) (S start)) lvl)
          as [hi_occ | netR rootR portsR kR] eqn:Eright.
        -- simpl. intros p Hin.
           destruct Hin as [Heq | [Heq | []]]; subst p.
           ++ exists 0. split; [lia | left; apply dcl_zero].
           ++ exists 0. split; [lia | right; apply dcl_zero].
        -- simpl in *. intros p Hin.
           destruct Hin as [Heq | Hin]. subst p.
           ++ exists 0. split; [lia | left; apply dcl_zero].
           ++ destruct (HR p Hin) as [l1 [Hl1 Hch]].
              destruct Hch as [Hch | Hch].
              ** assert (Hlab : exists l0 d1 d2,
                    agent_label idx_agent N (S start) = Some (ID l0 d1 d2)).
                 { assert (HextR' : idx_extends N (tree_res_net
                                    (build_tree_aux fuel' hi (S start) lvl)))
                     by (rewrite Eright; exact HextR).
                   pose proof (idx_tree_child_ID_label fuel' hi (S start) lvl N
                                 Hwf HextR' Hhi1 Hhi_fuel) as Hlab0.
                   rewrite Eright in Hlab0. exact Hlab0. }
                 assert (Hroot : rootR = (S start, 0)).
                 { pose proof (idx_tree_child_root fuel' hi (S start) lvl
                                 Hhi1 Hhi_fuel) as Hr0.
                   rewrite Eright in Hr0. exact Hr0. }
                 assert (Hlp : link_partner N (S start, 0) = Some (start, 2)).
                 { apply (idx_link_partner_mk_flip N _ (start, 2) (S start, 0) Hwf Hext).
                   - simpl. left. rewrite Hroot. reflexivity.
                   - intro Heq. injection Heq as Heq1 _. lia. }
                 try rewrite app_length in *; try rewrite app_nil_r in *.
                 exists (S l1). split; [lia | right].
                 eapply dup_chain_len_extend; eauto.
              ** assert (Hlab : exists l0 d1 d2,
                    agent_label idx_agent N (S start) = Some (ID l0 d1 d2)).
                 { assert (HextR' : idx_extends N (tree_res_net
                                    (build_tree_aux fuel' hi (S start) lvl)))
                     by (rewrite Eright; exact HextR).
                   pose proof (idx_tree_child_ID_label fuel' hi (S start) lvl N
                                 Hwf HextR' Hhi1 Hhi_fuel) as Hlab0.
                   rewrite Eright in Hlab0. exact Hlab0. }
                 assert (Hroot : rootR = (S start, 0)).
                 { pose proof (idx_tree_child_root fuel' hi (S start) lvl
                                 Hhi1 Hhi_fuel) as Hr0.
                   rewrite Eright in Hr0. exact Hr0. }
                 assert (Hlp : link_partner N (S start, 0) = Some (start, 2)).
                 { apply (idx_link_partner_mk_flip N _ (start, 2) (S start, 0) Hwf Hext).
                   - simpl. left. rewrite Hroot. reflexivity.
                   - intro Heq. injection Heq as Heq1 _. lia. }
                 try rewrite app_length in *; try rewrite app_nil_r in *.
                 exists (S l1). split; [lia | right].
                 eapply dup_chain_len_extend; eauto.
      * destruct (build_tree_aux fuel' hi
                    (tree_res_next (NodeRes netL rootL portsL kL) (S start)) lvl)
          as [hi_occ | netR rootR portsR kR] eqn:Eright.
        -- simpl in *. intros p Hin.
           apply in_app_or in Hin. destruct Hin as [Hin | Hin].
           ++ destruct (HL p Hin) as [l1 [Hl1 Hch]].
              destruct Hch as [Hch | Hch].
              ** assert (Hlab : exists l0 d1 d2,
                    agent_label idx_agent N (S start) = Some (ID l0 d1 d2)).
                 { assert (HextL' : idx_extends N (tree_res_net
                                    (build_tree_aux fuel' lo (S start) lvl)))
                     by (rewrite Eleft; exact HextL).
                   pose proof (idx_tree_child_ID_label fuel' lo (S start) lvl N
                                 Hwf HextL' Hlo1 Hlo_fuel) as Hlab0.
                   rewrite Eleft in Hlab0. exact Hlab0. }
                 assert (Hroot : rootL = (S start, 0)).
                 { pose proof (idx_tree_child_root fuel' lo (S start) lvl
                                 Hlo1 Hlo_fuel) as Hr0.
                   rewrite Eleft in Hr0. exact Hr0. }
                 assert (Hlp : link_partner N (S start, 0) = Some (start, 1)).
                 { apply (idx_link_partner_mk_flip N _ (start, 1) (S start, 0) Hwf Hext).
                   - simpl. left. rewrite Hroot. reflexivity.
                   - intro Heq. injection Heq as Heq1 _. lia. }
                 try rewrite app_length in *; try rewrite app_nil_r in *.
                 exists (S l1). split; [lia | left].
                 eapply dup_chain_len_extend; eauto.
              ** assert (Hlab : exists l0 d1 d2,
                    agent_label idx_agent N (S start) = Some (ID l0 d1 d2)).
                 { assert (HextL' : idx_extends N (tree_res_net
                                    (build_tree_aux fuel' lo (S start) lvl)))
                     by (rewrite Eleft; exact HextL).
                   pose proof (idx_tree_child_ID_label fuel' lo (S start) lvl N
                                 Hwf HextL' Hlo1 Hlo_fuel) as Hlab0.
                   rewrite Eleft in Hlab0. exact Hlab0. }
                 assert (Hroot : rootL = (S start, 0)).
                 { pose proof (idx_tree_child_root fuel' lo (S start) lvl
                                 Hlo1 Hlo_fuel) as Hr0.
                   rewrite Eleft in Hr0. exact Hr0. }
                 assert (Hlp : link_partner N (S start, 0) = Some (start, 1)).
                 { apply (idx_link_partner_mk_flip N _ (start, 1) (S start, 0) Hwf Hext).
                   - simpl. left. rewrite Hroot. reflexivity.
                   - intro Heq. injection Heq as Heq1 _. lia. }
                 try rewrite app_length in *; try rewrite app_nil_r in *.
                 exists (S l1). split; [lia | left].
                 eapply dup_chain_len_extend; eauto.
           ++ destruct Hin as [Heq | []]. subst p.
              exists 0. split; [lia | right; apply dcl_zero].
        -- simpl in *. intros p Hin.
           apply in_app_or in Hin. destruct Hin as [Hin | Hin].
           ++ destruct (HL p Hin) as [l1 [Hl1 Hch]].
              destruct Hch as [Hch | Hch].
              ** assert (Hlab : exists l0 d1 d2,
                    agent_label idx_agent N (S start) = Some (ID l0 d1 d2)).
                 { assert (HextL' : idx_extends N (tree_res_net
                                    (build_tree_aux fuel' lo (S start) lvl)))
                     by (rewrite Eleft; exact HextL).
                   pose proof (idx_tree_child_ID_label fuel' lo (S start) lvl N
                                 Hwf HextL' Hlo1 Hlo_fuel) as Hlab0.
                   rewrite Eleft in Hlab0. exact Hlab0. }
                 assert (Hroot : rootL = (S start, 0)).
                 { pose proof (idx_tree_child_root fuel' lo (S start) lvl
                                 Hlo1 Hlo_fuel) as Hr0.
                   rewrite Eleft in Hr0. exact Hr0. }
                 assert (Hlp : link_partner N (S start, 0) = Some (start, 1)).
                 { apply (idx_link_partner_mk_flip N _ (start, 1) (S start, 0) Hwf Hext).
                   - simpl. left. rewrite Hroot. reflexivity.
                   - intro Heq. injection Heq as Heq1 _. lia. }
                 try rewrite app_length in *; try rewrite app_nil_r in *.
                 exists (S l1). split; [lia | left].
                 eapply dup_chain_len_extend; eauto.
              ** assert (Hlab : exists l0 d1 d2,
                    agent_label idx_agent N (S start) = Some (ID l0 d1 d2)).
                 { assert (HextL' : idx_extends N (tree_res_net
                                    (build_tree_aux fuel' lo (S start) lvl)))
                     by (rewrite Eleft; exact HextL).
                   pose proof (idx_tree_child_ID_label fuel' lo (S start) lvl N
                                 Hwf HextL' Hlo1 Hlo_fuel) as Hlab0.
                   rewrite Eleft in Hlab0. exact Hlab0. }
                 assert (Hroot : rootL = (S start, 0)).
                 { pose proof (idx_tree_child_root fuel' lo (S start) lvl
                                 Hlo1 Hlo_fuel) as Hr0.
                   rewrite Eleft in Hr0. exact Hr0. }
                 assert (Hlp : link_partner N (S start, 0) = Some (start, 1)).
                 { apply (idx_link_partner_mk_flip N _ (start, 1) (S start, 0) Hwf Hext).
                   - simpl. left. rewrite Hroot. reflexivity.
                   - intro Heq. injection Heq as Heq1 _. lia. }
                 try rewrite app_length in *; try rewrite app_nil_r in *.
                 exists (S l1). split; [lia | left].
                 eapply dup_chain_len_extend; eauto.
           ++ destruct (HR p Hin) as [l1 [Hl1 Hch]].
              destruct Hch as [Hch | Hch].
              ** assert (Hlab : exists l0 d1 d2,
                    agent_label idx_agent N kL = Some (ID l0 d1 d2)).
                 { assert (HextR' : idx_extends N (tree_res_net
                                    (build_tree_aux fuel' hi kL lvl)))
                      by (rewrite Eright; exact HextR).
                   pose proof (idx_tree_child_ID_label fuel' hi kL lvl N
                                 Hwf HextR' Hhi1 Hhi_fuel) as Hlab0.
                   change (build_tree_aux fuel' hi
                             (tree_res_next (NodeRes netL rootL portsL kL)
                                            (S start)) lvl) with
                     (build_tree_aux fuel' hi kL lvl) in Hlab0.
                   rewrite Eright in Hlab0. exact Hlab0. }
                 assert (Hroot : rootR = (kL, 0)).
                 { pose proof (idx_tree_child_root fuel' hi kL lvl
                                 Hhi1 Hhi_fuel) as Hr0.
                   change (build_tree_aux fuel' hi
                             (tree_res_next (NodeRes netL rootL portsL kL)
                                            (S start)) lvl) with
                     (build_tree_aux fuel' hi kL lvl) in Hr0.
                   rewrite Eright in Hr0. exact Hr0. }
                 assert (Hlp : link_partner N (kL, 0) = Some (start, 2)).
                 { apply (idx_link_partner_mk_flip N _ (start, 2) (kL, 0) Hwf Hext).
                   - simpl. right. left. rewrite Hroot. reflexivity.
                   - intro Heq. injection Heq as Heq1 _.
                     assert (HkL : kL = S start + length lo - 1).
                     { pose proof (build_tree_aux_spec fuel' lo (S start) lvl
                                     Hlo1 Hlo_fuel) as Hspec.
                       rewrite Eleft in Hspec.
                       destruct Hspec as [_ [_ [_ [Hk _]]]]. exact Hk. }
                     lia. }
                 try rewrite app_length in *; try rewrite app_nil_r in *.
                 exists (S l1). split; [lia | right].
                 eapply dup_chain_len_extend; eauto.
              ** assert (Hlab : exists l0 d1 d2,
                    agent_label idx_agent N kL = Some (ID l0 d1 d2)).
                 { assert (HextR' : idx_extends N (tree_res_net
                                    (build_tree_aux fuel' hi kL lvl)))
                      by (rewrite Eright; exact HextR).
                   pose proof (idx_tree_child_ID_label fuel' hi kL lvl N
                                 Hwf HextR' Hhi1 Hhi_fuel) as Hlab0.
                   change (build_tree_aux fuel' hi
                             (tree_res_next (NodeRes netL rootL portsL kL)
                                            (S start)) lvl) with
                     (build_tree_aux fuel' hi kL lvl) in Hlab0.
                   rewrite Eright in Hlab0. exact Hlab0. }
                 assert (Hroot : rootR = (kL, 0)).
                 { pose proof (idx_tree_child_root fuel' hi kL lvl
                                 Hhi1 Hhi_fuel) as Hr0.
                   change (build_tree_aux fuel' hi
                             (tree_res_next (NodeRes netL rootL portsL kL)
                                            (S start)) lvl) with
                     (build_tree_aux fuel' hi kL lvl) in Hr0.
                   rewrite Eright in Hr0. exact Hr0. }
                 assert (Hlp : link_partner N (kL, 0) = Some (start, 2)).
                 { apply (idx_link_partner_mk_flip N _ (start, 2) (kL, 0) Hwf Hext).
                   - simpl. right. left. rewrite Hroot. reflexivity.
                   - intro Heq. injection Heq as Heq1 _.
                     assert (HkL : kL = S start + length lo - 1).
                     { pose proof (build_tree_aux_spec fuel' lo (S start) lvl
                                     Hlo1 Hlo_fuel) as Hspec.
                       rewrite Eleft in Hspec.
                       destruct Hspec as [_ [_ [_ [Hk _]]]]. exact Hk. }
                     lia. }
                 try rewrite app_length in *; try rewrite app_nil_r in *.
                 exists (S l1). split; [lia | right].
                 eapply dup_chain_len_extend; eauto.
Qed.

(** Decode form of [idx_tree_main_linked]: reading from a tree port at
    fuel [f] is reading from one of the node's main ports at fuel [f - l].
    The fuel hypothesis covers the chain bound. *)
Lemma idx_build_tree_decode : forall fuel occs start lvl N p ctx f,
  well_formed idx_agent idx_arity N ->
  idx_extends N (tree_res_net (build_tree_aux fuel occs start lvl)) ->
  1 <= length occs -> length occs <= fuel ->
  length (nt_links (tree_res_net (build_tree_aux fuel occs start lvl))) <= f ->
  (forall r, In r ctx -> forall l0 d1 d2,
     agent_label idx_agent N (fst r) = Some (ID l0 d1 d2) -> False) ->
  match build_tree_aux fuel occs start lvl with
  | LeafRes _ => decode_port_fuel f N p ctx = decode_port_fuel f N p ctx
  | NodeRes _ _ ports _ => In p ports ->
      exists l, l <= length (nt_links (tree_res_net
                         (build_tree_aux fuel occs start lvl))) /\
        (decode_port_fuel f N p ctx = decode_port_fuel (f - l) N (start, 1) ctx \/
         decode_port_fuel f N p ctx = decode_port_fuel (f - l) N (start, 2) ctx)
  end.
Proof.
  intros fuel occs start lvl N p ctx f Hwf Hext H1 Hle Hfuel Hnotin.
  pose proof (idx_tree_main_linked fuel occs start lvl N Hwf Hext H1 Hle) as Hm.
  destruct (build_tree_aux fuel occs start lvl) as [o | net root ports k] eqn:E.
  - reflexivity.
  - intro Hin.
    destruct (Hm p Hin) as [l [Hl Hch]].
    exists l. split; [exact Hl |].
    destruct Hch as [Hch | Hch].
    + left. eapply dup_chain_decode; eauto. lia.
    + right. eapply dup_chain_decode; eauto. lia.
Qed.

(** The body output of an [Abs] is never [(k, 1)] itself: it is either an
    agent of the body net (id at least [k']) or a port of the pushed
    context entry or of the outer context. *)
Lemma idx_abs_body_out_neq : forall body ctx k lvl entry k',
  k < k' -> (forall p, In p entry -> p <> (k, 1)) ->
  idx_ctx_fresh ctx k ->
  idx_ctx_fresh (entry :: ctx) k' -> idx_ctx_nodup (entry :: ctx) ->
  ctx_adequate body (entry :: ctx) -> idx_in_range body (length (entry :: ctx)) ->
  (k, 1) <> enc_out (encode_aux body (entry :: ctx) k' lvl).
Proof.
  intros body ctx k lvl entry k' Hklt Hentry Hfresh0 Hfresh Hnd Hadequate Hrange.
  pose proof (idx_enc_out_valid body (entry :: ctx) k' lvl Hadequate Hrange)
    as [[Hh | Hin] _].
  - intro Heq.
    pose proof (idx_encode_aux_net_ok body (entry :: ctx) k' lvl
                  Hfresh Hnd Hadequate Hrange) as Hok.
    pose proof (nok_ids _ _ _ _ _ _ _ _ Hok (fst (enc_out (encode_aux body
                     (entry :: ctx) k' lvl))) Hh) as Hr.
    apply (f_equal fst) in Heq. simpl in Heq. lia.
  - destruct (flat_ctx_entry_in (entry :: ctx) (enc_out (encode_aux body
              (entry :: ctx) k' lvl)) Hin) as [i Hi].
    destruct i as [| j].
    + change (nth_entry (entry :: ctx) 0) with entry in Hi.
      intro Heq. apply (Hentry _ Hi). symmetry. exact Heq.
    + intro Heq.
      change (nth_entry (entry :: ctx) (S j)) with (nth_entry ctx j) in Hi.
      specialize (Hfresh0 _ (nth_entry_in_flat_ctx ctx j _ Hi)).
      apply (f_equal fst) in Heq. simpl in Heq. lia.
Qed.

(** Decoding an [Abs] encoding: the body is read from [(k, 1)]'s partner
    with [(k, 2)] pushed on the decoder context. *)
Lemma idx_decode_aux_Abs : forall (body : lambda) (ctx : list (list port_ref))
  (k lvl : nat) (N : Net idx_agent) (dctx : list port_ref) (f c : nat),
  (forall (ctx' : list (list port_ref)) (k' lvl' : nat) (N' : Net idx_agent)
     (dctx' : list port_ref) (f' c' : nat),
     well_formed idx_agent idx_arity N' ->
     idx_extends N' (enc_net (encode_aux body ctx' k' lvl')) ->
     length dctx' = length ctx' -> NoDup dctx' ->
     (forall r, In r dctx' -> fst r < k') ->
     (forall r, In r dctx' -> forall l0 d1 d2,
        agent_label idx_agent N' (fst r) = Some (ID l0 d1 d2) -> False) ->
     (forall i p, In p (nth_entry ctx' i) -> exists l, l <= c' /\
        dup_chain_len N' p (nth_port dctx' i) l) ->
     idx_ctx_fresh ctx' k' -> idx_ctx_nodup ctx' ->
     ctx_adequate body ctx' -> idx_in_range body (length ctx') ->
     length (nt_links (enc_net (encode_aux body ctx' k' lvl'))) + c' <= f' ->
     decode_port_fuel f' N' (enc_out (encode_aux body ctx' k' lvl')) dctx'
       = Some body) ->
  well_formed idx_agent idx_arity N ->
  idx_extends N (enc_net (encode_aux (Abs body) ctx k lvl)) ->
  length dctx = length ctx -> NoDup dctx ->
  (forall r, In r dctx -> fst r < k) ->
  (forall r, In r dctx -> forall l0 d1 d2,
     agent_label idx_agent N (fst r) = Some (ID l0 d1 d2) -> False) ->
  (forall i p, In p (nth_entry ctx i) -> exists l, l <= c /\
     dup_chain_len N p (nth_port dctx i) l) ->
  idx_ctx_fresh ctx k -> idx_ctx_nodup ctx ->
  ctx_adequate (Abs body) ctx -> idx_in_range (Abs body) (length ctx) ->
  length (nt_links (enc_net (encode_aux (Abs body) ctx k lvl))) + c <= f ->
  decode_port_fuel f N (enc_out (encode_aux (Abs body) ctx k lvl)) dctx
    = Some (Abs body).
Proof.
  intros body ctx k lvl N dctx f c IHbody Hwf Hext Hdlen Hnd Hdfresh
         HnotID Hchain Hfresh Hndctx Hadequate Hrange Hfuel.
  cbn [encode_aux] in Hext, Hfuel |- *.
  destruct (length (occ_levels body 0 lvl)) as [|[| m]] eqn:Hlen; simpl in Hext, Hfuel |- *.
  - destruct (encode_aux body (nil :: ctx) (S k) lvl) as
      [netb outb ctxb kb] eqn:Hb.
    simpl in Hext, Hfuel.
    pose proof (idx_extends_add_link N _ _ Hext) as H1.
    pose proof (idx_extends_add_link N _ _ H1) as H2.
    pose proof (idx_extends_add_agent N _ _ _ H2) as H3.
    pose proof (idx_extends_add_agent N _ _ _ H3) as Hextb.
    assert (Hfr : idx_ctx_fresh (nil :: ctx) (S k)).
    { intros pr Hin. apply (proj1 (in_flat_ctx_cons nil ctx pr)) in Hin.
      destruct Hin as [Hin | Hin]; [contradiction |].
      specialize (Hfresh pr Hin). lia. }
    assert (Hnd' : idx_ctx_nodup (nil :: ctx)).
    { unfold idx_ctx_nodup in *. change (flat_ctx (nil :: ctx)) with (flat_ctx ctx).
      exact Hndctx. }
    assert (Hadequate' : ctx_adequate body (nil :: ctx)).
    { apply (ctx_adequate_abs_push body ctx lvl nil).
      - simpl. symmetry. exact Hlen.
      - exact Hadequate. }
    assert (Hrange' : idx_in_range body (length (nil :: ctx))) by (simpl; exact Hrange).
    assert (Hlab : agent_label idx_agent N k = Some IA).
    { apply (idx_extends_agent_label N _ Hwf Hext). simpl. left. reflexivity. }
    assert (Hio : index_of (k, 0) dctx = None).
    { apply index_of_not_In. intro Hin. specialize (Hdfresh _ Hin). simpl in Hdfresh. lia. }
    assert (Hcl : classify N (k, 0) dctx = Some (PC_Abs k))
      by (apply (classify_Abs_of N dctx k Hio Hlab)).
    assert (Hlp : link_partner N (k, 1) = Some outb).
    { apply (idx_link_partner_mk N _ (k, 1) outb Hwf Hext).
      - simpl. right. left. reflexivity.
      - assert (Hneq : (k, 1) <> enc_out (encode_aux body (nil :: ctx) (S k) lvl)).
        { apply (idx_abs_body_out_neq body ctx k lvl nil (S k)); try assumption.
          + lia.
          + intros p Hin. contradiction. }
        rewrite Hb in Hneq. simpl in Hneq. exact Hneq. }
    destruct f as [| f']; [lia |].
    rewrite (decode_port_fuel_compute (S f') N (k, 0) dctx (Some (PC_Abs k)) Hcl).
    rewrite Hlp.
    assert (Hbdec : decode_port_fuel f' N
               (enc_out (encode_aux body (nil :: ctx) (S k) lvl)) ((k, 2) :: dctx)
               = Some body).
    { apply (IHbody (nil :: ctx) (S k) lvl N ((k, 2) :: dctx) f' c).
      - exact Hwf.
      - rewrite Hb. exact Hextb.
      - simpl. lia.
      - apply NoDup_cons.
        + intro Hin. specialize (Hdfresh _ Hin). simpl in Hdfresh. lia.
        + exact Hnd.
      - intros [a' p'] Hin. simpl in Hin. destruct Hin as [Heq | Hin].
        + injection Heq as Heq1 Heq2. subst a' p'. simpl. lia.
        + specialize (Hdfresh _ Hin). lia.
      - intros [a' p'] Hin l0 d1 d2 Hlabr. simpl in Hin.
        destruct Hin as [Heq | Hin].
        + injection Heq as Heq1 Heq2. subst a' p'.
          simpl in Hlabr. rewrite Hlab in Hlabr. discriminate.
        + exact (HnotID _ Hin l0 d1 d2 Hlabr).
      - intros i p Hi. destruct i as [| i'].
        + simpl in Hi. contradiction.
        + change (nth_entry (nil :: ctx) (S i')) with (nth_entry ctx i') in Hi.
          change (nth_port ((k, 2) :: dctx) (S i')) with (nth_port dctx i').
          exact (Hchain i' p Hi).
      - exact Hfr.
      - exact Hnd'.
      - exact Hadequate'.
      - exact Hrange'.
      - rewrite Hb. simpl. lia. }
    rewrite Hb in Hbdec. simpl in Hbdec. rewrite Hbdec. reflexivity.
  - destruct (encode_aux body (((k, 2) :: nil) :: ctx) (S k) lvl) as
      [netb outb ctxb kb] eqn:Hb.
    simpl in Hext, Hfuel.
    pose proof (idx_extends_add_link N _ _ Hext) as H1.
    pose proof (idx_extends_add_agent N _ _ _ H1) as Hextb.
    assert (Hfr : idx_ctx_fresh (((k, 2) :: nil) :: ctx) (S k)).
    { intros pr Hin. apply (proj1 (in_flat_ctx_cons ((k, 2) :: nil) ctx pr)) in Hin.
      destruct Hin as [Hin | Hin].
      - simpl in Hin. destruct Hin as [Heq | Hin]; [subst pr; simpl; lia | contradiction].
      - specialize (Hfresh pr Hin). lia. }
    assert (Hnd' : idx_ctx_nodup (((k, 2) :: nil) :: ctx)).
    { unfold idx_ctx_nodup in *. simpl. apply NoDup_cons.
      - intro Hin. specialize (Hfresh (k, 2) Hin). simpl in Hfresh. lia.
      - exact Hndctx. }
    assert (Hadequate' : ctx_adequate body (((k, 2) :: nil) :: ctx)).
    { apply (ctx_adequate_abs_push body ctx lvl ((k, 2) :: nil)).
      - simpl. lia.
      - exact Hadequate. }
    assert (Hrange' : idx_in_range body (length (((k, 2) :: nil) :: ctx)))
      by (simpl; exact Hrange).
    assert (Hlab : agent_label idx_agent N k = Some IA).
    { apply (idx_extends_agent_label N _ Hwf Hext). simpl. left. reflexivity. }
    assert (Hio : index_of (k, 0) dctx = None).
    { apply index_of_not_In. intro Hin. specialize (Hdfresh _ Hin). simpl in Hdfresh. lia. }
    assert (Hcl : classify N (k, 0) dctx = Some (PC_Abs k))
      by (apply (classify_Abs_of N dctx k Hio Hlab)).
    assert (Hlp : link_partner N (k, 1) = Some outb).
    { apply (idx_link_partner_mk N _ (k, 1) outb Hwf Hext).
      - simpl. left. reflexivity.
      - assert (Hneq : (k, 1) <> enc_out (encode_aux body (((k, 2) :: nil) :: ctx) (S k) lvl)).
        { apply (idx_abs_body_out_neq body ctx k lvl ((k, 2) :: nil) (S k));
            try assumption.
          + lia.
          + intros p Hin. simpl in Hin. destruct Hin as [Heq | Hin];
              [subst p; discriminate | contradiction]. }
        rewrite Hb in Hneq. simpl in Hneq. exact Hneq. }
    destruct f as [| f']; [lia |].
    rewrite (decode_port_fuel_compute (S f') N (k, 0) dctx (Some (PC_Abs k)) Hcl).
    rewrite Hlp.
    assert (Hbdec : decode_port_fuel f' N
               (enc_out (encode_aux body (((k, 2) :: nil) :: ctx) (S k) lvl))
               ((k, 2) :: dctx) = Some body).
    { apply (IHbody (((k, 2) :: nil) :: ctx) (S k) lvl N ((k, 2) :: dctx) f' c).
      - exact Hwf.
      - rewrite Hb. exact Hextb.
      - simpl. lia.
      - apply NoDup_cons.
        + intro Hin. specialize (Hdfresh _ Hin). simpl in Hdfresh. lia.
        + exact Hnd.
      - intros [a' p'] Hin. simpl in Hin. destruct Hin as [Heq | Hin].
        + injection Heq as Heq1 Heq2. subst a' p'. simpl. lia.
        + specialize (Hdfresh _ Hin). lia.
      - intros [a' p'] Hin l0 d1 d2 Hlabr. simpl in Hin.
        destruct Hin as [Heq | Hin].
        + injection Heq as Heq1 Heq2. subst a' p'.
          simpl in Hlabr. rewrite Hlab in Hlabr. discriminate.
        + exact (HnotID _ Hin l0 d1 d2 Hlabr).
      - intros i p Hi. destruct i as [| i'].
        + change (nth_entry (((k, 2) :: nil) :: ctx) 0) with ((k, 2) :: nil) in Hi.
          simpl in Hi. destruct Hi as [Heq | Hi]; [subst p | contradiction].
          change (nth_port ((k, 2) :: dctx) 0) with (k, 2).
          exists 0. split; [lia | apply dcl_zero].
        + change (nth_entry (((k, 2) :: nil) :: ctx) (S i')) with (nth_entry ctx i') in Hi.
          change (nth_port ((k, 2) :: dctx) (S i')) with (nth_port dctx i').
          exact (Hchain i' p Hi).
      - exact Hfr.
      - exact Hnd'.
      - exact Hadequate'.
      - exact Hrange'.
      - rewrite Hb. simpl. lia. }
    rewrite Hb in Hbdec. simpl in Hbdec. rewrite Hbdec. reflexivity.
  - destruct (build_tree (occ_levels body 0 lvl) (S k) lvl) as
      [oo | tnet troot tports tk] eqn:Htree; simpl in Hext, Hfuel |- *.
    + exfalso.
      unfold build_tree in Htree.
      pose proof (build_tree_aux_spec (length (occ_levels body 0 lvl))
                    (occ_levels body 0 lvl) (S k) lvl ltac:(lia)
                    (Nat.le_refl _)) as Hspec.
      rewrite Htree in Hspec. destruct Hspec as [Hlen1 _]. lia.
    + destruct (encode_aux body (tports :: ctx) tk lvl) as
        [netb outb ctxb kb] eqn:Hb.
      simpl in Hext, Hfuel.
      pose proof (idx_extends_add_link N _ _ Hext) as H1.
      pose proof (idx_extends_add_link N _ _ H1) as H2.
      pose proof (idx_extends_add_agent N _ _ _ H2) as H3.
      destruct (idx_extends_join N _ _ H3) as [Hextt Hextb].
      assert (Htree_aux : build_tree_aux (length (occ_levels body 0 lvl))
                          (occ_levels body 0 lvl) (S k) lvl
                          = NodeRes tnet troot tports tk).
      { unfold build_tree in Htree. exact Htree. }
      assert (Htk : tk = S k + length (occ_levels body 0 lvl) - 1).
      { pose proof (build_tree_node_spec (occ_levels body 0 lvl) (S k) lvl
                      ltac:(lia)) as Hspec.
        destruct Hspec as [net' [root' [ports' [k' [Heq Hspec]]]]].
        rewrite Htree in Heq. inversion Heq; subst.
        destruct Hspec as [_ [_ [_ [Hk _]]]]. exact Hk. }
      assert (Hport_range : forall p, In p tports -> S k <= fst p < tk).
      { intros p Hp.
        pose proof (build_tree_node_spec (occ_levels body 0 lvl) (S k) lvl
                      ltac:(lia)) as Hspec.
        destruct Hspec as [net' [root' [ports' [k' [Heq Hspec]]]]].
        rewrite Htree in Heq. inversion Heq; subst.
        destruct Hspec as [_ [_ [_ [_ [_ Hport]]]]]. exact (Hport p Hp). }
      assert (Hfr : idx_ctx_fresh (tports :: ctx) tk).
      { intros pr Hin. apply (proj1 (in_flat_ctx_cons tports ctx pr)) in Hin.
        destruct Hin as [Hin | Hin].
        - specialize (Hport_range _ Hin). lia.
        - specialize (Hfresh pr Hin). lia. }
      assert (Hnd' : idx_ctx_nodup (tports :: ctx)).
      { unfold idx_ctx_nodup in *.
        change (flat_ctx (tports :: ctx)) with (tports ++ flat_ctx ctx).
        apply NoDup_app.
        - apply (build_tree_nodup_ports (occ_levels body 0 lvl) (S k) lvl
                    tnet troot tports tk); [lia | exact Htree].
        - exact Hndctx.
        - intros pr Hpr Hpr2. specialize (Hport_range _ Hpr).
          specialize (Hfresh pr Hpr2). lia. }
      assert (Hadequate' : ctx_adequate body (tports :: ctx)).
      { apply (ctx_adequate_abs_push body ctx lvl tports).
        - exact (build_tree_ports_length (occ_levels body 0 lvl) (S k) lvl
                   tnet troot tports tk ltac:(lia) Htree).
        - exact Hadequate. }
      assert (Hrange' : idx_in_range body (length (tports :: ctx)))
        by (simpl; exact Hrange).
      assert (Hlab : agent_label idx_agent N k = Some IA).
      { apply (idx_extends_agent_label N _ Hwf Hext). simpl. left. reflexivity. }
      assert (Hio : index_of (k, 0) dctx = None).
      { apply index_of_not_In. intro Hin. specialize (Hdfresh _ Hin). simpl in Hdfresh. lia. }
      assert (Hcl : classify N (k, 0) dctx = Some (PC_Abs k))
        by (apply (classify_Abs_of N dctx k Hio Hlab)).
      assert (Hlp : link_partner N (k, 1) = Some outb).
      { apply (idx_link_partner_mk N _ (k, 1) outb Hwf Hext).
        - simpl. right. left. reflexivity.
        - assert (Hneq : (k, 1) <> enc_out (encode_aux body (tports :: ctx) tk lvl)).
          { apply (idx_abs_body_out_neq body ctx k lvl tports tk); try assumption.
            + lia.
            + intros p Hin Heq. specialize (Hport_range _ Hin).
              apply (f_equal fst) in Heq. simpl in Heq. lia. }
          rewrite Hb in Hneq. simpl in Hneq. exact Hneq. }
      destruct f as [| f']; [lia |].
      rewrite (decode_port_fuel_compute (S f') N (k, 0) dctx (Some (PC_Abs k)) Hcl).
      rewrite Hlp.
      assert (Hbdec : decode_port_fuel f' N
                 (enc_out (encode_aux body (tports :: ctx) tk lvl)) ((k, 2) :: dctx)
                 = Some body).
      { apply (IHbody (tports :: ctx) tk lvl N ((k, 2) :: dctx) f'
                (c + length (nt_links tnet) + 1)).
        - exact Hwf.
        - rewrite Hb. exact Hextb.
        - simpl. lia.
        - apply NoDup_cons.
          + intro Hin. specialize (Hdfresh _ Hin). simpl in Hdfresh. lia.
          + exact Hnd.
        - intros [a' p'] Hin. simpl in Hin. destruct Hin as [Heq | Hin].
          + injection Heq as Heq1 Heq2. subst a' p'. simpl. lia.
          + specialize (Hdfresh _ Hin). lia.
        - intros [a' p'] Hin l0 d1 d2 Hlabr. simpl in Hin.
          destruct Hin as [Heq | Hin].
          + injection Heq as Heq1 Heq2. subst a' p'.
            simpl in Hlabr. rewrite Hlab in Hlabr. discriminate.
          + exact (HnotID _ Hin l0 d1 d2 Hlabr).
        - intros i p Hi. destruct i as [| i'].
          + change (nth_entry (tports :: ctx) 0) with tports in Hi.
            change (nth_port ((k, 2) :: dctx) 0) with (k, 2).
            assert (Hextt' : idx_extends N
                       (tree_res_net (build_tree_aux (length (occ_levels body 0 lvl))
                                        (occ_levels body 0 lvl) (S k) lvl))).
            { rewrite Htree_aux. simpl. exact Hextt. }
            pose proof (idx_tree_main_linked (length (occ_levels body 0 lvl))
                          (occ_levels body 0 lvl) (S k) lvl N Hwf Hextt'
                          ltac:(lia) (Nat.le_refl _)) as Hm.
            rewrite Htree_aux in Hm. simpl in Hm.
            destruct (Hm p Hi) as [l1 [Hl1 Hch]].
            assert (HlabID : exists l0 d1 d2,
                       agent_label idx_agent N (S k) = Some (ID l0 d1 d2)).
            { pose proof (idx_tree_child_ID_label (length (occ_levels body 0 lvl))
                            (occ_levels body 0 lvl) (S k) lvl N Hwf Hextt'
                            ltac:(lia) (Nat.le_refl _)) as Hlab0.
              rewrite Htree_aux in Hlab0. exact Hlab0. }
            assert (Hroot : troot = (S k, 0)).
            { exact (build_tree_root (occ_levels body 0 lvl) (S k) lvl
                       tnet troot tports tk ltac:(lia) Htree). }
            assert (Hlp2 : link_partner N (S k, 0) = Some (k, 2)).
            { apply (idx_link_partner_mk_flip N _ (k, 2) (S k, 0) Hwf Hext).
              - simpl. left. rewrite Hroot. reflexivity.
              - intro Heq. injection Heq as Heq1 _. lia. }
            exists (S l1). split; [lia |].
            destruct Hch as [Hch | Hch]; eapply dup_chain_len_extend; eauto.
          + change (nth_entry (tports :: ctx) (S i')) with (nth_entry ctx i') in Hi.
            change (nth_port ((k, 2) :: dctx) (S i')) with (nth_port dctx i').
            destruct (Hchain i' p Hi) as [l [Hl Hch2]].
            exists l. split; [lia | exact Hch2].
        - exact Hfr.
        - exact Hnd'.
        - exact Hadequate'.
        - exact Hrange'.
        - rewrite Hb. simpl. rewrite app_length in Hfuel. lia. }
      rewrite Hb in Hbdec. simpl in Hbdec. rewrite Hbdec. reflexivity.
Qed.

(** Decoding the encoding of [t] in an ambient net: starting from the
    encoded output port, with decoder context [dctx] corresponding
    entry-by-entry to [ctx] through duplication chains of total bound
    [c], decoding at fuel [f] recovers [t]. *)
Lemma idx_decode_aux : forall (t : lambda) (ctx : list (list port_ref))
  (k lvl : nat) (N : Net idx_agent) (dctx : list port_ref) (f c : nat),
  well_formed idx_agent idx_arity N ->
  idx_extends N (enc_net (encode_aux t ctx k lvl)) ->
  length dctx = length ctx -> NoDup dctx ->
  (forall r, In r dctx -> fst r < k) ->
  (forall r, In r dctx -> forall l0 d1 d2,
     agent_label idx_agent N (fst r) = Some (ID l0 d1 d2) -> False) ->
  (forall i p, In p (nth_entry ctx i) -> exists l, l <= c /\
     dup_chain_len N p (nth_port dctx i) l) ->
  idx_ctx_fresh ctx k -> idx_ctx_nodup ctx ->
  ctx_adequate t ctx -> idx_in_range t (length ctx) ->
  length (nt_links (enc_net (encode_aux t ctx k lvl))) + c <= f ->
  decode_port_fuel f N (enc_out (encode_aux t ctx k lvl)) dctx = Some t.
Proof.
  induction t as [n | body IHbody | fct IHf a IHa]; intros ctx k lvl N dctx f c
    Hwf Hext Hdlen Hnd Hdfresh HnotID Hchain Hfresh Hndctx Hadequate Hrange Hfuel.
  - simpl.
    assert (Hne : nth_entry ctx n <> nil).
    { intro Heq. specialize (Hadequate n Hrange). rewrite Heq in Hadequate.
      simpl in Hadequate. rewrite Nat.eqb_refl in Hadequate. lia. }
    destruct (nth_entry ctx n) as [| h rest] eqn:E; [contradiction |].
    simpl.
    destruct (Hchain n h) as [l [Hl Hch]].
    { rewrite E. left. reflexivity. }
    rewrite (dup_chain_decode l N h (nth_port dctx n) dctx f Hch ltac:(lia) HnotID).
    assert (Hio : index_of (nth_port dctx n) dctx = Some n).
    { apply (index_of_nth dctx n Hnd). rewrite Hdlen. exact Hrange. }
    rewrite (decode_port_fuel_compute (f - l) N (nth_port dctx n) dctx
               (Some (PC_Ref n)) (index_classify_ref N _ _ n Hio)).
    reflexivity.
  - apply (idx_decode_aux_Abs body ctx k lvl N dctx f c IHbody); assumption.
  - cbn [encode_aux] in Hext, Hfuel |- *.
    destruct (encode_aux fct ctx k lvl) as [netf outf ctxf kf] eqn:Hf.
    simpl in Hext, Hfuel.
    destruct (encode_aux a ctxf kf (S lvl)) as [neta outa ctxa ka] eqn:Ha.
    simpl in Hext, Hfuel |- *.
    pose proof (idx_extends_add_link N _ _ Hext) as H1.
    pose proof (idx_extends_add_link N _ _ H1) as H2.
    pose proof (idx_extends_add_agent N _ _ _ H2) as H3.
    destruct (idx_extends_join N _ _ H3) as [Hextf Hexta].
    assert (Hkge : k <= ka).
    { pose proof (idx_enc_k_ge fct ctx k lvl) as Hk1. rewrite Hf in Hk1. simpl in Hk1.
      pose proof (idx_enc_k_ge a ctxf kf (S lvl)) as Hk2. rewrite Ha in Hk2. simpl in Hk2.
      lia. }
    assert (Hio : index_of (ka, 1) dctx = None).
    { apply index_of_not_In. intro Hin. specialize (Hdfresh _ Hin).
      simpl in Hdfresh. lia. }
    assert (Hlab : agent_label idx_agent N ka = Some IA).
    { apply (idx_extends_agent_label N _ Hwf Hext). simpl. left. reflexivity. }
    assert (Hcl : classify N (ka, 1) dctx = Some (PC_App ka))
      by (apply (classify_App_of N dctx ka Hio Hlab)).
    assert (Hlp0 : link_partner N (ka, 0) = Some outf).
    { apply (idx_link_partner_mk N _ (ka, 0) outf Hwf Hext).
      - simpl. right. left. reflexivity.
      - intro Heq. apply (f_equal fst) in Heq. simpl in Heq.
        pose proof (idx_enc_out_valid fct ctx k lvl
                      (ctx_adequate_app_left fct a ctx Hadequate)
                      (proj1 Hrange)) as Hovf.
        destruct Hovf as [[Hh | Hin] _].
        + pose proof (idx_encode_aux_net_ok fct ctx k lvl Hfresh Hndctx
                        (ctx_adequate_app_left fct a ctx Hadequate)
                        (proj1 Hrange)) as Hokf.
          rewrite Hf in Hh, Hokf. simpl in Hh, Hokf.
          pose proof (nok_ids _ _ _ _ _ _ _ _ Hokf (fst outf) Hh) as Hr.
          pose proof (idx_enc_k_ge a ctxf kf (S lvl)) as Hk2. rewrite Ha in Hk2. simpl in Hk2. lia.
        + rewrite Hf in Hin. simpl in Hin. specialize (Hfresh outf Hin). lia. }
    assert (Hlp2 : link_partner N (ka, 2) = Some outa).
    { apply (idx_link_partner_mk N _ (ka, 2) outa Hwf Hext).
      - simpl. left. reflexivity.
      - intro Heq. apply (f_equal fst) in Heq. simpl in Heq.
        assert (Hadequatea : ctx_adequate a ctxf).
        { pose proof (ctx_adequate_app_arg fct a ctx k lvl Hadequate) as Had.
          rewrite Hf in Had. simpl in Had. exact Had. }
        assert (Hfresha : idx_ctx_fresh ctxf kf).
        { pose proof (idx_ctx_fresh_enc fct ctx k lvl Hfresh) as Hfr.
          rewrite Hf in Hfr. simpl in Hfr. exact Hfr. }
        assert (Hndctxa : idx_ctx_nodup ctxf).
        { pose proof (idx_ctx_nodup_enc fct ctx k lvl Hfresh Hndctx) as Hnd'.
          rewrite Hf in Hnd'. simpl in Hnd'. exact Hnd'. }
        assert (Hranga : idx_in_range a (length ctxf)).
        { pose proof (idx_encode_aux_ctx_length fct ctx k lvl) as Hl.
          rewrite Hf in Hl. simpl in Hl. rewrite Hl. exact (proj2 Hrange). }
        pose proof (idx_enc_out_valid a ctxf kf (S lvl) Hadequatea
                      Hranga) as Hova.
        destruct Hova as [[Hh | Hin] _].
        + pose proof (idx_encode_aux_net_ok a ctxf kf (S lvl)
                        Hfresha Hndctxa Hadequatea
                        Hranga) as Hoka.
          rewrite Ha in Hh, Hoka. simpl in Hh, Hoka.
          pose proof (nok_ids _ _ _ _ _ _ _ _ Hoka (fst outa) Hh) as Hr.
          pose proof (idx_enc_k_ge a ctxf kf (S lvl)) as Hk2. rewrite Ha in Hk2. simpl in Hk2. lia.
        + rewrite Ha in Hin. simpl in Hin. specialize (Hfresha outa Hin).
          pose proof (idx_enc_k_ge a ctxf kf (S lvl)) as Hk2. rewrite Ha in Hk2. simpl in Hk2. lia. }
    destruct f as [| f']; [lia |].
    rewrite Ha. simpl. rewrite Hcl. simpl. rewrite Hlp0. rewrite Hlp2. simpl.
    assert (Hdecf : decode_port_fuel f' N outf dctx = Some fct).
    { assert (Hdec : decode_port_fuel f' N (enc_out (encode_aux fct ctx k lvl)) dctx
                  = Some fct).
      { apply (IHf ctx k lvl N dctx f' c); try assumption.
        - try rewrite Hf. simpl. exact Hextf.
        - exact (ctx_adequate_app_left fct a ctx Hadequate).
        - exact (proj1 Hrange).
        - try rewrite Hf. simpl. rewrite app_length in Hfuel. lia. }
      rewrite Hf in Hdec. simpl in Hdec. exact Hdec. }
    assert (Hdeca : decode_port_fuel f' N outa dctx = Some a).
    { assert (Hdec : decode_port_fuel f' N
                  (enc_out (encode_aux a (enc_ctx (encode_aux fct ctx k lvl))
                                   (enc_k (encode_aux fct ctx k lvl)) (S lvl))) dctx
                  = Some a).
      { apply (IHa (enc_ctx (encode_aux fct ctx k lvl))
                (enc_k (encode_aux fct ctx k lvl)) (S lvl) N dctx f' c).
        - exact Hwf.
        - rewrite Hf. simpl. rewrite Ha. exact Hexta.
        - rewrite (idx_encode_aux_ctx_length fct ctx k lvl). exact Hdlen.
        - exact Hnd.
        - intros r Hr. specialize (Hdfresh r Hr).
          pose proof (idx_enc_k_ge fct ctx k lvl) as Hkg. lia.
        - exact HnotID.
        - intros i p Hi.
          exact (Hchain i p (idx_enc_ctx_entry_subset fct ctx k lvl i p Hi)).
        - exact (idx_ctx_fresh_enc fct ctx k lvl Hfresh).
        - exact (idx_ctx_nodup_enc fct ctx k lvl Hfresh Hndctx).
        - exact (ctx_adequate_app_arg fct a ctx k lvl Hadequate).
        - rewrite (idx_encode_aux_ctx_length fct ctx k lvl). exact (proj2 Hrange).
        - rewrite Hf. simpl. rewrite Ha. simpl. rewrite app_length in Hfuel. lia. }
      rewrite Hf in Hdec. simpl in Hdec. rewrite Ha in Hdec. simpl in Hdec.
      exact Hdec. }
    rewrite Hdecf. rewrite Hdeca. reflexivity.
Qed.

(** [port_used] is unchanged by adding an agent, and gains exactly the
    new link's ends when adding a link. *)
Lemma idx_add_agent_port_used : forall N a lbl pr,
  port_used idx_agent (idx_add_agent N a lbl) pr <-> port_used idx_agent N pr.
Proof. intros. rewrite idx_add_agent_g_eq. apply port_used_add_agent_g. Qed.

Lemma idx_add_link_port_used : forall N l pr,
  port_used idx_agent (idx_add_link N l) pr <->
  link_end l pr \/ port_used idx_agent N pr.
Proof. intros. rewrite idx_add_link_g_eq. apply port_used_add_link_g. Qed.

Lemma idx_join_port_used : forall N1 N2 pr,
  port_used idx_agent (idx_join N1 N2) pr <->
  port_used idx_agent N1 pr \/ port_used idx_agent N2 pr.
Proof. intros. rewrite idx_join_g_eq. apply port_used_join_g. Qed.

(** Context ports are consumed: encoding [t] against [ctx] either
    leaves [pr] in the remaining entry [i], wires it into the net,
    or returns it as the output port. *)
Lemma idx_encode_aux_entry_used : forall t ctx k lvl i pr,
  ctx_adequate t ctx ->
  In pr (nth_entry ctx i) ->
  In pr (nth_entry (enc_ctx (encode_aux t ctx k lvl)) i)
  \/ port_used idx_agent (enc_net (encode_aux t ctx k lvl)) pr
  \/ pr = enc_out (encode_aux t ctx k lvl).
Proof.
  induction t as [n | body IH | f IHf a IHa]; intros ctx k lvl i pr Hadequate Hin.
  - cbn [encode_aux]. simpl.
    rewrite (idx_drop_head_nth ctx n i).
    destruct (Nat.eqb n i) eqn:Heq.
    + apply Nat.eqb_eq in Heq. subst i. simpl.
      rewrite Nat.eqb_refl. simpl.
      destruct (nth_entry ctx n) as [| h rest] eqn:E; simpl in Hin |- *.
      * contradiction.
      * destruct Hin as [-> | Hin].
        -- right. right. reflexivity.
        -- left. exact Hin.
    + cbn [idx_use_count]. rewrite Heq. simpl. left. exact Hin.
  - cbn [encode_aux].
    destruct (length (occ_levels body 0 lvl)) as [| [| m]] eqn:Hlen; simpl.
    + destruct (encode_aux body (nil :: ctx) (S k) lvl) as [netb outb ctxb kb]
        eqn:Hb. simpl.
      assert (Had : ctx_adequate body (nil :: ctx)).
      { apply (ctx_adequate_abs_push body ctx lvl nil); [simpl; lia | exact Hadequate]. }
      pose proof (IH (nil :: ctx) (S k) lvl (S i) pr Had Hin) as H1.
      rewrite Hb in H1. simpl in H1.
      destruct H1 as [Hrem | [Hused | Heq]].
      * left. rewrite nth_entry_tl. exact Hrem.
      * right. left.
        apply (proj2 (idx_add_link_port_used _ _ _)); right.
        apply (proj2 (idx_add_link_port_used _ _ _)); right.
        apply (proj2 (idx_add_agent_port_used _ _ _ pr)).
        apply (proj2 (idx_add_agent_port_used _ _ _ pr)). exact Hused.
      * right. left. subst pr.
        apply (proj2 (idx_add_link_port_used _ _ _)); right.
        apply (proj2 (idx_add_link_port_used _ _ _)); left.
        apply (proj2 (mk_link_ends (k, 1) outb)).
    + destruct (encode_aux body (((k, 2) :: nil) :: ctx) (S k) lvl)
        as [netb outb ctxb kb] eqn:Hb. simpl.
      assert (Had : ctx_adequate body (((k, 2) :: nil) :: ctx)).
      { apply (ctx_adequate_abs_push body ctx lvl ((k, 2) :: nil));
          [simpl; symmetry; exact Hlen | exact Hadequate]. }
      pose proof (IH (((k, 2) :: nil) :: ctx) (S k) lvl (S i) pr Had Hin) as H1.
      rewrite Hb in H1. simpl in H1.
      destruct H1 as [Hrem | [Hused | Heq]].
      * left. rewrite nth_entry_tl. exact Hrem.
      * right. left.
        apply (proj2 (idx_add_link_port_used _ _ _)); right.
        apply (proj2 (idx_add_agent_port_used _ _ _ pr)). exact Hused.
      * right. left. subst pr.
        apply (proj2 (idx_add_link_port_used _ _ _)); left.
        apply (proj2 (mk_link_ends (k, 1) outb)).
    + destruct (build_tree (occ_levels body 0 lvl) (S k) lvl)
        as [o | tnet troot tports tk] eqn:Htree; simpl.
      * exfalso.
        pose proof (build_tree_node_spec (occ_levels body 0 lvl) (S k) lvl
                      ltac:(lia)) as [net' [root' [ports' [k' [Heq _]]]]].
        rewrite Htree in Heq. discriminate Heq.
      * destruct (encode_aux body (tports :: ctx) tk lvl) as [netb outb ctxb kb]
          eqn:Hb. simpl.
        assert (Hplen : length tports = length (occ_levels body 0 lvl)).
        { exact (build_tree_ports_length (occ_levels body 0 lvl) (S k) lvl
                   tnet troot tports tk ltac:(lia) Htree). }
        assert (Had : ctx_adequate body (tports :: ctx)).
        { apply (ctx_adequate_abs_push body ctx lvl tports); assumption. }
        pose proof (IH (tports :: ctx) tk lvl (S i) pr Had Hin) as H1.
        rewrite Hb in H1. simpl in H1.
        destruct H1 as [Hrem | [Hused | Heq]].
        -- left. rewrite nth_entry_tl. exact Hrem.
        -- right. left.
           apply (proj2 (idx_add_link_port_used _ _ _)); right.
           apply (proj2 (idx_add_link_port_used _ _ _)); right.
           apply (proj2 (idx_add_agent_port_used _ _ _ pr)).
           apply (proj2 (idx_join_port_used _ _ _)); right. exact Hused.
        -- right. left. subst pr.
           apply (proj2 (idx_add_link_port_used _ _ _)); right.
           apply (proj2 (idx_add_link_port_used _ _ _)); left.
           apply (proj2 (mk_link_ends (k, 1) outb)).
  - cbn [encode_aux].
    destruct (encode_aux f ctx k lvl) as [netf outf ctxf kf] eqn:Hf.
    destruct (encode_aux a ctxf kf (S lvl)) as [neta outa ctxa ka] eqn:Ha.
    simpl. rewrite Ha. simpl.
    assert (Hadf : ctx_adequate f ctx) by (exact (ctx_adequate_app_left f a ctx Hadequate)).
    assert (Hada : ctx_adequate a ctxf).
    { pose proof (ctx_adequate_app_arg f a ctx k lvl Hadequate) as Had.
      rewrite Hf in Had. simpl in Had. exact Had. }
    pose proof (IHf ctx k lvl i pr Hadf Hin) as H1. rewrite Hf in H1. simpl in H1.
    destruct H1 as [Hrem | [Hused | Heq]].
    + pose proof (IHa ctxf kf (S lvl) i pr Hada Hrem) as H2.
      rewrite Ha in H2. simpl in H2.
      destruct H2 as [Hrem' | [Hused' | Heq']].
      * left. exact Hrem'.
      * right. left.
        apply (proj2 (idx_add_link_port_used _ _ _)); right.
        apply (proj2 (idx_add_link_port_used _ _ _)); right.
        apply (proj2 (idx_add_agent_port_used _ _ _ pr)).
        apply (proj2 (idx_join_port_used _ _ _)); right. exact Hused'.
      * right. left. subst pr.
        apply (proj2 (idx_add_link_port_used _ _ _)); left.
        apply (proj2 (mk_link_ends (ka, 2) outa)).
    + right. left.
      apply (proj2 (idx_add_link_port_used _ _ _)); right.
      apply (proj2 (idx_add_link_port_used _ _ _)); right.
      apply (proj2 (idx_add_agent_port_used _ _ _ pr)).
      apply (proj2 (idx_join_port_used _ _ _)); left. exact Hused.
    + right. left. subst pr.
      apply (proj2 (idx_add_link_port_used _ _ _)); right.
      apply (proj2 (idx_add_link_port_used _ _ _)); left.
      apply (proj2 (mk_link_ends (ka, 0) outf)).
Qed.

Lemma idx_build_tree_aux_root : forall fuel occs start lvl net root ports k,
  build_tree_aux fuel occs start lvl = NodeRes net root ports k ->
  root = (start, 0).
Proof.
  induction fuel as [| fuel' IH]; intros occs start lvl net root ports k Hres.
  - simpl in Hres. discriminate Hres.
  - destruct occs as [| o [| o2 rest]];
      [simpl in Hres; discriminate Hres | simpl in Hres; discriminate Hres | ].
    destruct (split_half nat (o :: o2 :: rest)) as [lo hi] eqn:Hsplit.
    cbn [build_tree_aux] in Hres. rewrite Hsplit in Hres. cbn in Hres.
    destruct (build_tree_aux fuel' lo (S start) lvl) as [ol | netl rootl portsl kl]
      eqn:Hl; simpl in Hres.
    + destruct (build_tree_aux fuel' hi (S start) lvl) as [or_ | netr rootr portsr kr]
        eqn:Hr; simpl in Hres.
      * injection Hres as _ Hroot _ _. symmetry. exact Hroot.
      * injection Hres as _ Hroot _ _. symmetry. exact Hroot.
    + destruct (build_tree_aux fuel' hi kl lvl) as [or_ | netr rootr portsr kr]
        eqn:Hr; simpl in Hres.
      * injection Hres as _ Hroot _ _. symmetry. exact Hroot.
      * injection Hres as _ Hroot _ _. symmetry. exact Hroot.
Qed.

(** Every free port of a tree net is the root or one of the
    occurrence ports. *)
Lemma lookup_app_some : forall (A : Type) (a : nat) (l1 l2 : list (nat * A)) (la : A),
  agent_label_lookup A a (l1 ++ l2) = Some la ->
  agent_label_lookup A a l1 = Some la \/ agent_label_lookup A a l2 = Some la.
Proof.
  intros A a l1. induction l1 as [| [a0 lbl] l1 IH]; intros l2 la H.
  - simpl in H. right. exact H.
  - simpl in H. destruct (Nat.eqb a0 a) eqn:E.
    + left. simpl. rewrite E. inversion H; subst. reflexivity.
    + destruct (IH l2 la H) as [H1 | H2].
      * left. simpl. rewrite E. exact H1.
      * right. exact H2.
Qed.

(** Every free port of a tree net is the root or one of the
    occurrence ports. *)
Lemma idx_build_tree_free : forall fuel occs start lvl net root ports k,
  build_tree_aux fuel occs start lvl = NodeRes net root ports k ->
  forall pr, is_free idx_agent idx_arity net pr ->
             pr = (start, 0) \/ In pr ports.
Proof.
  induction fuel as [| fuel' IH]; intros occs start lvl net root ports k Hres pr Hfree.
  - simpl in Hres. discriminate Hres.
  - destruct occs as [| o [| o2 rest]];
      [simpl in Hres; discriminate Hres | simpl in Hres; discriminate Hres | ].
    destruct (split_half nat (o :: o2 :: rest)) as [lo hi] eqn:Hsplit.
    cbn [build_tree_aux] in Hres. rewrite Hsplit in Hres. cbn in Hres.
    destruct (build_tree_aux fuel' lo (S start) lvl) as [ol | netl rootl portsl kl]
      eqn:Hl; simpl in Hres.
    + destruct (build_tree_aux fuel' hi (S start) lvl) as [or_ | netr rootr portsr kr]
        eqn:Hr; simpl in Hres;
      injection Hres as Hnet Hroot Hports Hk; subst net root ports k; simpl in Hfree;
      destruct Hfree as [la [Hlab [Hrng Hnu]]];
      unfold agent_label in Hlab; simpl in Hlab; destruct pr as [a p].
      * (* both children leaves *)
        destruct (Nat.eqb start a) eqn:Ha.
        -- apply Nat.eqb_eq in Ha. subst a.
           destruct p as [| [| [| p]]].
           ++ left. reflexivity.
           ++ right. simpl. left. reflexivity.
           ++ right. simpl. right. left. reflexivity.
           ++ rewrite Nat.eqb_refl in Hlab. simpl in Hlab. inversion Hlab; subst.
              simpl in Hrng. lia.
        -- simpl in Hlab. rewrite Ha in Hlab. simpl in Hlab. discriminate Hlab.
      * (* left leaf, right node *)
        destruct (Nat.eqb start a) eqn:Ha.
        -- apply Nat.eqb_eq in Ha. subst a.
           destruct p as [| [| [| p]]].
           ++ left. reflexivity.
           ++ right. simpl. left. reflexivity.
           ++ exfalso. apply Hnu. exists (mk_link (start, 2) rootr).
              split; [simpl; left; reflexivity |
                      apply (proj1 (mk_link_ends (start, 2) rootr))].
           ++ rewrite Nat.eqb_refl in Hlab. simpl in Hlab. inversion Hlab; subst.
              simpl in Hrng. lia.
        -- simpl in Hlab. rewrite Ha in Hlab. simpl in Hlab.
           assert (Hnu_r : ~ port_used idx_agent netr (a, p)).
           { intro Hpu. apply Hnu. destruct Hpu as [l' [Hin Hle]].
             exists l'. split; [simpl; right; exact Hin | exact Hle]. }
           assert (Hfree_r : is_free idx_agent idx_arity netr (a, p)).
           { exists la. split; [unfold agent_label; exact Hlab |
               split; [exact Hrng | exact Hnu_r]]. }
           pose proof (IH hi (S start) lvl netr rootr portsr kr Hr (a, p) Hfree_r)
             as [Heq | Hin].
           ++ pose proof (idx_build_tree_aux_root fuel' hi (S start) lvl
                            netr rootr portsr kr Hr) as Hrootr.
              assert (Hpr : (a, p) = rootr). { rewrite Heq. symmetry. exact Hrootr. }
              rewrite Hpr in Hnu. exfalso. apply Hnu.
              exists (mk_link (start, 2) rootr).
              split; [simpl; left; reflexivity |
                      apply (proj2 (mk_link_ends (start, 2) rootr))].
           ++ right. simpl. right. exact Hin.
    + destruct (build_tree_aux fuel' hi kl lvl) as [or_ | netr rootr portsr kr]
        eqn:Hr; simpl in Hres;
      injection Hres as Hnet Hroot Hports Hk; subst net root ports k; simpl in Hfree;
      destruct Hfree as [la [Hlab [Hrng Hnu]]];
      unfold agent_label in Hlab; simpl in Hlab; destruct pr as [a p].
      * (* left node, right leaf *)
        destruct (Nat.eqb start a) eqn:Ha.
        -- apply Nat.eqb_eq in Ha. subst a.
           destruct p as [| [| [| p]]].
           ++ left. reflexivity.
           ++ exfalso. apply Hnu. exists (mk_link (start, 1) rootl).
              split; [simpl; left; reflexivity |
                      apply (proj1 (mk_link_ends (start, 1) rootl))].
           ++ right. apply in_or_app. right. simpl. left. reflexivity.
           ++ rewrite Nat.eqb_refl in Hlab. simpl in Hlab. inversion Hlab; subst.
              simpl in Hrng. lia.
        -- simpl in Hlab. rewrite Ha in Hlab. rewrite app_nil_r in Hlab.
           assert (Hnu_l : ~ port_used idx_agent netl (a, p)).
           { intro Hpu. apply Hnu. destruct Hpu as [l' [Hin Hle]].
             exists l'. split; [simpl; right; rewrite app_nil_r; exact Hin | exact Hle]. }
           assert (Hfree_l : is_free idx_agent idx_arity netl (a, p)).
           { exists la. split; [unfold agent_label; exact Hlab |
               split; [exact Hrng | exact Hnu_l]]. }
           pose proof (IH lo (S start) lvl netl rootl portsl kl Hl (a, p) Hfree_l)
             as [Heq | Hin].
           ++ pose proof (idx_build_tree_aux_root fuel' lo (S start) lvl
                            netl rootl portsl kl Hl) as Hrootl.
              assert (Hpr : (a, p) = rootl). { rewrite Heq. symmetry. exact Hrootl. }
              rewrite Hpr in Hnu. exfalso. apply Hnu.
              exists (mk_link (start, 1) rootl).
              split; [simpl; left; reflexivity |
                      apply (proj2 (mk_link_ends (start, 1) rootl))].
           ++ right. apply in_or_app. left. exact Hin.
      * (* both children nodes *)
        destruct (Nat.eqb start a) eqn:Ha.
        -- apply Nat.eqb_eq in Ha. subst a.
           destruct p as [| [| [| p]]].
           ++ left. reflexivity.
           ++ exfalso. apply Hnu. exists (mk_link (start, 1) rootl).
              split; [simpl; left; reflexivity |
                      apply (proj1 (mk_link_ends (start, 1) rootl))].
           ++ exfalso. apply Hnu. exists (mk_link (start, 2) rootr).
              split; [simpl; right; left; reflexivity |
                      apply (proj1 (mk_link_ends (start, 2) rootr))].
           ++ rewrite Nat.eqb_refl in Hlab. simpl in Hlab. inversion Hlab; subst.
              simpl in Hrng. lia.
        -- simpl in Hlab. rewrite Ha in Hlab.
           destruct (lookup_app_some idx_agent a (nt_agents netl) (nt_agents netr) la Hlab)
             as [Hlab_l | Hlab_r].
           ++ assert (Hnu_l : ~ port_used idx_agent netl (a, p)).
              { intro Hpu. apply Hnu. destruct Hpu as [l' [Hin Hle]].
                exists l'. split; [simpl; right; right; apply in_or_app; left; exact Hin | exact Hle]. }
              assert (Hfree_l : is_free idx_agent idx_arity netl (a, p)).
              { exists la. split; [unfold agent_label; exact Hlab_l |
                  split; [exact Hrng | exact Hnu_l]]. }
              pose proof (IH lo (S start) lvl netl rootl portsl kl Hl (a, p) Hfree_l)
                as [Heq | Hin].
              ** pose proof (idx_build_tree_aux_root fuel' lo (S start) lvl
                               netl rootl portsl kl Hl) as Hrootl.
                 assert (Hpr : (a, p) = rootl). { rewrite Heq. symmetry. exact Hrootl. }
                 rewrite Hpr in Hnu. exfalso. apply Hnu.
                 exists (mk_link (start, 1) rootl).
                 split; [simpl; left; reflexivity |
                         apply (proj2 (mk_link_ends (start, 1) rootl))].
              ** right. apply in_or_app. left. exact Hin.
           ++ assert (Hnu_r : ~ port_used idx_agent netr (a, p)).
              { intro Hpu. apply Hnu. destruct Hpu as [l' [Hin Hle]].
                exists l'. split; [simpl; right; right; apply in_or_app; right; exact Hin | exact Hle]. }
              assert (Hfree_r : is_free idx_agent idx_arity netr (a, p)).
              { exists la. split; [unfold agent_label; exact Hlab_r |
                  split; [exact Hrng | exact Hnu_r]]. }
              pose proof (IH hi kl lvl netr rootr portsr kr Hr (a, p) Hfree_r)
                as [Heq | Hin].
              ** pose proof (idx_build_tree_aux_root fuel' hi kl lvl
                               netr rootr portsr kr Hr) as Hrootr.
                 assert (Hpr : (a, p) = rootr). { rewrite Heq. symmetry. exact Hrootr. }
                 rewrite Hpr in Hnu. exfalso. apply Hnu.
                 exists (mk_link (start, 2) rootr).
                 split; [simpl; right; left; reflexivity |
                         apply (proj2 (mk_link_ends (start, 2) rootr))].
              ** right. apply in_or_app. right. exact Hin.
Qed.

(** Peeling [is_free] through the net assembly operations. *)
Lemma idx_agent_label_add_agent_ne : forall N a lbl a',
  Nat.eqb a a' = false ->
  agent_label idx_agent (idx_add_agent N a lbl) a' = agent_label idx_agent N a'.
Proof. intros. rewrite idx_add_agent_g_eq. apply agent_label_add_agent_g. exact H. Qed.

Lemma idx_agent_label_add_agent_self : forall N a lbl,
  agent_label idx_agent (idx_add_agent N a lbl) a = Some lbl.
Proof. intros. rewrite idx_add_agent_g_eq. apply agent_label_add_agent_g_self. Qed.

Lemma idx_agent_label_add_link : forall N l a',
  agent_label idx_agent (idx_add_link N l) a' = agent_label idx_agent N a'.
Proof. intros. rewrite idx_add_link_g_eq. apply agent_label_add_link_g. Qed.

Lemma idx_is_free_add_link : forall N l pr,
  is_free idx_agent idx_arity (idx_add_link N l) pr ->
  ~ link_end l pr -> is_free idx_agent idx_arity N pr.
Proof.
  intros N l pr [la [Hlab [Hrng Hnu]]] Hnot.
  rewrite idx_agent_label_add_link in Hlab.
  exists la. split; [exact Hlab | split; [exact Hrng |]].
  intro Hpu. apply Hnu. apply (proj2 (idx_add_link_port_used N l pr)). right. exact Hpu.
Qed.

Lemma idx_is_free_add_agent_ne : forall N a lbl pr,
  agent_of pr <> a -> is_free idx_agent idx_arity (idx_add_agent N a lbl) pr ->
  is_free idx_agent idx_arity N pr.
Proof.
  intros N a lbl pr Hne [la [Hlab [Hrng Hnu]]].
  assert (Heq : Nat.eqb a (agent_of pr) = false).
  { apply Nat.eqb_neq. intro Heq. apply Hne. symmetry. exact Heq. }
  rewrite (idx_agent_label_add_agent_ne N a lbl (agent_of pr) Heq) in Hlab.
  exists la. split; [exact Hlab | split; [exact Hrng |]].
  intro Hpu. apply Hnu. apply (proj2 (idx_add_agent_port_used N a lbl pr)). exact Hpu.
Qed.

Lemma idx_add_agent_self_facts : forall N a lbl pr,
  agent_of pr = a -> is_free idx_agent idx_arity (idx_add_agent N a lbl) pr ->
  port_of pr <= idx_arity lbl /\ ~ port_used idx_agent N pr.
Proof.
  intros N a lbl pr Ha [la [Hlab [Hrng Hnu]]].
  rewrite Ha in Hlab.
  rewrite (idx_agent_label_add_agent_self N a lbl) in Hlab.
  injection Hlab as Hla. subst la.
  split; [exact Hrng |].
  intro Hpu. apply Hnu. apply (proj2 (idx_add_agent_port_used N a lbl pr)). exact Hpu.
Qed.

Lemma idx_is_free_join_left : forall N1 N2 pr la,
  agent_label idx_agent N1 (agent_of pr) = Some la ->
  is_free idx_agent idx_arity (idx_join N1 N2) pr ->
  is_free idx_agent idx_arity N1 pr.
Proof.
  intros N1 N2 pr la Hlab [la' [Hj [Hrng Hnu]]].
  rewrite idx_join_g_eq in Hj.
  rewrite (agent_label_join_g_left idx_agent N1 N2 (agent_of pr) la Hlab) in Hj.
  injection Hj as Hla. subst la'.
  exists la. split; [exact Hlab | split; [exact Hrng |]].
  intro Hpu. apply Hnu. apply (proj2 (idx_join_port_used N1 N2 pr)). left. exact Hpu.
Qed.

Lemma idx_is_free_join_right : forall N1 N2 pr,
  agent_label idx_agent N1 (agent_of pr) = None ->
  is_free idx_agent idx_arity (idx_join N1 N2) pr ->
  is_free idx_agent idx_arity N2 pr.
Proof.
  intros N1 N2 pr Hnone [la [Hj [Hrng Hnu]]].
  rewrite idx_join_g_eq in Hj.
  rewrite (agent_label_join_g_right idx_agent N1 N2 (agent_of pr) Hnone) in Hj.
  exists la. split; [exact Hj | split; [exact Hrng |]].
  intro Hpu. apply Hnu. apply (proj2 (idx_join_port_used N1 N2 pr)). right. exact Hpu.
Qed.

(** Every free port of an encoded net is its output port: the
    remaining context ports are either still in the remaining entry,
    wired into the net, or are the output itself. *)
Lemma idx_encode_aux_free_char : forall t ctx k lvl,
  idx_ctx_fresh ctx k -> idx_ctx_nodup ctx ->
  ctx_adequate t ctx -> idx_in_range t (length ctx) ->
  forall pr, is_free idx_agent idx_arity (enc_net (encode_aux t ctx k lvl)) pr ->
             pr = enc_out (encode_aux t ctx k lvl).
Proof.
  induction t as [n | body IHb | f IHf a IHa]; intros ctx k lvl Hfresh Hnd Hadequate Hrange pr Hfree.
  - simpl in Hfree. destruct Hfree as [la [Hlab _]]. discriminate Hlab.
  - cbn [encode_aux] in Hfree |- *.
    destruct (length (occ_levels body 0 lvl)) as [|[| m]] eqn:Hlen; simpl.
    + (* zero occurrences: [IE] agent at [enc_k rb] *)
      destruct (encode_aux body (nil :: ctx) (S k) lvl) as [netb outb ctxb kb] eqn:Hb.
      simpl in Hfree.
      destruct Hfree as [la [Hlab [Hrng Hnu]]].
      assert (Hnot2 : ~ link_end (mk_link (k, 2) (kb, 0)) pr).
      { intro Hend. apply Hnu. apply (proj2 (idx_add_link_port_used _ _ _)). left. exact Hend. }
      assert (Hnot1 : ~ link_end (mk_link (k, 1) outb) pr).
      { intro Hend. apply Hnu. apply (proj2 (idx_add_link_port_used _ _ _)). right.
        apply (proj2 (idx_add_link_port_used _ _ _)). left. exact Hend. }
      pose proof (idx_is_free_add_link _ _ pr (ex_intro _ la (conj Hlab (conj Hrng Hnu))) Hnot2) as Hfree1.
      pose proof (idx_is_free_add_link _ _ pr Hfree1 Hnot1) as Hfree2.
      destruct (Nat.eqb (agent_of pr) k) eqn:Hak.
      * destruct (idx_add_agent_self_facts _ _ _ pr (proj1 (Nat.eqb_eq _ _) Hak) Hfree2)
          as [Hrng' _].
        destruct pr as [a p]. simpl in Hak. apply Nat.eqb_eq in Hak. subst a.
        destruct p as [| [| [| p]]].
        -- reflexivity.
        -- exfalso. apply Hnot1. apply (proj1 (mk_link_ends (k, 1) outb)).
        -- exfalso. apply Hnot2. apply (proj1 (mk_link_ends (k, 2) (kb, 0))).
        -- simpl in Hrng'. lia.
      * assert (Hne : agent_of pr <> k).
        { intro Heq. rewrite Heq in Hak. rewrite Nat.eqb_refl in Hak. discriminate. }
        pose proof (idx_is_free_add_agent_ne _ _ _ pr Hne Hfree2) as Hfree3.
        destruct (Nat.eqb (agent_of pr) kb) eqn:Hkb.
        -- destruct (idx_add_agent_self_facts _ _ _ pr (proj1 (Nat.eqb_eq _ _) Hkb) Hfree3)
             as [Hrng' _].
           destruct pr as [a p]. simpl in Hkb. apply Nat.eqb_eq in Hkb. subst a.
           destruct p as [| p].
           ++ exfalso. apply Hnot2. apply (proj2 (mk_link_ends (k, 2) (kb, 0))).
           ++ simpl in Hrng'. lia.
        -- assert (Hneb : agent_of pr <> kb).
           { intro Heq. rewrite Heq in Hkb. rewrite Nat.eqb_refl in Hkb. discriminate. }
           pose proof (idx_is_free_add_agent_ne _ _ _ pr Hneb Hfree3) as Hfreeb.
           assert (Hfresh0 : idx_ctx_fresh (nil :: ctx) (S k)).
           { intros pr' Hin. apply (proj1 (in_flat_ctx_cons nil ctx pr')) in Hin.
             destruct Hin as [Hin | Hin]; [contradiction |].
             specialize (Hfresh pr' Hin). lia. }
           assert (Hnd0 : idx_ctx_nodup (nil :: ctx)).
           { unfold idx_ctx_nodup in *. exact Hnd. }
           assert (Hada0 : ctx_adequate body (nil :: ctx)).
           { apply (ctx_adequate_abs_push body ctx lvl nil).
             - simpl. symmetry. exact Hlen.
             - exact Hadequate. }
           assert (Hrange0 : idx_in_range body (length (nil :: ctx))).
           { simpl. exact Hrange. }
           assert (Hfreeb' : is_free idx_agent idx_arity
                        (enc_net (encode_aux body (nil :: ctx) (S k) lvl)) pr).
           { rewrite Hb. simpl. exact Hfreeb. }
           specialize (IHb (nil :: ctx) (S k) lvl Hfresh0 Hnd0 Hada0 Hrange0 pr Hfreeb').
           rewrite Hb in IHb. simpl in IHb.
           exfalso. apply Hnot1. rewrite IHb. apply (proj2 (mk_link_ends (k, 1) outb)).
    + (* one occurrence *)
      destruct (encode_aux body (((k, 2) :: nil) :: ctx) (S k) lvl) as [netb outb ctxb kb] eqn:Hb.
      simpl in Hfree.
      destruct Hfree as [la [Hlab [Hrng Hnu]]].
      assert (Hnot1 : ~ link_end (mk_link (k, 1) outb) pr).
      { intro Hend. apply Hnu. apply (proj2 (idx_add_link_port_used _ _ _)). left. exact Hend. }
      pose proof (idx_is_free_add_link _ _ pr (ex_intro _ la (conj Hlab (conj Hrng Hnu))) Hnot1) as Hfree1.
      destruct (Nat.eqb (agent_of pr) k) eqn:Hak.
      * destruct (idx_add_agent_self_facts _ _ _ pr (proj1 (Nat.eqb_eq _ _) Hak) Hfree1)
          as [Hrng' _].
        destruct pr as [a p]. simpl in Hak. apply Nat.eqb_eq in Hak. subst a.
        destruct p as [| [| [| p]]].
        -- reflexivity.
        -- exfalso. apply Hnot1. apply (proj1 (mk_link_ends (k, 1) outb)).
        -- assert (Hada : ctx_adequate body (((k, 2) :: nil) :: ctx)).
           { apply (ctx_adequate_abs_push body ctx lvl ((k, 2) :: nil)).
             - simpl. symmetry. exact Hlen.
             - exact Hadequate. }
           assert (Hin0 : In (k, 2) (nth_entry (((k, 2) :: nil) :: ctx) 0)).
           { simpl. left. reflexivity. }
           pose proof (idx_encode_aux_entry_used body (((k, 2) :: nil) :: ctx) (S k) lvl 0
                         (k, 2) Hada Hin0) as Hused.
           rewrite Hb in Hused. simpl in Hused.
           destruct Hused as [Hrem | [Hpu | Heq]].
           ++ assert (Hrem2 : In (k, 2) (nth_entry
                              (enc_ctx (encode_aux body (((k, 2) :: nil) :: ctx) (S k) lvl)) 0)).
              { rewrite Hb. simpl. exact Hrem. }
              rewrite (idx_encode_aux_consume body (((k, 2) :: nil) :: ctx) (S k) lvl 0) in Hrem2.
              pose proof (occ_levels_length body 0 lvl) as Hoc.
              rewrite <- Hoc, Hlen in Hrem2. simpl in Hrem2. contradiction.
           ++ exfalso. destruct Hfree1 as [la1 [_ [_ Hnu1]]]. apply Hnu1.
              apply (proj2 (idx_add_agent_port_used netb k IA (k, 2))). exact Hpu.
           ++ exfalso. apply Hnot1. rewrite Heq.
              apply (proj2 (mk_link_ends (k, 1) outb)).
        -- simpl in Hrng'. lia.
      * assert (Hne : agent_of pr <> k).
        { intro Heq. rewrite Heq in Hak. rewrite Nat.eqb_refl in Hak. discriminate. }
        pose proof (idx_is_free_add_agent_ne _ _ _ pr Hne Hfree1) as Hfreeb.
        assert (Hfresh1 : idx_ctx_fresh (((k, 2) :: nil) :: ctx) (S k)).
        { intros pr' Hin. apply (proj1 (in_flat_ctx_cons ((k, 2) :: nil) ctx pr')) in Hin.
          destruct Hin as [Hin | Hin].
          - simpl in Hin. destruct Hin as [Heq | Hin]; [subst pr' | contradiction]. simpl. lia.
          - specialize (Hfresh pr' Hin). lia. }
        assert (Hnd1 : idx_ctx_nodup (((k, 2) :: nil) :: ctx)).
        { unfold idx_ctx_nodup in *. rewrite flat_ctx_cons.
          apply NoDup_app.
          - simpl. constructor; [intros Hc; simpl in Hc; contradiction | constructor].
          - exact Hnd.
          - intros pr' Hpr' Hpr2. simpl in Hpr'.
            destruct Hpr' as [Heq | Hc]; [| contradiction]. subst pr'.
            specialize (Hfresh (k, 2) Hpr2). simpl in Hfresh. lia. }
        assert (Hada1 : ctx_adequate body (((k, 2) :: nil) :: ctx)).
        { apply (ctx_adequate_abs_push body ctx lvl ((k, 2) :: nil)).
          - simpl. symmetry. exact Hlen.
          - exact Hadequate. }
        assert (Hrange1 : idx_in_range body (length (((k, 2) :: nil) :: ctx))).
        { simpl. exact Hrange. }
        assert (Hfreeb' : is_free idx_agent idx_arity
                     (enc_net (encode_aux body (((k, 2) :: nil) :: ctx) (S k) lvl)) pr).
        { rewrite Hb. simpl. exact Hfreeb. }
        specialize (IHb (((k, 2) :: nil) :: ctx) (S k) lvl Hfresh1 Hnd1 Hada1 Hrange1 pr Hfreeb').
        rewrite Hb in IHb. simpl in IHb.
        exfalso. apply Hnot1. rewrite IHb. apply (proj2 (mk_link_ends (k, 1) outb)).
    + (* at least two occurrences: replicator tree *)
      destruct (build_tree (occ_levels body 0 lvl) (S k) lvl) as [oo | tnet troot tports tk]
        eqn:Htree; simpl.
      * exfalso.
        destruct (build_tree_node_spec (occ_levels body 0 lvl) (S k) lvl ltac:(lia))
          as [net' [root' [ports' [k' [Heq _]]]]].
        rewrite Htree in Heq. discriminate Heq.
      * destruct (encode_aux body (tports :: ctx) tk lvl) as [netb outb ctxb kb] eqn:Hb.
        simpl in Hfree.
        destruct Hfree as [la [Hlab [Hrng Hnu]]].
        assert (Hnot2 : ~ link_end (mk_link (k, 2) troot) pr).
        { intro Hend. apply Hnu. apply (proj2 (idx_add_link_port_used _ _ _)). left. exact Hend. }
        assert (Hnot1 : ~ link_end (mk_link (k, 1) outb) pr).
        { intro Hend. apply Hnu. apply (proj2 (idx_add_link_port_used _ _ _)). right.
          apply (proj2 (idx_add_link_port_used _ _ _)). left. exact Hend. }
        pose proof (idx_is_free_add_link _ _ pr (ex_intro _ la (conj Hlab (conj Hrng Hnu))) Hnot2) as Hfree1.
        pose proof (idx_is_free_add_link _ _ pr Hfree1 Hnot1) as Hfree2.
        destruct (Nat.eqb (agent_of pr) k) eqn:Hak.
        -- destruct (idx_add_agent_self_facts _ _ _ pr (proj1 (Nat.eqb_eq _ _) Hak) Hfree2)
             as [Hrng' _].
           destruct pr as [a p]. simpl in Hak. apply Nat.eqb_eq in Hak. subst a.
           destruct p as [| [| [| p]]].
           ++ reflexivity.
           ++ exfalso. apply Hnot1. apply (proj1 (mk_link_ends (k, 1) outb)).
           ++ exfalso. apply Hnot2. apply (proj1 (mk_link_ends (k, 2) troot)).
           ++ simpl in Hrng'. lia.
        -- assert (Hne : agent_of pr <> k).
           { intro Heq. rewrite Heq in Hak. rewrite Nat.eqb_refl in Hak. discriminate. }
           pose proof (idx_is_free_add_agent_ne _ _ _ pr Hne Hfree2) as Hfreej.
           assert (HadaT : ctx_adequate body (tports :: ctx)).
           { apply (ctx_adequate_abs_push body ctx lvl tports).
             - exact (build_tree_ports_length (occ_levels body 0 lvl) (S k) lvl
                        tnet troot tports tk ltac:(lia) Htree).
             - exact Hadequate. }
           assert (HrangeT : idx_in_range body (length (tports :: ctx))).
           { simpl. exact Hrange. }
           assert (HfreshT : idx_ctx_fresh (tports :: ctx) tk).
           { intros pr' Hin. apply (proj1 (in_flat_ctx_cons tports ctx pr')) in Hin.
             destruct (build_tree_node_spec (occ_levels body 0 lvl) (S k) lvl ltac:(lia))
               as [net' [root' [ports' [k' [Heq [Hlenp [Hndp [Hrootp [Hkp [Hag Hportp]]]]]]]]]].
             rewrite Htree in Heq. inversion Heq; subst net' root' ports' k'.
             destruct Hin as [Hin | Hin].
             - specialize (Hportp pr' Hin). lia.
             - specialize (Hfresh pr' Hin). lia. }
           assert (HndT : idx_ctx_nodup (tports :: ctx)).
           { unfold idx_ctx_nodup in *. rewrite flat_ctx_cons.
             apply NoDup_app.
             - exact (build_tree_nodup_ports (occ_levels body 0 lvl) (S k) lvl
                        tnet troot tports tk ltac:(lia) Htree).
             - exact Hnd.
             - intros pr' Hpr' Hpr2.
               destruct (build_tree_node_spec (occ_levels body 0 lvl) (S k) lvl ltac:(lia))
                 as [net' [root' [ports' [k' [Heq [Hlenp [Hndp [Hrootp [Hkp [Hag Hportp]]]]]]]]]].
               rewrite Htree in Heq. inversion Heq; subst net' root' ports' k'.
               specialize (Hportp pr' Hpr'). specialize (Hfresh pr' Hpr2). lia. }
           destruct (agent_label idx_agent tnet (agent_of pr)) eqn:Hlt.
           ++ pose proof (idx_is_free_join_left tnet netb pr i Hlt Hfreej) as Hfreet.
              assert (Htreeaux : build_tree_aux (length (occ_levels body 0 lvl))
                           (occ_levels body 0 lvl) (S k) lvl = NodeRes tnet troot tports tk).
              { unfold build_tree in Htree. exact Htree. }
              pose proof (idx_build_tree_free (length (occ_levels body 0 lvl))
                            (occ_levels body 0 lvl) (S k) lvl tnet troot tports tk
                            Htreeaux pr Hfreet) as [Heq | Hin].
              ** pose proof (build_tree_root (occ_levels body 0 lvl) (S k) lvl
                               tnet troot tports tk ltac:(lia) Htree) as Hroot.
                 exfalso. apply Hnot2. rewrite Heq. rewrite <- Hroot.
                 apply (proj2 (mk_link_ends (k, 2) troot)).
              ** change (nth_entry (tports :: ctx) 0) with tports in Hin.
                 pose proof (idx_encode_aux_entry_used body (tports :: ctx) tk lvl 0 pr
                               HadaT Hin) as Hused.
                 rewrite Hb in Hused. simpl in Hused.
                 destruct Hused as [Hrem | [Hpu | Heq]].
                 --- assert (Hrem2 : In pr (nth_entry
                              (enc_ctx (encode_aux body (tports :: ctx) tk lvl)) 0)).
                     { rewrite Hb. simpl. exact Hrem. }
                     rewrite (idx_encode_aux_consume body (tports :: ctx) tk lvl 0) in Hrem2.
                     simpl in Hrem2.
                     pose proof (occ_levels_length body 0 lvl) as Hoc.
                     pose proof (build_tree_ports_length (occ_levels body 0 lvl) (S k) lvl
                                   tnet troot tports tk ltac:(lia) Htree) as Hlp.
                     rewrite <- Hoc in Hrem2. rewrite <- Hlp in Hrem2.
                     change (nth_entry (tports :: ctx) 0) with tports in Hrem2.
                     rewrite (skipn_all tports) in Hrem2.
                     simpl in Hrem2. contradiction.
                 --- destruct Hfreej as [lj [_ [_ Hnu_j]]]. exfalso. apply Hnu_j.
                     apply (proj2 (idx_join_port_used tnet netb pr)). right. exact Hpu.
                 --- exfalso. apply Hnot1. rewrite Heq.
                     apply (proj2 (mk_link_ends (k, 1) outb)).
           ++ pose proof (idx_is_free_join_right tnet netb pr Hlt Hfreej) as Hfreeb.
              assert (Hfreeb' : is_free idx_agent idx_arity
                           (enc_net (encode_aux body (tports :: ctx) tk lvl)) pr).
              { rewrite Hb. simpl. exact Hfreeb. }
              specialize (IHb (tports :: ctx) tk lvl HfreshT HndT HadaT HrangeT pr Hfreeb').
              rewrite Hb in IHb. simpl in IHb.
              exfalso. apply Hnot1. rewrite IHb. apply (proj2 (mk_link_ends (k, 1) outb)).
  - cbn [encode_aux] in Hfree |- *.
    destruct (encode_aux f ctx k lvl) as [netf outf ctxf kf] eqn:Hf.
    simpl in Hfree.
    destruct (encode_aux a ctxf kf (S lvl)) as [neta outa ctxa ka] eqn:Ha.
    simpl in Hfree. simpl. rewrite Ha. simpl.
    destruct Hfree as [la [Hlab [Hrng Hnu]]].
    assert (Hnot2 : ~ link_end (mk_link (ka, 2) outa) pr).
    { intro Hend. apply Hnu. apply (proj2 (idx_add_link_port_used _ _ _)). left. exact Hend. }
    assert (Hnot0 : ~ link_end (mk_link (ka, 0) outf) pr).
    { intro Hend. apply Hnu. apply (proj2 (idx_add_link_port_used _ _ _)). right.
      apply (proj2 (idx_add_link_port_used _ _ _)). left. exact Hend. }
    pose proof (idx_is_free_add_link _ _ pr
                  (ex_intro _ la (conj Hlab (conj Hrng Hnu))) Hnot2) as Hfree1.
    pose proof (idx_is_free_add_link _ _ pr Hfree1 Hnot0) as Hfree2.
    destruct (Nat.eqb (agent_of pr) ka) eqn:Hak.
    + destruct (idx_add_agent_self_facts _ _ _ pr
                  (proj1 (Nat.eqb_eq _ _) Hak) Hfree2) as [Hrng' Hnu'].
      destruct pr as [ag p]. simpl in Hak. apply Nat.eqb_eq in Hak. subst ag.
      destruct p as [| [| [| p]]].
      * exfalso. apply Hnot0. apply (proj1 (mk_link_ends (ka, 0) outf)).
      * reflexivity.
      * exfalso. apply Hnot2. apply (proj1 (mk_link_ends (ka, 2) outa)).
      * simpl in Hrng'. lia.
    + assert (Hne : agent_of pr <> ka).
      { intro Heq. rewrite Heq in Hak. rewrite Nat.eqb_refl in Hak. discriminate. }
      pose proof (idx_is_free_add_agent_ne _ _ _ pr Hne Hfree2) as Hfreej.
      destruct (agent_label idx_agent netf (agent_of pr)) eqn:Hlf.
      * pose proof (idx_is_free_join_left netf neta pr i Hlf Hfreej) as Hfreef.
        assert (Hfreef' : is_free idx_agent idx_arity (enc_net (encode_aux f ctx k lvl)) pr).
        { rewrite Hf. simpl. exact Hfreef. }
        specialize (IHf ctx k lvl Hfresh Hnd
                      (ctx_adequate_app_left f a ctx Hadequate) (proj1 Hrange) pr Hfreef').
        rewrite Hf in IHf. simpl in IHf.
        exfalso. apply Hnot0. rewrite IHf. apply (proj2 (mk_link_ends (ka, 0) outf)).
      * pose proof (idx_is_free_join_right netf neta pr Hlf Hfreej) as Hfreea.
        assert (Hfresha : idx_ctx_fresh ctxf kf).
        { pose proof (idx_ctx_fresh_enc f ctx k lvl Hfresh) as Hx.
          rewrite Hf in Hx. simpl in Hx. exact Hx. }
        assert (Hnda : idx_ctx_nodup ctxf).
        { pose proof (idx_ctx_nodup_enc f ctx k lvl Hfresh Hnd) as Hx.
          rewrite Hf in Hx. simpl in Hx. exact Hx. }
        assert (Hada : ctx_adequate a ctxf).
        { pose proof (ctx_adequate_app_arg f a ctx k lvl Hadequate) as Hx.
          rewrite Hf in Hx. simpl in Hx. exact Hx. }
        assert (Hrnga : idx_in_range a (length ctxf)).
        { pose proof (idx_encode_aux_ctx_length f ctx k lvl) as Hl.
          rewrite Hf in Hl. simpl in Hl. rewrite Hl. exact (proj2 Hrange). }
        assert (Hfreea' : is_free idx_agent idx_arity (enc_net (encode_aux a ctxf kf (S lvl))) pr).
        { rewrite Ha. simpl. exact Hfreea. }
        specialize (IHa ctxf kf (S lvl) Hfresha Hnda Hada Hrnga pr Hfreea').
        rewrite Ha in IHa. simpl in IHa.
        exfalso. apply Hnot2. rewrite IHa. apply (proj2 (mk_link_ends (ka, 2) outa)).
Qed.

(** The output port of a closed encoding is free. *)
Lemma idx_encode_out_free (t : lambda) (Hrange : idx_in_range t 0) :
  is_free idx_agent idx_arity (encode t) (enc_out (encode_aux t nil 0 0)).
Proof.
  assert (Hfresh : idx_ctx_fresh nil 0).
  { intros pr Hin. simpl in Hin. contradiction. }
  assert (Hnd : idx_ctx_nodup nil).
  { unfold idx_ctx_nodup. simpl. constructor. }
  assert (Hadequate : ctx_adequate t nil).
  { intros i Hi. simpl in Hi. lia. }
  pose proof (idx_encode_aux_net_ok t nil 0 0 Hfresh Hnd Hadequate Hrange) as Hok.
  cbn zeta in Hok. simpl in Hok.
  unfold encode.
  destruct Hok as [_ Hnpu _ _ _ _ [Hhas Hvalid] _ _ _ _].
  destruct (agent_label idx_agent (enc_net (encode_aux t nil 0 0))
              (fst (enc_out (encode_aux t nil 0 0)))) eqn:Hlab.
  - exists i. split; [exact Hlab | split].
    + exact (Hvalid i eq_refl).
    + exact Hnpu.
  - destruct Hhas as [Hhas | Hhas]; [| simpl in Hhas; contradiction].
    exfalso. apply Hhas. exact Hlab.
Qed.

Lemma idx_encode_interface_singleton (t : lambda) (Hrange : idx_in_range t 0) :
  interface idx_agent idx_arity (encode t) = enc_out (encode_aux t nil 0 0) :: nil.
Proof.
  set (N := encode t).
  set (out := enc_out (encode_aux t nil 0 0)).
  change (interface idx_agent idx_arity N = out :: nil).
  pose proof (idx_encode_wf_closed t Hrange) as Hwf.
  change (well_formed idx_agent idx_arity N) in Hwf.
  pose proof (interface_nodup idx_agent idx_arity N Hwf) as Hnodup.
  change (NoDup (interface idx_agent idx_arity N)) in Hnodup.
  pose proof (idx_encode_out_free t Hrange) as Houtfree.
  change (is_free idx_agent idx_arity N out) in Houtfree.
  pose proof (free_in_interface idx_agent idx_arity N Hwf out Houtfree) as Hin.
  change (In out (interface idx_agent idx_arity N)) in Hin.
  assert (Hall : forall pr, In pr (interface idx_agent idx_arity N) -> pr = out).
  { intros pr Hinpr.
    pose proof (interface_free idx_agent idx_arity N Hwf pr Hinpr) as Hfree.
    assert (Hfresh : idx_ctx_fresh nil 0).
    { intros pr' Hin'. simpl in Hin'. contradiction. }
    assert (Hnd : idx_ctx_nodup nil).
    { unfold idx_ctx_nodup. simpl. constructor. }
    assert (Hada : ctx_adequate t nil).
    { intros i Hi. simpl in Hi. lia. }
    exact (idx_encode_aux_free_char t nil 0 0 Hfresh Hnd Hada Hrange pr Hfree). }
  destruct (interface idx_agent idx_arity N) as [| p ps].
  { exfalso. inversion Hin. }
  { assert (Hp : p = out).
    { apply Hall. left. reflexivity. }
    subst p.
    assert (Hps : ps = nil).
    { destruct ps as [| q qs].
      { reflexivity. }
      { assert (Hq : q = out).
        { apply Hall. right. left. reflexivity. }
        subst q.
        apply (proj1 (NoDup_cons_iff out (out :: qs))) in Hnodup.
        destruct Hnodup as [Hnot _].
        exfalso. apply Hnot. left. reflexivity. } }
    subst ps. reflexivity. }
Qed.

(** Decoding the encoding of a closed term yields the term itself. *)
Theorem idx_roundtrip (t : lambda) (Hrange : idx_in_range t 0) :
  decode (encode t) = t.
Proof.
  set (out := enc_out (encode_aux t nil 0 0)).
  unfold decode.
  rewrite (idx_encode_interface_singleton t Hrange).
  simpl.
  change (decode_port (encode t) out nil = t).
  unfold decode_port.
  assert (Hdfresh : forall r, In r (@nil port_ref) -> fst r < 0).
  { intros r Hin. simpl in Hin. contradiction. }
  assert (HnotID : forall r, In r (@nil port_ref) -> forall l0 d1 d2,
              agent_label idx_agent (encode t) (fst r) = Some (ID l0 d1 d2) -> False).
  { intros r Hin. simpl in Hin. contradiction. }
  assert (Hchains : forall i p, In p (nth_entry (@nil (list port_ref)) i) ->
              exists l, l <= 0 /\ dup_chain_len (encode t) p (nth_port (@nil port_ref) i) l).
  { intros i p Hin. destruct i as [| i']; simpl in Hin; contradiction. }
  assert (Hfresh : idx_ctx_fresh (@nil (list port_ref)) 0).
  { intros pr Hin. simpl in Hin. contradiction. }
  assert (Hada : ctx_adequate t (@nil (list port_ref))).
  { intros i Hi. simpl in Hi. lia. }
  pose proof (idx_decode_aux t nil 0 0 (encode t) nil
                (length (nt_links (encode t))) 0
                (idx_encode_wf_closed t Hrange)
                (idx_extends_refl (enc_net (encode_aux t nil 0 0)))
                eq_refl (@NoDup_nil port_ref) Hdfresh HnotID Hchains
                Hfresh (@NoDup_nil port_ref) Hada Hrange
                ltac:(unfold encode; lia)) as Hsome.
  change (decode_port_fuel (length (nt_links (encode t))) (encode t) out nil
            = Some t) in Hsome.
  rewrite Hsome. simpl. reflexivity.
Qed.

(** Mandatory computation probe: the round trip on a term mixing
    an [Abs] over a nested application with an argument. *)
Compute decode (encode
  (App (Abs (App (App (Ref 0) (Abs (Ref 0))) (Ref 0)))
       (Abs (App (Ref 0) (Ref 0))))).

Example idx_roundtrip_probe_mandatory :
  decode (encode
    (App (Abs (App (App (Ref 0) (Abs (Ref 0))) (Ref 0)))
         (Abs (App (Ref 0) (Ref 0))))) =
  App (Abs (App (App (Ref 0) (Abs (Ref 0))) (Ref 0)))
      (Abs (App (Ref 0) (Ref 0))).
Proof. reflexivity. Qed.

(** Binder-occurrence probes: 0, 1, 2 and 4 uses of the bound variable. *)
Example idx_roundtrip_probe_0 :
  decode (encode (Abs (Abs (Ref 0)))) = Abs (Abs (Ref 0)).
Proof. reflexivity. Qed.

Example idx_roundtrip_probe_1 :
  decode (encode (Abs (Ref 0))) = Abs (Ref 0).
Proof. reflexivity. Qed.

Example idx_roundtrip_probe_2 :
  decode (encode (Abs (App (Ref 0) (Ref 0)))) = Abs (App (Ref 0) (Ref 0)).
Proof. reflexivity. Qed.

Example idx_roundtrip_probe_4 :
  decode (encode (Abs (App (App (Ref 0) (Ref 0)) (App (Ref 0) (Ref 0))))) =
  Abs (App (App (Ref 0) (Ref 0)) (App (Ref 0) (Ref 0))).
Proof. reflexivity. Qed.
