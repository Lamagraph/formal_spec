(**
 * Decode — the interaction-net to lambda-calculus translation.
 *
 * Defines [decode], the inverse reading of an interaction net over the
 * (a, d, e) agent system ([LamaGraph.LambdaCalculus.Agents]) back into an
 * untyped lambda term (de Bruijn indices,
 * [LamaGraph.LambdaCalculus.Huet.Terms.lambda]). It is the inverse of
 * [LamaGraph.LambdaCalculus.Encode.encode]: for every term [l],
 * [decode (encode l) = l] (proved in [LamaGraph.LambdaCalculus.RoundTrip]).
 *
 * **Reading rules.** [decode_port N p ctx] reads the term carried by the port
 * [p] of the net [N], against a context [ctx] (a list of port references
 * indexed by de Bruijn index, index [0] the innermost binder). A port is
 * classified, in this priority order:
 *
 *   * [p ∈ ctx] — [p] is a *context port*: the term is [Ref n] where [n] is
 *     the index of [p] in [ctx]. Context membership takes priority over the
 *     agent label, because a bound-variable port [(a, 2)] of an [A] agent is
 *     both a port of a present agent and a context port, and must be read as a
 *     variable reference.
 *   * [p = (a, 0)] with [a : A] — the result port of an abstraction: the term
 *     is [Abs body] where [body] is read from the port linked to [(a, 1)], in
 *     the context extended with [(a, 2)] (the bound variable pushed to index
 *     [0]).
 *   * [p = (a, 1)] with [a : A] — the result port of an application: the term
 *     is [App func arg] where [func] is read from the port linked to [(a, 0)]
 *     and [arg] from the port linked to [(a, 2)], both in [ctx].
 *   * [p = (d, 1)] or [p = (d, 2)] with [d : D] — a duplicator output: the
 *     term is the one read from the port linked to [(d, 0)] (the duplicator's
 *     input).
 *
 * **Duplicator transparency.** [D] agents are *transparent*: reading from
 * either output [(d, 1)] / [(d, 2)] is the same as reading from the input
 * [(d, 0)]. This is what makes the reading well-defined *without* having to
 * reconstruct the encoding's context modification
 * ([LamaGraph.LambdaCalculus.Encode.prepare_Ds_rec]): a shared variable is
 * duplicated into [(d, 1)] / [(d, 2)], and the duplicator's input [(d, 0)] is
 * linked to the *original* context port. So [decode_port] threads the
 * *original* context throughout (never the modified func/arg contexts), and a
 * duplicated variable is read back as the same [Ref n] by redirecting through
 * the [D] to the original context port.
 *
 * **Termination.** [decode_port] is a traversal of the net's link graph, from
 * the output port towards the context ports. It is defined with an explicit
 * *fuel* counter ([decode_port_fuel]) that is decremented at every recursive
 * step, so the function is total by construction: on any input it either
 * returns the read term or runs out of fuel and returns [None]. The public
 * [decode_port] supplies fuel equal to the number of links of the net, which
 * is provably sufficient on [LamaGraph.LambdaCalculus.Encode.encode_ok] nets:
 * the traversal follows a link at every step and never follows the same link
 * twice (the forward relation is acyclic on such nets), so no root-to-context
 * path is longer than the number of links. This acyclicity / finiteness
 * invariant is stated and proved below ([decode_port_fuel_some]).
 *
 * This module sits in the [LambdaCalculus] layer of the
 * {@ docs/design.md} layout: it depends on [LamaGraph.INet],
 * [LamaGraph.LambdaCalculus.Agents], and
 * [LamaGraph.LambdaCalculus.Encode], and is the inverse half of the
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
Require Import LamaGraph.LambdaCalculus.Huet.Terms.

(* [Net] opens [type_scope] (for [/\] and [\/]); [nat_scope] is opened last so
   that [+] and comparisons resolve to their [nat] meanings in term positions. *)
Open Scope type_scope.
Open Scope nat_scope.
Open Scope bool_scope.

(* [mkNet] declares its label-type parameter [A] explicit in [Net]; make it
   implicit here so [mkNet agents links] reads naturally. *)
Arguments mkNet {A} _ _.

(**************************************************************************)
(** ** Port classification *)

(** The four ways a port can be read: a context port (variable reference), an
    abstraction result, an application result, or a duplicator output. *)
Inductive port_class :=
| PC_Ref : nat -> port_class
| PC_Abs : nat -> port_class
| PC_App : nat -> port_class
| PC_Dup : nat -> port_class.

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

Definition link_partner (N : Net lam_agent) (pr : port_ref) : option port_ref :=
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

(** [classify N p ctx] classifies the port [p] for reading, against the
    context [ctx]. Context membership is checked first (a bound-variable port
    is a context port even though it belongs to a present [A] agent); then the
    agent label and port number select the abstraction / application /
    duplicator case. Returns [None] for a port that is neither a context port
    nor a readable result/output port (such a port is never reached by the
    traversal of a well-formed net). *)
Definition classify (N : Net lam_agent) (p : port_ref) (ctx : list port_ref)
    : option port_class :=
  match index_of p ctx with
  | Some n => Some (PC_Ref n)
  | None =>
      match p with
      | (a, 0) => match agent_label lam_agent N a with
                  | Some A => Some (PC_Abs a)
                  | _ => None
                  end
      | (a, 1) => match agent_label lam_agent N a with
                  | Some A => Some (PC_App a)
                  | Some D => Some (PC_Dup a)
                  | _ => None
                  end
      | (d, 2) => match agent_label lam_agent N d with
                  | Some D => Some (PC_Dup d)
                  | _ => None
                  end
      | _ => None
      end
  end.

(**************************************************************************)
(** ** The reading (fuelled, then total) *)

(** [decode_port_fuel f N p ctx] reads the port [p] of [N] against [ctx], with
    [f] units of fuel. Fuel is a *depth budget*: it is consumed only by a
    recursive step (an [A] result port or a [D] output), never by the base case
    (a context port reads as [Ref] for free). Running out of fuel yields
    [None]. This makes the reading total by construction. The reading rules are
    those documented in the module header: a context port reads as [Ref], an
    [A] result port reads as [Abs] / [App] (recursing on the linked body / func
    / arg ports), and a [D] output reads as its input. *)
Fixpoint decode_port_fuel (f : nat) (N : Net lam_agent) (p : port_ref)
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
  | Some (PC_Dup d) =>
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
Lemma decode_port_fuel_compute (f : nat) (N : Net lam_agent) (p : port_ref)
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
    | Some (PC_Dup d) =>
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
      { (* PC_Dup d *)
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
      { (* PC_Dup d *)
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
Definition decode_port (N : Net lam_agent) (p : port_ref) (ctx : list port_ref)
    : lambda :=
  match decode_port_fuel (length (nt_links N)) N p ctx with
  | Some t => t
  | None => Ref 0
  end.

(** [decode N] reads the closed net [N]: the net's unique free port (its
    interface, a singleton for a closed encoded net) is read against the empty
    context. The [Ref 0] fallback covers nets whose interface is not a
    singleton (not a closed encoded net). *)
Definition decode (N : Net lam_agent) : lambda :=
  match interface lam_agent lam_arity N with
  | p :: nil => decode_port N p nil
  | _ => Ref 0
  end.

(**************************************************************************)
(** ** Totality: the forward relation and the acyclicity invariant *)

(** [fwd N p q] is the one-step *forward* relation of the decode traversal:
    reading from the port [p], the next port read is [q]. It mirrors exactly
    the recursive steps of [decode_port_fuel]: an [A] result port steps to the
    port linked to its body / func / arg input port(s), and a [D] output steps
    to the port linked to the duplicator's input. A context port (the [Ref]
    case) has no forward step. *)
Definition fwd (N : Net lam_agent) (p q : port_ref) : Prop :=
  match p with
  | (a, 0) => agent_label lam_agent N a = Some A
              /\ link_partner N (a, 1) = Some q
  | (a, 1) => (agent_label lam_agent N a = Some A
               /\ (link_partner N (a, 0) = Some q
                   \/ link_partner N (a, 2) = Some q))
              \/ (agent_label lam_agent N a = Some D
                  /\ link_partner N (a, 0) = Some q)
  | (a, 2) => agent_label lam_agent N a = Some D
              /\ link_partner N (a, 0) = Some q
  | _ => False
  end.

(** The strict transitive closure of the forward relation: [fwd+ N p q] holds
    when [q] is reached from [p] by one or more forward steps. *)
Inductive fwd_plus (N : Net lam_agent) : port_ref -> port_ref -> Prop :=
| fwp_one : forall p q, fwd N p q -> fwd_plus N p q
| fwp_step : forall p q r, fwd N p q -> fwd_plus N q r -> fwd_plus N p r.

(** The *acyclicity / finiteness invariant* for the decode traversal on [N]:
    the forward relation has no cycle (no port is reached from itself by one
    or more forward steps). On [encode_ok] nets this holds because the (a,d,e)
    net is a tree of [A] agents with transparent [D] leaves — the traversal
    follows a link at every forward step and never follows the same link
    twice, so no forward path can loop. Combined with the finiteness of [N],
    this invariant is what makes the fuel supplied by [decode_port] (the
    number of links) sufficient: see [decode_acyclic_fuel]. *)
Definition decode_acyclic (N : Net lam_agent) : Prop :=
  forall p, ~ fwd_plus N p p.

(** [fwd_actual N ctx p q] is the one-step forward relation of the decode
    traversal *against the context* [ctx]: it is exactly the step taken by
    [decode_port_fuel] when reading [p] against [ctx] (a context port is a base
    case and has no step). Unlike [fwd], it respects the context, so it never
    takes the spurious "upward" steps that [fwd] admits for input ports. *)
Definition fwd_actual (N : Net lam_agent) (ctx : list port_ref)
    (p q : port_ref) : Prop :=
  match classify N p ctx with
  | Some (PC_Abs a) => link_partner N (a, 1) = Some q
  | Some (PC_App a) => link_partner N (a, 0) = Some q
                        \/ link_partner N (a, 2) = Some q
  | Some (PC_Dup d) => link_partner N (d, 0) = Some q
  | _ => False
  end.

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
Lemma link_partner_sound (N : Net lam_agent) (pr q : port_ref) :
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

Lemma link_partner_sound_other (N : Net lam_agent) (pr q : port_ref) :
  link_partner N pr = Some q ->
    exists l, In l (nt_links N) /\
      ((fst l = pr /\ snd l = q) \/ (snd l = pr /\ fst l = q)).
Proof.
  intro H.
  unfold link_partner in H.
  exact (link_partner_rec_sound_other pr (nt_links N) q H).
Qed.

(** A port that is the end of no link has no partner. *)
Lemma link_partner_unused_None (N : Net lam_agent) (pr : port_ref)
    (H : ~ port_used lam_agent N pr) :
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
Lemma link_partner_None_unused (N : Net lam_agent) (pr : port_ref)
    (H : link_partner N pr = None) : ~ port_used lam_agent N pr.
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
Lemma link_partner_find (N : Net lam_agent) (pr q : port_ref) (Hneq : q <> pr)
    (Hlink : exists l, In l (nt_links N) /\ link_end l pr /\ (fst l = q \/ snd l = q))
    (Hinj : port_used_at_most_once N pr) :
  link_partner N pr = Some q.
Proof.
  unfold link_partner.
  exact (link_partner_rec_find pr (nt_links N) q Hneq Hlink Hinj).
Qed.

(**************************************************************************)
(** ** Link characterization of the encoding *)

(** [rel_wf]'s port-injectivity clause implies [port_used_at_most_once]. *)
Lemma rwf_ports_puamo (N : Net lam_agent) (ctx : list port_ref)
    (Hrel : rel_wf N ctx) (pr : port_ref) : port_used_at_most_once N pr.
Proof.
  change (forall l1 l2 : port_ref * port_ref,
         In l1 (nt_links N) -> In l2 (nt_links N)
         -> link_end l1 pr -> link_end l2 pr -> l1 = l2).
  intros l1 l2 Hl1 Hl2 Hl1e Hl2e.
  assert (Hcontra : l1 <> l2 -> False).
  { intros Hne. apply (rwf_ports N ctx Hrel pr l1 l2 Hl1 Hl2 Hne). exact (conj Hl1e Hl2e). }
  destruct (classic (l1 = l2)) as [Heq | Hneq].
  - exact Heq.
  - exfalso. apply Hcontra. exact Hneq.
Qed.

(** [encode_ok] gives [net_ok], whose [nok_rel] gives port-injectivity. *)
Lemma encode_ok_puamo (t : lambda) (ctx : list port_ref) (k : nat)
    (Hfresh : forall pr, In pr ctx -> fst pr < k)
    (Hnodup : NoDup ctx)
    (Hrange : in_range t (length ctx))
    (pr : port_ref) :
  port_used_at_most_once (enc_net (encode_aux t ctx k)) pr.
Proof.
  pose proof (encode_ok_thm t ctx k Hfresh Hnodup Hrange) as Hok.
  unfold encode_ok in Hok. destruct Hok as [Hnetok _].
  destruct Hnetok as [Hrel _ _ _ _ _ _].
  apply (rwf_ports_puamo _ _ Hrel pr).
Qed.

(** The body output of an [Abs] encoding at counter [k] is never the port
    [(k, 1)]: it is either a context port of [(k, 2) :: ctx] (a [Ref] body) or
    a body-agent port whose id is [>= S k] (an [Abs] / [App] body). *)
Lemma enc_out_body_neq_k1 (b : lambda) (ctx : list port_ref) (k : nat)
    (Hfresh : forall pr, In pr ctx -> fst pr < k)
    (Hrange : in_range b (S (length ctx))) :
  enc_out (encode_aux b ((k, 2) :: ctx) (S k)) <> (k, 1).
Proof.
  intro Heq.
  induction b as [i | b2 IHb2 | f1 IHf1 f2 IHf2].
  - (* Ref i: enc_out rb = nth_port ((k,2)::ctx) i *)
    rewrite (enc_out_Ref i ((k, 2) :: ctx) (S k)) in Heq.
    destruct i as [|n'].
    { (* i = 0: nth_port = (k, 2) *)
      simpl in Heq. change ((k, 2) = (k, 1)) in Heq.
      inversion Heq. }
    { (* i = S n': nth_port = nth_port ctx n', a context port of ctx *)
      assert (Hn : n' < length ctx). { change (S n' < S (length ctx)) in Hrange. lia. }
      simpl in Heq.
      assert (Hctx : In (nth_port ctx n') ctx). { exact (nth_port_In ctx n' Hn). }
      assert (Hid : fst (nth_port ctx n') < k). { apply Hfresh. exact Hctx. }
      (* Heq : nth_port ctx n' = (k, 1); substitute into Hid *)
      rewrite Heq in Hid.
      simpl in Hid.
      lia. }
  - (* Abs b2: enc_out rb = (S k, 0) *)
    rewrite (enc_out_Abs b2 ((k, 2) :: ctx) (S k)) in Heq.
    change ((S k, 0) = (k, 1)) in Heq.
    inversion Heq.
  - (* App f1 f2: enc_out rb = (enc_k ra, 1) with enc_k ra >= S k *)
    set (rd := prepare_Ds_rec ((k, 2) :: ctx) 0 f1 f2 (S k)).
    set (rf := encode_aux f1 (ds_ctx_f rd) (ds_k rd)).
    set (ra := encode_aux f2 (ds_ctx_a rd) (enc_k rf)).
    rewrite (enc_out_App f1 f2 ((k, 2) :: ctx) (S k)) in Heq.
    change ((enc_k ra, 1) = (k, 1)) in Heq.
    injection Heq as Hk.
    (* enc_k ra >= enc_k rf >= ds_k rd >= S k > k, so enc_k ra <> k *)
    assert (Hge : S k <= enc_k ra).
    { assert (H1 : S k <= ds_k rd). { apply (ds_k_ge _ _ f1 f2 (S k)). }
      assert (H2 : ds_k rd <= enc_k rf). { apply (enc_k_ge f1 (ds_ctx_f rd) (ds_k rd)). }
      assert (H3 : enc_k rf <= enc_k ra). { apply (enc_k_ge f2 (ds_ctx_a rd) (enc_k rf)). }
      lia. }
    exfalso.
    rewrite Hk in Hge.
    lia.
Qed.

(** Structural facts about the net-assembly helpers, used to trace links
    through the encoding. *)
Lemma add_link_nt_links (N : Net lam_agent) (l : port_ref * port_ref) :
  nt_links (add_link N l) = l :: nt_links N.
Proof. simpl. reflexivity. Qed.

Lemma add_agent_nt_links (N : Net lam_agent) (a : nat) (lbl : lam_agent) :
  nt_links (add_agent N a lbl) = nt_links N.
Proof. simpl. reflexivity. Qed.

Lemma enc_net_mkEncResult (net : Net lam_agent) (out : port_ref) (kk : nat) :
  enc_net (mkEncResult net out kk) = net.
Proof. simpl. reflexivity. Qed.

(** The body link of an [Abs] encoding: the port [(k, 1)] (the [A] agent's body
    input) is linked to the body's output port. *)
Lemma enc_link_Abs_body (b : lambda) (ctx : list port_ref) (k : nat)
    (Hfresh : forall pr, In pr ctx -> fst pr < k)
    (Hnodup : NoDup ctx)
    (Hrange : in_range (Abs b) (length ctx)) :
  link_partner (enc_net (encode_aux (Abs b) ctx k)) (k, 1)
    = Some (enc_out (encode_aux b ((k, 2) :: ctx) (S k))).
Proof.
  set (N := enc_net (encode_aux (Abs b) ctx k)).
  set (rb := encode_aux b ((k, 2) :: ctx) (S k)).
  apply (link_partner_find N (k, 1) (enc_out rb)).
  - (* Hneq : enc_out rb <> (k, 1) *)
    apply (enc_out_body_neq_k1 b ctx k Hfresh).
    change (in_range b (S (length ctx))) in Hrange.
    exact Hrange.
  - (* Hlink : the body link is present in N *)
    exists (mk_link (k, 1) (enc_out rb)).
    split.
    { (* In (mk_link (k, 1) (enc_out rb)) (nt_links N) *)
      change (In (mk_link (k, 1) (enc_out rb))
              (nt_links (enc_net (encode_aux (Abs b) ctx k)))).
      unfold encode_aux.
      destruct (Nat.eqb (use_count b 0) 0) eqn:Huc.
      { simpl. right. left. reflexivity. }
      { simpl. left. reflexivity. } }
    { split.
      { (* link_end (mk_link (k, 1) (enc_out rb)) (k, 1) *)
        unfold link_end. unfold mk_link.
        destruct (PortRefOrder.leb (k, 1) (enc_out rb)) eqn:Hleb.
        { simpl. left. reflexivity. }
        { simpl. right. reflexivity. } }
      { (* the other end is enc_out rb *)
        unfold mk_link.
        destruct (PortRefOrder.leb (k, 1) (enc_out rb)) eqn:Hleb.
        { simpl. right. reflexivity. }
        { simpl. left. reflexivity. } } }
  - (* Hinj : port_used_at_most_once N (k, 1) *)
    apply (encode_ok_puamo (Abs b) ctx k Hfresh Hnodup Hrange).
Qed.

(** If the output port of an encoding is an agent port, its agent id lies
    strictly below the encoding's next-free counter [enc_k]: for [Abs] the
    output is [(k, 0)] and the counter advances past [k]; for [App] the output
    is [(enc_k ra, 1)] and the counter is [S (enc_k ra)]; for [Ref] there is no
    agent at all. *)
Lemma enc_out_agent_lt_enc_k (t : lambda) (ctx : list port_ref) (k : nat) :
  has_agent lam_agent (enc_net (encode_aux t ctx k)) (fst (enc_out (encode_aux t ctx k)))
    -> fst (enc_out (encode_aux t ctx k)) < enc_k (encode_aux t ctx k).
Proof.
  destruct t as [i | body | f a].
  - (* Ref i: enc_net = mkNet nil nil has no agents *)
    simpl.
    intros Hag.
    simpl in Hag.
    exfalso. apply Hag. reflexivity.
  - (* Abs body: enc_out = (k, 0), and k < enc_k by enc_k_Abs_gt *)
    rewrite (enc_out_Abs body ctx k).
    simpl.
    intros Hag.
    apply (enc_k_Abs_gt body ctx k).
  - (* App f a: enc_out = (enc_k ra, 1), enc_k = S (enc_k ra) *)
    rewrite (enc_out_App f a ctx k).
    rewrite (enc_k_App f a ctx k).
    simpl.
    intros Hag.
    lia.
Qed.

(** The func link of an [App] encoding: the port [(enc_k ra, 0)] (the fresh [A]
    agent's func input) is linked to the func's output port. *)
Lemma enc_link_App_func (f a : lambda) (ctx : list port_ref) (k : nat)
    (Hfresh : forall pr, In pr ctx -> fst pr < k)
    (Hnodup : NoDup ctx)
    (Hrange : in_range (App f a) (length ctx)) :
  let rd := prepare_Ds_rec ctx 0 f a k in
  let rf := encode_aux f (ds_ctx_f rd) (ds_k rd) in
  let ra := encode_aux a (ds_ctx_a rd) (enc_k rf) in
  link_partner (enc_net (encode_aux (App f a) ctx k)) (enc_k ra, 0)
    = Some (enc_out rf).
Proof.
  set (rd := prepare_Ds_rec ctx 0 f a k).
  set (rf := encode_aux f (ds_ctx_f rd) (ds_k rd)).
  set (ra := encode_aux a (ds_ctx_a rd) (enc_k rf)).
  set (N := enc_net (encode_aux (App f a) ctx k)).
  apply (link_partner_find N (enc_k ra, 0) (enc_out rf)).
  - (* Hneq: enc_out rf <> (enc_k ra, 0) *)
    assert (Hlen_f : length (ds_ctx_f rd) = length ctx).
    { exact (proj1 (prepare_Ds_len ctx 0 f a k)). }
    assert (Hrange_f : in_range f (length (ds_ctx_f rd))).
    { rewrite Hlen_f.
      change (in_range (App f a) (length ctx)) in Hrange.
      simpl in Hrange. exact (proj1 Hrange). }
    pose proof (enc_out_valid f (ds_ctx_f rd) (ds_k rd) Hrange_f) as Hov.
    destruct (proj1 Hov) as [Hag | Hctx].
    { (* agent port: fst (enc_out rf) < enc_k rf <= enc_k ra *)
      pose proof (enc_out_agent_lt_enc_k f (ds_ctx_f rd) (ds_k rd) Hag) as Hlt.
      assert (Hge : enc_k rf <= enc_k ra).
      { apply (enc_k_ge a (ds_ctx_a rd) (enc_k rf)). }
      assert (Hfst : fst (enc_out rf) < enc_k ra).
      { apply (Nat.lt_le_trans (fst (enc_out rf)) (enc_k rf) (enc_k ra)).
        exact Hlt. exact Hge. }
      intro Heq.
      assert (Hcontra : fst (enc_out rf) = enc_k ra).
      rewrite Heq. simpl. reflexivity.
      rewrite Hcontra in Hfst.
      exfalso. apply (Nat.lt_irrefl (enc_k ra)). exact Hfst. }
    { (* context port: fst (enc_out rf) < ds_k rd <= enc_k ra *)
      pose proof (ds_ctx_f_fresh ctx 0 f a k Hfresh) as Hfresh_ds.
      assert (Hlt : fst (enc_out rf) < ds_k rd).
      { apply Hfresh_ds. exact Hctx. }
      assert (Hge : ds_k rd <= enc_k rf).
      { apply (enc_k_ge f (ds_ctx_f rd) (ds_k rd)). }
      assert (Hge2 : enc_k rf <= enc_k ra).
      { apply (enc_k_ge a (ds_ctx_a rd) (enc_k rf)). }
      assert (Hmid : fst (enc_out rf) < enc_k rf).
      { apply (Nat.lt_le_trans (fst (enc_out rf)) (ds_k rd) (enc_k rf)).
        exact Hlt. exact Hge. }
      assert (Hfst : fst (enc_out rf) < enc_k ra).
      { apply (Nat.lt_le_trans (fst (enc_out rf)) (enc_k rf) (enc_k ra)).
        exact Hmid. exact Hge2. }
      intro Heq.
      assert (Hcontra : fst (enc_out rf) = enc_k ra).
      rewrite Heq. simpl. reflexivity.
      rewrite Hcontra in Hfst.
      exfalso. apply (Nat.lt_irrefl (enc_k ra)). exact Hfst. }
  - (* Hlink: the func link is present in N *)
    exists (mk_link (enc_k ra, 0) (enc_out rf)).
    split.
    { (* In (mk_link (enc_k ra, 0) (enc_out rf)) (nt_links N) *)
      change (In (mk_link (enc_k ra, 0) (enc_out rf))
              (nt_links (enc_net (encode_aux (App f a) ctx k)))).
      unfold encode_aux.
      simpl.
      right. left. reflexivity. }
    { split.
      { (* link_end *)
        unfold link_end. unfold mk_link.
        destruct (PortRefOrder.leb (enc_k ra, 0) (enc_out rf)) eqn:Hleb.
        { simpl. left. reflexivity. }
        { simpl. right. reflexivity. } }
      { (* the other end is enc_out rf *)
        unfold mk_link.
        destruct (PortRefOrder.leb (enc_k ra, 0) (enc_out rf)) eqn:Hleb.
        { simpl. right. reflexivity. }
        { simpl. left. reflexivity. } } }
  - (* Hinj: port_used_at_most_once N (enc_k ra, 0) *)
    apply (encode_ok_puamo (App f a) ctx k Hfresh Hnodup Hrange).
Qed.

(** The arg link of an [App] encoding: the port [(enc_k ra, 2)] (the fresh [A]
    agent's arg input) is linked to the arg's output port. *)
Lemma enc_link_App_arg (f a : lambda) (ctx : list port_ref) (k : nat)
    (Hfresh : forall pr, In pr ctx -> fst pr < k)
    (Hnodup : NoDup ctx)
    (Hrange : in_range (App f a) (length ctx)) :
  let rd := prepare_Ds_rec ctx 0 f a k in
  let rf := encode_aux f (ds_ctx_f rd) (ds_k rd) in
  let ra := encode_aux a (ds_ctx_a rd) (enc_k rf) in
  link_partner (enc_net (encode_aux (App f a) ctx k)) (enc_k ra, 2)
    = Some (enc_out ra).
Proof.
  set (rd := prepare_Ds_rec ctx 0 f a k).
  set (rf := encode_aux f (ds_ctx_f rd) (ds_k rd)).
  set (ra := encode_aux a (ds_ctx_a rd) (enc_k rf)).
  set (N := enc_net (encode_aux (App f a) ctx k)).
  apply (link_partner_find N (enc_k ra, 2) (enc_out ra)).
  - (* Hneq: enc_out ra <> (enc_k ra, 2) *)
    assert (Hlen_a : length (ds_ctx_a rd) = length ctx).
    { exact (proj2 (prepare_Ds_len ctx 0 f a k)). }
    assert (Hrange_a : in_range a (length (ds_ctx_a rd))).
    { rewrite Hlen_a.
      change (in_range (App f a) (length ctx)) in Hrange.
      simpl in Hrange. exact (proj2 Hrange). }
    pose proof (enc_out_valid a (ds_ctx_a rd) (enc_k rf) Hrange_a) as Hov.
    destruct (proj1 Hov) as [Hag | Hctx].
    { (* agent port: fst (enc_out ra) < enc_k ra *)
      pose proof (enc_out_agent_lt_enc_k a (ds_ctx_a rd) (enc_k rf) Hag) as Hlt.
      change (fst (enc_out ra) < enc_k ra) in Hlt.
      intro Heq.
      assert (Hcontra : fst (enc_out ra) = enc_k ra).
      rewrite Heq. simpl. reflexivity.
      rewrite Hcontra in Hlt.
      exfalso. apply (Nat.lt_irrefl (enc_k ra)). exact Hlt. }
    { (* context port: fst (enc_out ra) < ds_k rd <= enc_k ra *)
      pose proof (ds_ctx_a_fresh ctx 0 f a k Hfresh) as Hfresh_ds.
      assert (Hlt : fst (enc_out ra) < ds_k rd).
      { apply Hfresh_ds. exact Hctx. }
      assert (Hge : ds_k rd <= enc_k rf).
      { apply (enc_k_ge f (ds_ctx_f rd) (ds_k rd)). }
      assert (Hge2 : enc_k rf <= enc_k ra).
      { apply (enc_k_ge a (ds_ctx_a rd) (enc_k rf)). }
      assert (Hmid : fst (enc_out ra) < enc_k rf).
      { apply (Nat.lt_le_trans (fst (enc_out ra)) (ds_k rd) (enc_k rf)).
        exact Hlt. exact Hge. }
      assert (Hfst : fst (enc_out ra) < enc_k ra).
      { apply (Nat.lt_le_trans (fst (enc_out ra)) (enc_k rf) (enc_k ra)).
        exact Hmid. exact Hge2. }
      intro Heq.
      assert (Hcontra : fst (enc_out ra) = enc_k ra).
      rewrite Heq. simpl. reflexivity.
      rewrite Hcontra in Hfst.
      exfalso. apply (Nat.lt_irrefl (enc_k ra)). exact Hfst. }
  - (* Hlink: the arg link is present in N *)
    exists (mk_link (enc_k ra, 2) (enc_out ra)).
    split.
    { (* In (mk_link (enc_k ra, 2) (enc_out ra)) (nt_links N) *)
      change (In (mk_link (enc_k ra, 2) (enc_out ra))
              (nt_links (enc_net (encode_aux (App f a) ctx k)))).
      unfold encode_aux.
      simpl.
      left. reflexivity. }
    { split.
      { (* link_end *)
        unfold link_end. unfold mk_link.
        destruct (PortRefOrder.leb (enc_k ra, 2) (enc_out ra)) eqn:Hleb.
        { simpl. left. reflexivity. }
        { simpl. right. reflexivity. } }
      { (* the other end is enc_out ra *)
        unfold mk_link.
        destruct (PortRefOrder.leb (enc_k ra, 2) (enc_out ra)) eqn:Hleb.
        { simpl. right. reflexivity. }
        { simpl. left. reflexivity. } } }
  - (* Hinj: port_used_at_most_once N (enc_k ra, 2) *)
    apply (encode_ok_puamo (App f a) ctx k Hfresh Hnodup Hrange).
Qed.

(** Sub-encoding closure: all agent ids in the func and arg sub-nets of an
    [App] encoding are strictly below the fresh [A] agent's id [enc_k ra].
    This is the key property for the max-element acyclicity argument: the
    traversal from the App output can only reach A-ids below [enc_k ra], so it
    can never return to [enc_k ra] or higher. *)
Lemma app_subencoding_ids_lt (f a : lambda) (ctx : list port_ref) (k : nat)
    (Hfresh : forall pr, In pr ctx -> fst pr < k)
    (Hnodup : NoDup ctx)
    (Hrange : in_range (App f a) (length ctx)) :
  let rd := prepare_Ds_rec ctx 0 f a k in
  let rf := encode_aux f (ds_ctx_f rd) (ds_k rd) in
  let ra := encode_aux a (ds_ctx_a rd) (enc_k rf) in
  (forall a', has_agent lam_agent (enc_net rf) a' -> a' < enc_k ra)
  /\ (forall a', has_agent lam_agent (enc_net ra) a' -> a' < enc_k ra).
Proof.
  set (rd := prepare_Ds_rec ctx 0 f a k).
  set (rf := encode_aux f (ds_ctx_f rd) (ds_k rd)).
  set (ra := encode_aux a (ds_ctx_a rd) (enc_k rf)).
  split.
  - (* func: all agent ids in enc_net rf are < enc_k ra *)
    intros a' Ha'.
    assert (Hlen_f : length (ds_ctx_f rd) = length ctx).
    { exact (proj1 (prepare_Ds_len ctx 0 f a k)). }
    assert (Hrange_f : in_range f (length (ds_ctx_f rd))).
    { rewrite Hlen_f.
      change (in_range (App f a) (length ctx)) in Hrange.
      simpl in Hrange. exact (proj1 Hrange). }
    assert (Hfresh_f : forall pr, In pr (ds_ctx_f rd) -> fst pr < ds_k rd).
    { apply (ds_ctx_f_fresh ctx 0 f a k Hfresh). }
    assert (Hnodup_f : NoDup (ds_ctx_f rd)).
    { apply (ds_ctx_f_nodup ctx 0 f a k Hfresh Hnodup). }
    pose proof (encode_ok_thm f (ds_ctx_f rd) (ds_k rd) Hfresh_f Hnodup_f Hrange_f) as Henc_f.
    unfold encode_ok in Henc_f.
    destruct Henc_f as [Hnetok _].
    destruct Hnetok as [_ _ _ Hids _ _ _].
    assert (Hge : enc_k rf <= enc_k ra).
    { apply (enc_k_ge a (ds_ctx_a rd) (enc_k rf)). }
    assert (Hlt : a' < enc_k rf).
    { apply (proj2 (Hids a' Ha')). }
    apply (Nat.lt_le_trans a' (enc_k rf) (enc_k ra)).
    exact Hlt. exact Hge.
  - (* arg: all agent ids in enc_net ra are < enc_k ra *)
    intros a' Ha'.
    assert (Hlen_a : length (ds_ctx_a rd) = length ctx).
    { exact (proj2 (prepare_Ds_len ctx 0 f a k)). }
    assert (Hrange_a : in_range a (length (ds_ctx_a rd))).
    { rewrite Hlen_a.
      change (in_range (App f a) (length ctx)) in Hrange.
      simpl in Hrange. exact (proj2 Hrange). }
    assert (Hfresh_a0 : forall pr, In pr (ds_ctx_a rd) -> fst pr < ds_k rd).
    { apply (ds_ctx_a_fresh ctx 0 f a k Hfresh). }
    assert (Hge : ds_k rd <= enc_k rf).
    { apply (enc_k_ge f (ds_ctx_f rd) (ds_k rd)). }
    assert (Hfresh_a : forall pr, In pr (ds_ctx_a rd) -> fst pr < enc_k rf).
    { intros pr Hpr.
      apply (Nat.lt_le_trans (fst pr) (ds_k rd) (enc_k rf)).
      exact (Hfresh_a0 pr Hpr). exact Hge. }
    assert (Hnodup_a : NoDup (ds_ctx_a rd)).
    { apply (ds_ctx_a_nodup ctx 0 f a k Hfresh Hnodup). }
    pose proof (encode_ok_thm a (ds_ctx_a rd) (enc_k rf) Hfresh_a Hnodup_a Hrange_a) as Henc_a.
    unfold encode_ok in Henc_a.
    destruct Henc_a as [Hnetok _].
    destruct Hnetok as [_ _ _ Hids _ _ _].
    apply (proj2 (Hids a' Ha')).
Qed.

(** Abs step increases A-id: if the body's output of an [Abs] encoding at
    counter [k] is an agent port, its agent id is strictly above [k]. This is
    the other key property for the max-element acyclicity argument: the
    traversal from an Abs output can only reach A-ids above [k] (or a context
    port, which is terminal). *)
Lemma abs_body_agent_id_gt (b : lambda) (ctx : list port_ref) (k : nat)
    (Hfresh : forall pr, In pr ctx -> fst pr < k)
    (Hnodup : NoDup ctx)
    (Hrange : in_range (Abs b) (length ctx)) :
  has_agent lam_agent (enc_net (encode_aux b ((k, 2) :: ctx) (S k)))
             (fst (enc_out (encode_aux b ((k, 2) :: ctx) (S k))))
    -> fst (enc_out (encode_aux b ((k, 2) :: ctx) (S k))) > k.
Proof.
  set (rb := encode_aux b ((k, 2) :: ctx) (S k)).
  change (has_agent lam_agent (enc_net rb) (fst (enc_out rb))
            -> fst (enc_out rb) > k).
  intros Hag.
  (* encode_ok for the body encoding *)
  assert (Hfresh_b : forall pr, In pr ((k, 2) :: ctx) -> fst pr < S k).
  { intros pr Hpr.
    destruct Hpr as [Heq | Hpr].
    { subst pr. simpl. lia. }
    { assert (Hlt : fst pr < k). { apply Hfresh. exact Hpr. }
      lia. } }
  assert (Hnodup_b : NoDup ((k, 2) :: ctx)).
  { apply NoDup_cons.
    - (* ~ In (k, 2) ctx *)
      intros HIn.
      apply Hfresh in HIn.
      simpl in HIn. lia.
    - exact Hnodup. }
  assert (Hrange_b : in_range b (S (length ctx))).
  { change (in_range (Abs b) (length ctx)) in Hrange.
    simpl in Hrange. exact Hrange. }
  pose proof (encode_ok_thm b ((k, 2) :: ctx) (S k) Hfresh_b Hnodup_b Hrange_b) as Henc_b.
  unfold encode_ok in Henc_b.
  destruct Henc_b as [Hnetok _].
  destruct Hnetok as [_ _ _ Hids _ _ _].
  (* Hids : forall a', has_agent lam_agent (enc_net rb) a' -> S k <= a' < enc_k rb *)
  assert (Hge : S k <= fst (enc_out rb)).
  { apply (proj1 (Hids (fst (enc_out rb)) Hag)). }
  lia.
Qed.

(**************************************************************************)
(** ** Fuel monotonicity *)

(** A reading that succeeds with [f] units of fuel also succeeds with any
    larger budget. The reading is deterministic and fuel is only tested at
    recursive steps, so extra fuel is never harmful. This lets the induction
    hypothesis (stated at the sub-net's own fuel) be lifted to the full net's
    larger fuel in the totality / round-trip proofs. *)
Lemma decode_port_fuel_mono (f g : nat) (N : Net lam_agent) (p : port_ref)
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
        { (* PC_Dup d *)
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
        { (* PC_Dup d *)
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
Lemma decode_port_fuel_stable (f g : nat) (N : Net lam_agent) (p : port_ref)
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
        { (* PC_Dup d *)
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
        { (* PC_Dup d *)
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

(**************************************************************************)
(** ** Classification facts *)

(** A [PC_Ref] classification records exactly the context index. *)
Lemma classify_Ref_facts (N : Net lam_agent) (q : port_ref)
    (ctx' : list port_ref) (n : nat) :
  classify N q ctx' = Some (PC_Ref n) -> index_of q ctx' = Some n.
Proof.
  intros H.
  destruct q as [d nq].
  unfold classify in H.
  destruct (index_of (d, nq) ctx') as [n' | ] eqn:Hio.
  - (* Some n' branch: H : Some (PC_Ref n') = Some (PC_Ref n) *)
    simpl in H.
    injection H as Hnn.
    subst n'.
    reflexivity.
  - (* None branch: H is the agent-label match; the goal is None = Some n *)
    exfalso.
    simpl in H.
    (* Destruct to concrete values: a plain [destruct nq] keeps [S nq']
       (dependent elimination), which leaves the match stuck. *)
    destruct nq as [ | [ | [ | nq'']]].
    { (* nq = 0: H = match agent_label ... with Some A => Some (PC_Abs d) | _ => None end = Some (PC_Ref n) *)
      simpl in H.
      destruct (agent_label lam_agent N d) as [la | ].
      { destruct la.
        simpl in H.
        discriminate H.
        discriminate H.
        discriminate H. }
      { simpl in H. discriminate H. } }
    { (* nq = 1: H = match agent_label ... with Some A => Some (PC_App d) | Some D => Some (PC_Dup d) | _ => None end = Some (PC_Ref n) *)
      simpl in H.
      destruct (agent_label lam_agent N d) as [la | ].
      { destruct la.
        simpl in H.
        discriminate H.
        discriminate H.
        discriminate H. }
      { simpl in H. discriminate H. } }
    { (* nq = 2: H = match agent_label ... with Some D => Some (PC_Dup d) | _ => None end = Some (PC_Ref n) *)
      simpl in H.
      destruct (agent_label lam_agent N d) as [la | ].
      { destruct la.
        simpl in H.
        discriminate H.
        discriminate H.
        discriminate H. }
      { simpl in H. discriminate H. } }
    { (* nq >= 3: H = None = Some (PC_Ref n) *)
      simpl in H.
      discriminate H. }
Qed.

Lemma index_classify_ref (N : Net lam_agent) (q : port_ref)
    (ctx' : list port_ref) (n : nat) :
  index_of q ctx' = Some n -> classify N q ctx' = Some (PC_Ref n).
Proof.
  intros Hio.
  unfold classify.
  rewrite Hio. simpl. reflexivity.
Qed.

(** A [PC_Abs] classification of [q] against [N] pins [q] to [(a, 0)]
    and [a] to an [A] agent of [N]. *)
Lemma classify_Abs_facts (N : Net lam_agent) (q : port_ref) (ctx' : list port_ref) (a : nat)
    (H : classify N q ctx' = Some (PC_Abs a)) :
  q = (a, 0) /\ agent_label lam_agent N a = Some A.
Proof.
  unfold classify in H.
  destruct (index_of q ctx') as [n | ] eqn:Hio.
  { simpl in H. discriminate H. }
  { destruct q as [a' p'].
    simpl in H.
    destruct p' as [ | [ | [ | p''']]].
    { (* p' = 0: H = match agent_label ... with Some A => Some (PC_Abs a') | _ => None end = Some (PC_Abs a) *)
      simpl in H.
      destruct (agent_label lam_agent N a') as [la | ] eqn:Hlab.
      { destruct la.
        - simpl in H.
          injection H as Hnn. subst a'.
          split.
          { reflexivity. }
          { exact Hlab. }
        - simpl in H. discriminate H.
        - simpl in H. discriminate H. }
      { simpl in H. discriminate H. } }
    { (* p' = 1: arms are PC_App / PC_Dup / None, never PC_Abs *)
      simpl in H.
      destruct (agent_label lam_agent N a') as [la | ].
      { destruct la.
        - simpl in H. discriminate H.
        - simpl in H. discriminate H.
        - simpl in H. discriminate H. }
      { simpl in H. discriminate H. } }
    { (* p' = 2: arms are PC_Dup / None, never PC_Abs *)
      simpl in H.
      destruct (agent_label lam_agent N a') as [la | ].
      { destruct la.
        - simpl in H. discriminate H.
        - simpl in H. discriminate H.
        - simpl in H. discriminate H. }
      { simpl in H. discriminate H. } }
    { (* p' > 2: H = None = Some (PC_Abs a) *)
      simpl in H. discriminate H. } }
Qed.

(** A [PC_App] classification of [q] against [N] pins [q] to [(a, 1)]
    and [a] to an [A] agent of [N]. *)
Lemma classify_App_facts (N : Net lam_agent) (q : port_ref) (ctx' : list port_ref) (a : nat)
    (H : classify N q ctx' = Some (PC_App a)) :
  q = (a, 1) /\ agent_label lam_agent N a = Some A.
Proof.
  unfold classify in H.
  destruct (index_of q ctx') as [n | ] eqn:Hio.
  { simpl in H. discriminate H. }
  { destruct q as [a' p'].
    simpl in H.
    destruct p' as [ | [ | [ | p''']]].
    { (* p' = 0: arms are PC_Abs / None, never PC_App *)
      simpl in H.
      destruct (agent_label lam_agent N a') as [la | ].
      { destruct la.
        - simpl in H. discriminate H.
        - simpl in H. discriminate H.
        - simpl in H. discriminate H. }
      { simpl in H. discriminate H. } }
    { (* p' = 1: H = match agent_label ... with Some A => Some (PC_App a') | Some D => Some (PC_Dup a') | _ => None end = Some (PC_App a) *)
      simpl in H.
      destruct (agent_label lam_agent N a') as [la | ] eqn:Hlab.
      { destruct la.
        - simpl in H.
          injection H as Hnn. subst a'.
          split.
          { reflexivity. }
          { exact Hlab. }
        - simpl in H. discriminate H.
        - simpl in H. discriminate H. }
      { simpl in H. discriminate H. } }
    { (* p' = 2: arms are PC_Dup / None, never PC_App *)
      simpl in H.
      destruct (agent_label lam_agent N a') as [la | ].
      { destruct la.
        - simpl in H. discriminate H.
        - simpl in H. discriminate H.
        - simpl in H. discriminate H. }
      { simpl in H. discriminate H. } }
    { (* p' > 2: H = None = Some (PC_App a) *)
      simpl in H. discriminate H. } }
Qed.

(** A [PC_Dup] classification of [q] against [N] pins [q] to [(d, 1)]
    or [(d, 2)] and [d] to a [D] agent of [N]. *)
Lemma classify_Dup_facts (N : Net lam_agent) (q : port_ref) (ctx' : list port_ref) (d : nat)
    (H : classify N q ctx' = Some (PC_Dup d)) :
  (q = (d, 1) \/ q = (d, 2)) /\ agent_label lam_agent N d = Some D.
Proof.
  unfold classify in H.
  destruct (index_of q ctx') as [n | ] eqn:Hio.
  { simpl in H. discriminate H. }
  { destruct q as [a' p'].
    simpl in H.
    destruct p' as [ | [ | [ | p''']]].
    { (* p' = 0: arms are PC_Abs / None, never PC_Dup *)
      simpl in H.
      destruct (agent_label lam_agent N a') as [la | ].
      { destruct la.
        - simpl in H. discriminate H.
        - simpl in H. discriminate H.
        - simpl in H. discriminate H. }
      { simpl in H. discriminate H. } }
    { (* p' = 1: H = match agent_label ... with Some A => Some (PC_App a') | Some D => Some (PC_Dup a') | _ => None end = Some (PC_Dup d) *)
      simpl in H.
      destruct (agent_label lam_agent N a') as [la | ] eqn:Hlab.
      { destruct la.
        - simpl in H. discriminate H.
        - simpl in H.
          injection H as Hnn. subst a'.
          split.
          { left. reflexivity. }
          { exact Hlab. }
        - simpl in H. discriminate H. }
      { simpl in H. discriminate H. } }
    { (* p' = 2: H = match agent_label ... with Some D => Some (PC_Dup a') | _ => None end = Some (PC_Dup d) *)
      simpl in H.
      destruct (agent_label lam_agent N a') as [la | ] eqn:Hlab.
      { destruct la.
        - simpl in H. discriminate H.
        - simpl in H.
          injection H as Hnn. subst a'.
          split.
          { right. reflexivity. }
          { exact Hlab. }
        - simpl in H. discriminate H. }
      { simpl in H. discriminate H. } }
    { (* p' > 2: H = None = Some (PC_Dup d) *)
      simpl in H. discriminate H. } }
Qed.

(**************************************************************************)
(** ** Locality: reading a sub-encoding inside the full encoding *)

(** When an [Abs] is encoded, the body is encoded on its own (counter [S k],
    context [(k, 2) :: ctx]) and then wrapped: a fresh [A] agent [k] is added
    with its body input [(k, 1)] linked to the body's output, and — when the
    bound variable is unused — an [E] eraser absorbs [(k, 2)]. Reading a body
    port inside the full net therefore behaves exactly as reading it in the
    body net alone: the only new link touches [(k, 1)], which the traversal
    never follows from a body port. The lemmas below establish this for the
    [Abs] case; the [App] case is analogous (with the [D]-transparency
    adjustment). *)

Section AbsLocality.
Variables (b : lambda) (ctx : list port_ref) (k : nat).
Hypotheses Hfresh : forall pr, In pr ctx -> fst pr < k.
Hypotheses Hnodup : NoDup ctx.
Hypotheses Hrange : in_range (Abs b) (length ctx).

Definition rb := encode_aux b ((k, 2) :: ctx) (S k).
Definition Nbody := enc_net rb.
Definition Nfull := enc_net (encode_aux (Abs b) ctx k).

(** The full [Abs] net is the body net wrapped by the fresh [A] agent [k]
    (and, when the bound variable is unused, the [E] eraser [enc_k rb]):
    stated definitionally, so that the [add_agent]/[add_link] label lemmas
    apply directly. *)
Lemma abs_net_shape :
  enc_net (encode_aux (Abs b) ctx k) =
    if Nat.eqb (use_count b 0) 0 then
      add_link (add_agent (add_link (add_agent (enc_net rb) k A) (mk_link (k, 1) (enc_out rb))) (enc_k rb) E) (mk_link (k, 2) ((enc_k rb), 0))
    else
      add_link (add_agent (enc_net rb) k A) (mk_link (k, 1) (enc_out rb)).
Proof.
  destruct (Nat.eqb (use_count b 0) 0) eqn:H.
  - simpl. rewrite H. simpl. reflexivity.
  - simpl. rewrite H. simpl. reflexivity.
Qed.

(** Agent labels of the full [Abs] net: only [k] (label [A]) and, when the
    bound variable is unused, [enc_k rb] (label [E]) are new; every other id
    keeps its body label. *)
Lemma abs_agent_label (a : nat) :
  agent_label lam_agent Nfull a =
    if Nat.eqb a k then Some A
    else if Nat.eqb (use_count b 0) 0 then
           if Nat.eqb a (enc_k rb) then Some E
           else agent_label lam_agent Nbody a
         else agent_label lam_agent Nbody a.
Proof.
  (* The body is encoded at base [S k] and the counter never decreases, so
     [k] is strictly below [enc_k rb]; in particular the two ids differ. *)
  assert (Hge : S k <= enc_k rb).
  { apply (enc_k_ge b ((k, 2) :: ctx) (S k)). }
  assert (Hneq : Nat.eqb k (enc_k rb) = false).
  { apply Nat.eqb_neq.
    intro H.
    rewrite H in Hge.
    lia. }
  unfold Nfull.
  rewrite abs_net_shape.
  destruct (Nat.eqb (use_count b 0) 0) eqn:Huc.
  - (* eraser present: Nfull = net4 *)
    destruct (Nat.eqb a k) eqn:Hak.
    { (* a = k *)
      apply (Nat.eqb_eq a k) in Hak.
      subst a.
      rewrite (add_link_agent_label _ _ k).
      assert (Hstep : agent_label lam_agent (add_agent (add_link (add_agent (enc_net rb) k A) (mk_link (k, 1) (enc_out rb))) (enc_k rb) E) k = agent_label lam_agent (add_link (add_agent (enc_net rb) k A) (mk_link (k, 1) (enc_out rb))) k).
      { apply (add_agent_other_label _ k (enc_k rb) E). exact Hneq. }
      rewrite Hstep.
      rewrite (add_link_agent_label _ _ k).
      rewrite (add_agent_label _ k A).
      simpl.
      reflexivity. }
    { (* a <> k *)
      destruct (Nat.eqb a (enc_k rb)) eqn:Harb.
      { (* a = enc_k rb *)
        apply (Nat.eqb_eq a (enc_k rb)) in Harb.
        subst a.
        rewrite (add_link_agent_label _ _ (enc_k rb)).
        rewrite (add_agent_label _ (enc_k rb) E).
        simpl.
        reflexivity. }
      { (* a <> enc_k rb *)
        rewrite (add_link_agent_label _ _ a).
        assert (Hstep1 : agent_label lam_agent (add_agent (add_link (add_agent (enc_net rb) k A) (mk_link (k, 1) (enc_out rb))) (enc_k rb) E) a = agent_label lam_agent (add_link (add_agent (enc_net rb) k A) (mk_link (k, 1) (enc_out rb))) a).
        { apply (add_agent_other_label _ a (enc_k rb) E). exact Harb. }
        rewrite Hstep1.
        rewrite (add_link_agent_label _ _ a).
        assert (Hstep2 : agent_label lam_agent (add_agent (enc_net rb) k A) a = agent_label lam_agent (enc_net rb) a).
        { apply (add_agent_other_label _ a k A). exact Hak. }
        rewrite Hstep2.
        simpl.
        reflexivity. } }
  - (* no eraser: Nfull = net2 *)
    destruct (Nat.eqb a k) eqn:Hak.
    { (* a = k *)
      apply (Nat.eqb_eq a k) in Hak.
      subst a.
      rewrite (add_link_agent_label _ _ k).
      rewrite (add_agent_label _ k A).
      simpl.
      reflexivity. }
    { (* a <> k *)
      rewrite (add_link_agent_label _ _ a).
      assert (Hstep : agent_label lam_agent (add_agent (enc_net rb) k A) a = agent_label lam_agent (enc_net rb) a).
      { apply (add_agent_other_label _ a k A). exact Hak. }
      rewrite Hstep.
      simpl.
      reflexivity. }
Qed.

(**************************************************************************)
(** ** Facts about the body and full encodings *)

(** The body encoding satisfies [net_ok] against the body context
    [(k, 2) :: ctx], with counter range [[S k .. enc_k rb]]. *)
Lemma abs_body_netok :
  net_ok Nbody ((k, 2) :: ctx) (enc_out rb) (S k) (enc_k rb).
Proof.
  assert (Hfresh_b : forall pr, In pr ((k, 2) :: ctx) -> fst pr < S k).
  { intros pr Hpr.
    destruct Hpr as [Heq | Hpr].
    { subst pr. simpl. lia. }
    { apply Hfresh in Hpr. lia. } }
  assert (Hnodup_b : NoDup ((k, 2) :: ctx)).
  { apply NoDup_cons.
    { intros HIn. apply Hfresh in HIn. simpl in HIn. lia. }
    { exact Hnodup. } }
  assert (Hrange_b : in_range b (S (length ctx))).
  { change (in_range (Abs b) (length ctx)) in Hrange.
    simpl in Hrange. exact Hrange. }
  pose proof (encode_ok_thm b ((k, 2) :: ctx) (S k) Hfresh_b Hnodup_b Hrange_b)
    as Henc.
  unfold encode_ok in Henc.
  destruct Henc as [Hnetok _].
  exact Hnetok.
Qed.

(** The full [Abs] encoding satisfies [net_ok] against [ctx], with output
    [(k, 0)]. *)
Lemma abs_full_netok :
  net_ok Nfull ctx (k, 0) k (enc_k (encode_aux (Abs b) ctx k)).
Proof.
  pose proof (encode_ok_thm (Abs b) ctx k Hfresh Hnodup Hrange) as Henc.
  unfold encode_ok in Henc.
  destruct Henc as [Hnetok _].
  rewrite (enc_out_Abs b ctx k) in Hnetok.
  exact Hnetok.
Qed.

(** The body net has no agent [k] (its ids start at [S k]) and no agent
    [enc_k rb] (its ids are strictly below [enc_k rb]). *)
Lemma abs_no_agent_k : agent_label lam_agent Nbody k = None.
Proof.
  destruct (agent_label lam_agent Nbody k) as [la | ] eqn:Hlab.
  { (* Some la: k would be a body agent, but body ids start at [S k] *)
    assert (Hag : has_agent lam_agent Nbody k).
    { unfold has_agent.
      rewrite Hlab.
      intro H. discriminate H. }
    destruct (abs_body_netok) as [_ _ _ Hids _ _ _].
    pose proof (Hids k Hag) as Hge.
    lia. }
  { reflexivity. }
Qed.

Lemma abs_no_agent_enc_k : agent_label lam_agent Nbody (enc_k rb) = None.
Proof.
  destruct (agent_label lam_agent Nbody (enc_k rb)) as [la | ] eqn:Hlab.
  { (* Some la: enc_k rb would be a body agent, but body ids are < enc_k rb *)
    assert (Hag : has_agent lam_agent Nbody (enc_k rb)).
    { unfold has_agent.
      rewrite Hlab.
      intro H. discriminate H. }
    destruct (abs_body_netok) as [_ _ _ Hids _ _ _].
    pose proof (Hids (enc_k rb) Hag) as Hge.
    lia. }
  { reflexivity. }
Qed.

(** [(k, p)] with [p <> 2] occurs in no link of the body net: agent [k] is
    not an agent of the body, and [(k, p)] is not a body context port (the
    only body context port with agent id [k] is [(k, 2)]). *)
Lemma abs_kp_not_linked_body (p : nat) (Hp : p <> 2) :
  ~ port_used lam_agent Nbody (k, p).
Proof.
  unfold port_used.
  intros [l [Hl Hend]].
  destruct (abs_body_netok) as [_ _ _ Hids _ Hctxport Hctxport'].
  assert (Hnoagent : ~ has_agent lam_agent Nbody k).
  { intro Hag.
    pose proof (Hids k Hag) as Hge.
    lia. }
  unfold link_end in Hend.
  destruct Hend as [Hend | Hend].
  { (* fst l = (k, p): the first endpoint is (k, p), agent k *)
    destruct l as [x y].
    change (x = (k, p)) in Hend.
    subst x.
    destruct y as [b2 q2].
    pose proof (Hctxport k b2 p q2 Hl Hnoagent) as HIn.
    destruct HIn as [Heq2 | HIn].
    { (* (k, p) = (k, 2): p = 2, excluded *)
      pose proof (f_equal (fun pr : port_ref => snd pr) Heq2) as Hp2.
      simpl in Hp2.
      subst p.
      apply Hp. reflexivity. }
    { pose proof (Hfresh (k, p) HIn) as Hlt. simpl in Hlt. lia. } }
  { (* snd l = (k, p): the second endpoint is (k, p), agent k *)
    destruct l as [x y].
    change (y = (k, p)) in Hend.
    subst y.
    destruct x as [a2 r2].
    pose proof (Hctxport' a2 k r2 p Hl Hnoagent) as HIn.
    destruct HIn as [Heq2 | HIn].
    { (* (k, p) = (k, 2): p = 2, excluded *)
      pose proof (f_equal (fun pr : port_ref => snd pr) Heq2) as Hp2.
      simpl in Hp2.
      subst p.
      apply Hp. reflexivity. }
    { pose proof (Hfresh (k, p) HIn) as Hlt. simpl in Hlt. lia. } }
Qed.

(** The body output is free in the body net; [(k, 0)] is free in the full
    net (it is the full encoding's output). *)
Lemma abs_out_free_body : ~ port_used lam_agent Nbody (enc_out rb).
Proof.
  destruct (abs_body_netok) as [_ _ Hnpu _ _ _ _].
  exact Hnpu.
Qed.

Lemma abs_k0_free_full : ~ port_used lam_agent Nfull (k, 0).
Proof.
  destruct (abs_full_netok) as [_ _ Hnpu _ _ _ _].
  exact Hnpu.
Qed.

(**************************************************************************)
(** ** Classification agreement *)

(** For every port except the two new result ports [(k, 0)] and [(k, 1)],
    the full [Abs] net and the body net classify the port identically: the
    context is the same, and the only new agent labels ([A] at [k], [E] at
    [enc_k rb]) are readable at neither port number except the excluded
    ones. *)
Lemma abs_classify_agrees (q : port_ref) (ctx' : list port_ref)
    (Hq0 : q <> (k, 0)) (Hq1 : q <> (k, 1)) :
  classify Nfull q ctx' = classify Nbody q ctx'.
Proof.
  unfold classify.
  destruct (index_of q ctx') as [n | ] eqn:Hio.
  { (* context port: net-independent *)
    simpl. reflexivity. }
  { (* not a context port: [classify] depends only on the agent label *)
    destruct q as [a p].
    simpl.
    destruct (Nat.eqb a k) eqn:Hak.
    { (* a = k: the [Nfull] label is [A]; the body has no agent [k] *)
      rewrite (abs_agent_label a).
      rewrite Hak.
      simpl.
      assert (Ha : a = k).
      { apply (Nat.eqb_eq a k). exact Hak. }
      subst a.
      rewrite (abs_no_agent_k).
      destruct p as [ | [ | [ | p''']]].
      { (* p = 0: q = (k, 0), excluded *)
        exfalso. apply Hq0. reflexivity. }
      { (* p = 1: q = (k, 1), excluded *)
        exfalso. apply Hq1. reflexivity. }
      { (* p = 2: [A] is not [D], [None] is not [D] *)
        simpl. reflexivity. }
      { (* p > 2: neither net reads the port *)
        simpl. reflexivity. } }
    { (* a <> k *)
      destruct (Nat.eqb (use_count b 0) 0) eqn:Huc.
      { (* eraser present *)
        destruct (Nat.eqb a (enc_k rb)) eqn:Harb.
        { (* a = enc_k rb: the [Nfull] label is [E]; the body has no agent [enc_k rb] *)
          assert (Ha : a = enc_k rb).
          { apply (Nat.eqb_eq a (enc_k rb)). exact Harb. }
          subst a.
          rewrite (abs_agent_label (enc_k rb)).
          rewrite Hak. rewrite Huc.
          rewrite (Nat.eqb_refl (enc_k rb)).
          simpl.
          rewrite (abs_no_agent_enc_k).
          destruct p as [ | [ | [ | p''']]].
          { simpl. reflexivity. }
          { simpl. reflexivity. }
          { simpl. reflexivity. }
          { simpl. reflexivity. } }
        { (* a <> enc_k rb: the [Nfull] label equals the body label *)
          rewrite (abs_agent_label a).
          rewrite Hak. rewrite Huc. rewrite Harb.
          simpl. reflexivity. } }
      { (* no eraser: the [Nfull] label equals the body label *)
        rewrite (abs_agent_label a).
        rewrite Hak. rewrite Huc.
        simpl. reflexivity. } } }
Qed.

(**************************************************************************)
(** ** Locality of the reading *)

(** [index_of p lst = None] when [p] is not in [lst]. *)
Lemma index_of_not_In (p : port_ref) (lst : list port_ref)
    (H : ~ In p lst) : index_of p lst = None.
Proof.
  destruct (index_of p lst) as [n | ] eqn:Hio.
  { exfalso. apply H.
    apply (index_of_some_In p lst n). exact Hio. }
  { reflexivity. }
Qed.

(** Every link of the body net is a link of the full net. *)
Lemma abs_links_incl (l : port_ref * port_ref) :
  In l (nt_links Nbody) -> In l (nt_links Nfull).
Proof.
  intro H.
  unfold Nfull. unfold Nbody.
  rewrite abs_net_shape.
  destruct (Nat.eqb (use_count b 0) 0) eqn:Huc.
  { (* eraser present *)
    simpl. right. right. exact H. }
  { (* no eraser *)
    simpl. right. exact H. }
Qed.

(** A port that ends a link of the full net but of no link of the body is one
    of the four new link ends: [(k, 1)], [enc_out rb], [(k, 2)] and
    [(enc_k rb), 0]. *)
Lemma abs_new_link_ends (pr : port_ref) :
  (exists l, In l (nt_links Nfull) /\ ~ In l (nt_links Nbody) /\ link_end l pr)
    -> pr = (k, 1) \/ pr = enc_out rb \/ pr = (k, 2) \/ pr = (enc_k rb, 0).
Proof.
  intro H.
  destruct H as [l [Hlin [Hnotin Hend]]].
  unfold Nfull in Hlin.
  rewrite abs_net_shape in Hlin.
  destruct (Nat.eqb (use_count b 0) 0) eqn:Huc.
  { (* eraser present: new links (k, 2) - (enc_k rb, 0) and (k, 1) - enc_out rb *)
    simpl in Hlin.
    destruct Hlin as [Hl | Hl].
    { (* l = (k, 2) - (enc_k rb, 0) *)
      subst l.
      unfold link_end in Hend.
      unfold mk_link in Hend.
      destruct (PortRefOrder.leb (k, 2) ((enc_k rb), 0)) eqn:Hleb.
      { simpl in Hend.
        destruct Hend as [Hf | Hs].
        { right. right. left. symmetry. exact Hf. }
        { right. right. right. symmetry. exact Hs. } }
      { simpl in Hend.
        destruct Hend as [Hf | Hs].
        { right. right. right. symmetry. exact Hf. }
        { right. right. left. symmetry. exact Hs. } } }
    { destruct Hl as [Hl | Hl].
      { (* l = (k, 1) - enc_out rb *)
        subst l.
        unfold link_end in Hend.
        unfold mk_link in Hend.
        destruct (PortRefOrder.leb (k, 1) (enc_out rb)) eqn:Hleb.
        { simpl in Hend.
          destruct Hend as [Hf | Hs].
          { left. symmetry. exact Hf. }
          { right. left. symmetry. exact Hs. } }
        { simpl in Hend.
          destruct Hend as [Hf | Hs].
          { right. left. symmetry. exact Hf. }
          { left. symmetry. exact Hs. } } }
      { (* l is a body link *)
        exfalso. apply Hnotin.
        simpl in Hl. exact Hl. } } }
  { (* no eraser: new link (k, 1) - enc_out rb *)
    simpl in Hlin.
    destruct Hlin as [Hl | Hl].
    { (* l = (k, 1) - enc_out rb *)
      subst l.
      unfold link_end in Hend.
      unfold mk_link in Hend.
      destruct (PortRefOrder.leb (k, 1) (enc_out rb)) eqn:Hleb.
      { simpl in Hend.
        destruct Hend as [Hf | Hs].
        { left. symmetry. exact Hf. }
        { right. left. symmetry. exact Hs. } }
      { simpl in Hend.
        destruct Hend as [Hf | Hs].
        { right. left. symmetry. exact Hf. }
        { left. symmetry. exact Hs. } } }
    { (* l is a body link *)
      exfalso. apply Hnotin.
      simpl in Hl. exact Hl. } }
Qed.

(** The body output is linked to [(k, 1)] in the full net. *)
Lemma abs_out_linked_k1 : link_partner Nfull (enc_out rb) = Some (k, 1).
Proof.
  apply (link_partner_find Nfull (enc_out rb) (k, 1)).
  - (* (k, 1) <> enc_out rb *)
    intro H.
    apply (enc_out_body_neq_k1 b ctx k Hfresh).
    { change (in_range b (S (length ctx))) in Hrange.
      exact Hrange. }
    { symmetry. exact H. }
  - (* the link (k, 1) - enc_out rb is present in Nfull *)
    exists (mk_link (k, 1) (enc_out rb)).
    split.
    { unfold Nfull.
      rewrite abs_net_shape.
      destruct (Nat.eqb (use_count b 0) 0) eqn:Huc.
      { simpl. right. left. reflexivity. }
      { simpl. left. reflexivity. } }
    { split.
      { (* link_end (mk_link (k, 1) (enc_out rb)) (enc_out rb) *)
        unfold link_end. unfold mk_link.
        destruct (PortRefOrder.leb (k, 1) (enc_out rb)) eqn:Hleb.
        { simpl. right. reflexivity. }
        { simpl. left. reflexivity. } }
      { (* the other end is (k, 1) *)
        unfold mk_link.
        destruct (PortRefOrder.leb (k, 1) (enc_out rb)) eqn:Hleb.
        { simpl. left. reflexivity. }
        { simpl. right. reflexivity. } } }
  - (* port-injectivity in Nfull *)
    destruct (abs_full_netok) as [Hrel _ _ _ _ _ _].
    apply (rwf_ports_puamo Nfull ctx Hrel (enc_out rb)).
Qed.

(** A port that is free in the body net and is none of the four new link ends
    is free in the full net. *)
Lemma abs_free_lift (pr : port_ref)
    (Hfree : ~ port_used lam_agent Nbody pr)
    (Hk1 : pr <> (k, 1)) (Heo : pr <> enc_out rb)
    (Hk2 : pr <> (k, 2)) (Herb : pr <> (enc_k rb, 0)) :
  ~ port_used lam_agent Nfull pr.
Proof.
  unfold port_used.
  intros [l [Hl Hend]].
  assert (Hcase : In l (nt_links Nbody) \/ ~ In l (nt_links Nbody)).
  { exact (classic (In l (nt_links Nbody))). }
  destruct Hcase as [Hin | Hnotin].
  { (* l is a body link: contradicts freeness in the body *)
    exfalso. apply Hfree.
    exists l. split; [exact Hin | exact Hend]. }
  { (* l is a new link of the full net *)
    assert (Hnew : exists l', In l' (nt_links Nfull)
                  /\ ~ In l' (nt_links Nbody)
                  /\ link_end l' pr).
    { exists l. split; [exact Hl | split; [exact Hnotin | exact Hend]]. }
    apply (abs_new_link_ends pr) in Hnew.
    destruct Hnew as [H | [H | [H | H]]].
    { exfalso. apply Hk1. exact H. }
    { exfalso. apply Heo. exact H. }
    { exfalso. apply Hk2. exact H. }
    { exfalso. apply Herb. exact H. } }
Qed.

(** A port that is linked in the body net and is none of the four new link
    ends has the same partner in the full net. *)
Lemma abs_partner_lift (pr : port_ref) (q : port_ref)
    (Hlp : link_partner Nbody pr = Some q)
    (Hk1 : pr <> (k, 1)) (Heo : pr <> enc_out rb)
    (Hk2 : pr <> (k, 2)) (Herb : pr <> (enc_k rb, 0)) :
  link_partner Nfull pr = Some q.
Proof.
  apply (link_partner_sound_other Nbody pr q) in Hlp.
  destruct Hlp as [l [Hlin Hpair]].
  destruct (abs_body_netok) as [Hrelb _ _ _ _ _ _].
  assert (Hends : fst l <> snd l).
  { apply (rwf_ends Nbody ((k, 2) :: ctx) Hrelb l). exact Hlin. }
  assert (Hneq : q <> pr).
  { intro Hq. subst q.
    destruct Hpair as [Hp | Hp].
    { destruct Hp as [Hf Hs].
      exfalso. apply Hends.
      rewrite Hf. symmetry. exact Hs. }
    { destruct Hp as [Hs Hf].
      exfalso. apply Hends.
      rewrite Hs. exact Hf. } }
  apply (link_partner_find Nfull pr q Hneq).
  { (* the same link witnesses the partnership in Nfull *)
    exists l.
    split.
    { apply (abs_links_incl l). exact Hlin. }
    { destruct Hpair as [Hp | Hp].
      { destruct Hp as [Hf Hs].
        split.
        { left. exact Hf. }
        { right. exact Hs. } }
      { destruct Hp as [Hs Hf].
        split.
        { right. exact Hs. }
        { left. exact Hf. } } } }
  { (* port-injectivity in Nfull *)
    destruct (abs_full_netok) as [Hrelf _ _ _ _ _ _].
    apply (rwf_ports_puamo Nfull ctx Hrelf pr). }
Qed.

(** Locality of the reading: apart from the two new result ports [(k, 0)] and
    [(k, 1)], the full [Abs] net and the body net read identically, for any
    fuel and any context that does not contain [(k, 1)]. The latter keeps the
    [PC_App k] reading (which arises when the body output is followed through
    the new link) dead: it dies on the free port [(k, 0)]. *)
Lemma abs_locality (f : nat) (q : port_ref) (ctx' : list port_ref)
    (Hq0 : q <> (k, 0)) (Hctx' : ~ In (k, 1) ctx') :
  decode_port_fuel f Nfull q ctx' = decode_port_fuel f Nbody q ctx'.
Proof.
  (* The [PC_App k] reading of [(k, 1)] against [Nfull] is [None] for any fuel
     and any context not containing [(k, 1)]: [(k, 1)] classifies as
     [PC_App k] and [(k, 0)] is free in [Nfull]. *)
  assert (Hk1 : forall f' ctx'', ~ In (k, 1) ctx''
            -> decode_port_fuel f' Nfull (k, 1) ctx'' = None).
  { intros f' ctx'' Hnotin.
    assert (Hcl : classify Nfull (k, 1) ctx'' = Some (PC_App k)).
    { unfold classify.
      assert (Hio : index_of (k, 1) ctx'' = None).
      { apply (index_of_not_In (k, 1) ctx''). exact Hnotin. }
      rewrite Hio. simpl.
      rewrite (abs_agent_label k).
      rewrite (Nat.eqb_refl k). simpl. reflexivity. }
    pose proof (decode_port_fuel_compute f' Nfull (k, 1) ctx''
               (Some (PC_App k)) Hcl) as Hcomp.
    destruct f' as [ | f''].
    { simpl in Hcomp. exact Hcomp. }
    { simpl in Hcomp.
      assert (Hlp : link_partner Nfull (k, 0) = None).
      { apply (link_partner_unused_None Nfull (k, 0)).
        exact abs_k0_free_full. }
      rewrite Hlp in Hcomp. simpl in Hcomp. exact Hcomp. } }
  revert q ctx' Hq0 Hctx'.
  induction f as [| f IHf]; intros q ctx' Hq0 Hctx'.
  - (* f = 0 *)
    destruct (port_ref_eqb q (k, 1)) eqn:Hq1.
    { (* q = (k, 1) *)
      apply (port_ref_eqb_true q (k, 1)) in Hq1.
      subst q.
      destruct (index_of (k, 1) ctx') as [n | ] eqn:Hio.
      { (* (k, 1) in ctx': both sides read Ref n *)
        assert (Hcl' : classify Nfull (k, 1) ctx' = Some (PC_Ref n)).
        { apply (index_classify_ref Nfull (k, 1) ctx' n). exact Hio. }
        assert (Hcl : classify Nbody (k, 1) ctx' = Some (PC_Ref n)).
        { apply (index_classify_ref Nbody (k, 1) ctx' n). exact Hio. }
        assert (Hlhs : decode_port_fuel 0 Nfull (k, 1) ctx' = Some (Ref n)).
        { exact (decode_port_fuel_compute 0 Nfull (k, 1) ctx'
                 (Some (PC_Ref n)) Hcl'). }
        assert (Hrhs : decode_port_fuel 0 Nbody (k, 1) ctx' = Some (Ref n)).
        { exact (decode_port_fuel_compute 0 Nbody (k, 1) ctx'
                 (Some (PC_Ref n)) Hcl). }
        rewrite Hlhs. rewrite Hrhs. reflexivity. }
      { (* (k, 1) not in ctx' *)
        assert (Hlhs : decode_port_fuel 0 Nfull (k, 1) ctx' = None).
        { exact (Hk1 0 ctx' Hctx'). }
        assert (Hrhs : decode_port_fuel 0 Nbody (k, 1) ctx' = None).
        { assert (Hcl : classify Nbody (k, 1) ctx' = None).
          { unfold classify. rewrite Hio. simpl.
            rewrite (abs_no_agent_k). simpl. reflexivity. }
          exact (decode_port_fuel_compute 0 Nbody (k, 1) ctx' None Hcl). }
        rewrite Hlhs. rewrite Hrhs. reflexivity. } }
    { (* q <> (k, 1): the classifications agree, and with fuel 0 the reading
         depends on the net only through the classification *)
      assert (Hneq : q <> (k, 1)).
      { apply (port_ref_eqb_false_neq q (k, 1)). exact Hq1. }
      assert (Hag : classify Nfull q ctx' = classify Nbody q ctx').
      { apply (abs_classify_agrees q ctx' Hq0 Hneq). }
      destruct (classify Nbody q ctx') as [pc | ] eqn:Hcl.
      { (* classify Nbody = Some pc: both sides read the same *)
        assert (Hlhs : decode_port_fuel 0 Nfull q ctx' =
                     match pc with
                     | PC_Ref n => Some (Ref n)
                     | PC_Abs a => None
                     | PC_App a => None
                     | PC_Dup d => None
                     end).
        { exact (decode_port_fuel_compute 0 Nfull q ctx' (Some pc) Hag). }
        assert (Hrhs : decode_port_fuel 0 Nbody q ctx' =
                     match pc with
                     | PC_Ref n => Some (Ref n)
                     | PC_Abs a => None
                     | PC_App a => None
                     | PC_Dup d => None
                     end).
        { exact (decode_port_fuel_compute 0 Nbody q ctx' (Some pc) Hcl). }
        rewrite Hlhs. rewrite Hrhs. reflexivity. }
      { (* classify Nbody = None: both sides None *)
        assert (Hlhs : decode_port_fuel 0 Nfull q ctx' = None).
        { exact (decode_port_fuel_compute 0 Nfull q ctx' None Hag). }
        assert (Hrhs : decode_port_fuel 0 Nbody q ctx' = None).
        { exact (decode_port_fuel_compute 0 Nbody q ctx' None Hcl). }
        rewrite Hlhs. rewrite Hrhs. reflexivity. } }
  - (* f = S f *)
    destruct (port_ref_eqb q (k, 1)) eqn:Hq1.
    { (* q = (k, 1) *)
      apply (port_ref_eqb_true q (k, 1)) in Hq1.
      subst q.
      destruct (index_of (k, 1) ctx') as [n | ] eqn:Hio.
      { (* (k, 1) in ctx': both sides read Ref n *)
        assert (Hcl' : classify Nfull (k, 1) ctx' = Some (PC_Ref n)).
        { apply (index_classify_ref Nfull (k, 1) ctx' n). exact Hio. }
        assert (Hcl : classify Nbody (k, 1) ctx' = Some (PC_Ref n)).
        { apply (index_classify_ref Nbody (k, 1) ctx' n). exact Hio. }
        assert (Hlhs : decode_port_fuel (S f) Nfull (k, 1) ctx' = Some (Ref n)).
        { exact (decode_port_fuel_compute (S f) Nfull (k, 1) ctx'
                 (Some (PC_Ref n)) Hcl'). }
        assert (Hrhs : decode_port_fuel (S f) Nbody (k, 1) ctx' = Some (Ref n)).
        { exact (decode_port_fuel_compute (S f) Nbody (k, 1) ctx'
                 (Some (PC_Ref n)) Hcl). }
        rewrite Hlhs. rewrite Hrhs. reflexivity. }
      { (* (k, 1) not in ctx' *)
        assert (Hlhs : decode_port_fuel (S f) Nfull (k, 1) ctx' = None).
        { exact (Hk1 (S f) ctx' Hctx'). }
        assert (Hrhs : decode_port_fuel (S f) Nbody (k, 1) ctx' = None).
        { assert (Hcl : classify Nbody (k, 1) ctx' = None).
          { unfold classify. rewrite Hio. simpl.
            rewrite (abs_no_agent_k). simpl. reflexivity. }
          exact (decode_port_fuel_compute (S f) Nbody (k, 1) ctx' None Hcl). }
        rewrite Hlhs. rewrite Hrhs. reflexivity. } }
    { (* q <> (k, 1) *)
      assert (Hneq : q <> (k, 1)).
      { apply (port_ref_eqb_false_neq q (k, 1)). exact Hq1. }
      destruct (classify Nbody q ctx') as [pc | ] eqn:Hcl.
      { destruct pc as [n | a | a | d].
        { (* PC_Ref n: both sides read Ref n *)
          assert (Hio : index_of q ctx' = Some n).
          { apply (classify_Ref_facts Nbody q ctx' n). exact Hcl. }
          assert (Hcl' : classify Nfull q ctx' = Some (PC_Ref n)).
          { apply (index_classify_ref Nfull q ctx' n). exact Hio. }
          assert (Hlhs : decode_port_fuel (S f) Nfull q ctx' = Some (Ref n)).
          { exact (decode_port_fuel_compute (S f) Nfull q ctx'
                   (Some (PC_Ref n)) Hcl'). }
          assert (Hrhs : decode_port_fuel (S f) Nbody q ctx' = Some (Ref n)).
          { exact (decode_port_fuel_compute (S f) Nbody q ctx'
                   (Some (PC_Ref n)) Hcl). }
          rewrite Hlhs. rewrite Hrhs. reflexivity. }
        { (* PC_Abs a: q = (a, 0), a an A-agent of the body *)
          destruct (classify_Abs_facts Nbody q ctx' a Hcl) as [Hq Hlab].
          subst q.
          assert (Hak : a <> k).
          { intro H. subst a.
            rewrite (abs_no_agent_k) in Hlab. discriminate Hlab. }
          assert (Hq1' : (a, 0) <> (k, 1)).
          { intro H.
            pose proof (f_equal (fun pr : port_ref => snd pr) H) as Hp.
            simpl in Hp. discriminate Hp. }
          assert (Hcl' : classify Nfull (a, 0) ctx' = Some (PC_Abs a)).
          { rewrite <- Hcl.
            apply (abs_classify_agrees (a, 0) ctx' Hq0 Hq1'). }
          assert (Hlhs : decode_port_fuel (S f) Nfull (a, 0) ctx' =
                       match link_partner Nfull (a, 1) with
                       | None => None
                       | Some pb =>
                           match decode_port_fuel f Nfull pb ((a, 2) :: ctx')
                           with None => None | Some b' => Some (Abs b') end
                       end).
          { exact (decode_port_fuel_compute (S f) Nfull (a, 0) ctx'
                   (Some (PC_Abs a)) Hcl'). }
          assert (Hrhs : decode_port_fuel (S f) Nbody (a, 0) ctx' =
                       match link_partner Nbody (a, 1) with
                       | None => None
                       | Some pb =>
                           match decode_port_fuel f Nbody pb ((a, 2) :: ctx')
                           with None => None | Some b' => Some (Abs b') end
                       end).
          { exact (decode_port_fuel_compute (S f) Nbody (a, 0) ctx'
                   (Some (PC_Abs a)) Hcl). }
          rewrite Hlhs. rewrite Hrhs.
          destruct (link_partner Nbody (a, 1)) as [pb | ] eqn:Hlp.
          { (* (a, 1) linked in the body: the partner is the same in Nfull *)
            assert (Hlp' : link_partner Nfull (a, 1) = Some pb).
            { apply (abs_partner_lift (a, 1) pb Hlp).
              { intro H. apply Hak.
                pose proof (f_equal (fun pr : port_ref => fst pr) H) as Ha.
                simpl in Ha. exact Ha. }
              { intro H.
                exfalso. apply abs_out_free_body.
                apply (link_partner_sound Nbody (a, 1) pb) in Hlp.
                destruct Hlp as [l [Hlin [Hlend Hother]]].
                exists l.
                split; [exact Hlin | ].
                rewrite H in Hlend.
                exact Hlend. }
              { intro H. apply Hak.
                pose proof (f_equal (fun pr : port_ref => fst pr) H) as Ha.
                simpl in Ha. exact Ha. }
              { intro H.
                pose proof (f_equal (fun pr : port_ref => snd pr) H) as Hp.
                simpl in Hp. discriminate Hp. } }
            rewrite Hlp'.
            simpl.
            assert (Hpbk0 : pb <> (k, 0)).
            { intro H. subst pb.
              apply (link_partner_sound Nbody (a, 1) (k, 0)) in Hlp.
              destruct Hlp as [l [Hlin [Hlend Hother]]].
              exfalso.
              assert (Hk0free : ~ port_used lam_agent Nbody (k, 0)).
              { apply (abs_kp_not_linked_body 0).
                intro H. discriminate H. }
              apply Hk0free.
              exists l. split; [exact Hlin | exact Hother]. }
            assert (Hpbctx : ~ In (k, 1) ((a, 2) :: ctx')).
            { intro H.
              destruct H as [Heq | H].
              { apply Hak.
                pose proof (f_equal (fun pr : port_ref => fst pr) Heq) as Ha.
                simpl in Ha. exact Ha. }
              { exact (Hctx' H). } }
            rewrite (IHf pb ((a, 2) :: ctx') Hpbk0 Hpbctx).
            reflexivity. }
          { (* (a, 1) free in the body *)
            destruct (link_partner Nfull (a, 1)) as [pb | ] eqn:Hlp'.
            { (* (a, 1) gained a partner: it must be enc_out rb,
                 partnered with (k, 1) *)
              pose proof Hlp' as Hlp'eq.
              apply (link_partner_sound Nfull (a, 1) pb) in Hlp'.
              destruct Hlp' as [l [Hlin [Hlend Hother]]].
              assert (Hnotbody : ~ In l (nt_links Nbody)).
              { intro H.
                exfalso.
                destruct (abs_body_netok) as [Hrelb _ _ _ _ _ _].
                destruct Hlend as [Hf | Hs].
                { (* fst l = (a, 1): the partner is snd l *)
                  assert (Hqneq : snd l <> (a, 1)).
                  { intro Heq.
                    assert (Hends : fst l <> snd l).
                    { apply (rwf_ends Nbody ((k, 2) :: ctx) Hrelb l).
                      exact H. }
                    rewrite Hf in Hends. rewrite Heq in Hends.
                    exact (Hends eq_refl). }
                  assert (Hlink : exists l', In l' (nt_links Nbody)
                                /\ link_end l' (a, 1)
                                /\ (fst l' = snd l \/ snd l' = snd l)).
                  { exists l.
                    split; [exact H | split].
                    { left. exact Hf. }
                    { right. reflexivity. } }
                  pose proof (link_partner_find Nbody (a, 1) (snd l) Hqneq
                             Hlink
                             (rwf_ports_puamo Nbody ((k, 2) :: ctx)
                                               Hrelb (a, 1))) as Hsome.
                  rewrite Hlp in Hsome. discriminate Hsome. }
                { (* snd l = (a, 1): the partner is fst l *)
                  assert (Hqneq : fst l <> (a, 1)).
                  { intro Heq.
                    assert (Hends : fst l <> snd l).
                    { apply (rwf_ends Nbody ((k, 2) :: ctx) Hrelb l).
                      exact H. }
                    rewrite Hs in Hends. rewrite Heq in Hends.
                    exact (Hends eq_refl). }
                  assert (Hlink : exists l', In l' (nt_links Nbody)
                                /\ link_end l' (a, 1)
                                /\ (fst l' = fst l \/ snd l' = fst l)).
                  { exists l.
                    split; [exact H | split].
                    { right. exact Hs. }
                    { left. reflexivity. } }
                  pose proof (link_partner_find Nbody (a, 1) (fst l) Hqneq
                             Hlink
                             (rwf_ports_puamo Nbody ((k, 2) :: ctx)
                                               Hrelb (a, 1))) as Hsome.
                  rewrite Hlp in Hsome. discriminate Hsome. } }
              assert (Hnew : exists l', In l' (nt_links Nfull)
                            /\ ~ In l' (nt_links Nbody)
                            /\ link_end l' (a, 1)).
              { exists l.
                split; [exact Hlin | split; [exact Hnotbody | exact Hlend]]. }
              apply (abs_new_link_ends (a, 1)) in Hnew.
              destruct Hnew as [H | [H | [H | H]]].
              { (* (a, 1) = (k, 1): a = k, excluded *)
                exfalso. apply Hak.
                pose proof (f_equal (fun pr : port_ref => fst pr) H) as Ha.
                simpl in Ha. exact Ha. }
              { (* (a, 1) = enc_out rb: the partner is (k, 1) *)
                rewrite H in Hlp'eq.
                rewrite abs_out_linked_k1 in Hlp'eq.
                injection Hlp'eq as Hpb. subst pb.
                assert (Hpbctx : ~ In (k, 1) ((a, 2) :: ctx')).
                { intro Hin.
                  destruct Hin as [Heq | Hin].
                  { apply Hak.
                    pose proof (f_equal (fun pr : port_ref => fst pr) Heq)
                      as Ha.
                    simpl in Ha. exact Ha. }
                  { exact (Hctx' Hin). } }
                assert (Hnone : decode_port_fuel f Nfull (k, 1)
                          ((a, 2) :: ctx') = None).
                { exact (Hk1 f ((a, 2) :: ctx') Hpbctx). }
                rewrite Hnone. simpl. reflexivity. }
              { (* (a, 1) = (k, 2): a = k, excluded *)
                exfalso. apply Hak.
                pose proof (f_equal (fun pr : port_ref => fst pr) H) as Ha.
                simpl in Ha. exact Ha. }
              { (* (a, 1) = (enc_k rb, 0): port 1 <> 0 *)
                exfalso.
                pose proof (f_equal (fun pr : port_ref => snd pr) H) as Hp.
                simpl in Hp. discriminate Hp. } }
            { (* no partner in the full net either *)
              simpl. reflexivity. } } }
        { (* PC_App a: q = (a, 1), a an A-agent of the body *)
          destruct (classify_App_facts Nbody q ctx' a Hcl) as [Hq Hlab].
          subst q.
          assert (Hak : a <> k).
          { intro H. subst a.
            rewrite (abs_no_agent_k) in Hlab. discriminate Hlab. }
          assert (Hq0' : (a, 1) <> (k, 0)).
          { intro H.
            pose proof (f_equal (fun pr : port_ref => snd pr) H) as Hp.
            simpl in Hp. discriminate Hp. }
          assert (Hq1' : (a, 1) <> (k, 1)).
          { intro H. apply Hak.
            pose proof (f_equal (fun pr : port_ref => fst pr) H) as Ha.
            simpl in Ha. exact Ha. }
          assert (Hcl' : classify Nfull (a, 1) ctx' = Some (PC_App a)).
          { rewrite <- Hcl.
            apply (abs_classify_agrees (a, 1) ctx' Hq0' Hq1'). }
          assert (Hlhs : decode_port_fuel (S f) Nfull (a, 1) ctx' =
                       match link_partner Nfull (a, 0) with
                       | None => None
                       | Some pf =>
                           match link_partner Nfull (a, 2) with
                           | None => None
                           | Some pa =>
                               match decode_port_fuel f Nfull pf ctx' with
                               | None => None
                               | Some fu =>
                                   match decode_port_fuel f Nfull pa ctx'
                                   with None => None
                                       | Some ar => Some (App fu ar)
                                   end
                               end
                           end
                       end).
          { exact (decode_port_fuel_compute (S f) Nfull (a, 1) ctx'
                   (Some (PC_App a)) Hcl'). }
          assert (Hrhs : decode_port_fuel (S f) Nbody (a, 1) ctx' =
                       match link_partner Nbody (a, 0) with
                       | None => None
                       | Some pf =>
                           match link_partner Nbody (a, 2) with
                           | None => None
                           | Some pa =>
                               match decode_port_fuel f Nbody pf ctx' with
                               | None => None
                               | Some fu =>
                                   match decode_port_fuel f Nbody pa ctx'
                                   with None => None
                                       | Some ar => Some (App fu ar)
                                   end
                               end
                           end
                       end).
          { exact (decode_port_fuel_compute (S f) Nbody (a, 1) ctx'
                   (Some (PC_App a)) Hcl). }
          rewrite Hlhs. rewrite Hrhs.
          destruct (link_partner Nbody (a, 0)) as [pf | ] eqn:Hlpf.
          { (* (a, 0) linked in the body *)
            assert (Hlpf' : link_partner Nfull (a, 0) = Some pf).
            { apply (abs_partner_lift (a, 0) pf Hlpf).
              { intro H.
                pose proof (f_equal (fun pr : port_ref => snd pr) H) as Hp.
                simpl in Hp. discriminate Hp. }
              { intro H.
                exfalso. apply abs_out_free_body.
                apply (link_partner_sound Nbody (a, 0) pf) in Hlpf.
                destruct Hlpf as [l [Hlin [Hlend Hother]]].
                exists l.
                split; [exact Hlin | ].
                rewrite H in Hlend.
                exact Hlend. }
              { intro H. apply Hak.
                pose proof (f_equal (fun pr : port_ref => fst pr) H) as Ha.
                simpl in Ha. exact Ha. }
              { intro H.
                pose proof (f_equal (fun pr : port_ref => fst pr) H) as Ha.
                simpl in Ha. subst a.
                rewrite (abs_no_agent_enc_k) in Hlab. discriminate Hlab. } }
            rewrite Hlpf'.
            simpl.
            destruct (link_partner Nbody (a, 2)) as [pa | ] eqn:Hpap.
            { (* (a, 2) linked in the body: the partner is the same in Nfull *)
              assert (Hpap' : link_partner Nfull (a, 2) = Some pa).
              { apply (abs_partner_lift (a, 2) pa Hpap).
                { intro H.
                  pose proof (f_equal (fun pr : port_ref => snd pr) H) as Hp.
                  simpl in Hp. discriminate Hp. }
                { intro H.
                  exfalso. apply abs_out_free_body.
                  apply (link_partner_sound Nbody (a, 2) pa) in Hpap.
                  destruct Hpap as [l [Hlin [Hlend Hother]]].
                  exists l.
                  split; [exact Hlin | ].
                  rewrite H in Hlend.
                  exact Hlend. }
                { intro H. apply Hak.
                  pose proof (f_equal (fun pr : port_ref => fst pr) H) as Ha.
                  simpl in Ha. exact Ha. }
                { intro H.
                  pose proof (f_equal (fun pr : port_ref => snd pr) H) as Hp.
                  simpl in Hp. discriminate Hp. } }
              rewrite Hpap'.
              simpl.
              assert (Hpfk0 : pf <> (k, 0)).
              { intro H. subst pf.
                apply (link_partner_sound Nbody (a, 0) (k, 0)) in Hlpf.
                destruct Hlpf as [l [Hlin [Hlend Hother]]].
                exfalso.
                assert (Hk0free : ~ port_used lam_agent Nbody (k, 0)).
                { apply (abs_kp_not_linked_body 0).
                  intro H. discriminate H. }
                apply Hk0free.
                exists l. split; [exact Hlin | exact Hother]. }
              assert (Hpak0 : pa <> (k, 0)).
              { intro H. subst pa.
                apply (link_partner_sound Nbody (a, 2) (k, 0)) in Hpap.
                destruct Hpap as [l [Hlin [Hlend Hother]]].
                exfalso.
                assert (Hk0free : ~ port_used lam_agent Nbody (k, 0)).
                { apply (abs_kp_not_linked_body 0).
                  intro H. discriminate H. }
                apply Hk0free.
                exists l. split; [exact Hlin | exact Hother]. }
              rewrite (IHf pf ctx' Hpfk0 Hctx').
              rewrite (IHf pa ctx' Hpak0 Hctx').
              reflexivity. }
            { (* (a, 2) free in the body *)
              destruct (port_ref_eqb (a, 2) (enc_out rb)) eqn:Ha2.
              { (* (a, 2) = enc_out rb: in Nfull it is linked to (k, 1) *)
                apply (port_ref_eqb_true (a, 2) (enc_out rb)) in Ha2.
                rewrite Ha2.
                rewrite abs_out_linked_k1. simpl.
                assert (Hnone : decode_port_fuel f Nfull (k, 1) ctx' = None).
                { exact (Hk1 f ctx' Hctx'). }
                rewrite Hnone.
                destruct (decode_port_fuel f Nfull pf ctx') as [fu | ].
                - reflexivity.
                - reflexivity. }
              { (* (a, 2) <> enc_out rb: no partner in Nfull either *)
                assert (Hfree : ~ port_used lam_agent Nfull (a, 2)).
                { apply (abs_free_lift (a, 2)).
                  { apply (link_partner_None_unused Nbody (a, 2)).
                    exact Hpap. }
                  { intro H.
                    pose proof (f_equal (fun pr : port_ref => snd pr) H)
                      as Hp.
                    simpl in Hp. discriminate Hp. }
                  { apply (port_ref_eqb_false_neq (a, 2) (enc_out rb)).
                    exact Ha2. }
                  { intro H. apply Hak.
                    pose proof (f_equal (fun pr : port_ref => fst pr) H)
                      as Ha.
                    simpl in Ha. exact Ha. }
                  { intro H.
                    pose proof (f_equal (fun pr : port_ref => snd pr) H)
                      as Hp.
                    simpl in Hp. discriminate Hp. } }
                assert (Hlp'' : link_partner Nfull (a, 2) = None).
                { apply (link_partner_unused_None Nfull (a, 2)).
                  exact Hfree. }
                rewrite Hlp''. simpl.
                reflexivity. } } }
          { (* (a, 0) free in the body *)
            destruct (port_ref_eqb (a, 0) (enc_out rb)) eqn:Ha0.
            { (* (a, 0) = enc_out rb: in Nfull it is linked to (k, 1) *)
              apply (port_ref_eqb_true (a, 0) (enc_out rb)) in Ha0.
              rewrite Ha0.
              rewrite abs_out_linked_k1. simpl.
              assert (Hnone : decode_port_fuel f Nfull (k, 1) ctx' = None).
              { exact (Hk1 f ctx' Hctx'). }
              rewrite Hnone. simpl.
              destruct (link_partner Nfull (a, 2)); reflexivity. }
            { (* (a, 0) <> enc_out rb: no partner in Nfull either *)
              assert (Hfree : ~ port_used lam_agent Nfull (a, 0)).
              { apply (abs_free_lift (a, 0)).
                { apply (link_partner_None_unused Nbody (a, 0)).
                  exact Hlpf. }
                { intro H.
                  pose proof (f_equal (fun pr : port_ref => snd pr) H) as Hp.
                  simpl in Hp. discriminate Hp. }
                { apply (port_ref_eqb_false_neq (a, 0) (enc_out rb)).
                  exact Ha0. }
                { intro H. apply Hak.
                  pose proof (f_equal (fun pr : port_ref => fst pr) H) as Ha.
                  simpl in Ha. exact Ha. }
                { intro H.
                  pose proof (f_equal (fun pr : port_ref => fst pr) H) as Ha.
                  simpl in Ha.
                  assert (Hag : has_agent lam_agent Nbody a).
                  { unfold has_agent. rewrite Hlab.
                    intro Hc. discriminate Hc. }
                  destruct (abs_body_netok) as [_ _ _ Hids _ _ _].
                  pose proof (Hids a Hag) as Hbounds.
                  destruct Hbounds as [_ Hlt].
                  rewrite Ha in Hlt.
                  exfalso. apply (Nat.lt_irrefl (enc_k rb)). exact Hlt. } }
              assert (Hlp'' : link_partner Nfull (a, 0) = None).
              { apply (link_partner_unused_None Nfull (a, 0)).
                exact Hfree. }
              rewrite Hlp''. simpl.
              reflexivity. } } }
        { (* PC_Dup d: q = (d, 1) or (d, 2), d a D-agent of the body *)
          destruct (classify_Dup_facts Nbody q ctx' d Hcl) as [Hq Hlab].
          assert (Hdk : d <> k).
          { intro H. subst d.
            rewrite (abs_no_agent_k) in Hlab. discriminate Hlab. }
          destruct Hq as [Hq | Hq].
          { (* q = (d, 1) *)
            subst q.
            assert (Hq0' : (d, 1) <> (k, 0)).
            { intro H.
              pose proof (f_equal (fun pr : port_ref => snd pr) H) as Hp.
              simpl in Hp. discriminate Hp. }
            assert (Hq1' : (d, 1) <> (k, 1)).
            { intro H. apply Hdk.
              pose proof (f_equal (fun pr : port_ref => fst pr) H) as Hd.
              simpl in Hd. exact Hd. }
            assert (Hcl' : classify Nfull (d, 1) ctx' = Some (PC_Dup d)).
            { rewrite <- Hcl.
              apply (abs_classify_agrees (d, 1) ctx' Hq0' Hq1'). }
            assert (Hlhs : decode_port_fuel (S f) Nfull (d, 1) ctx' =
                     match link_partner Nfull (d, 0) with
                     | None => None
                     | Some pd => decode_port_fuel f Nfull pd ctx'
                     end).
            { exact (decode_port_fuel_compute (S f) Nfull (d, 1) ctx'
                     (Some (PC_Dup d)) Hcl'). }
            assert (Hrhs : decode_port_fuel (S f) Nbody (d, 1) ctx' =
                     match link_partner Nbody (d, 0) with
                     | None => None
                     | Some pd => decode_port_fuel f Nbody pd ctx'
                     end).
            { exact (decode_port_fuel_compute (S f) Nbody (d, 1) ctx'
                     (Some (PC_Dup d)) Hcl). }
            rewrite Hlhs. rewrite Hrhs.
            destruct (link_partner Nbody (d, 0)) as [pd | ] eqn:Hlpd.
            { (* (d, 0) linked in the body *)
              assert (Hlpd' : link_partner Nfull (d, 0) = Some pd).
              { apply (abs_partner_lift (d, 0) pd Hlpd).
                { intro H.
                  pose proof (f_equal (fun pr : port_ref => snd pr) H) as Hp.
                  simpl in Hp. discriminate Hp. }
                { intro H.
                  exfalso. apply abs_out_free_body.
                  apply (link_partner_sound Nbody (d, 0) pd) in Hlpd.
                  destruct Hlpd as [l [Hlin [Hlend Hother]]].
                  exists l.
                  split; [exact Hlin | ].
                  rewrite H in Hlend.
                  exact Hlend. }
                { intro H.
                  pose proof (f_equal (fun pr : port_ref => snd pr) H) as Hp.
                  simpl in Hp. discriminate Hp. }
                { intro H.
                  pose proof (f_equal (fun pr : port_ref => fst pr) H) as Hd.
                  simpl in Hd. subst d.
                  rewrite (abs_no_agent_enc_k) in Hlab. discriminate Hlab. } }
              rewrite Hlpd'.
              simpl.
              assert (Hpdk0 : pd <> (k, 0)).
              { intro H. subst pd.
                apply (link_partner_sound Nbody (d, 0) (k, 0)) in Hlpd.
                destruct Hlpd as [l [Hlin [Hlend Hother]]].
                exfalso.
                assert (Hk0free : ~ port_used lam_agent Nbody (k, 0)).
                { apply (abs_kp_not_linked_body 0).
                  intro H. discriminate H. }
                apply Hk0free.
                exists l. split; [exact Hlin | exact Hother]. }
              rewrite (IHf pd ctx' Hpdk0 Hctx').
              reflexivity. }
            { (* (d, 0) free in the body *)
              destruct (port_ref_eqb (d, 0) (enc_out rb)) eqn:Hd0.
              { (* (d, 0) = enc_out rb: in Nfull it is linked to (k, 1) *)
                apply (port_ref_eqb_true (d, 0) (enc_out rb)) in Hd0.
                rewrite Hd0.
                rewrite abs_out_linked_k1. simpl.
                assert (Hnone : decode_port_fuel f Nfull (k, 1) ctx' = None).
                { exact (Hk1 f ctx' Hctx'). }
                rewrite Hnone. simpl.
                reflexivity. }
              { (* (d, 0) <> enc_out rb: no partner in Nfull either *)
                assert (Hfree : ~ port_used lam_agent Nfull (d, 0)).
                { apply (abs_free_lift (d, 0)).
                  { apply (link_partner_None_unused Nbody (d, 0)).
                    exact Hlpd. }
                  { intro H.
                    pose proof (f_equal (fun pr : port_ref => snd pr) H)
                      as Hp.
                    simpl in Hp. discriminate Hp. }
                  { apply (port_ref_eqb_false_neq (d, 0) (enc_out rb)).
                    exact Hd0. }
                  { intro H.
                    pose proof (f_equal (fun pr : port_ref => snd pr) H)
                      as Hp.
                    simpl in Hp. discriminate Hp. }
                  { intro H.
                    pose proof (f_equal (fun pr : port_ref => fst pr) H)
                      as Hd.
                    simpl in Hd. subst d.
                    rewrite (abs_no_agent_enc_k) in Hlab. discriminate Hlab. } }
                assert (Hlp'' : link_partner Nfull (d, 0) = None).
                { apply (link_partner_unused_None Nfull (d, 0)).
                  exact Hfree. }
                rewrite Hlp''. simpl.
                reflexivity. } } }
          { (* q = (d, 2) *)
            subst q.
            assert (Hq0' : (d, 2) <> (k, 0)).
            { intro H.
              pose proof (f_equal (fun pr : port_ref => snd pr) H) as Hp.
              simpl in Hp. discriminate Hp. }
            assert (Hq1' : (d, 2) <> (k, 1)).
            { intro H.
              pose proof (f_equal (fun pr : port_ref => snd pr) H) as Hp.
              simpl in Hp. discriminate Hp. }
            assert (Hcl' : classify Nfull (d, 2) ctx' = Some (PC_Dup d)).
            { rewrite <- Hcl.
              apply (abs_classify_agrees (d, 2) ctx' Hq0' Hq1'). }
            assert (Hlhs : decode_port_fuel (S f) Nfull (d, 2) ctx' =
                     match link_partner Nfull (d, 0) with
                     | None => None
                     | Some pd => decode_port_fuel f Nfull pd ctx'
                     end).
            { exact (decode_port_fuel_compute (S f) Nfull (d, 2) ctx'
                     (Some (PC_Dup d)) Hcl'). }
            assert (Hrhs : decode_port_fuel (S f) Nbody (d, 2) ctx' =
                     match link_partner Nbody (d, 0) with
                     | None => None
                     | Some pd => decode_port_fuel f Nbody pd ctx'
                     end).
            { exact (decode_port_fuel_compute (S f) Nbody (d, 2) ctx'
                     (Some (PC_Dup d)) Hcl). }
            rewrite Hlhs. rewrite Hrhs.
            destruct (link_partner Nbody (d, 0)) as [pd | ] eqn:Hlpd.
            { (* (d, 0) linked in the body *)
              assert (Hlpd' : link_partner Nfull (d, 0) = Some pd).
              { apply (abs_partner_lift (d, 0) pd Hlpd).
                { intro H.
                  pose proof (f_equal (fun pr : port_ref => snd pr) H) as Hp.
                  simpl in Hp. discriminate Hp. }
                { intro H.
                  exfalso. apply abs_out_free_body.
                  apply (link_partner_sound Nbody (d, 0) pd) in Hlpd.
                  destruct Hlpd as [l [Hlin [Hlend Hother]]].
                  exists l.
                  split; [exact Hlin | ].
                  rewrite H in Hlend.
                  exact Hlend. }
                { intro H.
                  pose proof (f_equal (fun pr : port_ref => snd pr) H) as Hp.
                  simpl in Hp. discriminate Hp. }
                { intro H.
                  pose proof (f_equal (fun pr : port_ref => fst pr) H) as Hd.
                  simpl in Hd. subst d.
                  rewrite (abs_no_agent_enc_k) in Hlab. discriminate Hlab. } }
              rewrite Hlpd'.
              simpl.
              assert (Hpdk0 : pd <> (k, 0)).
              { intro H. subst pd.
                apply (link_partner_sound Nbody (d, 0) (k, 0)) in Hlpd.
                destruct Hlpd as [l [Hlin [Hlend Hother]]].
                exfalso.
                assert (Hk0free : ~ port_used lam_agent Nbody (k, 0)).
                { apply (abs_kp_not_linked_body 0).
                  intro H. discriminate H. }
                apply Hk0free.
                exists l. split; [exact Hlin | exact Hother]. }
              rewrite (IHf pd ctx' Hpdk0 Hctx').
              reflexivity. }
            { (* (d, 0) free in the body *)
              destruct (port_ref_eqb (d, 0) (enc_out rb)) eqn:Hd0.
              { (* (d, 0) = enc_out rb: in Nfull it is linked to (k, 1) *)
                apply (port_ref_eqb_true (d, 0) (enc_out rb)) in Hd0.
                rewrite Hd0.
                rewrite abs_out_linked_k1. simpl.
                assert (Hnone : decode_port_fuel f Nfull (k, 1) ctx' = None).
                { exact (Hk1 f ctx' Hctx'). }
                rewrite Hnone. simpl.
                reflexivity. }
              { (* (d, 0) <> enc_out rb: no partner in Nfull either *)
                assert (Hfree : ~ port_used lam_agent Nfull (d, 0)).
                { apply (abs_free_lift (d, 0)).
                  { apply (link_partner_None_unused Nbody (d, 0)).
                    exact Hlpd. }
                  { intro H.
                    pose proof (f_equal (fun pr : port_ref => snd pr) H)
                      as Hp.
                    simpl in Hp. discriminate Hp. }
                  { apply (port_ref_eqb_false_neq (d, 0) (enc_out rb)).
                    exact Hd0. }
                  { intro H.
                    pose proof (f_equal (fun pr : port_ref => snd pr) H)
                      as Hp.
                    simpl in Hp. discriminate Hp. }
                  { intro H.
                    pose proof (f_equal (fun pr : port_ref => fst pr) H)
                      as Hd.
                    simpl in Hd. subst d.
                    rewrite (abs_no_agent_enc_k) in Hlab. discriminate Hlab. } }
                assert (Hlp'' : link_partner Nfull (d, 0) = None).
                { apply (link_partner_unused_None Nfull (d, 0)).
                  exact Hfree. }
                rewrite Hlp''. simpl.
                reflexivity. } } } } }
      { (* None: both sides None *)
        assert (Hag : classify Nfull q ctx' = classify Nbody q ctx').
        { apply (abs_classify_agrees q ctx' Hq0 Hneq). }
        assert (Hrhs : decode_port_fuel (S f) Nbody q ctx' = None).
        { exact (decode_port_fuel_compute (S f) Nbody q ctx' None Hcl). }
        assert (Hlhs : decode_port_fuel (S f) Nfull q ctx' = None).
        { rewrite Hcl in Hag.
          exact (decode_port_fuel_compute (S f) Nfull q ctx' None Hag). }
        rewrite Hlhs. rewrite Hrhs. reflexivity. } }
Qed.

End AbsLocality.

(** [index_of (nth_port ctx0 n) ctx0 = Some n] when [ctx0] has no duplicates
    and [n] is in range: the [n]-th context port is found at index [n]. *)
Lemma index_of_nth_port (ctx0 : list port_ref) (n : nat) (Hnd : NoDup ctx0) (Hn : n < length ctx0) :
  index_of (nth_port ctx0 n) ctx0 = Some n.
Proof.
  revert n Hn.
  induction ctx0 as [|p rest IH]; intros n Hn.
  - exfalso. simpl in Hn. lia.
  - destruct n as [|n'].
    + (* n = 0 *)
      simpl.
      rewrite (port_ref_eqb_refl p).
      simpl.
      reflexivity.
    + (* n = S n' *)
      assert (Hn' : n' < length rest).
      { simpl in Hn. lia. }
      assert (Hnd' : NoDup rest).
      { apply (NoDup_cons_nodup _ _ _ Hnd). }
      assert (Hio : index_of (nth_port rest n') rest = Some n').
      { exact (IH Hnd' n' Hn'). }
      assert (Hneq : p <> nth_port rest n').
      { intro Heq.
        assert (Hin : In (nth_port rest n') rest).
        { apply (index_of_some_In (nth_port rest n') rest n').
          exact Hio. }
        rewrite <- Heq in Hin.
        apply (NoDup_cons_notin _ _ _ Hnd) in Hin.
        exact Hin. }
      simpl.
      assert (Heqb : port_ref_eqb p (nth_port rest n') = false).
      { destruct (port_ref_eqb p (nth_port rest n')) eqn:Heb.
        { apply (port_ref_eqb_true p (nth_port rest n')) in Heb.
          exfalso. apply Hneq. exact Heb. }
        { reflexivity. } }
      rewrite Heqb.
      rewrite Hio.
      simpl.
      reflexivity.
Qed.

(** [In x (l1 ++ l2)] iff [x] is in [l1] or in [l2]. *)
Lemma in_app_split (A : Type) (x : A) (l1 l2 : list A) :
  In x (l1 ++ l2) <-> In x l1 \/ In x l2.
Proof.
  induction l1 as [|ah l1 IH]; intros.
  - simpl. tauto.
  - simpl.
    rewrite IH.
    tauto.
Qed.

(** If the [D] output [(d, 1)] sits at position [i] of the [f]-prepared
    context, then the [D] link [mk_link (d, 0) (nth_port ctx0 i)] is a link of
    the [D]-net: the duplicator for slot [i] fans out the original port
    [nth_port ctx0 i]. Requires the usual freshness of [ctx0] and that [d] is a
    [D] id of the [D]-net. *)
Lemma ds_D_link_pos (ctx0 : list port_ref) (idx : nat) (f0 a0 : lambda) (k0 : nat)
    (Hfresh0 : forall pr, In pr ctx0 -> fst pr < k0)
    (i : nat) (d : nat)
    (Hilen : i < length ctx0)
    (Hd : k0 <= d < ds_k (prepare_Ds_rec ctx0 idx f0 a0 k0))
    (Hi : nth_port (ds_ctx_f (prepare_Ds_rec ctx0 idx f0 a0 k0)) i = (d, 1)) :
  In (mk_link (d, 0) (nth_port ctx0 i))
     (nt_links (ds_net (prepare_Ds_rec ctx0 idx f0 a0 k0))).
Proof.
  revert i d Hilen Hd Hi Hfresh0.
  generalize dependent idx.
  induction ctx0 as [|p rest IH]; intros idx i d Hilen Hd Hi Hfresh0.
  - exfalso. simpl in Hilen. lia.
  - set (r := prepare_Ds_rec rest (S idx) f0 a0 k0).
    destruct i as [|i'].
    + (* i = 0: the head slot, at index [idx] *)
      destruct (Nat.ltb 0 (use_count f0 idx)) eqn:Hf;
        destruct (Nat.ltb 0 (use_count a0 idx)) eqn:Ha.
      { (* shared at head *)
        simpl in Hi. rewrite Hf in Hi. rewrite Ha in Hi. simpl in Hi.
        simpl. rewrite Hf. rewrite Ha. simpl.
        (* Hi : (ds_k r, 1) = (d, 1) *)
        pose proof (f_equal (fun pr : port_ref => fst pr) Hi) as Hfd.
        simpl in Hfd.
        symmetry in Hfd. subst d.
        left. reflexivity. }
      { (* not shared (f unused) *)
        simpl in Hi. rewrite Hf in Hi. rewrite Ha in Hi. simpl in Hi.
        simpl in Hd. rewrite Hf in Hd. rewrite Ha in Hd. simpl in Hd.
        exfalso.
        assert (Hfp : fst p < k0). { apply Hfresh0. left. reflexivity. }
        pose proof (f_equal (fun pr : port_ref => fst pr) Hi) as Hfd.
        simpl in Hfd.
        rewrite Hfd in Hfp.
        lia. }
      { (* not shared (a unused) *)
        simpl in Hi. rewrite Hf in Hi. rewrite Ha in Hi. simpl in Hi.
        simpl in Hd. rewrite Hf in Hd. rewrite Ha in Hd. simpl in Hd.
        exfalso.
        assert (Hfp : fst p < k0). { apply Hfresh0. left. reflexivity. }
        pose proof (f_equal (fun pr : port_ref => fst pr) Hi) as Hfd.
        simpl in Hfd.
        rewrite Hfd in Hfp.
        lia. }
      { (* not shared *)
        simpl in Hi. rewrite Hf in Hi. rewrite Ha in Hi. simpl in Hi.
        simpl in Hd. rewrite Hf in Hd. rewrite Ha in Hd. simpl in Hd.
        exfalso.
        assert (Hfp : fst p < k0). { apply Hfresh0. left. reflexivity. }
        pose proof (f_equal (fun pr : port_ref => fst pr) Hi) as Hfd.
        simpl in Hfd.
        rewrite Hfd in Hfp.
        lia. }
    + (* i = S i': the (i'+1)-th slot, at index [idx + S i'] *)
      assert (Hilen' : i' < length rest). { simpl in Hilen. lia. }
      assert (Hfresh_r : forall pr, In pr rest -> fst pr < k0).
      { intros pr Hpr. apply Hfresh0. right. exact Hpr. }
      destruct (Nat.ltb 0 (use_count f0 idx)) eqn:Hf;
        destruct (Nat.ltb 0 (use_count a0 idx)) eqn:Ha.
      { (* shared at head: tail of ds_ctx_f is ds_ctx_f r *)
        simpl in Hi. rewrite Hf in Hi. rewrite Ha in Hi. simpl in Hi.
        simpl in Hd. rewrite Hf in Hd. rewrite Ha in Hd. simpl in Hd.
        change (S (ds_k (prepare_Ds_rec rest (S idx) f0 a0 k0))) with (S (ds_k r)) in Hd.
        simpl. rewrite Hf. rewrite Ha. simpl.
        (* Hi : nth_port (ds_ctx_f r) i' = (d, 1); Hd : k0 <= d < S (ds_k r) *)
        assert (Hd' : k0 <= d < ds_k r).
        { split.
          { exact (proj1 Hd). }
          { destruct (Nat.eqb d (ds_k r)) eqn:Hdeq.
            { (* d = ds_k r: (d,1) = (ds_k r,1) is the head, not in the tail *)
              apply (Nat.eqb_eq d (ds_k r)) in Hdeq. subst d.
              assert (Hin : In (nth_port (ds_ctx_f r) i') (ds_ctx_f r)).
              { apply (nth_port_In (ds_ctx_f r) i').
                unfold r.
                rewrite (proj1 (prepare_Ds_len rest (S idx) f0 a0 k0)).
                exact Hilen'. }
              apply (ds_ctx_f_elem rest (S idx) f0 a0 k0 (nth_port (ds_ctx_f r) i')) in Hin.
              destruct Hin as [Hc | [d'' [Hd'' Hpr]]].
              { exfalso.
                apply Hfresh_r in Hc.
                unfold r in Hc.
                pose proof (f_equal (fun pr : port_ref => fst pr) Hi) as Hfhi.
                simpl in Hfhi.
                rewrite Hfhi in Hc.
                assert (Hdk : k0 <= ds_k r). { exact (ds_k_ge rest (S idx) f0 a0 k0). }
                lia. }
              { exfalso.
                unfold r in Hpr.
                rewrite Hi in Hpr.
                pose proof (f_equal (fun pr : port_ref => fst pr) Hpr) as Hf2.
                simpl in Hf2.
                unfold r in Hf2.
                rewrite Hf2 in Hd''.
                lia. } }
            { apply (Nat.eqb_neq d (ds_k r)) in Hdeq.
              lia. } } }
        specialize (IH (S idx) i' d Hilen' Hd' Hi Hfresh_r) as Hih.
        right. exact Hih. }
      { (* not shared at head *)
        simpl in Hi. rewrite Hf in Hi. rewrite Ha in Hi. simpl in Hi.
        simpl in Hd. rewrite Hf in Hd. rewrite Ha in Hd. simpl in Hd.
        simpl. rewrite Hf. rewrite Ha. simpl.
        specialize (IH (S idx) i' d Hilen' Hd Hi Hfresh_r) as Hih.
        exact Hih. }
      { (* not shared at head *)
        simpl in Hi. rewrite Hf in Hi. rewrite Ha in Hi. simpl in Hi.
        simpl in Hd. rewrite Hf in Hd. rewrite Ha in Hd. simpl in Hd.
        simpl. rewrite Hf. rewrite Ha. simpl.
        specialize (IH (S idx) i' d Hilen' Hd Hi Hfresh_r) as Hih.
        exact Hih. }
      { (* not shared at head *)
        simpl in Hi. rewrite Hf in Hi. rewrite Ha in Hi. simpl in Hi.
        simpl in Hd. rewrite Hf in Hd. rewrite Ha in Hd. simpl in Hd.
        simpl. rewrite Hf. rewrite Ha. simpl.
        specialize (IH (S idx) i' d Hilen' Hd Hi Hfresh_r) as Hih.
        exact Hih. }
Qed.

(** [index_of] over an append: when [p] occurs in the first list, its index in
    the append is its index in the first list (the second list is never
    consulted, so the result is independent of [l2]). *)
Lemma index_of_app_head (p : port_ref) (l1 l2 : list port_ref) (H : In p l1) :
  index_of p (l1 ++ l2) = index_of p l1.
Proof.
  induction l1 as [|h rest IH]; intros.
  - inversion H.
  - simpl.
    destruct (port_ref_eqb h p) eqn:Hb.
    { reflexivity. }
    { destruct H as [Hhead | Hrest].
      { subst p.
        rewrite (port_ref_eqb_refl h) in Hb.
        discriminate Hb. }
      { specialize (IH Hrest).
        rewrite IH.
        reflexivity. } }
Qed.

(** [index_of] over an append: when [p] is absent from the first list, its
    index in the append is its index in the second list, shifted by the length
    of the first list. *)
Lemma index_of_app_tail (p : port_ref) (l1 l2 : list port_ref) (H : ~ In p l1) :
  index_of p (l1 ++ l2) =
    match index_of p l2 with
    | Some n => Some (length l1 + n)
    | None => None
    end.
Proof.
  induction l1 as [|h rest IH]; intros.
  - simpl.
    destruct (index_of p l2) eqn:Hio; simpl; reflexivity.
  - simpl.
    destruct (port_ref_eqb h p) eqn:Hb.
    { apply (port_ref_eqb_true h p) in Hb.
      exfalso. apply H. subst p. left. reflexivity. }
    { assert (Hnrest : ~ In p rest).
      { intro Heq. apply H. right. exact Heq. }
      specialize (IH Hnrest).
      rewrite IH.
      destruct (index_of p l2) eqn:Hio; simpl; reflexivity. }
Qed.

(**************************************************************************)
(** ** App locality (for the App case) *)

Section AppLocality.
Variables (f a : lambda) (ctx : list port_ref) (k : nat).
Hypotheses Hfresh : forall pr, In pr ctx -> fst pr < k.
Hypotheses Hnodup : NoDup ctx.
Hypotheses Hrange : in_range (App f a) (length ctx).

Definition rd := prepare_Ds_rec ctx 0 f a k.
Definition rf := encode_aux f (ds_ctx_f rd) (ds_k rd).
Definition ra := encode_aux a (ds_ctx_a rd) (enc_k rf).
Definition Nf := enc_net rf.
Definition Na := enc_net ra.
Definition Napp := enc_net (encode_aux (App f a) ctx k).

(** Every agent of the [D]-net is a [D] whose id lies in the counter range
    [[k .. ds_k)): the [D]-net is built solely from the duplicators that
    [prepare_Ds_rec] installs, each stamped with the current tail counter.
    Stated generally (over [ctx0]/[idx]) so the induction on [ctx0] can
    advance [idx] in the step case. *)
Lemma app_D_id_bound (ctx0 : list port_ref) (idx : nat) (f0 a0 : lambda) (k0 : nat) (a' : nat) :
  has_agent lam_agent (ds_net (prepare_Ds_rec ctx0 idx f0 a0 k0)) a'
    -> k0 <= a' < ds_k (prepare_Ds_rec ctx0 idx f0 a0 k0).
Proof.
  revert a'.
  generalize dependent idx.
  induction ctx0 as [|p rest IH]; intros idx a' Hag.
  - simpl in Hag.
    unfold has_agent in Hag.
    simpl in Hag.
    exfalso. apply Hag. reflexivity.
  - set (dn := ds_net (prepare_Ds_rec rest (S idx) f0 a0 k0)).
    set (dk := ds_k (prepare_Ds_rec rest (S idx) f0 a0 k0)).
    set (net_d := mkNet ((dk, D) :: nil) (mk_link (dk, 0) p :: nil)).
    simpl in Hag.
    change (k0 <= a' < ds_k
      (if Nat.ltb 0 (use_count f0 idx) && Nat.ltb 0 (use_count a0 idx)
       then {| ds_net := join net_d dn;
              ds_ctx_f := (dk, 1) :: ds_ctx_f (prepare_Ds_rec rest (S idx) f0 a0 k0);
              ds_ctx_a := (dk, 2) :: ds_ctx_a (prepare_Ds_rec rest (S idx) f0 a0 k0);
              ds_k := S dk |}
       else {| ds_net := dn;
              ds_ctx_f := p :: ds_ctx_f (prepare_Ds_rec rest (S idx) f0 a0 k0);
              ds_ctx_a := p :: ds_ctx_a (prepare_Ds_rec rest (S idx) f0 a0 k0);
              ds_k := dk |})).
    destruct (Nat.ltb 0 (use_count f0 idx) && Nat.ltb 0 (use_count a0 idx)) eqn:Hboth.
    + (* both used: ds_net = join net_d dn, ds_k = S dk *)
      cbn.
      change (k0 <= a' < S dk).
      cbn in Hag.
      unfold has_agent in Hag.
      destruct (Nat.eqb a' dk) eqn:Hdeq.
      { (* a' = dk: the new D agent *)
        apply (Nat.eqb_eq a' dk) in Hdeq.
        subst a'.
        split.
        { exact (ds_k_ge rest (S idx) f0 a0 k0). }
        { lia. } }
      { (* a' <> dk: an agent of the recursive D-net *)
        assert (Hnotd : agent_label lam_agent net_d a' = None).
        { unfold agent_label. simpl.
          rewrite (Nat.eqb_sym dk a').
          rewrite Hdeq.
          simpl. reflexivity. }
        assert (Hdn : has_agent lam_agent dn a').
        { unfold has_agent.
          rewrite <- (agent_label_join_right net_d dn a' Hnotd).
          exact Hag. }
        specialize (IH (S idx) a' Hdn).
        destruct IH as [Hlo Hhi].
        split.
        { exact Hlo. }
        { lia. } }
    + (* not both: ds_net = dn, ds_k = dk *)
      cbn.
      change (k0 <= a' < dk).
      cbn in Hag.
      unfold has_agent in Hag.
      exact (IH (S idx) a' Hag).
Qed.

Lemma app_net_shape :
  Napp = add_link (add_link (add_agent (join (join (ds_net rd) Nf) Na) (enc_k ra) A)
         (mk_link ((enc_k ra), 0) (enc_out rf)))
        (mk_link ((enc_k ra), 2) (enc_out ra)).
Proof.
  unfold Napp, rf, ra, rd.
  simpl.
  reflexivity.
Qed.

Lemma app_Nf_ids (a' : nat) :
  has_agent lam_agent Nf a' -> ds_k rd <= a' < enc_k rf.
Proof.
  intro Hag.
  assert (Hlen_f : length (ds_ctx_f rd) = length ctx).
  { exact (proj1 (prepare_Ds_len ctx 0 f a k)). }
  assert (Hrange_f : in_range f (length (ds_ctx_f rd))).
  { rewrite Hlen_f.
    change (in_range (App f a) (length ctx)) in Hrange.
    simpl in Hrange. exact (proj1 Hrange). }
  assert (Hfresh_f : forall pr, In pr (ds_ctx_f rd) -> fst pr < ds_k rd).
  { apply (ds_ctx_f_fresh ctx 0 f a k Hfresh). }
  assert (Hnodup_f : NoDup (ds_ctx_f rd)).
  { apply (ds_ctx_f_nodup ctx 0 f a k Hfresh Hnodup). }
  pose proof (encode_ok_thm f (ds_ctx_f rd) (ds_k rd) Hfresh_f Hnodup_f Hrange_f) as Henc.
  unfold encode_ok in Henc.
  destruct Henc as [Hnetok _].
  destruct Hnetok as [_ _ _ Hids _ _ _].
  exact (Hids a' Hag).
Qed.

Lemma app_Na_ids (a' : nat) :
  has_agent lam_agent Na a' -> enc_k rf <= a' < enc_k ra.
Proof.
  intro Hag.
  assert (Hlen_a : length (ds_ctx_a rd) = length ctx).
  { exact (proj2 (prepare_Ds_len ctx 0 f a k)). }
  assert (Hrange_a : in_range a (length (ds_ctx_a rd))).
  { rewrite Hlen_a.
    change (in_range (App f a) (length ctx)) in Hrange.
    simpl in Hrange. exact (proj2 Hrange). }
  assert (Hfresh_a0 : forall pr, In pr (ds_ctx_a rd) -> fst pr < ds_k rd).
  { apply (ds_ctx_a_fresh ctx 0 f a k Hfresh). }
  assert (Hge : ds_k rd <= enc_k rf).
  { apply (enc_k_ge f (ds_ctx_f rd) (ds_k rd)). }
  assert (Hfresh_a : forall pr, In pr (ds_ctx_a rd) -> fst pr < enc_k rf).
  { intros pr Hpr.
    apply (Nat.lt_le_trans (fst pr) (ds_k rd) (enc_k rf)).
    exact (Hfresh_a0 pr Hpr). exact Hge. }
  assert (Hnodup_a : NoDup (ds_ctx_a rd)).
  { apply (ds_ctx_a_nodup ctx 0 f a k Hfresh Hnodup). }
  pose proof (encode_ok_thm a (ds_ctx_a rd) (enc_k rf) Hfresh_a Hnodup_a Hrange_a) as Henc.
  unfold encode_ok in Henc.
  destruct Henc as [Hnetok _].
  destruct Hnetok as [_ _ _ Hids _ _ _].
  exact (Hids a' Hag).
Qed.

Lemma app_func_netok :
  net_ok Nf (ds_ctx_f rd) (enc_out rf) (ds_k rd) (enc_k rf).
Proof.
  assert (Hlen_f : length (ds_ctx_f rd) = length ctx).
  { exact (proj1 (prepare_Ds_len ctx 0 f a k)). }
  assert (Hrange_f : in_range f (length (ds_ctx_f rd))).
  { rewrite Hlen_f.
    change (in_range (App f a) (length ctx)) in Hrange.
    simpl in Hrange. exact (proj1 Hrange). }
  assert (Hfresh_f : forall pr, In pr (ds_ctx_f rd) -> fst pr < ds_k rd).
  { apply (ds_ctx_f_fresh ctx 0 f a k Hfresh). }
  assert (Hnodup_f : NoDup (ds_ctx_f rd)).
  { apply (ds_ctx_f_nodup ctx 0 f a k Hfresh Hnodup). }
  pose proof (encode_ok_thm f (ds_ctx_f rd) (ds_k rd) Hfresh_f Hnodup_f Hrange_f) as Henc.
  unfold encode_ok in Henc.
  destruct Henc as [Hnetok _].
  exact Hnetok.
Qed.

Lemma app_arg_netok :
  net_ok Na (ds_ctx_a rd) (enc_out ra) (enc_k rf) (enc_k ra).
Proof.
  assert (Hlen_a : length (ds_ctx_a rd) = length ctx).
  { exact (proj2 (prepare_Ds_len ctx 0 f a k)). }
  assert (Hrange_a : in_range a (length (ds_ctx_a rd))).
  { rewrite Hlen_a.
    change (in_range (App f a) (length ctx)) in Hrange.
    simpl in Hrange. exact (proj2 Hrange). }
  assert (Hfresh_a0 : forall pr, In pr (ds_ctx_a rd) -> fst pr < ds_k rd).
  { apply (ds_ctx_a_fresh ctx 0 f a k Hfresh). }
  assert (Hge : ds_k rd <= enc_k rf).
  { apply (enc_k_ge f (ds_ctx_f rd) (ds_k rd)). }
  assert (Hfresh_a : forall pr, In pr (ds_ctx_a rd) -> fst pr < enc_k rf).
  { intros pr Hpr.
    apply (Nat.lt_le_trans (fst pr) (ds_k rd) (enc_k rf)).
    exact (Hfresh_a0 pr Hpr). exact Hge. }
  assert (Hnodup_a : NoDup (ds_ctx_a rd)).
  { apply (ds_ctx_a_nodup ctx 0 f a k Hfresh Hnodup). }
  pose proof (encode_ok_thm a (ds_ctx_a rd) (enc_k rf) Hfresh_a Hnodup_a Hrange_a) as Henc.
  unfold encode_ok in Henc.
  destruct Henc as [Hnetok _].
  exact Hnetok.
Qed.

Lemma app_full_netok :
  net_ok Napp ctx (enc_out (encode_aux (App f a) ctx k)) k (enc_k (encode_aux (App f a) ctx k)).
Proof.
  pose proof (encode_ok_thm (App f a) ctx k Hfresh Hnodup Hrange) as Henc.
  unfold encode_ok in Henc.
  destruct Henc as [Hnetok _].
  exact Hnetok.
Qed.

(** The label of the fresh [App] agent is [A]; every other agent keeps the
    label it has in the join of the [D]-net, the func net and the arg net. *)
Lemma app_agent_label (a' : nat) :
  agent_label lam_agent Napp a' =
    if Nat.eqb a' (enc_k ra) then Some A
    else agent_label lam_agent (join (join (ds_net rd) Nf) Na) a'.
Proof.
  rewrite app_net_shape.
  rewrite (add_link_agent_label _ _ a').
  rewrite (add_link_agent_label _ _ a').
  destruct (Nat.eqb a' (enc_k ra)) eqn:Hak.
  { apply (Nat.eqb_eq a' (enc_k ra)) in Hak.
    subst a'.
    rewrite (add_agent_label _ (enc_k ra) A).
    reflexivity. }
  { exact (add_agent_other_label _ a' (enc_k ra) A Hak). }
Qed.

(** The two links added by the [App] encoding, in the order they appear in
    [nt_links Napp] (the outer [add_link] is the head). *)
Definition app_l2 := mk_link ((enc_k ra), 2) (enc_out ra).
Definition app_l1 := mk_link ((enc_k ra), 0) (enc_out rf).

(** [nt_links Napp] is the two [App] links (outer first) followed by the
    concatenation of the [D]-net, the func net and the arg net links. *)
Lemma app_nt_links :
  nt_links Napp =
    app_l2 :: app_l1 :: ((nt_links (ds_net rd) ++ nt_links Nf) ++ nt_links Na).
Proof.
  unfold Napp, Nf, Na, rd, rf, ra, app_l1, app_l2.
  cbn.
  reflexivity.
Qed.

(** Every link of the func sub-net is a link of the full net. *)
Lemma app_Nf_links_in_Napp (l : port_ref * port_ref) (H : In l (nt_links Nf)) :
  In l (nt_links Napp).
Proof.
  rewrite app_nt_links.
  right. right.
  apply (proj2 (in_app_split _ _ (nt_links (ds_net rd) ++ nt_links Nf) (nt_links Na))).
  left.
  apply (proj2 (in_app_split _ _ (nt_links (ds_net rd)) (nt_links Nf))).
  right. exact H.
Qed.

(** Every link of the arg sub-net is a link of the full net. *)
Lemma app_Na_links_in_Napp (l : port_ref * port_ref) (H : In l (nt_links Na)) :
  In l (nt_links Napp).
Proof.
  rewrite app_nt_links.
  right. right.
  apply (proj2 (in_app_split _ _ (nt_links (ds_net rd) ++ nt_links Nf) (nt_links Na))).
  right. exact H.
Qed.

(** A port linked in the func sub-net keeps the same partner in the full net:
    the witnessing link is present in the full net, and port-injectivity there
    makes the partner unique. *)
Lemma app_func_partner_lift (pr q : port_ref)
    (Hlp : link_partner Nf pr = Some q) :
  link_partner Napp pr = Some q.
Proof.
  apply (link_partner_sound_other Nf pr q) in Hlp.
  destruct Hlp as [l [Hlin Hpair]].
  destruct app_func_netok as [Hrelf _ _ _ _ _ _].
  assert (Hends : fst l <> snd l).
  { apply (rwf_ends Nf (ds_ctx_f rd) Hrelf l). exact Hlin. }
  assert (Hneq : q <> pr).
  { intro Hq. subst q.
    destruct Hpair as [Hp | Hp].
    { destruct Hp as [Hf Hs].
      exfalso. apply Hends.
      rewrite Hf. symmetry. exact Hs. }
    { destruct Hp as [Hs Hf].
      exfalso. apply Hends.
      rewrite Hs. exact Hf. } }
  apply (link_partner_find Napp pr q Hneq).
  { exists l.
    split.
    { apply (app_Nf_links_in_Napp l). exact Hlin. }
    { destruct Hpair as [Hp | Hp].
      { destruct Hp as [Hf Hs].
        split.
        { left. exact Hf. }
        { right. exact Hs. } }
      { destruct Hp as [Hs Hf].
        split.
        { right. exact Hs. }
        { left. exact Hf. } } } }
  { destruct app_full_netok as [Hrelfull _ _ _ _ _ _].
    apply (rwf_ports_puamo Napp ctx Hrelfull pr). }
Qed.

(** A port linked in the arg sub-net keeps the same partner in the full net. *)
Lemma app_arg_partner_lift (pr q : port_ref)
    (Hlp : link_partner Na pr = Some q) :
  link_partner Napp pr = Some q.
Proof.
  apply (link_partner_sound_other Na pr q) in Hlp.
  destruct Hlp as [l [Hlin Hpair]].
  destruct app_arg_netok as [Hrela _ _ _ _ _ _].
  assert (Hends : fst l <> snd l).
  { apply (rwf_ends Na (ds_ctx_a rd) Hrela l). exact Hlin. }
  assert (Hneq : q <> pr).
  { intro Hq. subst q.
    destruct Hpair as [Hp | Hp].
    { destruct Hp as [Hf Hs].
      exfalso. apply Hends.
      rewrite Hf. symmetry. exact Hs. }
    { destruct Hp as [Hs Hf].
      exfalso. apply Hends.
      rewrite Hs. exact Hf. } }
  apply (link_partner_find Napp pr q Hneq).
  { exists l.
    split.
    { apply (app_Na_links_in_Napp l). exact Hlin. }
    { destruct Hpair as [Hp | Hp].
      { destruct Hp as [Hf Hs].
        split.
        { left. exact Hf. }
        { right. exact Hs. } }
      { destruct Hp as [Hs Hf].
        split.
        { right. exact Hs. }
        { left. exact Hf. } } } }
  { destruct app_full_netok as [Hrelfull _ _ _ _ _ _].
    apply (rwf_ports_puamo Napp ctx Hrelfull pr). }
Qed.

Lemma app_func_locality (P : list port_ref) (q : port_ref) (f' : nat)
    (HP : forall pr, In pr P -> exists a, pr = (a, 2) /\ agent_label lam_agent Nf a = Some A)
    (HRHS : decode_port_fuel f' Nf q (P ++ ds_ctx_f rd) <> None) :
  decode_port_fuel (S f') Napp q (P ++ ctx) = decode_port_fuel f' Nf q (P ++ ds_ctx_f rd).
Proof.
  revert P q HP HRHS.
  induction f' as [|f' IH]; intros P q HP HRHS.
  - (* f' = 0: only [PC_Ref] can succeed with no fuel *)
    destruct (classify Nf q (P ++ ds_ctx_f rd)) as [pc | ] eqn:Hcl.
    { destruct pc as [n | aa | mm | dd].
      { (* PC_Ref n: both sides read [Ref n] *)
        assert (Hio : index_of q (P ++ ds_ctx_f rd) = Some n).
        { apply (classify_Ref_facts Nf q (P ++ ds_ctx_f rd) n). exact Hcl. }
        assert (Hrhs : decode_port_fuel 0 Nf q (P ++ ds_ctx_f rd) = Some (Ref n)).
        { exact (decode_port_fuel_compute 0 Nf q (P ++ ds_ctx_f rd)
                 (Some (PC_Ref n)) Hcl). }
        assert (Hinq : In q (P ++ ds_ctx_f rd)).
        { apply (index_of_some_In q (P ++ ds_ctx_f rd) n). exact Hio. }
        destruct (proj1 (in_app_split _ _ P (ds_ctx_f rd)) Hinq) as [Hinp | Hinds].
        { (* q in P: same index in [P ++ ctx] *)
          assert (HioP : index_of q P = Some n).
          { rewrite (index_of_app_head q P (ds_ctx_f rd) Hinp) in Hio.
            exact Hio. }
          assert (Hioctx : index_of q (P ++ ctx) = Some n).
          { rewrite (index_of_app_head q P ctx Hinp).
            exact HioP. }
          assert (Hclapp : classify Napp q (P ++ ctx) = Some (PC_Ref n)).
          { apply (index_classify_ref Napp q (P ++ ctx) n). exact Hioctx. }
          assert (Hlhs : decode_port_fuel 1 Napp q (P ++ ctx) = Some (Ref n)).
          { exact (decode_port_fuel_compute 1 Napp q (P ++ ctx)
                   (Some (PC_Ref n)) Hclapp). }
          rewrite Hlhs. rewrite Hrhs. reflexivity. }
        { (* q in the [f]-prepared context, not in [P] *)
          assert (Hnp : ~ In q P).
          { intro Hinp.
            destruct (HP _ Hinp) as [aa [Hqa Hag]].
            destruct (ds_ctx_f_elem ctx 0 f a k q Hinds) as [Hqc | [d [Hd Hqd]]].
            { (* q in ctx: fst q < k, but q = (a, 2) with a >= ds_k rd >= k *)
              apply Hfresh in Hqc.
              pose proof (f_equal (fun pr : port_ref => fst pr) Hqa) as Hfa.
              simpl in Hfa.
              rewrite Hfa in Hqc.
              assert (Hhas : has_agent lam_agent Nf aa).
              { unfold has_agent. intro H. rewrite H in Hag. discriminate Hag. }
              apply (app_Nf_ids aa) in Hhas.
              destruct Hhas as [Hlo Hhi].
              assert (Hge : k <= ds_k rd).
              { exact (ds_k_ge ctx 0 f a k). }
              lia. }
            { (* q = (d, 1) and q = (a, 2): port-number mismatch *)
              pose proof (f_equal (fun pr : port_ref => snd pr) Hqa) as Hsa.
              simpl in Hsa.
              pose proof (f_equal (fun pr : port_ref => snd pr) Hqd) as Hsd.
              simpl in Hsd.
              rewrite Hsa in Hsd.
              exfalso. lia. } }
          assert (Htail : index_of q (P ++ ds_ctx_f rd) =
                     match index_of q (ds_ctx_f rd) with
                     | Some i => Some (length P + i)
                     | None => None
                     end).
          { exact (index_of_app_tail q P (ds_ctx_f rd) Hnp). }
          rewrite Htail in Hio.
          destruct (index_of q (ds_ctx_f rd)) as [i | ] eqn:Hio2.
          { (* Some i: n = length P + i *)
            simpl in Hio.
            injection Hio as Hni. subst n.
            assert (Hqin : In q (ds_ctx_f rd)). { exact Hinds. }
            destruct (In_nth_port (ds_ctx_f rd) q Hqin) as [j [Hjl Hqj]].
            assert (Hioj : index_of (nth_port (ds_ctx_f rd) j) (ds_ctx_f rd) = Some j).
            { apply (index_of_nth_port (ds_ctx_f rd) j).
              { apply (ds_ctx_f_nodup ctx 0 f a k Hfresh Hnodup). }
              { exact Hjl. } }
            rewrite <- Hqj in Hioj.
            rewrite Hioj in Hio2.
            injection Hio2 as Hij. subst j.
            assert (Hilen : i < length ctx).
            { unfold rd in Hjl.
              rewrite (proj1 (prepare_Ds_len ctx 0 f a k)) in Hjl.
              exact Hjl. }
            destruct (Nat.ltb 0 (use_count f i) && Nat.ltb 0 (use_count a i)) eqn:Hboth.
            { (* shared at slot i: q = (d, 1), a [D] output *)
              apply (proj1 (andb_true_iff _ _)) in Hboth.
              destruct Hboth as [Hf Ha].
              assert (Hsh : Nat.ltb 0 (use_count f i) = true
                         /\ Nat.ltb 0 (use_count a i) = true).
              { split; [exact Hf | exact Ha]. }
              destruct (prepare_Ds_shared ctx 0 f a k i Hilen Hsh)
                as [d [Hd [Hqf Hqa]]].
              unfold rd in Hqj.
              rewrite Hqf in Hqj.
              assert (Hnctx : ~ In q (P ++ ctx)).
              { intro H.
                apply (proj1 (in_app_split _ _ P ctx)) in H.
                destruct H as [HqP | HqC].
                { exfalso. apply Hnp. exact HqP. }
                { apply Hfresh in HqC.
                  pose proof (f_equal (fun pr : port_ref => fst pr) Hqj) as Hfq.
                  change (fst q = d) in Hfq.
                  rewrite Hfq in HqC.
                  destruct Hd as [Hlo Hhi].
                  lia. } }
              assert (Hioapp : index_of q (P ++ ctx) = None).
              { apply (index_of_not_In q (P ++ ctx)). exact Hnctx. }
              assert (Hlab : agent_label lam_agent Napp d = Some D).
              { rewrite (app_agent_label d).
                assert (Hneq : d <> enc_k ra).
                { intro H. subst d.
                  destruct Hd as [Hlo Hhi].
                  change (enc_k ra < ds_k rd) in Hhi.
                  assert (Hge1 : ds_k rd <= enc_k rf).
                  { apply (enc_k_ge f (ds_ctx_f rd) (ds_k rd)). }
                  assert (Hge2 : enc_k rf <= enc_k ra).
                  { apply (enc_k_ge a (ds_ctx_a rd) (enc_k rf)). }
                  lia. }
                rewrite (proj2 (Nat.eqb_neq d (enc_k ra)) Hneq).
                simpl.
                assert (Hdn : agent_label lam_agent (ds_net rd) d = Some D).
                { exact (ds_D_label ctx 0 f a k d Hd). }
                assert (Hj1 : agent_label lam_agent (join (ds_net rd) Nf) d = Some D).
                { exact (agent_label_join_left (ds_net rd) Nf d D Hdn). }
                exact (agent_label_join_left (join (ds_net rd) Nf) Na d D Hj1). }
              assert (Hclapp : classify Napp q (P ++ ctx) = Some (PC_Dup d)).
              { unfold classify.
                rewrite Hioapp.
                destruct q as [dq pq].
                pose proof (f_equal (fun pr : port_ref => fst pr) Hqj) as Hfq.
                simpl in Hfq.
                pose proof (f_equal (fun pr : port_ref => snd pr) Hqj) as Hsq.
                simpl in Hsq.
                subst dq. subst pq.
                simpl.
                rewrite Hlab.
                simpl.
                reflexivity. }
              assert (Hlink : In (mk_link (d, 0) (nth_port ctx i))
                             (nt_links (ds_net rd))).
              { exact (ds_D_link_pos ctx 0 f a k Hfresh i d Hilen Hd Hqf). }
              assert (Hlinkapp : In (mk_link (d, 0) (nth_port ctx i))
                             (nt_links Napp)).
              { rewrite app_nt_links.
                right. right.
                apply (proj2 (in_app_split _ _ (nt_links (ds_net rd) ++ nt_links Nf) (nt_links Na))).
                left.
                apply (proj2 (in_app_split _ _ (nt_links (ds_net rd)) (nt_links Nf))).
                left.
                exact Hlink. }
              assert (Hneq : (nth_port ctx i) <> (d, 0)).
              { intro H.
                apply (f_equal (fun pr : port_ref => fst pr)) in H.
                simpl in H.
                assert (Hfctx : fst (nth_port ctx i) < k).
                { apply Hfresh.
                  apply (nth_port_In ctx i). exact Hilen. }
                destruct Hd as [Hlo Hhi].
                lia. }
              assert (Hlpapp : link_partner Napp (d, 0) = Some (nth_port ctx i)).
              { apply (link_partner_find Napp (d, 0) (nth_port ctx i) Hneq).
                { exists (mk_link (d, 0) (nth_port ctx i)).
                  split.
                  { exact Hlinkapp. }
                  { split.
                    { apply (proj1 (mk_link_ends (d, 0) (nth_port ctx i))). }
                    { apply (proj2 (mk_link_ends (d, 0) (nth_port ctx i))). } } }
                { destruct app_full_netok as [Hrelfull _ _ _ _ _ _].
                  apply (rwf_ports_puamo Napp ctx Hrelfull (d, 0)). } }
              assert (Hcomp : decode_port_fuel 1 Napp q (P ++ ctx) =
                       match link_partner Napp (d, 0) with
                       | None => None
                       | Some pd => decode_port_fuel 0 Napp pd (P ++ ctx)
                       end).
              { exact (decode_port_fuel_compute 1 Napp q (P ++ ctx)
                       (Some (PC_Dup d)) Hclapp). }
              rewrite Hcomp.
              rewrite Hlpapp.
              simpl.
              assert (Hnp3 : ~ In (nth_port ctx i) P).
              { intro Hinp.
                destruct (HP _ Hinp) as [aa [Hqa' Hag']].
                assert (Hfctx : fst (nth_port ctx i) < k).
                { apply Hfresh.
                  apply (nth_port_In ctx i). exact Hilen. }
                pose proof (f_equal (fun pr : port_ref => fst pr) Hqa') as Hfa.
                simpl in Hfa.
                rewrite Hfa in Hfctx.
                assert (Hhas : has_agent lam_agent Nf aa).
                { unfold has_agent. intro H. rewrite H in Hag'. discriminate Hag'. }
                apply (app_Nf_ids aa) in Hhas.
                destruct Hhas as [Hlo Hhi].
                assert (Hge : k <= ds_k rd).
                { exact (ds_k_ge ctx 0 f a k). }
                lia. }
              assert (Hioctx : index_of (nth_port ctx i) (P ++ ctx) = Some (length P + i)).
              { rewrite (index_of_app_tail (nth_port ctx i) P ctx Hnp3).
                rewrite (index_of_nth_port ctx i Hnodup Hilen).
                simpl.
                reflexivity. }
              assert (Hclref : classify Napp (nth_port ctx i) (P ++ ctx)
                       = Some (PC_Ref (length P + i))).
              { apply (index_classify_ref Napp (nth_port ctx i) (P ++ ctx) (length P + i)).
                exact Hioctx. }
              unfold decode_port_fuel.
              rewrite Hclref, Hcl.
              simpl.
              reflexivity. }
            { (* not shared at slot i: q = nth_port ctx i, a context port *)
              assert (Hns : ~ (Nat.ltb 0 (use_count f i) = true
                         /\ Nat.ltb 0 (use_count a i) = true)).
              { intro H.
                assert (Htrue : Nat.ltb 0 (use_count f i) && Nat.ltb 0 (use_count a i) = true).
                { apply (proj2 (andb_true_iff _ _)). exact H. }
                rewrite Htrue in Hboth.
                discriminate Hboth. }
              destruct (prepare_Ds_nonshared ctx 0 f a k i Hilen Hns) as [Hqf Hqa].
              unfold rd in Hqj.
              rewrite Hqf in Hqj.
              assert (Hqinctx : In q ctx).
              { rewrite Hqj.
                apply (nth_port_In ctx i). exact Hilen. }
              assert (Hnp2 : ~ In q P).
              { intro Hinp.
                destruct (HP _ Hinp) as [aa [Hqa' Hag']].
                apply Hfresh in Hqinctx.
                pose proof (f_equal (fun pr : port_ref => fst pr) Hqa') as Hfa.
                simpl in Hfa.
                rewrite Hfa in Hqinctx.
                assert (Hhas : has_agent lam_agent Nf aa).
                { unfold has_agent. intro H. rewrite H in Hag'. discriminate Hag'. }
                apply (app_Nf_ids aa) in Hhas.
                destruct Hhas as [Hlo Hhi].
                assert (Hge : k <= ds_k rd).
                { exact (ds_k_ge ctx 0 f a k). }
                lia. }
              assert (Hioctx : index_of q (P ++ ctx) = Some (length P + i)).
              { rewrite (index_of_app_tail q P ctx Hnp2).
                rewrite Hqj.
                rewrite (index_of_nth_port ctx i Hnodup Hilen).
                simpl.
                reflexivity. }
              assert (Hclapp : classify Napp q (P ++ ctx) = Some (PC_Ref (length P + i))).
              { apply (index_classify_ref Napp q (P ++ ctx) (length P + i)).
                exact Hioctx. }
              unfold decode_port_fuel.
              rewrite Hclapp, Hcl.
              simpl.
              reflexivity. } }
          { (* None: contradicts [Hio] *)
            simpl in Hio.
            discriminate Hio. } } } 
      { (* PC_Abs aa: no fuel -> None *)
        assert (Hcl' : classify Nf q (P ++ ds_ctx_f rd) = Some (PC_Abs aa)).
        { exact Hcl. }
        assert (H0 : decode_port_fuel 0 Nf q (P ++ ds_ctx_f rd) = None).
        { exact (decode_port_fuel_compute 0 Nf q (P ++ ds_ctx_f rd)
                 (Some (PC_Abs aa)) Hcl'). }
        rewrite H0 in HRHS. exfalso. apply HRHS. reflexivity. }
      { (* PC_App mm: no fuel -> None *)
        assert (Hcl' : classify Nf q (P ++ ds_ctx_f rd) = Some (PC_App mm)).
        { exact Hcl. }
        assert (H0 : decode_port_fuel 0 Nf q (P ++ ds_ctx_f rd) = None).
        { exact (decode_port_fuel_compute 0 Nf q (P ++ ds_ctx_f rd)
                 (Some (PC_App mm)) Hcl'). }
        rewrite H0 in HRHS. exfalso. apply HRHS. reflexivity. }
      { (* PC_Dup dd: no fuel -> None *)
        assert (Hcl' : classify Nf q (P ++ ds_ctx_f rd) = Some (PC_Dup dd)).
        { exact Hcl. }
        assert (H0 : decode_port_fuel 0 Nf q (P ++ ds_ctx_f rd) = None).
        { exact (decode_port_fuel_compute 0 Nf q (P ++ ds_ctx_f rd)
                 (Some (PC_Dup dd)) Hcl'). }
        rewrite H0 in HRHS. exfalso. apply HRHS. reflexivity. }
    }
    { (* classify = None *)
      assert (H0 : decode_port_fuel 0 Nf q (P ++ ds_ctx_f rd) = None).
      { unfold decode_port_fuel. rewrite Hcl. simpl. reflexivity. }
      rewrite H0 in HRHS. exfalso. apply HRHS. reflexivity. }
  - (* f' = S f': the general step *)
    destruct (classify Nf q (P ++ ds_ctx_f rd)) as [pc | ] eqn:Hcl.
    { destruct pc as [n | aa | mm | dd].
      { (* PC_Ref n: both sides read [Ref n] *)
        assert (Hio : index_of q (P ++ ds_ctx_f rd) = Some n).
        { apply (classify_Ref_facts Nf q (P ++ ds_ctx_f rd) n). exact Hcl. }
        assert (Hrhs : decode_port_fuel (S f') Nf q (P ++ ds_ctx_f rd) = Some (Ref n)).
        { exact (decode_port_fuel_compute (S f') Nf q (P ++ ds_ctx_f rd)
                 (Some (PC_Ref n)) Hcl). }
        assert (Hinq : In q (P ++ ds_ctx_f rd)).
        { apply (index_of_some_In q (P ++ ds_ctx_f rd) n). exact Hio. }
        destruct (proj1 (in_app_split _ _ P (ds_ctx_f rd)) Hinq) as [Hinp | Hinds].
        { (* q in P: same index in [P ++ ctx] *)
          assert (HioP : index_of q P = Some n).
          { rewrite (index_of_app_head q P (ds_ctx_f rd) Hinp) in Hio.
            exact Hio. }
          assert (Hioctx : index_of q (P ++ ctx) = Some n).
          { rewrite (index_of_app_head q P ctx Hinp).
            exact HioP. }
          assert (Hclapp : classify Napp q (P ++ ctx) = Some (PC_Ref n)).
          { apply (index_classify_ref Napp q (P ++ ctx) n). exact Hioctx. }
          assert (Hlhs : decode_port_fuel (S (S f')) Napp q (P ++ ctx) = Some (Ref n)).
          { exact (decode_port_fuel_compute (S (S f')) Napp q (P ++ ctx)
                   (Some (PC_Ref n)) Hclapp). }
          rewrite Hlhs. rewrite Hrhs. reflexivity. }
        { (* q in the [f]-prepared context, not in [P] *)
          assert (Hnp : ~ In q P).
          { intro Hinp.
            destruct (HP _ Hinp) as [aa [Hqa Hag]].
            destruct (ds_ctx_f_elem ctx 0 f a k q Hinds) as [Hqc | [d [Hd Hqd]]].
            { (* q in ctx: fst q < k, but q = (a, 2) with a >= ds_k rd >= k *)
              apply Hfresh in Hqc.
              pose proof (f_equal (fun pr : port_ref => fst pr) Hqa) as Hfa.
              simpl in Hfa.
              rewrite Hfa in Hqc.
              assert (Hhas : has_agent lam_agent Nf aa).
              { unfold has_agent. intro H. rewrite H in Hag. discriminate Hag. }
              apply (app_Nf_ids aa) in Hhas.
              destruct Hhas as [Hlo Hhi].
              assert (Hge : k <= ds_k rd).
              { exact (ds_k_ge ctx 0 f a k). }
              lia. }
            { (* q = (d, 1) and q = (a, 2): port-number mismatch *)
              pose proof (f_equal (fun pr : port_ref => snd pr) Hqa) as Hsa.
              simpl in Hsa.
              pose proof (f_equal (fun pr : port_ref => snd pr) Hqd) as Hsd.
              simpl in Hsd.
              rewrite Hsa in Hsd.
              exfalso. lia. } }
          assert (Htail : index_of q (P ++ ds_ctx_f rd) =
                     match index_of q (ds_ctx_f rd) with
                     | Some i => Some (length P + i)
                     | None => None
                     end).
          { exact (index_of_app_tail q P (ds_ctx_f rd) Hnp). }
          rewrite Htail in Hio.
          destruct (index_of q (ds_ctx_f rd)) as [i | ] eqn:Hio2.
          { (* Some i: n = length P + i *)
            simpl in Hio.
            injection Hio as Hni. subst n.
            assert (Hqin : In q (ds_ctx_f rd)). { exact Hinds. }
            destruct (In_nth_port (ds_ctx_f rd) q Hqin) as [j [Hjl Hqj]].
            assert (Hioj : index_of (nth_port (ds_ctx_f rd) j) (ds_ctx_f rd) = Some j).
            { apply (index_of_nth_port (ds_ctx_f rd) j).
              { apply (ds_ctx_f_nodup ctx 0 f a k Hfresh Hnodup). }
              { exact Hjl. } }
            rewrite <- Hqj in Hioj.
            rewrite Hioj in Hio2.
            injection Hio2 as Hij. subst j.
            assert (Hilen : i < length ctx).
            { unfold rd in Hjl.
              rewrite (proj1 (prepare_Ds_len ctx 0 f a k)) in Hjl.
              exact Hjl. }
            destruct (Nat.ltb 0 (use_count f i) && Nat.ltb 0 (use_count a i)) eqn:Hboth.
            { (* shared at slot i: q = (d, 1), a [D] output *)
              apply (proj1 (andb_true_iff _ _)) in Hboth.
              destruct Hboth as [Hf Ha].
              assert (Hsh : Nat.ltb 0 (use_count f i) = true
                         /\ Nat.ltb 0 (use_count a i) = true).
              { split; [exact Hf | exact Ha]. }
              destruct (prepare_Ds_shared ctx 0 f a k i Hilen Hsh)
                as [d [Hd [Hqf Hqa]]].
              unfold rd in Hqj.
              rewrite Hqf in Hqj.
              assert (Hnctx : ~ In q (P ++ ctx)).
              { intro H.
                apply (proj1 (in_app_split _ _ P ctx)) in H.
                destruct H as [HqP | HqC].
                { exfalso. apply Hnp. exact HqP. }
                { apply Hfresh in HqC.
                  pose proof (f_equal (fun pr : port_ref => fst pr) Hqj) as Hfq.
                  change (fst q = d) in Hfq.
                  rewrite Hfq in HqC.
                  destruct Hd as [Hlo Hhi].
                  lia. } }
              assert (Hioapp : index_of q (P ++ ctx) = None).
              { apply (index_of_not_In q (P ++ ctx)). exact Hnctx. }
              assert (Hlab : agent_label lam_agent Napp d = Some D).
              { rewrite (app_agent_label d).
                assert (Hneq : d <> enc_k ra).
                { intro H. subst d.
                  destruct Hd as [Hlo Hhi].
                  change (enc_k ra < ds_k rd) in Hhi.
                  assert (Hge1 : ds_k rd <= enc_k rf).
                  { apply (enc_k_ge f (ds_ctx_f rd) (ds_k rd)). }
                  assert (Hge2 : enc_k rf <= enc_k ra).
                  { apply (enc_k_ge a (ds_ctx_a rd) (enc_k rf)). }
                  lia. }
                rewrite (proj2 (Nat.eqb_neq d (enc_k ra)) Hneq).
                simpl.
                assert (Hdn : agent_label lam_agent (ds_net rd) d = Some D).
                { exact (ds_D_label ctx 0 f a k d Hd). }
                assert (Hj1 : agent_label lam_agent (join (ds_net rd) Nf) d = Some D).
                { exact (agent_label_join_left (ds_net rd) Nf d D Hdn). }
                exact (agent_label_join_left (join (ds_net rd) Nf) Na d D Hj1). }
              assert (Hclapp : classify Napp q (P ++ ctx) = Some (PC_Dup d)).
              { unfold classify.
                rewrite Hioapp.
                destruct q as [dq pq].
                pose proof (f_equal (fun pr : port_ref => fst pr) Hqj) as Hfq.
                simpl in Hfq.
                pose proof (f_equal (fun pr : port_ref => snd pr) Hqj) as Hsq.
                simpl in Hsq.
                subst dq. subst pq.
                simpl.
                rewrite Hlab.
                simpl.
                reflexivity. }
              assert (Hlink : In (mk_link (d, 0) (nth_port ctx i))
                             (nt_links (ds_net rd))).
              { exact (ds_D_link_pos ctx 0 f a k Hfresh i d Hilen Hd Hqf). }
              assert (Hlinkapp : In (mk_link (d, 0) (nth_port ctx i))
                             (nt_links Napp)).
              { rewrite app_nt_links.
                right. right.
                apply (proj2 (in_app_split _ _ (nt_links (ds_net rd) ++ nt_links Nf) (nt_links Na))).
                left.
                apply (proj2 (in_app_split _ _ (nt_links (ds_net rd)) (nt_links Nf))).
                left.
                exact Hlink. }
              assert (Hneq : (nth_port ctx i) <> (d, 0)).
              { intro H.
                apply (f_equal (fun pr : port_ref => fst pr)) in H.
                simpl in H.
                assert (Hfctx : fst (nth_port ctx i) < k).
                { apply Hfresh.
                  apply (nth_port_In ctx i). exact Hilen. }
                destruct Hd as [Hlo Hhi].
                lia. }
              assert (Hlpapp : link_partner Napp (d, 0) = Some (nth_port ctx i)).
              { apply (link_partner_find Napp (d, 0) (nth_port ctx i) Hneq).
                { exists (mk_link (d, 0) (nth_port ctx i)).
                  split.
                  { exact Hlinkapp. }
                  { split.
                    { apply (proj1 (mk_link_ends (d, 0) (nth_port ctx i))). }
                    { apply (proj2 (mk_link_ends (d, 0) (nth_port ctx i))). } } }
                { destruct app_full_netok as [Hrelfull _ _ _ _ _ _].
                  apply (rwf_ports_puamo Napp ctx Hrelfull (d, 0)). } }
              assert (Hcomp : decode_port_fuel (S (S f')) Napp q (P ++ ctx) =
                       match link_partner Napp (d, 0) with
                       | None => None
                       | Some pd => decode_port_fuel (S f') Napp pd (P ++ ctx)
                       end).
              { exact (decode_port_fuel_compute (S (S f')) Napp q (P ++ ctx)
                       (Some (PC_Dup d)) Hclapp). }
              rewrite Hcomp.
              rewrite Hlpapp.
              simpl.
              assert (Hnp3 : ~ In (nth_port ctx i) P).
              { intro Hinp.
                destruct (HP _ Hinp) as [aa [Hqa' Hag']].
                assert (Hfctx : fst (nth_port ctx i) < k).
                { apply Hfresh.
                  apply (nth_port_In ctx i). exact Hilen. }
                pose proof (f_equal (fun pr : port_ref => fst pr) Hqa') as Hfa.
                simpl in Hfa.
                rewrite Hfa in Hfctx.
                assert (Hhas : has_agent lam_agent Nf aa).
                { unfold has_agent. intro H. rewrite H in Hag'. discriminate Hag'. }
                apply (app_Nf_ids aa) in Hhas.
                destruct Hhas as [Hlo Hhi].
                assert (Hge : k <= ds_k rd).
                { exact (ds_k_ge ctx 0 f a k). }
                lia. }
              assert (Hioctx : index_of (nth_port ctx i) (P ++ ctx) = Some (length P + i)).
              { rewrite (index_of_app_tail (nth_port ctx i) P ctx Hnp3).
                rewrite (index_of_nth_port ctx i Hnodup Hilen).
                simpl.
                reflexivity. }
              assert (Hclref : classify Napp (nth_port ctx i) (P ++ ctx)
                       = Some (PC_Ref (length P + i))).
              { apply (index_classify_ref Napp (nth_port ctx i) (P ++ ctx) (length P + i)).
                exact Hioctx. }
              unfold decode_port_fuel.
              rewrite Hclref, Hcl.
              simpl.
              reflexivity. }
            { (* not shared at slot i: q = nth_port ctx i, a context port *)
              assert (Hns : ~ (Nat.ltb 0 (use_count f i) = true
                         /\ Nat.ltb 0 (use_count a i) = true)).
              { intro H.
                assert (Htrue : Nat.ltb 0 (use_count f i) && Nat.ltb 0 (use_count a i) = true).
                { apply (proj2 (andb_true_iff _ _)). exact H. }
                rewrite Htrue in Hboth.
                discriminate Hboth. }
              destruct (prepare_Ds_nonshared ctx 0 f a k i Hilen Hns) as [Hqf Hqa].
              unfold rd in Hqj.
              rewrite Hqf in Hqj.
              assert (Hqinctx : In q ctx).
              { rewrite Hqj.
                apply (nth_port_In ctx i). exact Hilen. }
              assert (Hnp2 : ~ In q P).
              { intro Hinp.
                destruct (HP _ Hinp) as [aa [Hqa' Hag']].
                apply Hfresh in Hqinctx.
                pose proof (f_equal (fun pr : port_ref => fst pr) Hqa') as Hfa.
                simpl in Hfa.
                rewrite Hfa in Hqinctx.
                assert (Hhas : has_agent lam_agent Nf aa).
                { unfold has_agent. intro H. rewrite H in Hag'. discriminate Hag'. }
                apply (app_Nf_ids aa) in Hhas.
                destruct Hhas as [Hlo Hhi].
                assert (Hge : k <= ds_k rd).
                { exact (ds_k_ge ctx 0 f a k). }
                lia. }
              assert (Hioctx : index_of q (P ++ ctx) = Some (length P + i)).
              { rewrite (index_of_app_tail q P ctx Hnp2).
                rewrite Hqj.
                rewrite (index_of_nth_port ctx i Hnodup Hilen).
                simpl.
                reflexivity. }
              assert (Hclapp : classify Napp q (P ++ ctx) = Some (PC_Ref (length P + i))).
              { apply (index_classify_ref Napp q (P ++ ctx) (length P + i)).
                exact Hioctx. }
              unfold decode_port_fuel.
              rewrite Hclapp, Hcl.
              simpl.
              reflexivity. } }
          { (* None: contradicts [Hio] *)
            simpl in Hio.
            discriminate Hio. } } } 
      { (* PC_Abs aa: q = (aa, 0), aa an [A]-agent of [Nf]; both sides take an
          [Abs] hop to the partner of [(aa, 1)], then the IH with [P' = (aa, 2) :: P] *)
        destruct (classify_Abs_facts Nf q (P ++ ds_ctx_f rd) aa Hcl) as [Hq Hlab].
        subst q.
        assert (Hlabapp : agent_label lam_agent Napp aa = Some A).
        { rewrite (app_agent_label aa).
          assert (Hneq : aa <> enc_k ra).
          { intro H.
            assert (Hhas : has_agent lam_agent Nf aa).
            { unfold has_agent. intro Hh. rewrite Hh in Hlab. discriminate Hlab. }
            apply (app_Nf_ids aa) in Hhas.
            destruct Hhas as [Hlo Hhi].
            assert (Hge : enc_k rf <= enc_k ra).
            { apply (enc_k_ge a (ds_ctx_a rd) (enc_k rf)). }
            rewrite H in Hhi.
            lia. }
          rewrite (proj2 (Nat.eqb_neq aa (enc_k ra)) Hneq).
          simpl.
          assert (Hnone : agent_label lam_agent (ds_net rd) aa = None).
          { assert (Hno : agent_label lam_agent (ds_net rd) aa <> None -> False).
            { intro Hhas.
              apply (app_D_id_bound ctx 0 f a k aa) in Hhas.
              destruct Hhas as [Hlo Hhi].
              change (aa < ds_k rd) in Hhi.
              assert (HhasNf : has_agent lam_agent Nf aa).
              { unfold has_agent. intro Hh. rewrite Hh in Hlab. discriminate Hlab. }
              apply (app_Nf_ids aa) in HhasNf.
              destruct HhasNf as [Hlo2 Hhi2].
              lia. }
            destruct (agent_label lam_agent (ds_net rd) aa) as [la | ].
            { simpl. exfalso. apply Hno. intro H. discriminate H. }
            { reflexivity. } }
          assert (Hj1 : agent_label lam_agent (join (ds_net rd) Nf) aa = Some A).
          { apply (agent_label_join_right (ds_net rd) Nf aa) in Hnone.
            rewrite Hnone.
            exact Hlab. }
          exact (agent_label_join_left (join (ds_net rd) Nf) Na aa A Hj1). }
        assert (Hnctx : ~ In (aa, 0) (P ++ ctx)).
        { intro H.
          apply (proj1 (in_app_split _ _ P ctx)) in H.
          destruct H as [HqP | HqC].
          { (* (aa, 0) in P: port-number mismatch with (a, 2) *)
            destruct (HP _ HqP) as [a' [Hqa Hag]].
            pose proof (f_equal (fun pr : port_ref => snd pr) Hqa) as Hsa.
            simpl in Hsa.
            discriminate Hsa. }
          { (* (aa, 0) in ctx: fst aa >= ds_k rd >= k, but ctx ports have fst < k *)
            apply Hfresh in HqC.
            change (aa < k) in HqC.
            assert (Hhas : has_agent lam_agent Nf aa).
            { unfold has_agent. intro Hh. rewrite Hh in Hlab. discriminate Hlab. }
            apply (app_Nf_ids aa) in Hhas.
            destruct Hhas as [Hlo Hhi].
            assert (Hge : k <= ds_k rd).
            { exact (ds_k_ge ctx 0 f a k). }
            lia. } }
        assert (Hioapp : index_of (aa, 0) (P ++ ctx) = None).
        { apply (index_of_not_In (aa, 0) (P ++ ctx)). exact Hnctx. }
        assert (Hclapp : classify Napp (aa, 0) (P ++ ctx) = Some (PC_Abs aa)).
        { unfold classify.
          rewrite Hioapp.
          simpl.
          rewrite Hlabapp.
          simpl.
          reflexivity. }
        assert (HcompL : decode_port_fuel (S (S f')) Napp (aa, 0) (P ++ ctx) =
                 match link_partner Napp (aa, 1) with
                 | None => None
                 | Some pb =>
                     match decode_port_fuel (S f') Napp pb ((aa, 2) :: P ++ ctx) with
                     | None => None
                     | Some b => Some (Abs b)
                     end
                 end).
        { exact (decode_port_fuel_compute (S (S f')) Napp (aa, 0) (P ++ ctx)
                 (Some (PC_Abs aa)) Hclapp). }
        assert (HcompR : decode_port_fuel (S f') Nf (aa, 0) (P ++ ds_ctx_f rd) =
                 match link_partner Nf (aa, 1) with
                 | None => None
                 | Some pb =>
                     match decode_port_fuel f' Nf pb ((aa, 2) :: P ++ ds_ctx_f rd) with
                     | None => None
                     | Some b => Some (Abs b)
                     end
                 end).
        { exact (decode_port_fuel_compute (S f') Nf (aa, 0) (P ++ ds_ctx_f rd)
                 (Some (PC_Abs aa)) Hcl). }
        destruct (link_partner Nf (aa, 1)) as [pb | ] eqn:Hlp.
        { (* (aa, 1) linked: the partner is the same in [Napp], then the IH
             with [P' = (aa, 2) :: P] *)
          assert (Hlp' : link_partner Napp (aa, 1) = Some pb).
          { apply (app_func_partner_lift (aa, 1) pb Hlp). }
          rewrite HcompR in HRHS.
          (* HRHS : (match decode_port_fuel f' Nf pb ((aa, 2) :: P ++ ds_ctx_f rd)
                     *          with | None => None | Some b => Some (Abs b) end) <> None *)
           rewrite HcompL. rewrite HcompR.
           rewrite Hlp'.
           simpl.
           f_equal.
           simpl.
           (* goal: decode_port_fuel (S f') Napp pb ((aa, 2) :: P ++ ctx)
                    = decode_port_fuel f' Nf pb ((aa, 2) :: P ++ ds_ctx_f rd) *)
           assert (HP' : forall pr, In pr ((aa, 2) :: P) ->
                      exists a, pr = (a, 2) /\ agent_label lam_agent Nf a = Some A).
           { intros pr Hpr.
             destruct Hpr as [Hpr0 | Hprrest].
             { subst pr.
               exists aa.
               split.
               { reflexivity. }
               { exact Hlab. } }
             { exact (HP _ Hprrest). } }
           assert (Hpre : decode_port_fuel f' Nf pb ((aa, 2) :: P ++ ds_ctx_f rd) <> None).
           { intro H.
             rewrite H in HRHS.
             simpl in HRHS.
             exfalso. apply HRHS. reflexivity. }
           pose proof (IH ((aa, 2) :: P) pb HP' Hpre) as HIHeq.
           simpl in HIHeq.
           rewrite HIHeq at 1.
           reflexivity. }
        { (* (aa, 1) free in [Nf]: RHS = None, contradicts [HRHS] *)
          assert (H0 : decode_port_fuel (S f') Nf (aa, 0) (P ++ ds_ctx_f rd) = None).
          { exact HcompR. }
          rewrite H0 in HRHS. exfalso. apply HRHS. reflexivity. } }
      { (* PC_App mm: q = (mm, 1), mm an [A]-agent of [Nf]; both sides take an
          [App] hop to the partners of [(mm, 0)] and [(mm, 2)], then the IH
          twice with [P] unchanged. Destructing the [Nf] partners reduces
          [HcompR] in each branch, so the [None] branches contradict [HRHS]
          directly. *)
        destruct (classify_App_facts Nf q (P ++ ds_ctx_f rd) mm Hcl) as [Hq Hlab].
        subst q.
        assert (Hlabapp : agent_label lam_agent Napp mm = Some A).
        { rewrite (app_agent_label mm).
          assert (Hneq : mm <> enc_k ra).
          { intro H.
            assert (Hhas : has_agent lam_agent Nf mm).
            { unfold has_agent. intro Hh. rewrite Hh in Hlab. discriminate Hlab. }
            apply (app_Nf_ids mm) in Hhas.
            destruct Hhas as [Hlo Hhi].
            assert (Hge : enc_k rf <= enc_k ra).
            { apply (enc_k_ge a (ds_ctx_a rd) (enc_k rf)). }
            rewrite H in Hhi.
            lia. }
          rewrite (proj2 (Nat.eqb_neq mm (enc_k ra)) Hneq).
          simpl.
          assert (Hnone : agent_label lam_agent (ds_net rd) mm = None).
          { assert (Hno : agent_label lam_agent (ds_net rd) mm <> None -> False).
            { intro Hhas.
              apply (app_D_id_bound ctx 0 f a k mm) in Hhas.
              destruct Hhas as [Hlo Hhi].
              change (mm < ds_k rd) in Hhi.
              assert (HhasNf : has_agent lam_agent Nf mm).
              { unfold has_agent. intro Hh. rewrite Hh in Hlab. discriminate Hlab. }
              apply (app_Nf_ids mm) in HhasNf.
              destruct HhasNf as [Hlo2 Hhi2].
              lia. }
            destruct (agent_label lam_agent (ds_net rd) mm) as [la | ].
            { simpl. exfalso. apply Hno. intro H. discriminate H. }
            { reflexivity. } }
          assert (Hj1 : agent_label lam_agent (join (ds_net rd) Nf) mm = Some A).
          { apply (agent_label_join_right (ds_net rd) Nf mm) in Hnone.
            rewrite Hnone.
            exact Hlab. }
          exact (agent_label_join_left (join (ds_net rd) Nf) Na mm A Hj1). }
        assert (Hnctx : ~ In (mm, 1) (P ++ ctx)).
        { intro H.
          apply (proj1 (in_app_split _ _ P ctx)) in H.
          destruct H as [HqP | HqC].
          { (* (mm, 1) in P: port-number mismatch with (a, 2) *)
            destruct (HP _ HqP) as [a' [Hqa Hag']].
            pose proof (f_equal (fun pr : port_ref => snd pr) Hqa) as Hsa.
            simpl in Hsa.
            discriminate Hsa. }
          { (* (mm, 1) in ctx: fst mm >= ds_k rd >= k, but ctx ports have fst < k *)
            apply Hfresh in HqC.
            change (mm < k) in HqC.
            assert (Hhas : has_agent lam_agent Nf mm).
            { unfold has_agent. intro Hh. rewrite Hh in Hlab. discriminate Hlab. }
            apply (app_Nf_ids mm) in Hhas.
            destruct Hhas as [Hlo Hhi].
            assert (Hge : k <= ds_k rd).
            { exact (ds_k_ge ctx 0 f a k). }
            lia. } }
        assert (Hioapp : index_of (mm, 1) (P ++ ctx) = None).
        { apply (index_of_not_In (mm, 1) (P ++ ctx)). exact Hnctx. }
        assert (Hclapp : classify Napp (mm, 1) (P ++ ctx) = Some (PC_App mm)).
        { unfold classify.
          rewrite Hioapp.
          simpl.
          rewrite Hlabapp.
          simpl.
          reflexivity. }
        assert (HcompL : decode_port_fuel (S (S f')) Napp (mm, 1) (P ++ ctx) =
                 match link_partner Napp (mm, 0) with
                 | None => None
                 | Some pf =>
                     match link_partner Napp (mm, 2) with
                     | None => None
                     | Some pa =>
                         match decode_port_fuel (S f') Napp pf (P ++ ctx) with
                         | None => None
                         | Some fu =>
                             match decode_port_fuel (S f') Napp pa (P ++ ctx) with
                             | None => None
                             | Some ar => Some (App fu ar)
                             end
                         end
                     end
                 end).
        { exact (decode_port_fuel_compute (S (S f')) Napp (mm, 1) (P ++ ctx)
                 (Some (PC_App mm)) Hclapp). }
        assert (HcompR : decode_port_fuel (S f') Nf (mm, 1) (P ++ ds_ctx_f rd) =
                 match link_partner Nf (mm, 0) with
                 | None => None
                 | Some pf =>
                     match link_partner Nf (mm, 2) with
                     | None => None
                     | Some pa =>
                         match decode_port_fuel f' Nf pf (P ++ ds_ctx_f rd) with
                         | None => None
                         | Some fu =>
                             match decode_port_fuel f' Nf pa (P ++ ds_ctx_f rd) with
                             | None => None
                             | Some ar => Some (App fu ar)
                             end
                         end
                     end
                 end).
        { exact (decode_port_fuel_compute (S f') Nf (mm, 1) (P ++ ds_ctx_f rd)
                 (Some (PC_App mm)) Hcl). }
        destruct (link_partner Nf (mm, 0)) as [pf | ] eqn:Hlpf.
        { (* (mm, 0) linked: the partner is the same in [Napp] *)
          assert (Hlpf' : link_partner Napp (mm, 0) = Some pf).
          { apply (app_func_partner_lift (mm, 0) pf Hlpf). }
          destruct (link_partner Nf (mm, 2)) as [pa | ] eqn:Hlpa.
          { (* (mm, 2) linked: the partner is the same in [Napp]; by [HRHS] both
               inner reads succeed, then the IH twice with [P] unchanged *)
            assert (Hlpa' : link_partner Napp (mm, 2) = Some pa).
            { apply (app_func_partner_lift (mm, 2) pa Hlpa). }
            rewrite HcompL.
            rewrite Hlpf'. rewrite Hlpa'.
            rewrite HcompR.
            simpl.
             destruct (decode_port_fuel f' Nf pf (P ++ ds_ctx_f rd)) as [fu | ] eqn:Hdf.
             { (* func decode = Some fu *)
               destruct (decode_port_fuel f' Nf pa (P ++ ds_ctx_f rd)) as [ar | ] eqn:Hda.
                { (* arg decode = Some ar: RHS = [Some (App fu ar)]; the IH twice
                     (with [P] unchanged) gives the LHS *)
                  assert (Hpre1 : decode_port_fuel f' Nf pf (P ++ ds_ctx_f rd) <> None).
                  { intro H. rewrite Hdf in H. discriminate H. }
                  pose proof (IH P pf HP Hpre1) as HIHeq.
                  assert (Hlhs : decode_port_fuel (S f') Napp pf (P ++ ctx) = Some fu).
                  { rewrite HIHeq. rewrite Hdf. reflexivity. }
                   setoid_rewrite Hlhs. simpl.
                  assert (Hpre2 : decode_port_fuel f' Nf pa (P ++ ds_ctx_f rd) <> None).
                  { intro H. rewrite Hda in H. discriminate H. }
                  pose proof (IH P pa HP Hpre2) as HIHeq2.
                  assert (Hlhs2 : decode_port_fuel (S f') Napp pa (P ++ ctx) = Some ar).
                  { rewrite HIHeq2. rewrite Hda. reflexivity. }
                   setoid_rewrite Hlhs2. simpl.
                  reflexivity. }
               { (* arg decode = None: RHS = None, contradicts [HRHS] *)
                 assert (H0 : decode_port_fuel (S f') Nf (mm, 1) (P ++ ds_ctx_f rd) = None).
                 { rewrite (decode_port_fuel_compute (S f') Nf (mm, 1) (P ++ ds_ctx_f rd)
                          (Some (PC_App mm)) Hcl).
                   simpl.
                   rewrite Hlpf. simpl.
                   rewrite Hlpa. simpl.
                   rewrite Hdf. simpl.
                   rewrite Hda. simpl.
                   reflexivity. }
                 rewrite H0 in HRHS. exfalso. apply HRHS. reflexivity. }
             }
             { (* func decode = None: RHS = None, contradicts [HRHS] *)
               assert (H0 : decode_port_fuel (S f') Nf (mm, 1) (P ++ ds_ctx_f rd) = None).
               { rewrite (decode_port_fuel_compute (S f') Nf (mm, 1) (P ++ ds_ctx_f rd)
                        (Some (PC_App mm)) Hcl).
                 simpl.
                 rewrite Hlpf. simpl.
                 rewrite Hlpa. simpl.
                 rewrite Hdf. simpl.
                 reflexivity. }
               rewrite H0 in HRHS. exfalso. apply HRHS. reflexivity. }
           }
          { (* (mm, 2) free in [Nf]: RHS = None, contradicts [HRHS] *)
            assert (H0 : decode_port_fuel (S f') Nf (mm, 1) (P ++ ds_ctx_f rd) = None).
            { rewrite (decode_port_fuel_compute (S f') Nf (mm, 1) (P ++ ds_ctx_f rd)
                     (Some (PC_App mm)) Hcl).
              simpl.
              rewrite Hlpf. simpl.
              rewrite Hlpa. simpl.
              reflexivity. }
            rewrite H0 in HRHS. exfalso. apply HRHS. reflexivity. }
        }
        { (* (mm, 0) free in [Nf]: RHS = None, contradicts [HRHS] *)
          assert (H0 : decode_port_fuel (S f') Nf (mm, 1) (P ++ ds_ctx_f rd) = None).
          { rewrite (decode_port_fuel_compute (S f') Nf (mm, 1) (P ++ ds_ctx_f rd)
                   (Some (PC_App mm)) Hcl).
            simpl.
            rewrite Hlpf. simpl.
            reflexivity. }
          rewrite H0 in HRHS. exfalso. apply HRHS. reflexivity. }
       }
      { (* PC_Dup dd: both sides take a [D] hop, then the IH with the same [P] *)
        destruct (classify_Dup_facts Nf q (P ++ ds_ctx_f rd) dd Hcl) as [Hq Hlab].
        (* Hq : q = (dd, 1) \/ q = (dd, 2); Hlab : agent_label lam_agent Nf dd = Some D *)
        assert (Hlabapp : agent_label lam_agent Napp dd = Some D).
        { rewrite (app_agent_label dd).
          assert (Hneq : dd <> enc_k ra).
          { intro H.
            assert (Hhas : has_agent lam_agent Nf dd).
            { unfold has_agent. intro Hh. rewrite Hh in Hlab. discriminate Hlab. }
            apply (app_Nf_ids dd) in Hhas.
            destruct Hhas as [Hlo Hhi].
            assert (Hge : enc_k rf <= enc_k ra).
            { apply (enc_k_ge a (ds_ctx_a rd) (enc_k rf)). }
            rewrite H in Hhi.
            lia. }
          rewrite (proj2 (Nat.eqb_neq dd (enc_k ra)) Hneq).
          simpl.
          (* [dd] is a [D]-agent of [Nf], whose ids lie in [[ds_k rd .. enc_k rf)),
             disjoint from the [D]-net ids [[k .. ds_k rd)]; hence [dd] is
             absent from [ds_net rd]. *)
          assert (Hnone : agent_label lam_agent (ds_net rd) dd = None).
          { assert (Hno : agent_label lam_agent (ds_net rd) dd <> None -> False).
            { intro Hhas.
              apply (app_D_id_bound ctx 0 f a k dd) in Hhas.
              destruct Hhas as [Hlo Hhi].
              change (dd < ds_k rd) in Hhi.
              assert (HhasNf : has_agent lam_agent Nf dd).
              { unfold has_agent. intro Hh. rewrite Hh in Hlab. discriminate Hlab. }
              apply (app_Nf_ids dd) in HhasNf.
              destruct HhasNf as [Hlo2 Hhi2].
              lia. }
            destruct (agent_label lam_agent (ds_net rd) dd) as [la | ].
            { simpl. exfalso. apply Hno. intro H. discriminate H. }
            { reflexivity. } }
          assert (Hj1 : agent_label lam_agent (join (ds_net rd) Nf) dd = Some D).
          { apply (agent_label_join_right (ds_net rd) Nf dd) in Hnone.
            rewrite Hnone.
            exact Hlab. }
          exact (agent_label_join_left (join (ds_net rd) Nf) Na dd D Hj1). }
        assert (Hnctx : ~ In q (P ++ ctx)).
        { intro H.
          apply (proj1 (in_app_split _ _ P ctx)) in H.
          destruct H as [HqP | HqC].
          { (* q in P *)
            destruct Hq as [Hq1 | Hq2].
            { (* q = (dd, 1): port-number mismatch with (aa, 2) *)
              destruct (HP _ HqP) as [aa [Hqa Hag]].
              pose proof (f_equal (fun pr : port_ref => snd pr) Hqa) as Hsa.
              simpl in Hsa.
              pose proof (f_equal (fun pr : port_ref => snd pr) Hq1) as Hs1.
              simpl in Hs1.
              rewrite Hs1 in Hsa.
              exfalso. lia. }
            { (* q = (dd, 2): aa = dd, but aa is an [A] agent and dd a [D] agent *)
              destruct (HP _ HqP) as [aa [Hqa Hag]].
              pose proof (f_equal (fun pr : port_ref => fst pr) Hqa) as Hfa.
              simpl in Hfa.
              pose proof (f_equal (fun pr : port_ref => fst pr) Hq2) as Hf2.
              simpl in Hf2.
              rewrite Hf2 in Hfa.
              subst aa.
              rewrite Hlab in Hag.
              discriminate Hag. } }
          { (* q in ctx: fst q = dd >= ds_k rd >= k, but ctx ports have fst < k *)
            destruct Hq as [Hq1 | Hq2].
            { apply Hfresh in HqC.
              pose proof (f_equal (fun pr : port_ref => fst pr) Hq1) as Hf1.
              simpl in Hf1.
              rewrite Hf1 in HqC.
              assert (Hhas : has_agent lam_agent Nf dd).
              { unfold has_agent. intro Hh. rewrite Hh in Hlab. discriminate Hlab. }
              apply (app_Nf_ids dd) in Hhas.
              destruct Hhas as [Hlo Hhi].
              assert (Hge : k <= ds_k rd).
              { exact (ds_k_ge ctx 0 f a k). }
              lia. }
            { apply Hfresh in HqC.
              pose proof (f_equal (fun pr : port_ref => fst pr) Hq2) as Hf2.
              simpl in Hf2.
              rewrite Hf2 in HqC.
              assert (Hhas : has_agent lam_agent Nf dd).
              { unfold has_agent. intro Hh. rewrite Hh in Hlab. discriminate Hlab. }
              apply (app_Nf_ids dd) in Hhas.
              destruct Hhas as [Hlo Hhi].
              assert (Hge : k <= ds_k rd).
              { exact (ds_k_ge ctx 0 f a k). }
              lia. } } }
        assert (Hioapp : index_of q (P ++ ctx) = None).
        { apply (index_of_not_In q (P ++ ctx)). exact Hnctx. }
        assert (Hclapp : classify Napp q (P ++ ctx) = Some (PC_Dup dd)).
        { unfold classify.
          rewrite Hioapp.
          destruct Hq as [Hq1 | Hq2].
          { (* q = (dd, 1) *)
            rewrite Hq1.
            simpl.
            rewrite Hlabapp.
            simpl.
            reflexivity. }
          { (* q = (dd, 2) *)
            rewrite Hq2.
            simpl.
            rewrite Hlabapp.
            simpl.
            reflexivity. } }
        assert (HcompL : decode_port_fuel (S (S f')) Napp q (P ++ ctx) =
                 match link_partner Napp (dd, 0) with
                 | None => None
                 | Some pd => decode_port_fuel (S f') Napp pd (P ++ ctx)
                 end).
        { exact (decode_port_fuel_compute (S (S f')) Napp q (P ++ ctx)
                 (Some (PC_Dup dd)) Hclapp). }
        assert (HcompR : decode_port_fuel (S f') Nf q (P ++ ds_ctx_f rd) =
                 match link_partner Nf (dd, 0) with
                 | None => None
                 | Some pd => decode_port_fuel f' Nf pd (P ++ ds_ctx_f rd)
                 end).
        { exact (decode_port_fuel_compute (S f') Nf q (P ++ ds_ctx_f rd)
                 (Some (PC_Dup dd)) Hcl). }
        destruct (link_partner Nf (dd, 0)) as [pd | ] eqn:Hlp.
        { (* (dd, 0) linked: the partner is the same in [Napp], then the IH *)
          assert (Hlp' : link_partner Napp (dd, 0) = Some pd).
          { apply (app_func_partner_lift (dd, 0) pd Hlp). }
          rewrite HcompR in HRHS.
          (* HRHS : decode_port_fuel f' Nf pd (P ++ ds_ctx_f rd) <> None *)
          transitivity (decode_port_fuel (S f') Napp pd (P ++ ctx)).
          { (* LHS = decode_port_fuel (S f') Napp pd (P ++ ctx) *)
            rewrite HcompL. rewrite Hlp'. simpl. reflexivity. }
          { (* decode_port_fuel (S f') Napp pd (P ++ ctx) = RHS *)
            rewrite (IH P pd HP HRHS).
            rewrite <- HcompR.
            reflexivity. } }
        { (* (dd, 0) free in [Nf]: RHS = None, contradicts [HRHS] *)
          assert (H0 : decode_port_fuel (S f') Nf q (P ++ ds_ctx_f rd) = None).
          { exact HcompR. }
          rewrite H0 in HRHS. exfalso. apply HRHS. reflexivity. } }
    }
    { (* classify = None: RHS = None, contradicts [HRHS] *)
      assert (H0 : decode_port_fuel (S f') Nf q (P ++ ds_ctx_f rd) = None).
      { exact (decode_port_fuel_compute (S f') Nf q (P ++ ds_ctx_f rd)
               None Hcl). }
      rewrite H0 in HRHS. exfalso. apply HRHS. reflexivity. }
Qed.

Lemma app_arg_locality (P : list port_ref) (q : port_ref) (f' : nat)
    (HP : forall pr, In pr P -> exists a, pr = (a, 2) /\ agent_label lam_agent Na a = Some A)
    (HRHS : decode_port_fuel f' Na q (P ++ ds_ctx_a rd) <> None) :
  decode_port_fuel (S f') Napp q (P ++ ctx) = decode_port_fuel f' Na q (P ++ ds_ctx_a rd).
Proof.
  revert P q HP HRHS.
  induction f' as [|f' IH]; intros P q HP HRHS.
  - (* f' = 0: only [PC_Ref] can succeed with no fuel *)
    destruct (classify Na q (P ++ ds_ctx_a rd)) as [pc | ] eqn:Hcl.
    { destruct pc as [n | aa | mm | dd].
      { (* PC_Ref n: both sides read [Ref n] *)
        assert (Hio : index_of q (P ++ ds_ctx_a rd) = Some n).
        { apply (classify_Ref_facts Na q (P ++ ds_ctx_a rd) n). exact Hcl. }
        assert (Hrhs : decode_port_fuel 0 Na q (P ++ ds_ctx_a rd) = Some (Ref n)).
        { exact (decode_port_fuel_compute 0 Na q (P ++ ds_ctx_a rd)
                 (Some (PC_Ref n)) Hcl). }
        assert (Hinq : In q (P ++ ds_ctx_a rd)).
        { apply (index_of_some_In q (P ++ ds_ctx_a rd) n). exact Hio. }
        destruct (proj1 (in_app_split _ _ P (ds_ctx_a rd)) Hinq) as [Hinp | Hinds].
        { (* q in P: same index in [P ++ ctx] *)
          assert (HioP : index_of q P = Some n).
          { rewrite (index_of_app_head q P (ds_ctx_a rd) Hinp) in Hio.
            exact Hio. }
          assert (Hioctx : index_of q (P ++ ctx) = Some n).
          { rewrite (index_of_app_head q P ctx Hinp).
            exact HioP. }
          assert (Hclapp : classify Napp q (P ++ ctx) = Some (PC_Ref n)).
          { apply (index_classify_ref Napp q (P ++ ctx) n). exact Hioctx. }
          assert (Hlhs : decode_port_fuel 1 Napp q (P ++ ctx) = Some (Ref n)).
          { exact (decode_port_fuel_compute 1 Napp q (P ++ ctx)
                   (Some (PC_Ref n)) Hclapp). }
          rewrite Hlhs. rewrite Hrhs. reflexivity. }
        { (* q in the [f]-prepared context, not in [P] *)
          assert (Hnp : ~ In q P).
          { intro Hinp.
            destruct (HP _ Hinp) as [aa [Hqa Hag]].
            destruct (ds_ctx_a_elem ctx 0 f a k q Hinds) as [Hqc | [d [Hd Hqd]]].
            { (* q in ctx: fst q < k, but q = (a, 2) with a >= ds_k rd >= k *)
              apply Hfresh in Hqc.
              pose proof (f_equal (fun pr : port_ref => fst pr) Hqa) as Hfa.
              simpl in Hfa.
              rewrite Hfa in Hqc.
              assert (Hhas : has_agent lam_agent Na aa).
              { unfold has_agent. intro H. rewrite H in Hag. discriminate Hag. }
              apply (app_Na_ids aa) in Hhas.
              destruct Hhas as [Hlo Hhi].
              assert (Hge : k <= ds_k rd).
              { exact (ds_k_ge ctx 0 f a k). }
              assert (Hge2 : ds_k rd <= enc_k rf).
              { apply (enc_k_ge f (ds_ctx_f rd) (ds_k rd)). }
              lia. }
            { (* q = (d, 2) and q = (aa, 2): aa = d, but aa is an A-agent of Na, d a D-agent *)
              pose proof (f_equal (fun pr : port_ref => fst pr) Hqa) as Hfa.
              simpl in Hfa.
              pose proof (f_equal (fun pr : port_ref => fst pr) Hqd) as Hfd.
              simpl in Hfd.
              rewrite Hfa in Hfd.
              assert (Hhas : has_agent lam_agent Na aa).
              { unfold has_agent. intro H. rewrite H in Hag. discriminate Hag. }
              apply (app_Na_ids aa) in Hhas.
              destruct Hhas as [Hlo Hhi].
              rewrite Hfd in Hlo.
              assert (Hge2 : ds_k rd <= enc_k rf).
              { apply (enc_k_ge f (ds_ctx_f rd) (ds_k rd)). }
              destruct Hd as [Hdk Hdd].
              change (d < ds_k rd) in Hdd.
              exfalso. lia. } }
          assert (Htail : index_of q (P ++ ds_ctx_a rd) =
                     match index_of q (ds_ctx_a rd) with
                     | Some i => Some (length P + i)
                     | None => None
                     end).
          { exact (index_of_app_tail q P (ds_ctx_a rd) Hnp). }
          rewrite Htail in Hio.
          destruct (index_of q (ds_ctx_a rd)) as [i | ] eqn:Hio2.
          { (* Some i: n = length P + i *)
            simpl in Hio.
            injection Hio as Hni. subst n.
            assert (Hqin : In q (ds_ctx_a rd)). { exact Hinds. }
            destruct (In_nth_port (ds_ctx_a rd) q Hqin) as [j [Hjl Hqj]].
            assert (Hioj : index_of (nth_port (ds_ctx_a rd) j) (ds_ctx_a rd) = Some j).
            { apply (index_of_nth_port (ds_ctx_a rd) j).
              { apply (ds_ctx_a_nodup ctx 0 f a k Hfresh Hnodup). }
                            { exact Hjl. } }
            rewrite <- Hqj in Hioj.
            rewrite Hioj in Hio2.
            injection Hio2 as Hij. subst j.
            assert (Hilen : i < length ctx).
            { unfold rd in Hjl.
              rewrite (proj2 (prepare_Ds_len ctx 0 f a k)) in Hjl.
                            exact Hjl. }
            destruct (Nat.ltb 0 (use_count f i) && Nat.ltb 0 (use_count a i)) eqn:Hboth.
            { (* shared at slot i: q = (d, 1), a [D] output *)
              apply (proj1 (andb_true_iff _ _)) in Hboth.
              destruct Hboth as [Hf Ha].
              assert (Hsh : Nat.ltb 0 (use_count f i) = true
                         /\ Nat.ltb 0 (use_count a i) = true).
              { split; [exact Hf | exact Ha]. }
              destruct (prepare_Ds_shared ctx 0 f a k i Hilen Hsh)
                as [d [Hd [Hqf Hqa]]].
              unfold rd in Hqj.
              rewrite Hqa in Hqj.
              assert (Hnctx : ~ In q (P ++ ctx)).
              { intro H.
                apply (proj1 (in_app_split _ _ P ctx)) in H.
                destruct H as [HqP | HqC].
                { exfalso. apply Hnp. exact HqP. }
                { apply Hfresh in HqC.
                  pose proof (f_equal (fun pr : port_ref => fst pr) Hqj) as Hfq.
                  change (fst q = d) in Hfq.
                  rewrite Hfq in HqC.
                  destruct Hd as [Hlo Hhi].
                  lia. } }
              assert (Hioapp : index_of q (P ++ ctx) = None).
              { apply (index_of_not_In q (P ++ ctx)). exact Hnctx. }
              assert (Hlab : agent_label lam_agent Napp d = Some D).
              { rewrite (app_agent_label d).
                assert (Hneq : d <> enc_k ra).
                { intro H. subst d.
                  destruct Hd as [Hlo Hhi].
                  change (enc_k ra < ds_k rd) in Hhi.
                  assert (Hge1 : ds_k rd <= enc_k rf).
                  { apply (enc_k_ge f (ds_ctx_f rd) (ds_k rd)). }
                  assert (Hge2 : enc_k rf <= enc_k ra).
                  { apply (enc_k_ge a (ds_ctx_a rd) (enc_k rf)). }
                  lia. }
                rewrite (proj2 (Nat.eqb_neq d (enc_k ra)) Hneq).
                simpl.
                assert (Hdn : agent_label lam_agent (ds_net rd) d = Some D).
                { exact (ds_D_label ctx 0 f a k d Hd). }
                assert (Hj1 : agent_label lam_agent (join (ds_net rd) Nf) d = Some D).
                { exact (agent_label_join_left (ds_net rd) Nf d D Hdn). }
                exact (agent_label_join_left (join (ds_net rd) Nf) Na d D Hj1). }
              assert (Hclapp : classify Napp q (P ++ ctx) = Some (PC_Dup d)).
              { unfold classify.
                rewrite Hioapp.
                destruct q as [dq pq].
                pose proof (f_equal (fun pr : port_ref => fst pr) Hqj) as Hfq.
                simpl in Hfq.
                pose proof (f_equal (fun pr : port_ref => snd pr) Hqj) as Hsq.
                simpl in Hsq.
                subst dq. subst pq.
                simpl.
                rewrite Hlab.
                simpl.
                reflexivity. }
              assert (Hlink : In (mk_link (d, 0) (nth_port ctx i))
                             (nt_links (ds_net rd))).
              { exact (ds_D_link_pos ctx 0 f a k Hfresh i d Hilen Hd Hqf). }
              assert (Hlinkapp : In (mk_link (d, 0) (nth_port ctx i))
                             (nt_links Napp)).
              { rewrite app_nt_links.
                right. right.
                apply (proj2 (in_app_split _ _ (nt_links (ds_net rd) ++ nt_links Nf) (nt_links Na))).
                left.
                apply (proj2 (in_app_split _ _ (nt_links (ds_net rd)) (nt_links Nf))).
                left.
                exact Hlink. }
              assert (Hneq : (nth_port ctx i) <> (d, 0)).
              { intro H.
                apply (f_equal (fun pr : port_ref => fst pr)) in H.
                simpl in H.
                assert (Hfctx : fst (nth_port ctx i) < k).
                { apply Hfresh.
                  apply (nth_port_In ctx i). exact Hilen. }
                destruct Hd as [Hlo Hhi].
                lia. }
              assert (Hlpapp : link_partner Napp (d, 0) = Some (nth_port ctx i)).
              { apply (link_partner_find Napp (d, 0) (nth_port ctx i) Hneq).
                { exists (mk_link (d, 0) (nth_port ctx i)).
                  split.
                  { exact Hlinkapp. }
                  { split.
                    { apply (proj1 (mk_link_ends (d, 0) (nth_port ctx i))). }
                    { apply (proj2 (mk_link_ends (d, 0) (nth_port ctx i))). } } }
                { destruct app_full_netok as [Hrelfull _ _ _ _ _ _].
                  apply (rwf_ports_puamo Napp ctx Hrelfull (d, 0)). } }
              assert (Hcomp : decode_port_fuel 1 Napp q (P ++ ctx) =
                       match link_partner Napp (d, 0) with
                       | None => None
                       | Some pd => decode_port_fuel 0 Napp pd (P ++ ctx)
                       end).
              { exact (decode_port_fuel_compute 1 Napp q (P ++ ctx)
                       (Some (PC_Dup d)) Hclapp). }
              rewrite Hcomp.
              rewrite Hlpapp.
              simpl.
              assert (Hnp3 : ~ In (nth_port ctx i) P).
              { intro Hinp.
                destruct (HP _ Hinp) as [aa [Hqa' Hag']].
                assert (Hfctx : fst (nth_port ctx i) < k).
                { apply Hfresh.
                  apply (nth_port_In ctx i). exact Hilen. }
                pose proof (f_equal (fun pr : port_ref => fst pr) Hqa') as Hfa.
                simpl in Hfa.
                rewrite Hfa in Hfctx.
                assert (Hhas : has_agent lam_agent Na aa).
                { unfold has_agent. intro H. rewrite H in Hag'. discriminate Hag'. }
                apply (app_Na_ids aa) in Hhas.
                destruct Hhas as [Hlo Hhi].
                assert (Hge : k <= ds_k rd).
                { exact (ds_k_ge ctx 0 f a k). }
                assert (Hge2 : ds_k rd <= enc_k rf).
                { apply (enc_k_ge f (ds_ctx_f rd) (ds_k rd)). }
                lia. }
              assert (Hioctx : index_of (nth_port ctx i) (P ++ ctx) = Some (length P + i)).
              { rewrite (index_of_app_tail (nth_port ctx i) P ctx Hnp3).
                rewrite (index_of_nth_port ctx i Hnodup Hilen).
                simpl.
                reflexivity. }
              assert (Hclref : classify Napp (nth_port ctx i) (P ++ ctx)
                       = Some (PC_Ref (length P + i))).
              { apply (index_classify_ref Napp (nth_port ctx i) (P ++ ctx) (length P + i)).
                exact Hioctx. }
              unfold decode_port_fuel.
              rewrite Hclref, Hcl.
              simpl.
              reflexivity. }
            { (* not shared at slot i: q = nth_port ctx i, a context port *)
              assert (Hns : ~ (Nat.ltb 0 (use_count f i) = true
                         /\ Nat.ltb 0 (use_count a i) = true)).
              { intro H.
                assert (Htrue : Nat.ltb 0 (use_count f i) && Nat.ltb 0 (use_count a i) = true).
                { apply (proj2 (andb_true_iff _ _)). exact H. }
                rewrite Htrue in Hboth.
                discriminate Hboth. }
              destruct (prepare_Ds_nonshared ctx 0 f a k i Hilen Hns) as [Hqf Hqa].
              unfold rd in Hqj.
              rewrite Hqa in Hqj.
              assert (Hqinctx : In q ctx).
              { rewrite Hqj.
                apply (nth_port_In ctx i). exact Hilen. }
              assert (Hnp2 : ~ In q P).
              { intro Hinp.
                destruct (HP _ Hinp) as [aa [Hqa' Hag']].
                apply Hfresh in Hqinctx.
                pose proof (f_equal (fun pr : port_ref => fst pr) Hqa') as Hfa.
                simpl in Hfa.
                rewrite Hfa in Hqinctx.
                assert (Hhas : has_agent lam_agent Na aa).
                { unfold has_agent. intro H. rewrite H in Hag'. discriminate Hag'. }
                apply (app_Na_ids aa) in Hhas.
                destruct Hhas as [Hlo Hhi].
                assert (Hge : k <= ds_k rd).
                { exact (ds_k_ge ctx 0 f a k). }
                assert (Hge2 : ds_k rd <= enc_k rf).
                { apply (enc_k_ge f (ds_ctx_f rd) (ds_k rd)). }
                lia. }
              assert (Hioctx : index_of q (P ++ ctx) = Some (length P + i)).
              { rewrite (index_of_app_tail q P ctx Hnp2).
                rewrite Hqj.
                rewrite (index_of_nth_port ctx i Hnodup Hilen).
                simpl.
                reflexivity. }
              assert (Hclapp : classify Napp q (P ++ ctx) = Some (PC_Ref (length P + i))).
              { apply (index_classify_ref Napp q (P ++ ctx) (length P + i)).
                exact Hioctx. }
              unfold decode_port_fuel.
              rewrite Hclapp, Hcl.
              simpl.
              reflexivity. } }
          { (* None: contradicts [Hio] *)
            simpl in Hio.
            discriminate Hio. } } } 
      { (* PC_Abs aa: no fuel -> None *)
        assert (Hcl' : classify Na q (P ++ ds_ctx_a rd) = Some (PC_Abs aa)).
        { exact Hcl. }
        assert (H0 : decode_port_fuel 0 Na q (P ++ ds_ctx_a rd) = None).
        { exact (decode_port_fuel_compute 0 Na q (P ++ ds_ctx_a rd)
                 (Some (PC_Abs aa)) Hcl'). }
        rewrite H0 in HRHS. exfalso. apply HRHS. reflexivity. }
      { (* PC_App mm: no fuel -> None *)
        assert (Hcl' : classify Na q (P ++ ds_ctx_a rd) = Some (PC_App mm)).
        { exact Hcl. }
        assert (H0 : decode_port_fuel 0 Na q (P ++ ds_ctx_a rd) = None).
        { exact (decode_port_fuel_compute 0 Na q (P ++ ds_ctx_a rd)
                 (Some (PC_App mm)) Hcl'). }
        rewrite H0 in HRHS. exfalso. apply HRHS. reflexivity. }
      { (* PC_Dup dd: no fuel -> None *)
        assert (Hcl' : classify Na q (P ++ ds_ctx_a rd) = Some (PC_Dup dd)).
        { exact Hcl. }
        assert (H0 : decode_port_fuel 0 Na q (P ++ ds_ctx_a rd) = None).
        { exact (decode_port_fuel_compute 0 Na q (P ++ ds_ctx_a rd)
                 (Some (PC_Dup dd)) Hcl'). }
        rewrite H0 in HRHS. exfalso. apply HRHS. reflexivity. }
    }
    { (* classify = None *)
      assert (H0 : decode_port_fuel 0 Na q (P ++ ds_ctx_a rd) = None).
      { unfold decode_port_fuel. rewrite Hcl. simpl. reflexivity. }
      rewrite H0 in HRHS. exfalso. apply HRHS. reflexivity. }
  - (* f' = S f': the general step *)
    destruct (classify Na q (P ++ ds_ctx_a rd)) as [pc | ] eqn:Hcl.
    { destruct pc as [n | aa | mm | dd].
      { (* PC_Ref n: both sides read [Ref n] *)
        assert (Hio : index_of q (P ++ ds_ctx_a rd) = Some n).
        { apply (classify_Ref_facts Na q (P ++ ds_ctx_a rd) n). exact Hcl. }
        assert (Hrhs : decode_port_fuel (S f') Na q (P ++ ds_ctx_a rd) = Some (Ref n)).
        { exact (decode_port_fuel_compute (S f') Na q (P ++ ds_ctx_a rd)
                 (Some (PC_Ref n)) Hcl). }
        assert (Hinq : In q (P ++ ds_ctx_a rd)).
        { apply (index_of_some_In q (P ++ ds_ctx_a rd) n). exact Hio. }
        destruct (proj1 (in_app_split _ _ P (ds_ctx_a rd)) Hinq) as [Hinp | Hinds].
        { (* q in P: same index in [P ++ ctx] *)
          assert (HioP : index_of q P = Some n).
          { rewrite (index_of_app_head q P (ds_ctx_a rd) Hinp) in Hio.
            exact Hio. }
          assert (Hioctx : index_of q (P ++ ctx) = Some n).
          { rewrite (index_of_app_head q P ctx Hinp).
            exact HioP. }
          assert (Hclapp : classify Napp q (P ++ ctx) = Some (PC_Ref n)).
          { apply (index_classify_ref Napp q (P ++ ctx) n). exact Hioctx. }
          assert (Hlhs : decode_port_fuel (S (S f')) Napp q (P ++ ctx) = Some (Ref n)).
          { exact (decode_port_fuel_compute (S (S f')) Napp q (P ++ ctx)
                   (Some (PC_Ref n)) Hclapp). }
          rewrite Hlhs. rewrite Hrhs. reflexivity. }
        { (* q in the [f]-prepared context, not in [P] *)
          assert (Hnp : ~ In q P).
          { intro Hinp.
            destruct (HP _ Hinp) as [aa [Hqa Hag]].
            destruct (ds_ctx_a_elem ctx 0 f a k q Hinds) as [Hqc | [d [Hd Hqd]]].
            { (* q in ctx: fst q < k, but q = (a, 2) with a >= ds_k rd >= k *)
              apply Hfresh in Hqc.
              pose proof (f_equal (fun pr : port_ref => fst pr) Hqa) as Hfa.
              simpl in Hfa.
              rewrite Hfa in Hqc.
              assert (Hhas : has_agent lam_agent Na aa).
              { unfold has_agent. intro H. rewrite H in Hag. discriminate Hag. }
              apply (app_Na_ids aa) in Hhas.
              destruct Hhas as [Hlo Hhi].
              assert (Hge : k <= ds_k rd).
              { exact (ds_k_ge ctx 0 f a k). }
              assert (Hge2 : ds_k rd <= enc_k rf).
              { apply (enc_k_ge f (ds_ctx_f rd) (ds_k rd)). }
              lia. }
            { (* q = (d, 2) and q = (aa, 2): aa = d, but aa is an A-agent of Na, d a D-agent *)
              pose proof (f_equal (fun pr : port_ref => fst pr) Hqa) as Hfa.
              simpl in Hfa.
              pose proof (f_equal (fun pr : port_ref => fst pr) Hqd) as Hfd.
              simpl in Hfd.
              rewrite Hfa in Hfd.
              assert (Hhas : has_agent lam_agent Na aa).
              { unfold has_agent. intro H. rewrite H in Hag. discriminate Hag. }
              apply (app_Na_ids aa) in Hhas.
              destruct Hhas as [Hlo Hhi].
              rewrite Hfd in Hlo.
              assert (Hge2 : ds_k rd <= enc_k rf).
              { apply (enc_k_ge f (ds_ctx_f rd) (ds_k rd)). }
              destruct Hd as [Hdk Hdd].
              change (d < ds_k rd) in Hdd.
              exfalso. lia. } }
          assert (Htail : index_of q (P ++ ds_ctx_a rd) =
                     match index_of q (ds_ctx_a rd) with
                     | Some i => Some (length P + i)
                     | None => None
                     end).
          { exact (index_of_app_tail q P (ds_ctx_a rd) Hnp). }
          rewrite Htail in Hio.
          destruct (index_of q (ds_ctx_a rd)) as [i | ] eqn:Hio2.
          { (* Some i: n = length P + i *)
            simpl in Hio.
            injection Hio as Hni. subst n.
            assert (Hqin : In q (ds_ctx_a rd)). { exact Hinds. }
            destruct (In_nth_port (ds_ctx_a rd) q Hqin) as [j [Hjl Hqj]].
            assert (Hioj : index_of (nth_port (ds_ctx_a rd) j) (ds_ctx_a rd) = Some j).
            { apply (index_of_nth_port (ds_ctx_a rd) j).
              { apply (ds_ctx_a_nodup ctx 0 f a k Hfresh Hnodup). }
                            { exact Hjl. } }
            rewrite <- Hqj in Hioj.
            rewrite Hioj in Hio2.
            injection Hio2 as Hij. subst j.
            assert (Hilen : i < length ctx).
            { unfold rd in Hjl.
              rewrite (proj2 (prepare_Ds_len ctx 0 f a k)) in Hjl.
                            exact Hjl. }
            destruct (Nat.ltb 0 (use_count f i) && Nat.ltb 0 (use_count a i)) eqn:Hboth.
            { (* shared at slot i: q = (d, 1), a [D] output *)
              apply (proj1 (andb_true_iff _ _)) in Hboth.
              destruct Hboth as [Hf Ha].
              assert (Hsh : Nat.ltb 0 (use_count f i) = true
                         /\ Nat.ltb 0 (use_count a i) = true).
              { split; [exact Hf | exact Ha]. }
              destruct (prepare_Ds_shared ctx 0 f a k i Hilen Hsh)
                as [d [Hd [Hqf Hqa]]].
              unfold rd in Hqj.
              rewrite Hqa in Hqj.
              assert (Hnctx : ~ In q (P ++ ctx)).
              { intro H.
                apply (proj1 (in_app_split _ _ P ctx)) in H.
                destruct H as [HqP | HqC].
                { exfalso. apply Hnp. exact HqP. }
                { apply Hfresh in HqC.
                  pose proof (f_equal (fun pr : port_ref => fst pr) Hqj) as Hfq.
                  change (fst q = d) in Hfq.
                  rewrite Hfq in HqC.
                  destruct Hd as [Hlo Hhi].
                  lia. } }
              assert (Hioapp : index_of q (P ++ ctx) = None).
              { apply (index_of_not_In q (P ++ ctx)). exact Hnctx. }
              assert (Hlab : agent_label lam_agent Napp d = Some D).
              { rewrite (app_agent_label d).
                assert (Hneq : d <> enc_k ra).
                { intro H. subst d.
                  destruct Hd as [Hlo Hhi].
                  change (enc_k ra < ds_k rd) in Hhi.
                  assert (Hge1 : ds_k rd <= enc_k rf).
                  { apply (enc_k_ge f (ds_ctx_f rd) (ds_k rd)). }
                  assert (Hge2 : enc_k rf <= enc_k ra).
                  { apply (enc_k_ge a (ds_ctx_a rd) (enc_k rf)). }
                  lia. }
                rewrite (proj2 (Nat.eqb_neq d (enc_k ra)) Hneq).
                simpl.
                assert (Hdn : agent_label lam_agent (ds_net rd) d = Some D).
                { exact (ds_D_label ctx 0 f a k d Hd). }
                assert (Hj1 : agent_label lam_agent (join (ds_net rd) Nf) d = Some D).
                { exact (agent_label_join_left (ds_net rd) Nf d D Hdn). }
                exact (agent_label_join_left (join (ds_net rd) Nf) Na d D Hj1). }
              assert (Hclapp : classify Napp q (P ++ ctx) = Some (PC_Dup d)).
              { unfold classify.
                rewrite Hioapp.
                destruct q as [dq pq].
                pose proof (f_equal (fun pr : port_ref => fst pr) Hqj) as Hfq.
                simpl in Hfq.
                pose proof (f_equal (fun pr : port_ref => snd pr) Hqj) as Hsq.
                simpl in Hsq.
                subst dq. subst pq.
                simpl.
                rewrite Hlab.
                simpl.
                reflexivity. }
              assert (Hlink : In (mk_link (d, 0) (nth_port ctx i))
                             (nt_links (ds_net rd))).
              { exact (ds_D_link_pos ctx 0 f a k Hfresh i d Hilen Hd Hqf). }
              assert (Hlinkapp : In (mk_link (d, 0) (nth_port ctx i))
                             (nt_links Napp)).
              { rewrite app_nt_links.
                right. right.
                apply (proj2 (in_app_split _ _ (nt_links (ds_net rd) ++ nt_links Nf) (nt_links Na))).
                left.
                apply (proj2 (in_app_split _ _ (nt_links (ds_net rd)) (nt_links Nf))).
                left.
                exact Hlink. }
              assert (Hneq : (nth_port ctx i) <> (d, 0)).
              { intro H.
                apply (f_equal (fun pr : port_ref => fst pr)) in H.
                simpl in H.
                assert (Hfctx : fst (nth_port ctx i) < k).
                { apply Hfresh.
                  apply (nth_port_In ctx i). exact Hilen. }
                destruct Hd as [Hlo Hhi].
                lia. }
              assert (Hlpapp : link_partner Napp (d, 0) = Some (nth_port ctx i)).
              { apply (link_partner_find Napp (d, 0) (nth_port ctx i) Hneq).
                { exists (mk_link (d, 0) (nth_port ctx i)).
                  split.
                  { exact Hlinkapp. }
                  { split.
                    { apply (proj1 (mk_link_ends (d, 0) (nth_port ctx i))). }
                    { apply (proj2 (mk_link_ends (d, 0) (nth_port ctx i))). } } }
                { destruct app_full_netok as [Hrelfull _ _ _ _ _ _].
                  apply (rwf_ports_puamo Napp ctx Hrelfull (d, 0)). } }
              assert (Hcomp : decode_port_fuel (S (S f')) Napp q (P ++ ctx) =
                       match link_partner Napp (d, 0) with
                       | None => None
                       | Some pd => decode_port_fuel (S f') Napp pd (P ++ ctx)
                       end).
              { exact (decode_port_fuel_compute (S (S f')) Napp q (P ++ ctx)
                       (Some (PC_Dup d)) Hclapp). }
              rewrite Hcomp.
              rewrite Hlpapp.
              simpl.
              assert (Hnp3 : ~ In (nth_port ctx i) P).
              { intro Hinp.
                destruct (HP _ Hinp) as [aa [Hqa' Hag']].
                assert (Hfctx : fst (nth_port ctx i) < k).
                { apply Hfresh.
                  apply (nth_port_In ctx i). exact Hilen. }
                pose proof (f_equal (fun pr : port_ref => fst pr) Hqa') as Hfa.
                simpl in Hfa.
                rewrite Hfa in Hfctx.
                assert (Hhas : has_agent lam_agent Na aa).
                { unfold has_agent. intro H. rewrite H in Hag'. discriminate Hag'. }
                apply (app_Na_ids aa) in Hhas.
                destruct Hhas as [Hlo Hhi].
                assert (Hge : k <= ds_k rd).
                { exact (ds_k_ge ctx 0 f a k). }
                assert (Hge2 : ds_k rd <= enc_k rf).
                { apply (enc_k_ge f (ds_ctx_f rd) (ds_k rd)). }
                lia. }
              assert (Hioctx : index_of (nth_port ctx i) (P ++ ctx) = Some (length P + i)).
              { rewrite (index_of_app_tail (nth_port ctx i) P ctx Hnp3).
                rewrite (index_of_nth_port ctx i Hnodup Hilen).
                simpl.
                reflexivity. }
              assert (Hclref : classify Napp (nth_port ctx i) (P ++ ctx)
                       = Some (PC_Ref (length P + i))).
              { apply (index_classify_ref Napp (nth_port ctx i) (P ++ ctx) (length P + i)).
                exact Hioctx. }
              unfold decode_port_fuel.
              rewrite Hclref, Hcl.
              simpl.
              reflexivity. }
            { (* not shared at slot i: q = nth_port ctx i, a context port *)
              assert (Hns : ~ (Nat.ltb 0 (use_count f i) = true
                         /\ Nat.ltb 0 (use_count a i) = true)).
              { intro H.
                assert (Htrue : Nat.ltb 0 (use_count f i) && Nat.ltb 0 (use_count a i) = true).
                { apply (proj2 (andb_true_iff _ _)). exact H. }
                rewrite Htrue in Hboth.
                discriminate Hboth. }
              destruct (prepare_Ds_nonshared ctx 0 f a k i Hilen Hns) as [Hqf Hqa].
              unfold rd in Hqj.
              rewrite Hqa in Hqj.
              assert (Hqinctx : In q ctx).
              { rewrite Hqj.
                apply (nth_port_In ctx i). exact Hilen. }
              assert (Hnp2 : ~ In q P).
              { intro Hinp.
                destruct (HP _ Hinp) as [aa [Hqa' Hag']].
                apply Hfresh in Hqinctx.
                pose proof (f_equal (fun pr : port_ref => fst pr) Hqa') as Hfa.
                simpl in Hfa.
                rewrite Hfa in Hqinctx.
                assert (Hhas : has_agent lam_agent Na aa).
                { unfold has_agent. intro H. rewrite H in Hag'. discriminate Hag'. }
                apply (app_Na_ids aa) in Hhas.
                destruct Hhas as [Hlo Hhi].
                assert (Hge : k <= ds_k rd).
                { exact (ds_k_ge ctx 0 f a k). }
                assert (Hge2 : ds_k rd <= enc_k rf).
                { apply (enc_k_ge f (ds_ctx_f rd) (ds_k rd)). }
                lia. }
              assert (Hioctx : index_of q (P ++ ctx) = Some (length P + i)).
              { rewrite (index_of_app_tail q P ctx Hnp2).
                rewrite Hqj.
                rewrite (index_of_nth_port ctx i Hnodup Hilen).
                simpl.
                reflexivity. }
              assert (Hclapp : classify Napp q (P ++ ctx) = Some (PC_Ref (length P + i))).
              { apply (index_classify_ref Napp q (P ++ ctx) (length P + i)).
                exact Hioctx. }
              unfold decode_port_fuel.
              rewrite Hclapp, Hcl.
              simpl.
              reflexivity. } }
          { (* None: contradicts [Hio] *)
            simpl in Hio.
            discriminate Hio. } } } 
      { (* PC_Abs aa: q = (aa, 0), aa an [A]-agent of [Na]; both sides take an
          [Abs] hop to the partner of [(aa, 1)], then the IH with [P' = (aa, 2) :: P] *)
        destruct (classify_Abs_facts Na q (P ++ ds_ctx_a rd) aa Hcl) as [Hq Hlab].
        subst q.
        assert (Hlabapp : agent_label lam_agent Napp aa = Some A).
        { rewrite (app_agent_label aa).
          assert (Hneq : aa <> enc_k ra).
          { intro H.
            assert (Hhas : has_agent lam_agent Na aa).
            { unfold has_agent. intro Hh. rewrite Hh in Hlab. discriminate Hlab. }
            apply (app_Na_ids aa) in Hhas.
            destruct Hhas as [Hlo Hhi].
            assert (Hge : enc_k rf <= enc_k ra).
            { apply (enc_k_ge a (ds_ctx_a rd) (enc_k rf)). }
            rewrite H in Hhi.
            lia. }
          rewrite (proj2 (Nat.eqb_neq aa (enc_k ra)) Hneq).
          simpl.
          assert (Hnone : agent_label lam_agent (ds_net rd) aa = None).
          { assert (Hno : agent_label lam_agent (ds_net rd) aa <> None -> False).
            { intro Hhas.
              apply (app_D_id_bound ctx 0 f a k aa) in Hhas.
              destruct Hhas as [Hlo Hhi].
              change (aa < ds_k rd) in Hhi.
              assert (HhasNa : has_agent lam_agent Na aa).
              { unfold has_agent. intro Hh. rewrite Hh in Hlab. discriminate Hlab. }
              apply (app_Na_ids aa) in HhasNa.
              destruct HhasNa as [Hlo2 Hhi2].
              assert (Hge2 : ds_k rd <= enc_k rf).
              { apply (enc_k_ge f (ds_ctx_f rd) (ds_k rd)). }
              lia. }
            destruct (agent_label lam_agent (ds_net rd) aa) as [la | ].
            { simpl. exfalso. apply Hno. intro H. discriminate H. }
            { reflexivity. } }
          assert (Hnonef : agent_label lam_agent Nf aa = None).
            { assert (Hno : agent_label lam_agent Nf aa <> None -> False).
              { intro Hhas.
                apply (app_Nf_ids aa) in Hhas.
                destruct Hhas as [Hlo Hhi].
                assert (HhasNa : has_agent lam_agent Na aa).
                { unfold has_agent. intro Hh. rewrite Hh in Hlab. discriminate Hlab. }
                apply (app_Na_ids aa) in HhasNa.
                destruct HhasNa as [Hlo2 Hhi2].
                lia. }
              destruct (agent_label lam_agent Nf aa) as [la | ].
              { simpl. exfalso. apply Hno. intro H. discriminate H. }
              { reflexivity. } }
          assert (Hnonej : agent_label lam_agent (join (ds_net rd) Nf) aa = None).
            { apply (agent_label_join_right (ds_net rd) Nf aa) in Hnone.
              rewrite Hnone.
              exact Hnonef. }
          rewrite (agent_label_join_right (join (ds_net rd) Nf) Na aa Hnonej).
          exact Hlab. }
        assert (Hnctx : ~ In (aa, 0) (P ++ ctx)).
        { intro H.
          apply (proj1 (in_app_split _ _ P ctx)) in H.
          destruct H as [HqP | HqC].
          { (* (aa, 0) in P: port-number mismatch with (a, 2) *)
            destruct (HP _ HqP) as [a' [Hqa Hag]].
            pose proof (f_equal (fun pr : port_ref => snd pr) Hqa) as Hsa.
            simpl in Hsa.
            discriminate Hsa. }
          { (* (aa, 0) in ctx: fst aa >= ds_k rd >= k, but ctx ports have fst < k *)
            apply Hfresh in HqC.
            change (aa < k) in HqC.
            assert (Hhas : has_agent lam_agent Na aa).
            { unfold has_agent. intro Hh. rewrite Hh in Hlab. discriminate Hlab. }
            apply (app_Na_ids aa) in Hhas.
            destruct Hhas as [Hlo Hhi].
            assert (Hge : k <= ds_k rd).
            { exact (ds_k_ge ctx 0 f a k). }
            assert (Hge2 : ds_k rd <= enc_k rf).
            { apply (enc_k_ge f (ds_ctx_f rd) (ds_k rd)). }
            lia. } }
        assert (Hioapp : index_of (aa, 0) (P ++ ctx) = None).
        { apply (index_of_not_In (aa, 0) (P ++ ctx)). exact Hnctx. }
        assert (Hclapp : classify Napp (aa, 0) (P ++ ctx) = Some (PC_Abs aa)).
        { unfold classify.
          rewrite Hioapp.
          simpl.
          rewrite Hlabapp.
          simpl.
          reflexivity. }
        assert (HcompL : decode_port_fuel (S (S f')) Napp (aa, 0) (P ++ ctx) =
                 match link_partner Napp (aa, 1) with
                 | None => None
                 | Some pb =>
                     match decode_port_fuel (S f') Napp pb ((aa, 2) :: P ++ ctx) with
                     | None => None
                     | Some b => Some (Abs b)
                     end
                 end).
        { exact (decode_port_fuel_compute (S (S f')) Napp (aa, 0) (P ++ ctx)
                 (Some (PC_Abs aa)) Hclapp). }
        assert (HcompR : decode_port_fuel (S f') Na (aa, 0) (P ++ ds_ctx_a rd) =
                 match link_partner Na (aa, 1) with
                 | None => None
                 | Some pb =>
                     match decode_port_fuel f' Na pb ((aa, 2) :: P ++ ds_ctx_a rd) with
                     | None => None
                     | Some b => Some (Abs b)
                     end
                 end).
        { exact (decode_port_fuel_compute (S f') Na (aa, 0) (P ++ ds_ctx_a rd)
                 (Some (PC_Abs aa)) Hcl). }
        destruct (link_partner Na (aa, 1)) as [pb | ] eqn:Hlp.
        { (* (aa, 1) linked: the partner is the same in [Napp], then the IH
             with [P' = (aa, 2) :: P] *)
          assert (Hlp' : link_partner Napp (aa, 1) = Some pb).
          { apply (app_arg_partner_lift (aa, 1) pb Hlp). }
          rewrite HcompR in HRHS.
          (* HRHS : (match decode_port_fuel f' Na pb ((aa, 2) :: P ++ ds_ctx_a rd)
                     *          with | None => None | Some b => Some (Abs b) end) <> None *)
           rewrite HcompL. rewrite HcompR.
           rewrite Hlp'.
           simpl.
           f_equal.
           simpl.
           (* goal: decode_port_fuel (S f') Napp pb ((aa, 2) :: P ++ ctx)
                    = decode_port_fuel f' Na pb ((aa, 2) :: P ++ ds_ctx_a rd) *)
           assert (HP' : forall pr, In pr ((aa, 2) :: P) ->
                      exists a, pr = (a, 2) /\ agent_label lam_agent Na a = Some A).
           { intros pr Hpr.
             destruct Hpr as [Hpr0 | Hprrest].
             { subst pr.
               exists aa.
               split.
               { reflexivity. }
               { exact Hlab. } }
             { exact (HP _ Hprrest). } }
           assert (Hpre : decode_port_fuel f' Na pb ((aa, 2) :: P ++ ds_ctx_a rd) <> None).
           { intro H.
             rewrite H in HRHS.
             simpl in HRHS.
             exfalso. apply HRHS. reflexivity. }
           pose proof (IH ((aa, 2) :: P) pb HP' Hpre) as HIHeq.
           simpl in HIHeq.
           rewrite HIHeq at 1.
           reflexivity. }
        { (* (aa, 1) free in [Na]: RHS = None, contradicts [HRHS] *)
          assert (H0 : decode_port_fuel (S f') Na (aa, 0) (P ++ ds_ctx_a rd) = None).
          { exact HcompR. }
          rewrite H0 in HRHS. exfalso. apply HRHS. reflexivity. } }
      { (* PC_App mm: q = (mm, 1), mm an [A]-agent of [Na]; both sides take an
          [App] hop to the partners of [(mm, 0)] and [(mm, 2)], then the IH
          twice with [P] unchanged. Destructing the [Na] partners reduces
          [HcompR] in each branch, so the [None] branches contradict [HRHS]
          directly. *)
        destruct (classify_App_facts Na q (P ++ ds_ctx_a rd) mm Hcl) as [Hq Hlab].
        subst q.
        assert (Hlabapp : agent_label lam_agent Napp mm = Some A).
        { rewrite (app_agent_label mm).
          assert (Hneq : mm <> enc_k ra).
          { intro H.
            assert (Hhas : has_agent lam_agent Na mm).
            { unfold has_agent. intro Hh. rewrite Hh in Hlab. discriminate Hlab. }
            apply (app_Na_ids mm) in Hhas.
            destruct Hhas as [Hlo Hhi].
            assert (Hge : enc_k rf <= enc_k ra).
            { apply (enc_k_ge a (ds_ctx_a rd) (enc_k rf)). }
            rewrite H in Hhi.
            lia. }
          rewrite (proj2 (Nat.eqb_neq mm (enc_k ra)) Hneq).
          simpl.
          assert (Hnone : agent_label lam_agent (ds_net rd) mm = None).
          { assert (Hno : agent_label lam_agent (ds_net rd) mm <> None -> False).
            { intro Hhas.
              apply (app_D_id_bound ctx 0 f a k mm) in Hhas.
              destruct Hhas as [Hlo Hhi].
              change (mm < ds_k rd) in Hhi.
              assert (HhasNa : has_agent lam_agent Na mm).
              { unfold has_agent. intro Hh. rewrite Hh in Hlab. discriminate Hlab. }
              apply (app_Na_ids mm) in HhasNa.
              destruct HhasNa as [Hlo2 Hhi2].
              assert (Hge2 : ds_k rd <= enc_k rf).
              { apply (enc_k_ge f (ds_ctx_f rd) (ds_k rd)). }
              lia. }
            destruct (agent_label lam_agent (ds_net rd) mm) as [la | ].
            { simpl. exfalso. apply Hno. intro H. discriminate H. }
            { reflexivity. } }
          assert (Hnonef : agent_label lam_agent Nf mm = None).
            { assert (Hno : agent_label lam_agent Nf mm <> None -> False).
              { intro Hhas.
                apply (app_Nf_ids mm) in Hhas.
                destruct Hhas as [Hlo Hhi].
                assert (HhasNa : has_agent lam_agent Na mm).
                { unfold has_agent. intro Hh. rewrite Hh in Hlab. discriminate Hlab. }
                apply (app_Na_ids mm) in HhasNa.
                destruct HhasNa as [Hlo2 Hhi2].
                lia. }
              destruct (agent_label lam_agent Nf mm) as [la | ].
              { simpl. exfalso. apply Hno. intro H. discriminate H. }
              { reflexivity. } }
          assert (Hnonej : agent_label lam_agent (join (ds_net rd) Nf) mm = None).
            { apply (agent_label_join_right (ds_net rd) Nf mm) in Hnone.
              rewrite Hnone.
              exact Hnonef. }
          rewrite (agent_label_join_right (join (ds_net rd) Nf) Na mm Hnonej).
          exact Hlab. }
        assert (Hnctx : ~ In (mm, 1) (P ++ ctx)).
        { intro H.
          apply (proj1 (in_app_split _ _ P ctx)) in H.
          destruct H as [HqP | HqC].
          { (* (mm, 1) in P: port-number mismatch with (a, 2) *)
            destruct (HP _ HqP) as [a' [Hqa Hag']].
            pose proof (f_equal (fun pr : port_ref => snd pr) Hqa) as Hsa.
            simpl in Hsa.
            discriminate Hsa. }
          { (* (mm, 1) in ctx: fst mm >= ds_k rd >= k, but ctx ports have fst < k *)
            apply Hfresh in HqC.
            change (mm < k) in HqC.
            assert (Hhas : has_agent lam_agent Na mm).
            { unfold has_agent. intro Hh. rewrite Hh in Hlab. discriminate Hlab. }
            apply (app_Na_ids mm) in Hhas.
            destruct Hhas as [Hlo Hhi].
            assert (Hge : k <= ds_k rd).
            { exact (ds_k_ge ctx 0 f a k). }
            assert (Hge2 : ds_k rd <= enc_k rf).
            { apply (enc_k_ge f (ds_ctx_f rd) (ds_k rd)). }
            lia. } }
        assert (Hioapp : index_of (mm, 1) (P ++ ctx) = None).
        { apply (index_of_not_In (mm, 1) (P ++ ctx)). exact Hnctx. }
        assert (Hclapp : classify Napp (mm, 1) (P ++ ctx) = Some (PC_App mm)).
        { unfold classify.
          rewrite Hioapp.
          simpl.
          rewrite Hlabapp.
          simpl.
          reflexivity. }
        assert (HcompL : decode_port_fuel (S (S f')) Napp (mm, 1) (P ++ ctx) =
                 match link_partner Napp (mm, 0) with
                 | None => None
                 | Some pf =>
                     match link_partner Napp (mm, 2) with
                     | None => None
                     | Some pa =>
                         match decode_port_fuel (S f') Napp pf (P ++ ctx) with
                         | None => None
                         | Some fu =>
                             match decode_port_fuel (S f') Napp pa (P ++ ctx) with
                             | None => None
                             | Some ar => Some (App fu ar)
                             end
                         end
                     end
                 end).
        { exact (decode_port_fuel_compute (S (S f')) Napp (mm, 1) (P ++ ctx)
                 (Some (PC_App mm)) Hclapp). }
        assert (HcompR : decode_port_fuel (S f') Na (mm, 1) (P ++ ds_ctx_a rd) =
                 match link_partner Na (mm, 0) with
                 | None => None
                 | Some pf =>
                     match link_partner Na (mm, 2) with
                     | None => None
                     | Some pa =>
                         match decode_port_fuel f' Na pf (P ++ ds_ctx_a rd) with
                         | None => None
                         | Some fu =>
                             match decode_port_fuel f' Na pa (P ++ ds_ctx_a rd) with
                             | None => None
                             | Some ar => Some (App fu ar)
                             end
                         end
                     end
                 end).
        { exact (decode_port_fuel_compute (S f') Na (mm, 1) (P ++ ds_ctx_a rd)
                 (Some (PC_App mm)) Hcl). }
        destruct (link_partner Na (mm, 0)) as [pf | ] eqn:Hlpf.
        { (* (mm, 0) linked: the partner is the same in [Napp] *)
          assert (Hlpf' : link_partner Napp (mm, 0) = Some pf).
          { apply (app_arg_partner_lift (mm, 0) pf Hlpf). }
          destruct (link_partner Na (mm, 2)) as [pa | ] eqn:Hlpa.
          { (* (mm, 2) linked: the partner is the same in [Napp]; by [HRHS] both
               inner reads succeed, then the IH twice with [P] unchanged *)
            assert (Hlpa' : link_partner Napp (mm, 2) = Some pa).
            { apply (app_arg_partner_lift (mm, 2) pa Hlpa). }
            rewrite HcompL.
            rewrite Hlpf'. rewrite Hlpa'.
            rewrite HcompR.
            simpl.
             destruct (decode_port_fuel f' Na pf (P ++ ds_ctx_a rd)) as [fu | ] eqn:Hdf.
             { (* func decode = Some fu *)
               destruct (decode_port_fuel f' Na pa (P ++ ds_ctx_a rd)) as [ar | ] eqn:Hda.
                { (* arg decode = Some ar: RHS = [Some (App fu ar)]; the IH twice
                     (with [P] unchanged) gives the LHS *)
                  assert (Hpre1 : decode_port_fuel f' Na pf (P ++ ds_ctx_a rd) <> None).
                  { intro H. rewrite Hdf in H. discriminate H. }
                  pose proof (IH P pf HP Hpre1) as HIHeq.
                  assert (Hlhs : decode_port_fuel (S f') Napp pf (P ++ ctx) = Some fu).
                  { rewrite HIHeq. rewrite Hdf. reflexivity. }
                   setoid_rewrite Hlhs. simpl.
                  assert (Hpre2 : decode_port_fuel f' Na pa (P ++ ds_ctx_a rd) <> None).
                  { intro H. rewrite Hda in H. discriminate H. }
                  pose proof (IH P pa HP Hpre2) as HIHeq2.
                  assert (Hlhs2 : decode_port_fuel (S f') Napp pa (P ++ ctx) = Some ar).
                  { rewrite HIHeq2. rewrite Hda. reflexivity. }
                   setoid_rewrite Hlhs2. simpl.
                  reflexivity. }
               { (* arg decode = None: RHS = None, contradicts [HRHS] *)
                 assert (H0 : decode_port_fuel (S f') Na (mm, 1) (P ++ ds_ctx_a rd) = None).
                 { rewrite (decode_port_fuel_compute (S f') Na (mm, 1) (P ++ ds_ctx_a rd)
                          (Some (PC_App mm)) Hcl).
                   simpl.
                   rewrite Hlpf. simpl.
                   rewrite Hlpa. simpl.
                   rewrite Hdf. simpl.
                   rewrite Hda. simpl.
                   reflexivity. }
                 rewrite H0 in HRHS. exfalso. apply HRHS. reflexivity. }
             }
             { (* func decode = None: RHS = None, contradicts [HRHS] *)
               assert (H0 : decode_port_fuel (S f') Na (mm, 1) (P ++ ds_ctx_a rd) = None).
               { rewrite (decode_port_fuel_compute (S f') Na (mm, 1) (P ++ ds_ctx_a rd)
                        (Some (PC_App mm)) Hcl).
                 simpl.
                 rewrite Hlpf. simpl.
                 rewrite Hlpa. simpl.
                 rewrite Hdf. simpl.
                 reflexivity. }
               rewrite H0 in HRHS. exfalso. apply HRHS. reflexivity. }
           }
          { (* (mm, 2) free in [Na]: RHS = None, contradicts [HRHS] *)
            assert (H0 : decode_port_fuel (S f') Na (mm, 1) (P ++ ds_ctx_a rd) = None).
            { rewrite (decode_port_fuel_compute (S f') Na (mm, 1) (P ++ ds_ctx_a rd)
                     (Some (PC_App mm)) Hcl).
              simpl.
              rewrite Hlpf. simpl.
              rewrite Hlpa. simpl.
              reflexivity. }
            rewrite H0 in HRHS. exfalso. apply HRHS. reflexivity. }
        }
        { (* (mm, 0) free in [Na]: RHS = None, contradicts [HRHS] *)
          assert (H0 : decode_port_fuel (S f') Na (mm, 1) (P ++ ds_ctx_a rd) = None).
          { rewrite (decode_port_fuel_compute (S f') Na (mm, 1) (P ++ ds_ctx_a rd)
                   (Some (PC_App mm)) Hcl).
            simpl.
            rewrite Hlpf. simpl.
            reflexivity. }
          rewrite H0 in HRHS. exfalso. apply HRHS. reflexivity. }
       }
      { (* PC_Dup dd: both sides take a [D] hop, then the IH with the same [P] *)
        destruct (classify_Dup_facts Na q (P ++ ds_ctx_a rd) dd Hcl) as [Hq Hlab].
        (* Hq : q = (dd, 1) \/ q = (dd, 2); Hlab : agent_label lam_agent Na dd = Some D *)
        assert (Hlabapp : agent_label lam_agent Napp dd = Some D).
        { rewrite (app_agent_label dd).
          assert (Hneq : dd <> enc_k ra).
          { intro H.
            assert (Hhas : has_agent lam_agent Na dd).
            { unfold has_agent. intro Hh. rewrite Hh in Hlab. discriminate Hlab. }
            apply (app_Na_ids dd) in Hhas.
            destruct Hhas as [Hlo Hhi].
            assert (Hge : enc_k rf <= enc_k ra).
            { apply (enc_k_ge a (ds_ctx_a rd) (enc_k rf)). }
            rewrite H in Hhi.
            lia. }
          rewrite (proj2 (Nat.eqb_neq dd (enc_k ra)) Hneq).
          simpl.
          (* [dd] is a [D]-agent of [Na], whose ids lie in [[ds_k rd .. enc_k rf)),
             disjoint from the [D]-net ids [[k .. ds_k rd)]; hence [dd] is
             absent from [ds_net rd]. *)
          assert (Hnone : agent_label lam_agent (ds_net rd) dd = None).
          { assert (Hno : agent_label lam_agent (ds_net rd) dd <> None -> False).
            { intro Hhas.
              apply (app_D_id_bound ctx 0 f a k dd) in Hhas.
              destruct Hhas as [Hlo Hhi].
              change (dd < ds_k rd) in Hhi.
              assert (HhasNa : has_agent lam_agent Na dd).
              { unfold has_agent. intro Hh. rewrite Hh in Hlab. discriminate Hlab. }
              apply (app_Na_ids dd) in HhasNa.
              destruct HhasNa as [Hlo2 Hhi2].
              assert (Hge2 : ds_k rd <= enc_k rf).
              { apply (enc_k_ge f (ds_ctx_f rd) (ds_k rd)). }
              lia. }
            destruct (agent_label lam_agent (ds_net rd) dd) as [la | ].
            { simpl. exfalso. apply Hno. intro H. discriminate H. }
            { reflexivity. } }
          assert (Hnonef : agent_label lam_agent Nf dd = None).
            { assert (Hno : agent_label lam_agent Nf dd <> None -> False).
              { intro Hhas.
                apply (app_Nf_ids dd) in Hhas.
                destruct Hhas as [Hlo Hhi].
                assert (HhasNa : has_agent lam_agent Na dd).
                { unfold has_agent. intro Hh. rewrite Hh in Hlab. discriminate Hlab. }
                apply (app_Na_ids dd) in HhasNa.
                destruct HhasNa as [Hlo2 Hhi2].
                lia. }
              destruct (agent_label lam_agent Nf dd) as [la | ].
              { simpl. exfalso. apply Hno. intro H. discriminate H. }
              { reflexivity. } }
          assert (Hnonej : agent_label lam_agent (join (ds_net rd) Nf) dd = None).
            { apply (agent_label_join_right (ds_net rd) Nf dd) in Hnone.
              rewrite Hnone.
              exact Hnonef. }
          rewrite (agent_label_join_right (join (ds_net rd) Nf) Na dd Hnonej).
          exact Hlab. }
        assert (Hnctx : ~ In q (P ++ ctx)).
        { intro H.
          apply (proj1 (in_app_split _ _ P ctx)) in H.
          destruct H as [HqP | HqC].
          { (* q in P *)
            destruct Hq as [Hq1 | Hq2].
            { (* q = (dd, 1): port-number mismatch with (aa, 2) *)
              destruct (HP _ HqP) as [aa [Hqa Hag]].
              pose proof (f_equal (fun pr : port_ref => snd pr) Hqa) as Hsa.
              simpl in Hsa.
              pose proof (f_equal (fun pr : port_ref => snd pr) Hq1) as Hs1.
              simpl in Hs1.
              rewrite Hs1 in Hsa.
              exfalso. lia. }
            { (* q = (dd, 2): aa = dd, but aa is an [A] agent and dd a [D] agent *)
              destruct (HP _ HqP) as [aa [Hqa Hag]].
              pose proof (f_equal (fun pr : port_ref => fst pr) Hqa) as Hfa.
              simpl in Hfa.
              pose proof (f_equal (fun pr : port_ref => fst pr) Hq2) as Hf2.
              simpl in Hf2.
              rewrite Hf2 in Hfa.
              subst aa.
              rewrite Hlab in Hag.
              discriminate Hag. } }
          { (* q in ctx: fst q = dd >= ds_k rd >= k, but ctx ports have fst < k *)
            destruct Hq as [Hq1 | Hq2].
            { apply Hfresh in HqC.
              pose proof (f_equal (fun pr : port_ref => fst pr) Hq1) as Hf1.
              simpl in Hf1.
              rewrite Hf1 in HqC.
              assert (Hhas : has_agent lam_agent Na dd).
              { unfold has_agent. intro Hh. rewrite Hh in Hlab. discriminate Hlab. }
              apply (app_Na_ids dd) in Hhas.
              destruct Hhas as [Hlo Hhi].
              assert (Hge : k <= ds_k rd).
              { exact (ds_k_ge ctx 0 f a k). }
              assert (Hge2 : ds_k rd <= enc_k rf).
              { apply (enc_k_ge f (ds_ctx_f rd) (ds_k rd)). }
              lia. }
            { apply Hfresh in HqC.
              pose proof (f_equal (fun pr : port_ref => fst pr) Hq2) as Hf2.
              simpl in Hf2.
              rewrite Hf2 in HqC.
              assert (Hhas : has_agent lam_agent Na dd).
              { unfold has_agent. intro Hh. rewrite Hh in Hlab. discriminate Hlab. }
              apply (app_Na_ids dd) in Hhas.
              destruct Hhas as [Hlo Hhi].
              assert (Hge : k <= ds_k rd).
              { exact (ds_k_ge ctx 0 f a k). }
              assert (Hge2 : ds_k rd <= enc_k rf).
              { apply (enc_k_ge f (ds_ctx_f rd) (ds_k rd)). }
              lia. } } }
        assert (Hioapp : index_of q (P ++ ctx) = None).
        { apply (index_of_not_In q (P ++ ctx)). exact Hnctx. }
        assert (Hclapp : classify Napp q (P ++ ctx) = Some (PC_Dup dd)).
        { unfold classify.
          rewrite Hioapp.
          destruct Hq as [Hq1 | Hq2].
          { (* q = (dd, 1) *)
            rewrite Hq1.
            simpl.
            rewrite Hlabapp.
            simpl.
            reflexivity. }
          { (* q = (dd, 2) *)
            rewrite Hq2.
            simpl.
            rewrite Hlabapp.
            simpl.
            reflexivity. } }
        assert (HcompL : decode_port_fuel (S (S f')) Napp q (P ++ ctx) =
                 match link_partner Napp (dd, 0) with
                 | None => None
                 | Some pd => decode_port_fuel (S f') Napp pd (P ++ ctx)
                 end).
        { exact (decode_port_fuel_compute (S (S f')) Napp q (P ++ ctx)
                 (Some (PC_Dup dd)) Hclapp). }
        assert (HcompR : decode_port_fuel (S f') Na q (P ++ ds_ctx_a rd) =
                 match link_partner Na (dd, 0) with
                 | None => None
                 | Some pd => decode_port_fuel f' Na pd (P ++ ds_ctx_a rd)
                 end).
        { exact (decode_port_fuel_compute (S f') Na q (P ++ ds_ctx_a rd)
                 (Some (PC_Dup dd)) Hcl). }
        destruct (link_partner Na (dd, 0)) as [pd | ] eqn:Hlp.
        { (* (dd, 0) linked: the partner is the same in [Napp], then the IH *)
          assert (Hlp' : link_partner Napp (dd, 0) = Some pd).
          { apply (app_arg_partner_lift (dd, 0) pd Hlp). }
          rewrite HcompR in HRHS.
          (* HRHS : decode_port_fuel f' Na pd (P ++ ds_ctx_a rd) <> None *)
          transitivity (decode_port_fuel (S f') Napp pd (P ++ ctx)).
          { (* LHS = decode_port_fuel (S f') Napp pd (P ++ ctx) *)
            rewrite HcompL. rewrite Hlp'. simpl. reflexivity. }
          { (* decode_port_fuel (S f') Napp pd (P ++ ctx) = RHS *)
            rewrite (IH P pd HP HRHS).
            rewrite <- HcompR.
            reflexivity. } }
        { (* (dd, 0) free in [Na]: RHS = None, contradicts [HRHS] *)
          assert (H0 : decode_port_fuel (S f') Na q (P ++ ds_ctx_a rd) = None).
          { exact HcompR. }
          rewrite H0 in HRHS. exfalso. apply HRHS. reflexivity. } }
    }
    { (* classify = None: RHS = None, contradicts [HRHS] *)
      assert (H0 : decode_port_fuel (S f') Na q (P ++ ds_ctx_a rd) = None).
      { exact (decode_port_fuel_compute (S f') Na q (P ++ ds_ctx_a rd)
               None Hcl). }
      rewrite H0 in HRHS. exfalso. apply HRHS. reflexivity. }
Qed.


End AppLocality.

(**************************************************************************)
(** ** Totality: reading the output port with link-count fuel yields the
    original term on [encode_ok] fragments. *)

(** [decode_port_fuel_some]: on a well-scoped term [t] in a fresh, duplicate-
    free context, reading the output port of the encoding with fuel equal to
    the number of links yields [Some t]. This is the fuel-sufficiency (totality)
    lemma: the link count is enough fuel to complete the decode traversal. *)
Lemma decode_port_fuel_some (t : lambda) (ctx : list port_ref) (k : nat)
    (Hfresh : forall pr, In pr ctx -> fst pr < k)
    (Hnodup : NoDup ctx)
    (Hrange : in_range t (length ctx)) :
  decode_port_fuel (length (nt_links (enc_net (encode_aux t ctx k))))
                   (enc_net (encode_aux t ctx k))
                   (enc_out (encode_aux t ctx k))
                   ctx = Some t.
Proof.
  revert Hrange.
  revert Hnodup.
  revert Hfresh.
  revert k.
  revert ctx.
  induction t as [n | b IHb | tf IHTf ta IHTa];
    intros ctx k Hfresh Hnodup Hrange.
  - (* t = Ref n: the fragment is the empty net, output is the [n]-th context
       port; reading it classifies as [PC_Ref n]. *)
    simpl.
    assert (Hn : n < length ctx). { exact Hrange. }
    assert (Hio : index_of (nth_port ctx n) ctx = Some n).
    { apply (index_of_nth_port ctx n). exact Hnodup. exact Hn. }
    assert (Hcl : classify (mkNet nil nil) (nth_port ctx n) ctx = Some (PC_Ref n)).
    { unfold classify. rewrite Hio. simpl. reflexivity. }
    rewrite Hcl. simpl. reflexivity.
  - (* t = Abs b: the output is [(k, 0)]; one [Abs] hop to the body output,
       then the IH on the body (transferred to the full net by locality). *)
    set (rb := encode_aux b ((k, 2) :: ctx) (S k)).
    change (length (nt_links (enc_net (encode_aux (Abs b) ctx k))))
      with (length (nt_links (Nfull b ctx k))).
    change (enc_net (encode_aux (Abs b) ctx k)) with (Nfull b ctx k).
    rewrite (enc_out_Abs b ctx k).
    (* The body output is never [(k, 0)]: it is either a body-agent port
       (id >= S k) or a context port of [(k, 2) :: ctx]. *)
    assert (Houtb : enc_out rb <> (k, 0)).
    { intro Heq.
      pose proof (enc_out_valid b ((k, 2) :: ctx) (S k) Hrange) as Hov.
      unfold encode_aux in Hov. simpl in Hov.
      destruct Hov as [Hov1 _].
      destruct Hov1 as [Hag | Hinc].
      { (* enc_out rb is an agent port of the body net (id >= S k) *)
        assert (Hfreshb : forall pr, In pr ((k, 2) :: ctx) -> fst pr < S k).
        { intros pr Hpr. destruct Hpr as [Hh | Hh].
          { subst pr. simpl. lia. }
          { apply Hfresh in Hh. lia. } }
        assert (Hnodupb : NoDup ((k, 2) :: ctx)).
        { apply NoDup_cons.
          { intro H. apply Hfresh in H. change (fst (k, 2) < k) in H. simpl in H. lia. }
          exact Hnodup. }
        pose proof (encode_ok_thm b ((k, 2) :: ctx) (S k) Hfreshb Hnodupb Hrange) as Henc.
        unfold encode_ok in Henc. destruct Henc as [Hnetok _].
        destruct Hnetok as [_ _ _ Hids _ _ _].
        apply (Hids (fst (enc_out rb))) in Hag.
        rewrite Heq in Hag. simpl in Hag. lia. }
      { (* enc_out rb is a context port of [(k, 2) :: ctx] *)
        change (In (enc_out rb) ((k, 2) :: ctx)) in Hinc.
        rewrite Heq in Hinc. simpl in Hinc.
        destruct Hinc as [Hh | Hh].
        { inversion Hh. }
        { apply Hfresh in Hh. change (fst (k, 0) < k) in Hh. simpl in Hh. lia. } } }
    (* classify (Nfull b ctx k) (k, 0) ctx = Some (PC_Abs k) *)
    assert (Hnctx : ~ In (k, 0) ctx).
    { intro H. apply Hfresh in H. change (fst (k, 0) < k) in H. simpl in H. lia. }
    assert (Hio : index_of (k, 0) ctx = None).
    { apply (index_of_not_In (k, 0) ctx). exact Hnctx. }
    assert (Hlab : agent_label lam_agent (Nfull b ctx k) k = Some A).
    { rewrite (abs_agent_label b ctx k k).
      rewrite (Nat.eqb_refl k). simpl. reflexivity. }
    assert (Hcl : classify (Nfull b ctx k) (k, 0) ctx = Some (PC_Abs k)).
    { unfold classify. rewrite Hio. simpl. rewrite Hlab. simpl. reflexivity. }
    (* Split on the E/no-E branch to know the net shape (hence the fuel). *)
    destruct (Nat.eqb (use_count b 0) 0) eqn:Huc.
    { (* E branch: F = S (S (length (nt_links (enc_net rb)))) *)
      assert (Hlinks : length (nt_links (Nfull b ctx k)) =
        S (S (length (nt_links (enc_net rb))))).
      { unfold Nfull. rewrite (abs_net_shape b ctx k).
        rewrite Huc. simpl. reflexivity. }
      destruct (length (nt_links (Nfull b ctx k))) as [|F'] eqn:Hlen.
      { exfalso. rewrite Hlinks in Hlen. simpl in Hlen. lia. }
      { (* F = S F'; from Hlinks, F' = S (length (nt_links (enc_net rb))) *)
        assert (HF' : F' = S (length (nt_links (enc_net rb)))).
        { injection Hlinks as Hf'. exact Hf'. }
        rewrite (decode_port_fuel_compute (S F') (Nfull b ctx k) (k, 0) ctx
                 (Some (PC_Abs k)) Hcl).
        assert (Hpar : link_partner (Nfull b ctx k) (k, 1) = Some (enc_out rb)).
        { exact (enc_link_Abs_body b ctx k Hfresh Hnodup Hrange). }
        rewrite Hpar. simpl.
        assert (Hloc : decode_port_fuel F' (Nfull b ctx k) (enc_out rb) ((k, 2) :: ctx)
                   = decode_port_fuel F' (enc_net rb) (enc_out rb) ((k, 2) :: ctx)).
        { apply (abs_locality b ctx k Hfresh Hnodup Hrange F' (enc_out rb) ((k, 2) :: ctx)).
          { exact Houtb. }
          { intro H. simpl in H. destruct H as [Hh | Hh].
            { inversion Hh. }
            { apply Hfresh in Hh. change (fst (k, 1) < k) in Hh. simpl in Hh. lia. } } }
        rewrite Hloc. rewrite HF'.
        assert (HIH : decode_port_fuel (length (nt_links (enc_net rb)))
                   (enc_net rb) (enc_out rb) ((k, 2) :: ctx) = Some b).
        { apply IHb.
          { intros pr Hpr. destruct Hpr as [Hh | Hh].
            { subst pr. simpl. lia. }
            { apply Hfresh in Hh. lia. } }
          { apply NoDup_cons.
            { intro H. apply Hfresh in H. change (fst (k, 2) < k) in H. simpl in H. lia. }
            exact Hnodup. }
          { exact Hrange. } }
        assert (Hst : decode_port_fuel (S (length (nt_links (enc_net rb))))
                   (enc_net rb) (enc_out rb) ((k, 2) :: ctx)
                 = decode_port_fuel (length (nt_links (enc_net rb)))
                   (enc_net rb) (enc_out rb) ((k, 2) :: ctx)).
        { apply (decode_port_fuel_stable (length (nt_links (enc_net rb)))
                 (S (length (nt_links (enc_net rb)))) (enc_net rb) (enc_out rb) ((k, 2) :: ctx)).
          { rewrite HIH. intros H. discriminate H. }
          lia. }
        rewrite Hst. rewrite HIH. simpl. reflexivity. } }
    { (* no-E branch: F = S (length (nt_links (enc_net rb))) *)
      assert (Hlinks : length (nt_links (Nfull b ctx k)) =
        S (length (nt_links (enc_net rb)))).
      { unfold Nfull. rewrite (abs_net_shape b ctx k).
        rewrite Huc. simpl. reflexivity. }
      destruct (length (nt_links (Nfull b ctx k))) as [|F'] eqn:Hlen.
      { exfalso. rewrite Hlinks in Hlen. simpl in Hlen. lia. }
      { (* F = S F'; from Hlinks, F' = length (nt_links (enc_net rb)) *)
        assert (HF' : F' = length (nt_links (enc_net rb))).
        { injection Hlinks as Hf'. exact Hf'. }
        rewrite (decode_port_fuel_compute (S F') (Nfull b ctx k) (k, 0) ctx
                 (Some (PC_Abs k)) Hcl).
        assert (Hpar : link_partner (Nfull b ctx k) (k, 1) = Some (enc_out rb)).
        { exact (enc_link_Abs_body b ctx k Hfresh Hnodup Hrange). }
        rewrite Hpar. simpl.
        assert (Hloc : decode_port_fuel F' (Nfull b ctx k) (enc_out rb) ((k, 2) :: ctx)
                   = decode_port_fuel F' (enc_net rb) (enc_out rb) ((k, 2) :: ctx)).
        { apply (abs_locality b ctx k Hfresh Hnodup Hrange F' (enc_out rb) ((k, 2) :: ctx)).
          { exact Houtb. }
          { intro H. simpl in H. destruct H as [Hh | Hh].
            { inversion Hh. }
            { apply Hfresh in Hh. change (fst (k, 1) < k) in Hh. simpl in Hh. lia. } } }
        rewrite Hloc. rewrite HF'.
        assert (HIH : decode_port_fuel (length (nt_links (enc_net rb)))
                   (enc_net rb) (enc_out rb) ((k, 2) :: ctx) = Some b).
        { apply IHb.
          { intros pr Hpr. destruct Hpr as [Hh | Hh].
            { subst pr. simpl. lia. }
            { apply Hfresh in Hh. lia. } }
          { apply NoDup_cons.
            { intro H. apply Hfresh in H. change (fst (k, 2) < k) in H. simpl in H. lia. }
            exact Hnodup. }
          { exact Hrange. } }
        rewrite HIH. simpl. reflexivity. } }
  - (* t = App tf ta *)
    change (enc_net (encode_aux (App tf ta) ctx k)) with (Napp tf ta ctx k).
    change (enc_out (encode_aux (App tf ta) ctx k)) with (enc_k (ra tf ta ctx k), 1).
    (* The output port (enc_k ra, 1) is not ta context port (its id >= k). *)
    assert (Hnctx : ~ In (enc_k (ra tf ta ctx k), 1) ctx).
    { intro H. apply Hfresh in H.
      change (fst (enc_k (ra tf ta ctx k), 1) < k) in H. simpl in H.
      assert (Hge : k <= enc_k (ra tf ta ctx k)).
      { apply (enc_out_App_fst_ge tf ta ctx k). }
      lia. }
    assert (Hio : index_of (enc_k (ra tf ta ctx k), 1) ctx = None).
    { apply (index_of_not_In (enc_k (ra tf ta ctx k), 1) ctx). exact Hnctx. }
    assert (Hlab : agent_label lam_agent (Napp tf ta ctx k) (enc_k (ra tf ta ctx k)) = Some A).
    { rewrite (app_agent_label tf ta ctx k (enc_k (ra tf ta ctx k))).
      rewrite (Nat.eqb_refl (enc_k (ra tf ta ctx k))). simpl. reflexivity. }
    assert (Hcl : classify (Napp tf ta ctx k) (enc_k (ra tf ta ctx k), 1) ctx
             = Some (PC_App (enc_k (ra tf ta ctx k)))).
    { unfold classify. rewrite Hio. simpl. rewrite Hlab. simpl. reflexivity. }
    (* Fuel: F = 2 + length (nt_links (ds_net rd)) + length (nt_links Nf) + length (nt_links Na) *)
    assert (Hlinks : length (nt_links (Napp tf ta ctx k)) =
      2 + length (nt_links (ds_net (rd tf ta ctx k)))
          + length (nt_links (Nf tf ta ctx k))
          + length (nt_links (Na tf ta ctx k))).
    { rewrite (app_nt_links tf ta ctx k). simpl. f_equal. rewrite length_app. rewrite length_app. lia. }
    (* Destruct F = S (S F'') *)
    destruct (length (nt_links (Napp tf ta ctx k))) as [|F1] eqn:Hlen1.
    { exfalso. lia. }
    { (* F = S F1: one [App] hop, then the func/arg reads with fuel [F1] *)
      rewrite (decode_port_fuel_compute (S F1) (Napp tf ta ctx k)
               (enc_k (ra tf ta ctx k), 1) ctx
               (Some (PC_App (enc_k (ra tf ta ctx k)))) Hcl).
      simpl.
      (* Partner facts *)
      assert (Hparf : link_partner (Napp tf ta ctx k) (enc_k (ra tf ta ctx k), 0)
                 = Some (enc_out (rf tf ta ctx k))).
      { exact (enc_link_App_func tf ta ctx k Hfresh Hnodup Hrange). }
      assert (Hpara : link_partner (Napp tf ta ctx k) (enc_k (ra tf ta ctx k), 2)
                 = Some (enc_out (ra tf ta ctx k))).
      { exact (enc_link_App_arg tf ta ctx k Hfresh Hnodup Hrange). }
      rewrite Hparf. rewrite Hpara. simpl.
      destruct F1 as [|F''] eqn:Hlen2.
      { exfalso. lia. }
      { (* F1 = S F''; the goal fuel is now [S (S F'')] by substitution *)
        (* Fuel bounds: F'' = 1 + Ld + Lf + La, hence F'' >= Lf and F'' >= La *)
      assert (Hge_f : length (nt_links (Nf tf ta ctx k)) <= F'').
      { lia. }
      assert (Hge_a : length (nt_links (Na tf ta ctx k)) <= F'').
      { lia. }
      (* IH premises for the func *)
      assert (Hlen_f : length (ds_ctx_f (rd tf ta ctx k)) = length ctx).
      { exact (proj1 (prepare_Ds_len ctx 0 tf ta k)). }
      assert (Hrange_f : in_range tf (length (ds_ctx_f (rd tf ta ctx k)))).
      { rewrite Hlen_f.
        change (in_range (App tf ta) (length ctx)) in Hrange.
        simpl in Hrange. exact (proj1 Hrange). }
      assert (Hfresh_f : forall pr, In pr (ds_ctx_f (rd tf ta ctx k))
               -> fst pr < ds_k (rd tf ta ctx k)).
      { apply (ds_ctx_f_fresh ctx 0 tf ta k Hfresh). }
      assert (Hnodup_f : NoDup (ds_ctx_f (rd tf ta ctx k))).
      { apply (ds_ctx_f_nodup ctx 0 tf ta k Hfresh Hnodup). }
      assert (HIHf0 : decode_port_fuel (length (nt_links (Nf tf ta ctx k)))
                 (Nf tf ta ctx k) (enc_out (rf tf ta ctx k))
                 (ds_ctx_f (rd tf ta ctx k)) = Some tf).
      { apply IHTf.
        { exact Hfresh_f. }
        { exact Hnodup_f. }
        { exact Hrange_f. } }
      assert (HIHf : decode_port_fuel F'' (Nf tf ta ctx k)
                 (enc_out (rf tf ta ctx k)) (ds_ctx_f (rd tf ta ctx k)) = Some tf).
      { assert (Hstf : decode_port_fuel F'' (Nf tf ta ctx k)
                   (enc_out (rf tf ta ctx k)) (ds_ctx_f (rd tf ta ctx k))
                 = decode_port_fuel (length (nt_links (Nf tf ta ctx k)))
                   (Nf tf ta ctx k) (enc_out (rf tf ta ctx k))
                   (ds_ctx_f (rd tf ta ctx k))).
        { apply (decode_port_fuel_stable (length (nt_links (Nf tf ta ctx k))) F''
                 (Nf tf ta ctx k) (enc_out (rf tf ta ctx k)) (ds_ctx_f (rd tf ta ctx k))).
          { rewrite HIHf0. intros H. discriminate H. }
          exact Hge_f. }
        rewrite Hstf. exact HIHf0. }
      assert (Hlocf : decode_port_fuel (S F'') (Napp tf ta ctx k)
                 (enc_out (rf tf ta ctx k)) ctx
               = decode_port_fuel F'' (Nf tf ta ctx k)
                 (enc_out (rf tf ta ctx k)) (ds_ctx_f (rd tf ta ctx k))).
      { apply (app_func_locality tf ta ctx k Hfresh Hnodup Hrange
               nil (enc_out (rf tf ta ctx k)) F'').
        { intros pr Hpr. inversion Hpr. }
        { simpl. rewrite HIHf. intros H. discriminate H. } }
      (* IH premises for the arg *)
      assert (Hlen_a : length (ds_ctx_a (rd tf ta ctx k)) = length ctx).
      { exact (proj2 (prepare_Ds_len ctx 0 tf ta k)). }
      assert (Hrange_a : in_range ta (length (ds_ctx_a (rd tf ta ctx k)))).
      { rewrite Hlen_a.
        change (in_range (App tf ta) (length ctx)) in Hrange.
        simpl in Hrange. exact (proj2 Hrange). }
      assert (Hfresh_a0 : forall pr, In pr (ds_ctx_a (rd tf ta ctx k))
               -> fst pr < ds_k (rd tf ta ctx k)).
      { apply (ds_ctx_a_fresh ctx 0 tf ta k Hfresh). }
      assert (Hge1 : ds_k (rd tf ta ctx k) <= enc_k (rf tf ta ctx k)).
      { apply (enc_k_ge tf (ds_ctx_f (rd tf ta ctx k)) (ds_k (rd tf ta ctx k))). }
      assert (Hfresh_a : forall pr, In pr (ds_ctx_a (rd tf ta ctx k))
               -> fst pr < enc_k (rf tf ta ctx k)).
      { intros pr Hpr.
        apply (Nat.lt_le_trans (fst pr) (ds_k (rd tf ta ctx k)) (enc_k (rf tf ta ctx k))).
        exact (Hfresh_a0 pr Hpr). exact Hge1. }
      assert (Hnodup_a : NoDup (ds_ctx_a (rd tf ta ctx k))).
      { apply (ds_ctx_a_nodup ctx 0 tf ta k Hfresh Hnodup). }
      assert (HIHa0 : decode_port_fuel (length (nt_links (Na tf ta ctx k)))
                 (Na tf ta ctx k) (enc_out (ra tf ta ctx k))
                 (ds_ctx_a (rd tf ta ctx k)) = Some ta).
      { apply IHTa.
        { exact Hfresh_a. }
        { exact Hnodup_a. }
        { exact Hrange_a. } }
      assert (HIHa : decode_port_fuel F'' (Na tf ta ctx k)
                 (enc_out (ra tf ta ctx k)) (ds_ctx_a (rd tf ta ctx k)) = Some ta).
      { assert (Hsta : decode_port_fuel F'' (Na tf ta ctx k)
                   (enc_out (ra tf ta ctx k)) (ds_ctx_a (rd tf ta ctx k))
                 = decode_port_fuel (length (nt_links (Na tf ta ctx k)))
                   (Na tf ta ctx k) (enc_out (ra tf ta ctx k))
                   (ds_ctx_a (rd tf ta ctx k))).
        { apply (decode_port_fuel_stable (length (nt_links (Na tf ta ctx k))) F''
                 (Na tf ta ctx k) (enc_out (ra tf ta ctx k)) (ds_ctx_a (rd tf ta ctx k))).
          { rewrite HIHa0. intros H. discriminate H. }
          exact Hge_a. }
        rewrite Hsta. exact HIHa0. }
      assert (Hloca : decode_port_fuel (S F'') (Napp tf ta ctx k)
                 (enc_out (ra tf ta ctx k)) ctx
               = decode_port_fuel F'' (Na tf ta ctx k)
                 (enc_out (ra tf ta ctx k)) (ds_ctx_a (rd tf ta ctx k))).
      { apply (app_arg_locality tf ta ctx k Hfresh Hnodup Hrange
               nil (enc_out (ra tf ta ctx k)) F'').
        { intros pr Hpr. inversion Hpr. }
        { simpl. rewrite HIHa. intros H. discriminate H. } }
      rewrite Hlocf. rewrite Hloca.
      rewrite HIHf. rewrite HIHa. simpl. reflexivity. }
    }
Qed.
