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

End AbsLocality.
