(**
 * Encode — the lambda-calculus to interaction-net translation.
 *
 * Defines [encode], the structural translation of a closed untyped lambda term
 * (de Bruijn indices, [LamaGraph.LambdaCalculus.Huet.Terms.lambda]) into an
 * interaction net over the (a, d, e) agent system
 * ([LamaGraph.LambdaCalculus.Agents]). The translation is inductive on the
 * term structure and follows the standard lambda-calculus / interaction-net
 * correspondence:
 *
 *   * **Abstraction** [Abs body] — an [A] (constructor) agent [a]:
 *     [a(0 <- out/free, 1 <- body, 2 <- arg)]. Port [0] is the lambda's
 *     result (the net's free port); port [1] carries the body; port [2] is
 *     the freshly-bound variable (the "argument" slot).
 *   * **Application** [App func arg] — an [A] (constructor) agent [a]:
 *     [a(0 <- func, 1 <- res/free, 2 <- arg)]. Port [1] is the application's
 *     result (the net's free port); port [0] carries the function; port [2]
 *     carries the argument.
 *   * **Variable use** [Ref n] — no agent of its own: it is a *use* of the
 *     [n]-th enclosing binder's value. When a binder's value is used more than
 *     once, a [D] (duplicator) fans it out to the use sites; when a binder's
 *     value is never used, an [E] (eraser) discards it (garbage collection of
 *     the obsolete subnet).
 *
 * **De Bruijn bookkeeping (context threading).** The recursion threads an
 * explicit *context*: a list of port references indexed by de Bruijn index
 * (index [0] is the head, the innermost / most-recently-bound variable). The
 * context port at index [n] is the port that carries the value of the [n]-th
 * enclosing binder. An [Abs] pushes its argument port onto the context; a
 * [Ref n] reads the [n]-th context port. Because a de Bruijn term is not
 * linear (a variable may be used several times, or not at all), the encoding
 * keeps every context port *single-use* by inserting a [D] whenever a context
 * port would otherwise be consumed by two sub-terms (an [App] whose function
 * and argument both use the variable), and an [E] when a binder's value is
 * never consumed.
 *
 * **The invariant.** [encode_wf] proves that the net produced by [encode] is
 * well-formed ([LamaGraph.INet.Net.well_formed] under [lam_arity]): unique
 * agent ids, valid links, port-injectivity, canonical link orientation, and
 * distinct link ends. The proof proceeds by induction on the term, maintaining
 * a *relative* well-formedness invariant ([rel_wf]) that tolerates the
 * "dangling" links a sub-net carries to its enclosing context's ports; for a
 * closed term the top-level context is empty, so the relative invariant
 * collapses to ordinary well-formedness.
 *
 * This module sits in the [LambdaCalculus] layer of the
 * {@ docs/design.md} layout: it depends on [LamaGraph.INet] and
 * [LamaGraph.LambdaCalculus.Agents], and is the forward half of the
 * lambda/IN round trip (the inverse reading is [LamaGraph.LambdaCalculus.Decode]).
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Lists.List.
Require Import Stdlib.micromega.Lia.
Require Import LamaGraph.INet.Net.
Require Import LamaGraph.INet.NetIso.
Require Import LamaGraph.LambdaCalculus.Agents.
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
(** ** Bookkeeping helpers *)

(** Boolean equality on port references. *)
Definition port_ref_eqb (p1 p2 : port_ref) : bool :=
  match p1, p2 with
  | (a1, p), (a2, q) => Nat.eqb a1 a2 && Nat.eqb p q
  end.

(** [port_ref_eqb p1 p2 = true] implies [p1 = p2]. *)
Lemma port_ref_eqb_true : forall p1 p2 : port_ref, port_ref_eqb p1 p2 = true -> p1 = p2.
Proof.
  intros p1 p2. destruct p1 as [a1 p]; destruct p2 as [a2 q].
  intros H.
  change (Nat.eqb a1 a2 && Nat.eqb p q = true) in H.
  apply (proj1 (andb_true_iff _ _)) in H. destruct H as [Ha Hp].
  apply f_equal2.
  - apply (proj1 (Nat.eqb_eq a1 a2)). exact Ha.
  - apply (proj1 (Nat.eqb_eq p q)). exact Hp.
Qed.

(** [port_ref_eqb p p = true] (reflexivity of boolean equality). *)
Lemma port_ref_eqb_refl : forall p : port_ref, port_ref_eqb p p = true.
Proof.
  intros p. destruct p as [a b].
  change (Nat.eqb a a && Nat.eqb b b = true).
  apply (proj2 (andb_true_iff _ _)). split.
  - apply (proj2 (Nat.eqb_eq a a)). reflexivity.
  - apply (proj2 (Nat.eqb_eq b b)). reflexivity.
Qed.

(** [port_ref_eqb p1 p2 = false] implies [p1 <> p2]. *)
Lemma port_ref_eqb_false_neq : forall p1 p2 : port_ref, port_ref_eqb p1 p2 = false -> p1 <> p2.
Proof.
  intros p1 p2 Hf.
  intro Heq. subst p2.
  rewrite (port_ref_eqb_refl p1) in Hf.
  discriminate Hf.
Qed.

(** Boolean equality on links (pairs of port references). *)
Definition link_eqb (l1 l2 : port_ref * port_ref) : bool :=
  match l1, l2 with
  | (a1, p1), (a2, p2) => port_ref_eqb a1 a2 && port_ref_eqb p1 p2
  end.

(** [link_eqb l1 l2 = true] implies [l1 = l2]. *)
Lemma link_eqb_true : forall l1 l2 : port_ref * port_ref, link_eqb l1 l2 = true -> l1 = l2.
Proof.
  intros l1 l2. destruct l1 as [a1 p1]; destruct l2 as [a2 p2].
  intros H.
  change (port_ref_eqb a1 a2 && port_ref_eqb p1 p2 = true) in H.
  apply (proj1 (andb_true_iff _ _)) in H. destruct H as [Ha Hp].
  apply f_equal2.
  - apply (port_ref_eqb_true a1 a2). exact Ha.
  - apply (port_ref_eqb_true p1 p2). exact Hp.
Qed.

(** [link_eqb l l = true] (reflexivity of boolean equality on links). *)
Lemma link_eqb_refl : forall l : port_ref * port_ref, link_eqb l l = true.
Proof.
  intros l. destruct l as [a p].
  change (port_ref_eqb a a && port_ref_eqb p p = true).
  apply (proj2 (andb_true_iff _ _)). split.
  - exact (port_ref_eqb_refl a).
  - exact (port_ref_eqb_refl p).
Qed.

(** [link_eqb l1 l2 = false] implies [l1 <> l2]. *)
Lemma link_eqb_false_neq : forall l1 l2 : port_ref * port_ref, link_eqb l1 l2 = false -> l1 <> l2.
Proof.
  intros l1 l2 Hf.
  intro Heq. subst l2.
  rewrite (link_eqb_refl l1) in Hf.
  discriminate Hf.
Qed.

(** [nth_port ctx n] is the [n]-th port of the context list [ctx] (index [0]
    is the head). For a closed term the context is always long enough, so the
    fallback [(0, 0)] is never selected in practice; it only keeps the function
    total. *)
Fixpoint nth_port (ctx : list port_ref) (n : nat) : port_ref :=
  match ctx, n with
  | nil, _ => (0, 0)
  | p :: _, 0 => p
  | _ :: rest, S n' => nth_port rest n'
  end.

(** [use_count t n] is the number of times the variable at de Bruijn index
    [n] (in [t]'s context) is used by [t]. Under an [Abs] the index shifts up
    by one (the bound variable occupies index [0] of the body); under an
    [App] the counts of the two sub-terms add. *)
Fixpoint use_count (t : lambda) (n : nat) : nat :=
  match t with
  | Ref i => if Nat.eqb i n then 1 else 0
  | Abs body => use_count body (S n)
  | App f a => use_count f n + use_count a n
  end.

(**************************************************************************)
(** ** Net assembly helpers *)

(** [join N1 N2] is the net whose agents and links are the concatenations of
    those of [N1] and [N2]. *)
Definition join (N1 N2 : Net lam_agent) : Net lam_agent :=
  mkNet (nt_agents N1 ++ nt_agents N2) (nt_links N1 ++ nt_links N2).

(** [add_agent N a lbl] is [N] with the agent [(a, lbl)] prepended. *)
Definition add_agent (N : Net lam_agent) (a : nat) (lbl : lam_agent) : Net lam_agent :=
  mkNet ((a, lbl) :: nt_agents N) (nt_links N).

(** [add_link N l] is [N] with the link [l] prepended. *)
Definition add_link (N : Net lam_agent) (l : port_ref * port_ref) : Net lam_agent :=
  mkNet (nt_agents N) (l :: nt_links N).

(**************************************************************************)
(** ** Relative well-formedness *)

(** [port_used_at_most_once N pr] holds when the port reference [pr] is an end
    of at most one link of [N] (two links that both end at [pr] are equal). *)
Definition port_used_at_most_once (N : Net lam_agent) (pr : port_ref) : Prop :=
  forall l1 l2, In l1 (nt_links N) -> In l2 (nt_links N)
    -> link_end l1 pr -> link_end l2 pr -> l1 = l2.

(** [rel_wf N ctx] is the *relative* well-formedness of the net fragment [N]
    with respect to the context [ctx]. It is [well_formed] except that the
    link-validity condition allows a link end to name a port of a *context*
    agent (an agent supplied by the enclosing term, not yet present in [N]):
    such a "dangling" end is legal for a fragment and becomes an ordinary
    internal link once the fragment is spliced into its context. With an empty
    context, [rel_wf N []] is exactly [well_formed lam_agent lam_arity N].
    The five conjuncts mirror the five fields of [well_formed]:
    * unique agent ids;
    * valid links (each end names a present-or-context agent, in-range port);
    * port-injectivity (no port ends two distinct links);
    * canonical link orientation;
    * distinct link ends. *)
(** The validity of a single link end-pair [((a,p),(b,q))] relative to [ctx]:
    each end names a present-or-context agent, and each port is in range for
    its agent's arity. Factored out of [rel_wf.rwf_links] as a record so the
    four conditions can be destructured and constructed flat. *)
Record link_wf (N : Net lam_agent) (ctx : list port_ref)
    (a b : nat) (p q : nat) : Prop := mkLinkWf
  { lwf_a  : has_agent lam_agent N a \/ In (a, p) ctx
  ; lwf_b  : has_agent lam_agent N b \/ In (b, q) ctx
  ; lwf_pa : forall la, agent_label lam_agent N a = Some la -> p <= lam_arity la
  ; lwf_pb : forall lb, agent_label lam_agent N b = Some lb -> q <= lam_arity lb
  }.

Record rel_wf (N : Net lam_agent) (ctx : list port_ref) : Prop := mkRelWf
  { rwf_ids : NoDup (map fst (nt_agents N))
  ; rwf_links : forall a b p q, In ((a, p), (b, q)) (nt_links N)
        -> link_wf N ctx a b p q
  ; rwf_ports : forall pr l1 l2, In l1 (nt_links N) -> In l2 (nt_links N)
        -> l1 <> l2 -> ~(link_end l1 pr /\ link_end l2 pr)
  ; rwf_canonical : forall l, In l (nt_links N) -> l = mk_link (fst l) (snd l)
  ; rwf_ends : forall l, In l (nt_links N) -> fst l <> snd l
  }.

(**************************************************************************)
(** ** The encoding *)

(** A bundle for the result of [prepare_Ds_rec]: the duplicator net, the two
    modified contexts (function side, argument side), and the advanced id
    counter. *)
Record DsResult := mkDsResult
  { ds_net : Net lam_agent
  ; ds_ctx_f : list port_ref
  ; ds_ctx_a : list port_ref
  ; ds_k : nat
  }.

(** A bundle for the result of [encode_aux]: the net fragment, the port that
    carries the term's value (its "output"), and the advanced id counter. *)
Record EncResult := mkEncResult
  { enc_net : Net lam_agent
  ; enc_out : port_ref
  ; enc_k : nat
  }.

(** [prepare_Ds_rec ctx idx func arg k] walks the context [ctx] (with [idx]
    the de Bruijn index of the current element) and, for every index used by
    *both* [func] and [arg], installs a [D] (duplicator) whose source is the
    context port and whose two outputs feed the two sub-terms. It returns the
    net of the duplicators, the two modified contexts (each pointing a shared
    index at one duplicator output), and the advanced id counter. Non-shared
    indices are passed through unchanged in both contexts. *)
Fixpoint prepare_Ds_rec (ctx : list port_ref) (idx : nat) (func arg : lambda) (k : nat)
    : DsResult :=
  match ctx with
  | nil => mkDsResult (mkNet nil nil) nil nil k
  | p :: rest =>
      let r := prepare_Ds_rec rest (S idx) func arg k in
      if Nat.ltb 0 (use_count func idx) && Nat.ltb 0 (use_count arg idx) then
        let d_id := ds_k r in
        let net_d := mkNet ((d_id, D) :: nil) (mk_link (d_id, 0) p :: nil) in
        mkDsResult (join net_d (ds_net r))
                   ((d_id, 1) :: ds_ctx_f r)
                   ((d_id, 2) :: ds_ctx_a r)
                   (S (ds_k r))
      else
        mkDsResult (ds_net r)
                   (p :: ds_ctx_f r)
                   (p :: ds_ctx_a r)
                   (ds_k r)
  end.

(** [encode_aux t ctx k] encodes the term [t] in the context [ctx] starting
    the fresh-id counter at [k]. It returns the net fragment, the port that
    carries [t]'s value (its "output"), and the advanced counter. The fragment
    is well-formed relative to [ctx] ([rel_wf]), uses each context port at most
    once, leaves its output port free, and assigns agent ids in [k .. k'). *)
Fixpoint encode_aux (t : lambda) (ctx : list port_ref) (k : nat)
    : EncResult :=
  match t with
  | Ref n =>
      mkEncResult (mkNet nil nil) (nth_port ctx n) k
  | Abs body =>
      let rb := encode_aux body ((k, 2) :: ctx) (S k) in
      let net1 := add_agent (enc_net rb) k A in
      let net2 := add_link net1 (mk_link (k, 1) (enc_out rb)) in
      if Nat.eqb (use_count body 0) 0 then
        let net3 := add_agent net2 (enc_k rb) E in
        let net4 := add_link net3 (mk_link (k, 2) ((enc_k rb), 0)) in
        mkEncResult net4 (k, 0) (S (enc_k rb))
      else
        mkEncResult net2 (k, 0) (enc_k rb)
  | App func arg =>
      let rd := prepare_Ds_rec ctx 0 func arg k in
      let rf := encode_aux func (ds_ctx_f rd) (ds_k rd) in
      let ra := encode_aux arg (ds_ctx_a rd) (enc_k rf) in
      let net1 := join (join (ds_net rd) (enc_net rf)) (enc_net ra) in
      let net2 := add_agent net1 (enc_k ra) A in
      let net3 := add_link net2 (mk_link ((enc_k ra), 0) (enc_out rf)) in
      let net4 := add_link net3 (mk_link ((enc_k ra), 2) (enc_out ra)) in
      mkEncResult net4 ((enc_k ra), 1) (S (enc_k ra))
  end.

(** [encode t] is the interaction net of the closed term [t]: the fragment
    produced by [encode_aux] with an empty context and counter [0]. *)
Definition encode (t : lambda) : Net lam_agent :=
  enc_net (encode_aux t nil 0).

(**************************************************************************)
(** ** The well-formedness invariant *)

(** [in_range t n] holds when every de Bruijn index used by [t] is [< n]
    (i.e. [t] is well-scoped in a context of length [n]). *)
Fixpoint in_range (t : lambda) (n : nat) : Prop :=
  match t with
  | Ref i => i < n
  | Abs body => in_range body (S n)
  | App f a => in_range f n /\ in_range a n
  end.

(** [net_ok N ctx out k k'] bundles the four *net-only* properties that the
    encoding maintains: [N] is well-formed relative to [ctx], uses each context
    port at most once, leaves its output port [out] free, and assigns agent ids
    in the counter's range [k .. k'). The fifth, term-dependent property (an
    unused variable leaves its context port untouched) is added by [encode_ok]. *)
Record net_ok (N : Net lam_agent) (ctx : list port_ref) (out : port_ref)
    (k k' : nat) : Prop := mkNetOk
  { nok_rel : rel_wf N ctx
  ; nok_puamo : forall pr, In pr ctx -> port_used_at_most_once N pr
  ; nok_npu : ~ port_used lam_agent N out
  ; nok_ids : forall a, has_agent lam_agent N a -> k <= a < k'
  ; nok_kle : k <= k'
  ; nok_ctxport : forall a b p q, In ((a, p), (b, q)) (nt_links N)
                    -> ~ has_agent lam_agent N a -> In (a, p) ctx
  ; nok_ctxport' : forall a b p q, In ((a, p), (b, q)) (nt_links N)
                     -> ~ has_agent lam_agent N b -> In (b, q) ctx
  }.

(** [encode_ok t ctx k Hfresh Hnodup Hrange] is the induction invariant of the
    encoding, stated for a well-scoped term [t] ([Hrange]) in a context [ctx]
    whose ports all name *older* agents ([Hfresh]: every context port's agent
    id is [< k]) and are pairwise distinct ([Hnodup]). The fragment
    [encode_aux t ctx k] satisfies [net_ok] and — crucially for the
    [E]-insertion step — leaves the [n]-th context port untouched whenever the
    variable at index [n] is unused by [t]. *)
Definition encode_ok (t : lambda) (ctx : list port_ref) (k : nat)
    (Hfresh : forall pr, In pr ctx -> fst pr < k)
    (Hnodup : NoDup ctx)
    (Hrange : in_range t (length ctx)) : Prop :=
  let r := encode_aux t ctx k in
  net_ok (enc_net r) ctx (enc_out r) k (enc_k r)
  /\ (forall n, n < length ctx -> use_count t n = 0
        -> ~ port_used lam_agent (enc_net r) (nth_port ctx n)).

(**************************************************************************)
(** ** Auxiliary facts about the context and the duplicator preparation *)

(** [nth_port] on a cons: index [0] is the head, [S n] drops the head. *)
Lemma nth_port_cons0 (p : port_ref) (ctx : list port_ref) :
  nth_port (p :: ctx) 0 = p.
Proof. simpl. reflexivity. Qed.

Lemma nth_port_consS (p : port_ref) (ctx : list port_ref) (n : nat) :
  nth_port (p :: ctx) (S n) = nth_port ctx n.
Proof. simpl. reflexivity. Qed.

(** [prepare_Ds_rec] preserves the context length (it rewrites ports but
    never adds or removes context slots). *)
Lemma prepare_Ds_len (ctx : list port_ref) (idx : nat) (f a : lambda) (k : nat) :
  length (ds_ctx_f (prepare_Ds_rec ctx idx f a k)) = length ctx
  /\ length (ds_ctx_a (prepare_Ds_rec ctx idx f a k)) = length ctx.
Proof.
  revert idx.
  induction ctx as [|p rest IH]; intros idx; simpl.
  - split; [reflexivity | reflexivity].
  - destruct (Nat.ltb 0 (use_count f idx)) eqn:Hf;
    destruct (Nat.ltb 0 (use_count a idx)) eqn:Ha; simpl.
    + specialize (IH (S idx)) as [Hlf Hla]. split; [f_equal; exact Hlf | f_equal; exact Hla].
    + specialize (IH (S idx)) as [Hlf Hla]. split; [f_equal; exact Hlf | f_equal; exact Hla].
    + specialize (IH (S idx)) as [Hlf Hla]. split; [f_equal; exact Hlf | f_equal; exact Hla].
    + specialize (IH (S idx)) as [Hlf Hla]. split; [f_equal; exact Hlf | f_equal; exact Hla].
Qed.

(** A context slot that is *not* shared by [f] and [a] is passed through
    unchanged in both prepared contexts. *)
Lemma prepare_Ds_nonshared (ctx : list port_ref) (idx : nat) (f a : lambda) (k : nat) (n : nat)
    (Hlen : n < length ctx)
    (Hns : ~ (Nat.ltb 0 (use_count f (idx + n)) = true
              /\ Nat.ltb 0 (use_count a (idx + n)) = true)) :
  nth_port (ds_ctx_f (prepare_Ds_rec ctx idx f a k)) n = nth_port ctx n
  /\ nth_port (ds_ctx_a (prepare_Ds_rec ctx idx f a k)) n = nth_port ctx n.
Proof.
  revert idx n Hlen Hns.
  induction ctx as [|p rest IH]; intros idx n Hlen Hns; simpl in *.
  - exfalso. lia.
  - destruct n as [|n'].
    + (* n = 0: the head slot, at index [idx] *)
      rewrite Nat.add_0_r in Hns.
      destruct (Nat.ltb 0 (use_count f idx)) eqn:Hf;
        destruct (Nat.ltb 0 (use_count a idx)) eqn:Ha; simpl.
      * exfalso. apply Hns. split; [reflexivity | reflexivity].
      * split; [reflexivity | reflexivity].
      * split; [reflexivity | reflexivity].
      * split; [reflexivity | reflexivity].
    + (* n = S n': the (n'+1)-th slot, at index [idx + S n'] *)
      assert (Hlen' : n' < length rest). { simpl in Hlen. lia. }
      assert (Hns' : ~ (Nat.ltb 0 (use_count f (S idx + n')) = true
                        /\ Nat.ltb 0 (use_count a (S idx + n')) = true)).
      { rewrite Nat.add_succ_r in Hns.
        change (S idx + n') with (S (idx + n')).
        exact Hns. }
      specialize (IH (S idx) n' Hlen' Hns') as [Hf' Ha'].
      destruct (Nat.ltb 0 (use_count f idx)) eqn:Hf;
        destruct (Nat.ltb 0 (use_count a idx)) eqn:Ha; simpl;
        repeat split; try (exact Hf' || exact Ha').
Qed.

(** The [n]-th port of a context of length [> n] is an element of the context. *)
Lemma nth_port_In (ctx : list port_ref) (n : nat) (Hlen : n < length ctx) :
  In (nth_port ctx n) ctx.
Proof.
  generalize dependent n.
  induction ctx as [|p rest IH]; intros n Hlen.
  - inversion Hlen.
  - destruct n as [|n'].
    + simpl. left. reflexivity.
    + simpl. right. apply IH.
      cbn in Hlen.
      lia.
Qed.

(** The converse of [nth_port_In]: an element of a list is the [n]-th port
    for some in-range [n]. *)
Lemma In_nth_port (ctx : list port_ref) (p : port_ref) (H : In p ctx) :
  exists n, n < length ctx /\ p = nth_port ctx n.
Proof.
  generalize dependent H.
  induction ctx as [|p' rest IH]; intros H.
  - inversion H.
  - destruct H as [Heq | Hrest].
    { exists 0. split.
      { simpl. lia. }
      { simpl. subst. reflexivity. } }
    { destruct (IH Hrest) as [n [Hlen Heq']].
      exists (S n). split.
      { simpl. lia. }
      { simpl. exact Heq'. } }
Qed.

(** In a [NoDup] context, distinct in-range indices pick out distinct ports. *)
Lemma nth_port_inj (ctx : list port_ref) (Hnodup : NoDup ctx) (i n : nat)
    (Hi : i < length ctx) (Hn : n < length ctx) :
  nth_port ctx i = nth_port ctx n -> i = n.
Proof.
  generalize dependent i.
  generalize dependent n.
  revert Hnodup.
  induction ctx as [|p rest IH]; intros Hnodup n Hn i Hi Heq.
  - inversion Hi.
  - destruct i as [|i']; destruct n as [|n'].
    + simpl in Heq. reflexivity.
    + (* i = 0, n = S n' *)
      simpl in Heq.
      exfalso.
      apply (NoDup_cons_notin _ _ _ Hnodup).
      rewrite Heq.
      apply nth_port_In.
      cbn in Hn.
      lia.
    + (* i = S i', n = 0 *)
      simpl in Heq.
      exfalso.
      apply (NoDup_cons_notin _ _ _ Hnodup).
      rewrite <- Heq.
      apply nth_port_In.
      cbn in Hi.
      lia.
    + (* i = S i', n = S n' *)
      simpl in Heq.
      assert (Heq' : i' = n').
      { refine (IH _ n' _ i' _ Heq).
        - apply (NoDup_cons_nodup _ _ _ Hnodup).
        - cbn in Hn. lia.
        - cbn in Hi. lia. }
      rewrite Heq'. reflexivity.
Qed.

(** [prepare_Ds_rec] never decreases the counter. *)
Lemma ds_k_ge (ctx : list port_ref) (idx : nat) (f a : lambda) (k : nat) :
  k <= ds_k (prepare_Ds_rec ctx idx f a k).
Proof.
  generalize dependent idx.
  induction ctx as [|p rest IH]; intros idx; simpl.
  - lia.
  - destruct (Nat.ltb 0 (use_count f idx)) eqn:Hf;
    destruct (Nat.ltb 0 (use_count a idx)) eqn:Ha; simpl.
    + (* both used: a D is added, so the counter advances by one *)
      assert (HIH : k <= ds_k (prepare_Ds_rec rest (S idx) f a k)).
      { exact (IH (S idx)). }
      lia.
    + exact (IH (S idx)).
    + exact (IH (S idx)).
    + exact (IH (S idx)).
Qed.

(** Every port in the [f]-prepared context names an agent below the advanced
    counter: a non-shared context port keeps its original (low) agent, and a
    shared index contributes a [D] output port whose [D] id is below the
    counter. Symmetric for the [a]-prepared context. *)
Lemma ds_ctx_f_fresh (ctx : list port_ref) (idx : nat) (f a : lambda) (k : nat)
    (Hfresh : forall pr, In pr ctx -> fst pr < k) :
  forall pr, In pr (ds_ctx_f (prepare_Ds_rec ctx idx f a k))
    -> fst pr < ds_k (prepare_Ds_rec ctx idx f a k).
Proof.
  generalize dependent idx.
  induction ctx as [|p rest IH]; intros idx pr Hin.
  - exfalso. apply Hin.
  - simpl in Hin.
    assert (Hfresh_r : forall q, In q rest -> fst q < k).
    { intros q Hq. apply Hfresh. right. exact Hq. }
    destruct (Nat.ltb 0 (use_count f idx)) eqn:Hf;
      destruct (Nat.ltb 0 (use_count a idx)) eqn:Ha.
    + (* both used: head (dk,1), counter S dk *)
      simpl in Hin. simpl.
      rewrite Hf. rewrite Ha. simpl.
      destruct Hin as [Heq | Hrest].
      * subst pr. simpl. lia.
      * assert (Hih : fst pr < ds_k (prepare_Ds_rec rest (S idx) f a k)).
        { exact (IH Hfresh_r (S idx) pr Hrest). }
        lia.
    + (* not both: head p, counter unchanged *)
      simpl in Hin. simpl.
      rewrite Hf. rewrite Ha. simpl.
      destruct Hin as [Heq | Hrest].
      * subst pr.
        assert (Hpk : fst p < k). { apply Hfresh. left. reflexivity. }
        assert (Hkg : k <= ds_k (prepare_Ds_rec rest (S idx) f a k)).
        { exact (ds_k_ge rest (S idx) f a k). }
        lia.
      * exact (IH Hfresh_r (S idx) pr Hrest).
    + (* not both: head p, counter unchanged *)
      simpl in Hin. simpl.
      rewrite Hf. rewrite Ha. simpl.
      destruct Hin as [Heq | Hrest].
      * subst pr.
        assert (Hpk : fst p < k). { apply Hfresh. left. reflexivity. }
        assert (Hkg : k <= ds_k (prepare_Ds_rec rest (S idx) f a k)).
        { exact (ds_k_ge rest (S idx) f a k). }
        lia.
      * exact (IH Hfresh_r (S idx) pr Hrest).
    + (* not both: head p, counter unchanged *)
      simpl in Hin. simpl.
      rewrite Hf. rewrite Ha. simpl.
      destruct Hin as [Heq | Hrest].
      * subst pr.
        assert (Hpk : fst p < k). { apply Hfresh. left. reflexivity. }
        assert (Hkg : k <= ds_k (prepare_Ds_rec rest (S idx) f a k)).
        { exact (ds_k_ge rest (S idx) f a k). }
        lia.
      * exact (IH Hfresh_r (S idx) pr Hrest).
Qed.

Lemma ds_ctx_a_fresh (ctx : list port_ref) (idx : nat) (f a : lambda) (k : nat)
    (Hfresh : forall pr, In pr ctx -> fst pr < k) :
  forall pr, In pr (ds_ctx_a (prepare_Ds_rec ctx idx f a k))
    -> fst pr < ds_k (prepare_Ds_rec ctx idx f a k).
Proof.
  generalize dependent idx.
  induction ctx as [|p rest IH]; intros idx pr Hin.
  - exfalso. apply Hin.
  - simpl in Hin.
    assert (Hfresh_r : forall q, In q rest -> fst q < k).
    { intros q Hq. apply Hfresh. right. exact Hq. }
    destruct (Nat.ltb 0 (use_count f idx)) eqn:Hf;
      destruct (Nat.ltb 0 (use_count a idx)) eqn:Ha.
    + (* both used: head (dk,2), counter S dk *)
      simpl in Hin. simpl.
      rewrite Hf. rewrite Ha. simpl.
      destruct Hin as [Heq | Hrest].
      * subst pr. simpl. lia.
      * assert (Hih : fst pr < ds_k (prepare_Ds_rec rest (S idx) f a k)).
        { exact (IH Hfresh_r (S idx) pr Hrest). }
        lia.
    + (* not both: head p, counter unchanged *)
      simpl in Hin. simpl.
      rewrite Hf. rewrite Ha. simpl.
      destruct Hin as [Heq | Hrest].
      * subst pr.
        assert (Hpk : fst p < k). { apply Hfresh. left. reflexivity. }
        assert (Hkg : k <= ds_k (prepare_Ds_rec rest (S idx) f a k)).
        { exact (ds_k_ge rest (S idx) f a k). }
        lia.
      * exact (IH Hfresh_r (S idx) pr Hrest).
    + (* not both: head p, counter unchanged *)
      simpl in Hin. simpl.
      rewrite Hf. rewrite Ha. simpl.
      destruct Hin as [Heq | Hrest].
      * subst pr.
        assert (Hpk : fst p < k). { apply Hfresh. left. reflexivity. }
        assert (Hkg : k <= ds_k (prepare_Ds_rec rest (S idx) f a k)).
        { exact (ds_k_ge rest (S idx) f a k). }
        lia.
      * exact (IH Hfresh_r (S idx) pr Hrest).
    + (* not both: head p, counter unchanged *)
      simpl in Hin. simpl.
      rewrite Hf. rewrite Ha. simpl.
      destruct Hin as [Heq | Hrest].
      * subst pr.
        assert (Hpk : fst p < k). { apply Hfresh. left. reflexivity. }
        assert (Hkg : k <= ds_k (prepare_Ds_rec rest (S idx) f a k)).
        { exact (ds_k_ge rest (S idx) f a k). }
        lia.
      * exact (IH Hfresh_r (S idx) pr Hrest).
Qed.

(** A port whose agent id is at least [k] cannot occur in a context all of
    whose ports name agents below [k]. *)
Lemma notin_low (ctx : list port_ref) (k : nat)
    (Hfresh : forall pr, In pr ctx -> fst pr < k)
    (d : nat) (Hdk : k <= d) (q : nat) :
  ~ In (d, q) ctx.
Proof.
  induction ctx as [|p rest IH]; intros.
  - intro H. exfalso. apply H.
  - intro H.
    assert (Hfresh_r : forall r, In r rest -> fst r < k).
    { intros r Hr. apply Hfresh. right. exact Hr. }
    destruct H as [Heq | Hrest].
    { exfalso.
      pose proof (f_equal fst Heq) as Hf.
      simpl in Hf.
      assert (Hpk : fst p < k). { apply Hfresh. left. reflexivity. }
      lia. }
    { exact (IH Hfresh_r Hrest). }
Qed.

(** Membership in the [f]-prepared context: an element is either an original
    context port or a [D] output port [(d, 1)] whose [D] id lies in
    [k .. ds_k). Symmetric for the [a]-prepared context (port [2]). *)
Lemma ds_ctx_f_elem (ctx : list port_ref) (idx : nat) (f a : lambda) (k : nat)
    (pr : port_ref)
    (H : In pr (ds_ctx_f (prepare_Ds_rec ctx idx f a k))) :
  In pr ctx \/ (exists d, k <= d < ds_k (prepare_Ds_rec ctx idx f a k)
                 /\ pr = (d, 1)).
Proof.
  generalize dependent idx.
  induction ctx as [|p rest IH]; intros idx H.
  - exfalso. apply H.
  - simpl in H.
    destruct (Nat.ltb 0 (use_count f idx)) eqn:Hf;
      destruct (Nat.ltb 0 (use_count a idx)) eqn:Ha.
    + (* both used: head (dk,1), counter S dk *)
      simpl in H. simpl.
      rewrite Hf. rewrite Ha. simpl.
      destruct H as [Heq | Hrest].
      { right.
        exists (ds_k (prepare_Ds_rec rest (S idx) f a k)).
        split.
        { split.
          - exact (ds_k_ge rest (S idx) f a k).
          - lia. }
        { subst pr. reflexivity. } }
      { specialize (IH (S idx) Hrest) as Hih.
        destruct Hih as [Hc | [d [Hdk Hpr]]].
        { left. right. exact Hc. }
        { right.
          exists d.
          split.
          { split.
            - exact (proj1 Hdk).
            - transitivity (ds_k (prepare_Ds_rec rest (S idx) f a k)).
              { exact (proj2 Hdk). }
              { lia. } }
          { exact Hpr. } } }
    + (* not both: head p *)
      simpl in H. simpl.
      rewrite Hf. rewrite Ha. simpl.
      destruct H as [Heq | Hrest].
      { left. left. exact Heq. }
      { specialize (IH (S idx) Hrest) as Hih.
        destruct Hih as [Hc | [d [Hdk Hpr]]].
        { left. right. exact Hc. }
        { right. exists d. split; [exact Hdk | exact Hpr]. } }
    + (* not both: head p *)
      simpl in H. simpl.
      rewrite Hf. rewrite Ha. simpl.
      destruct H as [Heq | Hrest].
      { left. left. exact Heq. }
      { specialize (IH (S idx) Hrest) as Hih.
        destruct Hih as [Hc | [d [Hdk Hpr]]].
        { left. right. exact Hc. }
        { right. exists d. split; [exact Hdk | exact Hpr]. } }
    + (* not both: head p *)
      simpl in H. simpl.
      rewrite Hf. rewrite Ha. simpl.
      destruct H as [Heq | Hrest].
      { left. left. exact Heq. }
      { specialize (IH (S idx) Hrest) as Hih.
        destruct Hih as [Hc | [d [Hdk Hpr]]].
        { left. right. exact Hc. }
        { right. exists d. split; [exact Hdk | exact Hpr]. } }
Qed.

Lemma ds_ctx_a_elem (ctx : list port_ref) (idx : nat) (f a : lambda) (k : nat)
    (pr : port_ref)
    (H : In pr (ds_ctx_a (prepare_Ds_rec ctx idx f a k))) :
  In pr ctx \/ (exists d, k <= d < ds_k (prepare_Ds_rec ctx idx f a k)
                 /\ pr = (d, 2)).
Proof.
  generalize dependent idx.
  induction ctx as [|p rest IH]; intros idx H.
  - exfalso. apply H.
  - simpl in H.
    destruct (Nat.ltb 0 (use_count f idx)) eqn:Hf;
      destruct (Nat.ltb 0 (use_count a idx)) eqn:Ha.
    + (* both used: head (dk,2), counter S dk *)
      simpl in H. simpl.
      rewrite Hf. rewrite Ha. simpl.
      destruct H as [Heq | Hrest].
      { right.
        exists (ds_k (prepare_Ds_rec rest (S idx) f a k)).
        split.
        { split.
          - exact (ds_k_ge rest (S idx) f a k).
          - lia. }
        { subst pr. reflexivity. } }
      { specialize (IH (S idx) Hrest) as Hih.
        destruct Hih as [Hc | [d [Hdk Hpr]]].
        { left. right. exact Hc. }
        { right.
          exists d.
          split.
          { split.
            - exact (proj1 Hdk).
            - transitivity (ds_k (prepare_Ds_rec rest (S idx) f a k)).
              { exact (proj2 Hdk). }
              { lia. } }
          { exact Hpr. } } }
    + (* not both: head p *)
      simpl in H. simpl.
      rewrite Hf. rewrite Ha. simpl.
      destruct H as [Heq | Hrest].
      { left. left. exact Heq. }
      { specialize (IH (S idx) Hrest) as Hih.
        destruct Hih as [Hc | [d [Hdk Hpr]]].
        { left. right. exact Hc. }
        { right. exists d. split; [exact Hdk | exact Hpr]. } }
    + (* not both: head p *)
      simpl in H. simpl.
      rewrite Hf. rewrite Ha. simpl.
      destruct H as [Heq | Hrest].
      { left. left. exact Heq. }
      { specialize (IH (S idx) Hrest) as Hih.
        destruct Hih as [Hc | [d [Hdk Hpr]]].
        { left. right. exact Hc. }
        { right. exists d. split; [exact Hdk | exact Hpr]. } }
    + (* not both: head p *)
      simpl in H. simpl.
      rewrite Hf. rewrite Ha. simpl.
      destruct H as [Heq | Hrest].
      { left. left. exact Heq. }
      { specialize (IH (S idx) Hrest) as Hih.
        destruct Hih as [Hc | [d [Hdk Hpr]]].
        { left. right. exact Hc. }
        { right. exists d. split; [exact Hdk | exact Hpr]. } }
Qed.

(** The [f]-prepared context has no duplicate ports: a [D] output port is
    fresh (its [D] id is at least [k], above every context port, and strictly
    below the final counter, above every [D] id contributed below), and
    non-shared context ports stay distinct. Symmetric for the [a]-prepared
    context. *)
Lemma ds_ctx_f_nodup (ctx : list port_ref) (idx : nat) (f a : lambda) (k : nat)
    (Hfresh : forall pr, In pr ctx -> fst pr < k) (Hnodup : NoDup ctx) :
  NoDup (ds_ctx_f (prepare_Ds_rec ctx idx f a k)).
Proof.
  generalize dependent idx.
  induction ctx as [|p rest IH]; intros idx; simpl.
  - apply NoDup_nil.
  - set (dk := ds_k (prepare_Ds_rec rest (S idx) f a k)).
    assert (Hfresh_r : forall pr, In pr rest -> fst pr < k).
    { intros pr Hpr. apply Hfresh. right. exact Hpr. }
    assert (Hnodup_r : NoDup rest).
    { exact (NoDup_cons_nodup _ _ _ Hnodup). }
    assert (Hih : NoDup (ds_ctx_f (prepare_Ds_rec rest (S idx) f a k))).
    { exact (IH Hfresh_r Hnodup_r (S idx)). }
    destruct (Nat.ltb 0 (use_count f idx)) eqn:Hf;
      destruct (Nat.ltb 0 (use_count a idx)) eqn:Ha.
    + (* both used: head (dk,1) *)
      simpl.
      apply NoDup_cons.
      { intro Heq.
        apply (ds_ctx_f_elem rest (S idx) f a k (dk, 1)) in Heq.
        destruct Heq as [Hc | [d [Hdk Hpr]]].
        { exfalso.
          exact (notin_low rest k Hfresh_r dk (ds_k_ge rest (S idx) f a k) 1 Hc). }
        { destruct Hdk as [Hdl Hdu].
          pose proof (f_equal fst Hpr) as Hfd.
          simpl in Hfd.
          subst d.
          lia. } }
      { exact Hih. }
    + (* not both: head p *)
      simpl.
      apply NoDup_cons.
      { intro Heq.
        apply (ds_ctx_f_elem rest (S idx) f a k p) in Heq.
        destruct Heq as [Hc | [d [Hdk Hpr]]].
        { exfalso.
          exact (NoDup_cons_notin _ _ _ Hnodup Hc). }
        { subst p.
          assert (Hpk : fst (d, 1) < k).
          { apply Hfresh. left. reflexivity. }
          simpl in Hpk.
          destruct Hdk as [Hdl Hdu].
          lia. } }
      { exact Hih. }
    + (* not both: head p *)
      simpl.
      apply NoDup_cons.
      { intro Heq.
        apply (ds_ctx_f_elem rest (S idx) f a k p) in Heq.
        destruct Heq as [Hc | [d [Hdk Hpr]]].
        { exfalso.
          exact (NoDup_cons_notin _ _ _ Hnodup Hc). }
        { subst p.
          assert (Hpk : fst (d, 1) < k).
          { apply Hfresh. left. reflexivity. }
          simpl in Hpk.
          destruct Hdk as [Hdl Hdu].
          lia. } }
      { exact Hih. }
    + (* not both: head p *)
      simpl.
      apply NoDup_cons.
      { intro Heq.
        apply (ds_ctx_f_elem rest (S idx) f a k p) in Heq.
        destruct Heq as [Hc | [d [Hdk Hpr]]].
        { exfalso.
          exact (NoDup_cons_notin _ _ _ Hnodup Hc). }
        { subst p.
          assert (Hpk : fst (d, 1) < k).
          { apply Hfresh. left. reflexivity. }
          simpl in Hpk.
          destruct Hdk as [Hdl Hdu].
          lia. } }
      { exact Hih. }
Qed.

Lemma ds_ctx_a_nodup (ctx : list port_ref) (idx : nat) (f a : lambda) (k : nat)
    (Hfresh : forall pr, In pr ctx -> fst pr < k) (Hnodup : NoDup ctx) :
  NoDup (ds_ctx_a (prepare_Ds_rec ctx idx f a k)).
Proof.
  generalize dependent idx.
  induction ctx as [|p rest IH]; intros idx; simpl.
  - apply NoDup_nil.
  - set (dk := ds_k (prepare_Ds_rec rest (S idx) f a k)).
    assert (Hfresh_r : forall pr, In pr rest -> fst pr < k).
    { intros pr Hpr. apply Hfresh. right. exact Hpr. }
    assert (Hnodup_r : NoDup rest).
    { exact (NoDup_cons_nodup _ _ _ Hnodup). }
    assert (Hih : NoDup (ds_ctx_a (prepare_Ds_rec rest (S idx) f a k))).
    { exact (IH Hfresh_r Hnodup_r (S idx)). }
    destruct (Nat.ltb 0 (use_count f idx)) eqn:Hf;
      destruct (Nat.ltb 0 (use_count a idx)) eqn:Ha.
    + (* both used: head (dk,2) *)
      simpl.
      apply NoDup_cons.
      { intro Heq.
        apply (ds_ctx_a_elem rest (S idx) f a k (dk, 2)) in Heq.
        destruct Heq as [Hc | [d [Hdk Hpr]]].
        { exfalso.
          exact (notin_low rest k Hfresh_r dk (ds_k_ge rest (S idx) f a k) 2 Hc). }
        { destruct Hdk as [Hdl Hdu].
          pose proof (f_equal fst Hpr) as Hfd.
          simpl in Hfd.
          subst d.
          lia. } }
      { exact Hih. }
    + (* not both: head p *)
      simpl.
      apply NoDup_cons.
      { intro Heq.
        apply (ds_ctx_a_elem rest (S idx) f a k p) in Heq.
        destruct Heq as [Hc | [d [Hdk Hpr]]].
        { exfalso.
          exact (NoDup_cons_notin _ _ _ Hnodup Hc). }
        { subst p.
          assert (Hpk : fst (d, 2) < k).
          { apply Hfresh. left. reflexivity. }
          simpl in Hpk.
          destruct Hdk as [Hdl Hdu].
          lia. } }
      { exact Hih. }
    + (* not both: head p *)
      simpl.
      apply NoDup_cons.
      { intro Heq.
        apply (ds_ctx_a_elem rest (S idx) f a k p) in Heq.
        destruct Heq as [Hc | [d [Hdk Hpr]]].
        { exfalso.
          exact (NoDup_cons_notin _ _ _ Hnodup Hc). }
        { subst p.
          assert (Hpk : fst (d, 2) < k).
          { apply Hfresh. left. reflexivity. }
          simpl in Hpk.
          destruct Hdk as [Hdl Hdu].
          lia. } }
      { exact Hih. }
    + (* not both: head p *)
      simpl.
      apply NoDup_cons.
      { intro Heq.
        apply (ds_ctx_a_elem rest (S idx) f a k p) in Heq.
        destruct Heq as [Hc | [d [Hdk Hpr]]].
        { exfalso.
          exact (NoDup_cons_notin _ _ _ Hnodup Hc). }
        { subst p.
          assert (Hpk : fst (d, 2) < k).
          { apply Hfresh. left. reflexivity. }
          simpl in Hpk.
          destruct Hdk as [Hdl Hdu].
          lia. } }
      { exact Hih. }
Qed.

(** A context slot that *is* shared by [f] and [a] points, in both prepared
    contexts, at the outputs of one [D] whose id lies in [k .. ds_k). *)
Lemma prepare_Ds_shared (ctx : list port_ref) (idx : nat) (f a : lambda) (k : nat) (n : nat)
    (Hlen : n < length ctx)
    (Hsh : Nat.ltb 0 (use_count f (idx + n)) = true
           /\ Nat.ltb 0 (use_count a (idx + n)) = true) :
  exists d, k <= d < ds_k (prepare_Ds_rec ctx idx f a k)
    /\ nth_port (ds_ctx_f (prepare_Ds_rec ctx idx f a k)) n = (d, 1)
    /\ nth_port (ds_ctx_a (prepare_Ds_rec ctx idx f a k)) n = (d, 2).
Proof.
  revert idx n Hlen Hsh.
  induction ctx as [|p rest IH]; intros idx n Hlen Hsh; simpl in *.
  - exfalso. lia.
  - destruct n as [|n'].
    + (* n = 0: the head slot, at index [idx] *)
      rewrite Nat.add_0_r in Hsh.
      destruct (Nat.ltb 0 (use_count f idx)) eqn:Hf;
        destruct (Nat.ltb 0 (use_count a idx)) eqn:Ha; simpl.
      { exists (ds_k (prepare_Ds_rec rest (S idx) f a k)).
        split.
        { split.
          - exact (ds_k_ge rest (S idx) f a k).
          - lia. }
        { split; [reflexivity | reflexivity]. } }
      { exfalso. discriminate (proj2 Hsh). }
      { exfalso. discriminate (proj1 Hsh). }
      { exfalso. discriminate (proj1 Hsh). }
    + (* n = S n': the (n'+1)-th slot, at index [idx + S n'] *)
      assert (Hlen' : n' < length rest). { simpl in Hlen. lia. }
      assert (Hsh' : Nat.ltb 0 (use_count f (S idx + n')) = true
                 /\ Nat.ltb 0 (use_count a (S idx + n')) = true).
      { rewrite Nat.add_succ_r in Hsh.
        change (S (idx + n')) with (S idx + n') in Hsh.
        exact Hsh. }
      specialize (IH (S idx) n' Hlen' Hsh') as [d Hbody].
      destruct (Nat.ltb 0 (use_count f idx)) eqn:Hf;
        destruct (Nat.ltb 0 (use_count a idx)) eqn:Ha; simpl.
      { exists d.
        split.
        { split.
          - exact (proj1 (proj1 Hbody)).
          - lia. }
        { split; [exact (proj1 (proj2 Hbody)) | exact (proj2 (proj2 Hbody))]. } }
      { exists d. exact Hbody. }
      { exists d. exact Hbody. }
      { exists d. exact Hbody. }
Qed.

(** A shared context slot's original port does not occur in the [f]-prepared
    context: its slot is replaced by a [D] output port, and no other slot can
    carry it (distinct context ports, [D] ids at or above [k]). Symmetric for
    the [a]-prepared context. *)
Lemma prepare_Ds_shared_notin_f (ctx : list port_ref) (idx : nat) (f a : lambda) (k : nat)
    (Hfresh : forall pr, In pr ctx -> fst pr < k) (Hnodup : NoDup ctx) (n : nat)
    (Hlen : n < length ctx)
    (Hsh : Nat.ltb 0 (use_count f (idx + n)) = true
           /\ Nat.ltb 0 (use_count a (idx + n)) = true) :
  ~ In (nth_port ctx n) (ds_ctx_f (prepare_Ds_rec ctx idx f a k)).
Proof.
  revert idx n Hlen Hsh.
  induction ctx as [|p rest IH]; intros idx n Hlen Hsh.
  - exfalso. simpl in Hlen. lia.
  - destruct n as [|n'].
    + (* n = 0 *)
      rewrite Nat.add_0_r in Hsh.
      destruct (Nat.ltb 0 (use_count f idx)) eqn:Hf;
        destruct (Nat.ltb 0 (use_count a idx)) eqn:Ha; simpl.
      { (* shared at head: list = (dk,1) :: L *)
        intro Hin.
        rewrite Hf in Hin. rewrite Ha in Hin. simpl in Hin.
        destruct Hin as [Heq | Hrest].
        { exfalso.
          pose proof (f_equal fst Heq) as Hf2.
          simpl in Hf2.
          assert (Hpk : fst p < k). { apply Hfresh. left. reflexivity. }
          assert (Hdk : k <= ds_k (prepare_Ds_rec rest (S idx) f a k)).
          { exact (ds_k_ge rest (S idx) f a k). }
          lia. }
        { exfalso.
          apply ds_ctx_f_elem in Hrest.
          destruct Hrest as [Hc | [d [Hdk Hpr]]].
          { apply (NoDup_cons_notin _ _ _ Hnodup) in Hc.
            exact Hc. }
          { pose proof (f_equal fst Hpr) as Hf2.
            simpl in Hf2.
            assert (Hpk : fst p < k). { apply Hfresh. left. reflexivity. }
            lia. } } }
      { exfalso. discriminate (proj2 Hsh). }
      { exfalso. discriminate (proj1 Hsh). }
      { exfalso. discriminate (proj1 Hsh). }
    + (* n = S n' *)
      assert (Hfresh_r : forall q, In q rest -> fst q < k).
      { intros q Hq. apply Hfresh. right. exact Hq. }
      assert (Hnodup_r : NoDup rest).
      { exact (NoDup_cons_nodup _ _ _ Hnodup). }
      assert (Hlen' : n' < length rest). { simpl in Hlen. lia. }
      assert (Hsh' : Nat.ltb 0 (use_count f (S idx + n')) = true
                 /\ Nat.ltb 0 (use_count a (S idx + n')) = true).
      { rewrite Nat.add_succ_r in Hsh.
        change (S (idx + n')) with (S idx + n') in Hsh.
        exact Hsh. }
      specialize (IH Hfresh_r Hnodup_r (S idx) n' Hlen' Hsh') as Hih.
      destruct (Nat.ltb 0 (use_count f idx)) eqn:Hf;
        destruct (Nat.ltb 0 (use_count a idx)) eqn:Ha; simpl.
      { (* shared at head: list = (dk,1) :: L *)
        intro Hin.
        rewrite Hf in Hin. rewrite Ha in Hin. simpl in Hin.
        destruct Hin as [Heq | Hrest].
        { exfalso.
          pose proof (f_equal fst Heq) as Hf2.
          simpl in Hf2.
          assert (Hpn : fst (nth_port rest n') < k).
          { apply Hfresh. right. apply nth_port_In. exact Hlen'. }
          assert (Hdk : k <= ds_k (prepare_Ds_rec rest (S idx) f a k)).
          { exact (ds_k_ge rest (S idx) f a k). }
          lia. }
        { exact (Hih Hrest). } }
      { (* not shared at head: list = p :: L *)
        intro Hin.
        rewrite Hf in Hin. rewrite Ha in Hin. simpl in Hin.
        destruct Hin as [Heq | Hrest].
        { exfalso.
          simpl in Heq.
          assert (Hin_rest : In p rest).
          { rewrite Heq. apply nth_port_In. exact Hlen'. }
          apply (NoDup_cons_notin _ _ _ Hnodup) in Hin_rest.
          exact Hin_rest. }
        { exact (Hih Hrest). } }
      { (* not shared at head: list = p :: L *)
        intro Hin.
        rewrite Hf in Hin. rewrite Ha in Hin. simpl in Hin.
        destruct Hin as [Heq | Hrest].
        { exfalso.
          simpl in Heq.
          assert (Hin_rest : In p rest).
          { rewrite Heq. apply nth_port_In. exact Hlen'. }
          apply (NoDup_cons_notin _ _ _ Hnodup) in Hin_rest.
          exact Hin_rest. }
        { exact (Hih Hrest). } }
      { (* not shared at head: list = p :: L *)
        intro Hin.
        rewrite Hf in Hin. rewrite Ha in Hin. simpl in Hin.
        destruct Hin as [Heq | Hrest].
        { exfalso.
          simpl in Heq.
          assert (Hin_rest : In p rest).
          { rewrite Heq. apply nth_port_In. exact Hlen'. }
          apply (NoDup_cons_notin _ _ _ Hnodup) in Hin_rest.
          exact Hin_rest. }
        { exact (Hih Hrest). } }
Qed.

Lemma prepare_Ds_shared_notin_a (ctx : list port_ref) (idx : nat) (f a : lambda) (k : nat)
    (Hfresh : forall pr, In pr ctx -> fst pr < k) (Hnodup : NoDup ctx) (n : nat)
    (Hlen : n < length ctx)
    (Hsh : Nat.ltb 0 (use_count f (idx + n)) = true
           /\ Nat.ltb 0 (use_count a (idx + n)) = true) :
  ~ In (nth_port ctx n) (ds_ctx_a (prepare_Ds_rec ctx idx f a k)).
Proof.
  revert idx n Hlen Hsh.
  induction ctx as [|p rest IH]; intros idx n Hlen Hsh.
  - exfalso. simpl in Hlen. lia.
  - destruct n as [|n'].
    + (* n = 0 *)
      rewrite Nat.add_0_r in Hsh.
      destruct (Nat.ltb 0 (use_count f idx)) eqn:Hf;
        destruct (Nat.ltb 0 (use_count a idx)) eqn:Ha; simpl.
      { (* shared at head: list = (dk,2) :: L *)
        intro Hin.
        rewrite Hf in Hin. rewrite Ha in Hin. simpl in Hin.
        destruct Hin as [Heq | Hrest].
        { exfalso.
          pose proof (f_equal fst Heq) as Hf2.
          simpl in Hf2.
          assert (Hpk : fst p < k). { apply Hfresh. left. reflexivity. }
          assert (Hdk : k <= ds_k (prepare_Ds_rec rest (S idx) f a k)).
          { exact (ds_k_ge rest (S idx) f a k). }
          lia. }
        { exfalso.
          apply ds_ctx_a_elem in Hrest.
          destruct Hrest as [Hc | [d [Hdk Hpr]]].
          { apply (NoDup_cons_notin _ _ _ Hnodup) in Hc.
            exact Hc. }
          { pose proof (f_equal fst Hpr) as Hf2.
            simpl in Hf2.
            assert (Hpk : fst p < k). { apply Hfresh. left. reflexivity. }
            lia. } } }
      { exfalso. discriminate (proj2 Hsh). }
      { exfalso. discriminate (proj1 Hsh). }
      { exfalso. discriminate (proj1 Hsh). }
    + (* n = S n' *)
      assert (Hfresh_r : forall q, In q rest -> fst q < k).
      { intros q Hq. apply Hfresh. right. exact Hq. }
      assert (Hnodup_r : NoDup rest).
      { exact (NoDup_cons_nodup _ _ _ Hnodup). }
      assert (Hlen' : n' < length rest). { simpl in Hlen. lia. }
      assert (Hsh' : Nat.ltb 0 (use_count f (S idx + n')) = true
                 /\ Nat.ltb 0 (use_count a (S idx + n')) = true).
      { rewrite Nat.add_succ_r in Hsh.
        change (S (idx + n')) with (S idx + n') in Hsh.
        exact Hsh. }
      specialize (IH Hfresh_r Hnodup_r (S idx) n' Hlen' Hsh') as Hih.
      destruct (Nat.ltb 0 (use_count f idx)) eqn:Hf;
        destruct (Nat.ltb 0 (use_count a idx)) eqn:Ha; simpl.
      { (* shared at head: list = (dk,2) :: L *)
        intro Hin.
        rewrite Hf in Hin. rewrite Ha in Hin. simpl in Hin.
        destruct Hin as [Heq | Hrest].
        { exfalso.
          pose proof (f_equal fst Heq) as Hf2.
          simpl in Hf2.
          assert (Hpn : fst (nth_port rest n') < k).
          { apply Hfresh. right. apply nth_port_In. exact Hlen'. }
          assert (Hdk : k <= ds_k (prepare_Ds_rec rest (S idx) f a k)).
          { exact (ds_k_ge rest (S idx) f a k). }
          lia. }
        { exact (Hih Hrest). } }
      { (* not shared at head: list = p :: L *)
        intro Hin.
        rewrite Hf in Hin. rewrite Ha in Hin. simpl in Hin.
        destruct Hin as [Heq | Hrest].
        { exfalso.
          simpl in Heq.
          assert (Hin_rest : In p rest).
          { rewrite Heq. apply nth_port_In. exact Hlen'. }
          apply (NoDup_cons_notin _ _ _ Hnodup) in Hin_rest.
          exact Hin_rest. }
        { exact (Hih Hrest). } }
      { (* not shared at head: list = p :: L *)
        intro Hin.
        rewrite Hf in Hin. rewrite Ha in Hin. simpl in Hin.
        destruct Hin as [Heq | Hrest].
        { exfalso.
          simpl in Heq.
          assert (Hin_rest : In p rest).
          { rewrite Heq. apply nth_port_In. exact Hlen'. }
          apply (NoDup_cons_notin _ _ _ Hnodup) in Hin_rest.
          exact Hin_rest. }
        { exact (Hih Hrest). } }
      { (* not shared at head: list = p :: L *)
        intro Hin.
        rewrite Hf in Hin. rewrite Ha in Hin. simpl in Hin.
        destruct Hin as [Heq | Hrest].
        { exfalso.
          simpl in Heq.
          assert (Hin_rest : In p rest).
          { rewrite Heq. apply nth_port_In. exact Hlen'. }
          apply (NoDup_cons_notin _ _ _ Hnodup) in Hin_rest.
          exact Hin_rest. }
        { exact (Hih Hrest). } }
Qed.

(** In a [NoDup] context, every element is the [n]-th port for some in-range
    [n]. *)
Lemma in_nth_port (ctx : list port_ref) (Hnodup : NoDup ctx) (pr : port_ref)
    (Hin : In pr ctx) :
  exists n, n < length ctx /\ pr = nth_port ctx n.
Proof.
  generalize dependent pr.
  induction ctx as [|p rest IH]; intros pr Hin.
  - exfalso. apply Hin.
  - destruct Hin as [Heq | Hrest].
    { exists 0. split. { simpl. lia. } { subst pr. reflexivity. } }
    { specialize (IH (NoDup_cons_nodup _ _ _ Hnodup) pr Hrest) as [n [Hn Hpr]].
      exists (S n).
      split.
      { simpl. lia. }
      { simpl. exact Hpr. } }
Qed.

(** A port used by [join N1 N2] is used by [N1] or by [N2]. *)
Lemma port_used_join_split (N1 N2 : Net lam_agent) (pr : port_ref) :
  port_used lam_agent (join N1 N2) pr
  -> port_used lam_agent N1 pr \/ port_used lam_agent N2 pr.
Proof.
  intro H.
  destruct H as [l Hbody].
  destruct Hbody as [Hlin Hlend].
  apply (proj1 (in_app_iff _ _ _)) in Hlin.
  destruct Hlin as [Hl1 | Hl2].
  { left. exists l. split; [exact Hl1 | exact Hlend]. }
  { right. exists l. split; [exact Hl2 | exact Hlend]. }
Qed.

(** A port that is neither a context port of [ctx] nor a port of one of
    [N]'s own agents is not used by [N]: every link of [N] ends at a port of
    [ctx] or at one of [N]'s own agents. *)
Lemma net_ok_port_free (N : Net lam_agent) (ctx : list port_ref)
    (out : port_ref) (k k' : nat)
    (Hok : net_ok N ctx out k k')
    (p : port_ref)
    (Hnotin : ~ In p ctx)
    (Hnoagent : ~ has_agent lam_agent N (fst p)) :
  ~ port_used lam_agent N p.
Proof.
  destruct Hok as [Hrel Hpuamo Hnpu Hids Hkle Hctxp Hctxp'].
  destruct Hrel as [Hnodup Hlinks Hinject Hcanon Hends].
  intro Hused.
  destruct Hused as [l Hlin].
  destruct Hlin as [Hlin Hlend].
  destruct l as [[a pa] [b pb]].
  pose proof (Hlinks a b pa pb Hlin) as Hlw.
  destruct Hlend as [Hpe | Hpe].
  - (* p = (a, pa): the end is a present agent or a ctx port *)
    simpl in Hpe.
    destruct (lwf_a N ctx a b pa pb Hlw) as [Ha | Ha].
    { exfalso.
      pose proof (f_equal fst Hpe) as Haf. simpl in Haf.
      apply Hnoagent. rewrite <- Haf. exact Ha. }
    { exfalso. apply Hnotin. rewrite Hpe in Ha. exact Ha. }
  - (* p = (b, pb): symmetric *)
    simpl in Hpe.
    destruct (lwf_b N ctx a b pa pb Hlw) as [Hb | Hb].
    { exfalso.
      pose proof (f_equal fst Hpe) as Hbf. simpl in Hbf.
      apply Hnoagent. rewrite <- Hbf. exact Hb. }
    { exfalso. apply Hnotin. rewrite Hpe in Hb. exact Hb. }
Qed.

(** Encoding an [Abs] always advances the counter past its base: the body is
    encoded at base [S k], so the resulting counter is [>= S k]. *)

(** The fresh-id counter never decreases: the encoding of [t] starting at
    counter [k] finishes at a counter [>= k]. *)
Lemma enc_k_ge (t : lambda) (ctx : list port_ref) (k : nat) :
  k <= enc_k (encode_aux t ctx k).
Proof.
  generalize dependent k.
  generalize dependent ctx.
  induction t as [|body IHb |f1 IHf1 f2 IHf2]; intros ctx k; simpl.
  - lia.
  - destruct (Nat.eqb (use_count body 0) 0) eqn:Huc; simpl.
    + (* E branch: goal k <= S (enc_k rb) *)
      assert (Hib : S k <= enc_k (encode_aux body ((k, 2) :: ctx) (S k))).
      { exact (IHb ((k, 2) :: ctx) (S k)). }
      lia.
    + (* no-E branch: goal k <= enc_k rb *)
      assert (Hib : S k <= enc_k (encode_aux body ((k, 2) :: ctx) (S k))).
      { exact (IHb ((k, 2) :: ctx) (S k)). }
      lia.
  - set (rd := prepare_Ds_rec ctx 0 f1 f2 k).
    set (kf := enc_k (encode_aux f1 (ds_ctx_f rd) (ds_k rd))).
    assert (Hd : k <= ds_k rd). { exact (ds_k_ge ctx 0 f1 f2 k). }
    assert (Hf : ds_k rd <= kf). { exact (IHf1 (ds_ctx_f rd) (ds_k rd)). }
    assert (Ha : kf <= enc_k (encode_aux f2 (ds_ctx_a rd) kf)).
    { exact (IHf2 (ds_ctx_a rd) kf). }
    lia.
Qed.

Lemma enc_k_Abs_gt (b : lambda) (ctx : list port_ref) (k : nat) :
  k < enc_k (encode_aux (Abs b) ctx k).
Proof.
  cbn.
  destruct (Nat.eqb (use_count b 0) 0) eqn:Huc; cbn.
  { assert (Hib : S k <= enc_k (encode_aux b ((k, 2) :: ctx) (S k))).
    { exact (enc_k_ge b ((k, 2) :: ctx) (S k)). }
    lia. }
  { assert (Hib : S k <= enc_k (encode_aux b ((k, 2) :: ctx) (S k))).
    { exact (enc_k_ge b ((k, 2) :: ctx) (S k)). }
    lia. }
Qed.



(**************************************************************************)
(** ** Combine lemmas: preserving [net_ok] under net assembly *)

(** Looking up an agent [a'] distinct from [a] in [add_agent N a lbl] is the
    same as looking it up in [N]. *)
Lemma agent_label_add_agent (N : Net lam_agent) (a a' : nat) (lbl : lam_agent) :
  Nat.eqb a a' = false ->
  agent_label lam_agent (add_agent N a lbl) a' = agent_label lam_agent N a'.
Proof.
  intros Heq.
  unfold add_agent, agent_label.
  simpl.
  rewrite Heq.
  reflexivity.
Qed.

(** Adding an agent never removes an existing one: presence is monotone. *)
Lemma add_agent_preserves_has (N : Net lam_agent) (a a' : nat) (lbl : lam_agent) :
  has_agent lam_agent N a' -> has_agent lam_agent (add_agent N a lbl) a'.
Proof.
  intros Hha'.
  unfold has_agent, add_agent in *.
  cbn.
  destruct (Nat.eqb a a') eqn:Heq.
  - (* a' = a: the freshly-added agent is present *)
    cbn. discriminate.
  - (* a' <> a: the label is unchanged *)
    cbn. exact Hha'.
Qed.

(** Adding a fresh agent *below* the counter's range extends the range
    downward and preserves [net_ok]. *)
Lemma add_agent_below (N : Net lam_agent) (ctx : list port_ref) (out : port_ref)
    (k k' : nat) (a : nat) (lbl : lam_agent)
    (Hok : net_ok N ctx out k k')
    (Hkk : k <= k')
    (Hfresh : ~ has_agent lam_agent N a)
    (Hnotctx : ~ (exists q, In (a, q) ctx))
    (Hbelow : a < k) :
  net_ok (add_agent N a lbl) ctx out a k'.
Proof.
  destruct Hok as [Hrel Hpuamo Hnpu Hids _ Hctxp Hctxp'].
  destruct Hrel as [Hnodup Hlinks Hinject Hcanon Hends].
  split.
  - (* rel_wf *)
    split.
    + (* rwf_ids *)
      cbn.
      apply NoDup_cons.
      { intro Hin.
        apply Hfresh.
        apply (proj2 (has_agent_In _ _ a)).
        exact Hin. }
      { exact Hnodup. }
    + (* rwf_links: [nt_links] is unchanged by [add_agent]; transfer each end *)
      intros a' b' p q Hin.
      apply (Hlinks a' b' p q) in Hin.
      destruct Hin as [Ha Hb Hpa Hpb].
      split.
      * (* lwf_a: a' present-or-context *)
        destruct Ha as [Ha0 | Ha0].
        { left. exact (add_agent_preserves_has N a a' lbl Ha0). }
        { right. exact Ha0. }
      * (* lwf_b: b' present-or-context *)
        destruct Hb as [Hb0 | Hb0].
        { left. exact (add_agent_preserves_has N a b' lbl Hb0). }
        { right. exact Hb0. }
      * (* lwf_pa: port bound for [a']; [a'] is not the fresh agent [a] *)
        intros la Hla.
        assert (Ha'ne : a' <> a).
        { intro Heqa.
          rewrite Heqa in Ha.
          destruct Ha as [Ha0 | Ha0].
          { exfalso. apply Hfresh. exact Ha0. }
          { exfalso. apply Hnotctx. exists p. exact Ha0. } }
        assert (Heq' : Nat.eqb a a' = false).
        { destruct (Nat.eqb a a') eqn:Hc.
          + exfalso. apply Ha'ne. apply (proj1 (Nat.eqb_eq a a')) in Hc. symmetry in Hc. exact Hc.
          + reflexivity. }
        rewrite (agent_label_add_agent N a a' lbl Heq') in Hla.
        exact (Hpa la Hla).
      * (* lwf_pb: port bound for [b']; symmetric *)
        intros lb Hlb.
        assert (Hb'ne : b' <> a).
        { intro Heqa.
          rewrite Heqa in Hb.
          destruct Hb as [Hb0 | Hb0].
          { exfalso. apply Hfresh. exact Hb0. }
          { exfalso. apply Hnotctx. exists q. exact Hb0. } }
        assert (Heq' : Nat.eqb a b' = false).
        { destruct (Nat.eqb a b') eqn:Hc.
          + exfalso. apply Hb'ne. apply (proj1 (Nat.eqb_eq a b')) in Hc. symmetry in Hc. exact Hc.
          + reflexivity. }
        rewrite (agent_label_add_agent N a b' lbl Heq') in Hlb.
        exact (Hpb lb Hlb).
    + (* rwf_ports: no new links *)
      exact Hinject.
    + (* rwf_canonical: no new links *)
      exact Hcanon.
    + (* rwf_ends: no new links *)
      exact Hends.
  - (* nok_puamo: no new links *)
    exact Hpuamo.
  - (* nok_npu: no new links *)
    exact Hnpu.
  - (* nok_ids: id range [a, k') *)
    intros a' Ha'.
    destruct (Nat.eqb a' a) eqn:Heq.
    + (* a' = a *)
      apply (proj1 (Nat.eqb_eq a' a)) in Heq.
      split; [lia | lia].
    + (* a' <> a: an agent of N *)
      assert (Heq' : Nat.eqb a a' = false).
      { rewrite <- Nat.eqb_sym. exact Heq. }
      assert (Hha : has_agent lam_agent N a').
      { unfold has_agent.
        rewrite <- (agent_label_add_agent N a a' lbl Heq').
        exact Ha'. }
      assert (Hrange' : k <= a' < k').
      { apply (Hids a'). exact Hha. }
      split.
      * lia.
      * exact (proj2 Hrange').
  - (* nok_kle: [a <= k'] from [a < k] and [k <= k'] *)
    lia.
  - (* nok_ctxport: links unchanged; if [a'] not in [add_agent N a lbl] then
       not in [N] (unless [a' = a], but then [a'] IS in [add_agent N a lbl]) *)
    intros a' b' p' q' Hin Hna'.
    assert (Hna : ~ has_agent lam_agent N a').
    { intro Hh.
      apply Hna'.
      exact (add_agent_preserves_has N a a' lbl Hh). }
    exact (Hctxp a' b' p' q' Hin Hna).
  - (* nok_ctxport': symmetric *)
    intros a' b' p' q' Hin Hnb'.
    assert (Hnb : ~ has_agent lam_agent N b').
    { intro Hh.
      apply Hnb'.
      exact (add_agent_preserves_has N a b' lbl Hh). }
    exact (Hctxp' a' b' p' q' Hin Hnb).
Qed.

(** Adding a fresh agent *at or above* the counter's upper bound extends the
    range upward and preserves [net_ok]. *)
Lemma add_agent_above (N : Net lam_agent) (ctx : list port_ref) (out : port_ref)
    (k k' : nat) (a : nat) (lbl : lam_agent)
    (Hok : net_ok N ctx out k k')
    (Hkk : k <= k')
    (Hfresh : ~ has_agent lam_agent N a)
    (Hnotctx : ~ (exists q, In (a, q) ctx))
    (Habove : k' <= a) :
  net_ok (add_agent N a lbl) ctx out k (S a).
Proof.
  destruct Hok as [Hrel Hpuamo Hnpu Hids _ Hctxp Hctxp'].
  destruct Hrel as [Hnodup Hlinks Hinject Hcanon Hends].
  split.
  - (* rel_wf *)
    split.
    + (* rwf_ids *)
      cbn.
      apply NoDup_cons.
      { intro Hin.
        apply Hfresh.
        apply (proj2 (has_agent_In _ _ a)).
        exact Hin. }
      { exact Hnodup. }
    + (* rwf_links: [nt_links] is unchanged by [add_agent]; transfer each end *)
      intros a' b' p q Hin.
      apply (Hlinks a' b' p q) in Hin.
      destruct Hin as [Ha Hb Hpa Hpb].
      split.
      * (* lwf_a: a' present-or-context *)
        destruct Ha as [Ha0 | Ha0].
        { left. exact (add_agent_preserves_has N a a' lbl Ha0). }
        { right. exact Ha0. }
      * (* lwf_b: b' present-or-context *)
        destruct Hb as [Hb0 | Hb0].
        { left. exact (add_agent_preserves_has N a b' lbl Hb0). }
        { right. exact Hb0. }
      * (* lwf_pa: port bound for [a']; [a'] is not the fresh agent [a] *)
        intros la Hla.
        assert (Ha'ne : a' <> a).
        { intro Heqa.
          rewrite Heqa in Ha.
          destruct Ha as [Ha0 | Ha0].
          { exfalso. apply Hfresh. exact Ha0. }
          { exfalso. apply Hnotctx. exists p. exact Ha0. } }
        assert (Heq' : Nat.eqb a a' = false).
        { destruct (Nat.eqb a a') eqn:Hc.
          + exfalso. apply Ha'ne. apply (proj1 (Nat.eqb_eq a a')) in Hc. symmetry in Hc. exact Hc.
          + reflexivity. }
        rewrite (agent_label_add_agent N a a' lbl Heq') in Hla.
        exact (Hpa la Hla).
      * (* lwf_pb: port bound for [b']; symmetric *)
        intros lb Hlb.
        assert (Hb'ne : b' <> a).
        { intro Heqa.
          rewrite Heqa in Hb.
          destruct Hb as [Hb0 | Hb0].
          { exfalso. apply Hfresh. exact Hb0. }
          { exfalso. apply Hnotctx. exists q. exact Hb0. } }
        assert (Heq' : Nat.eqb a b' = false).
        { destruct (Nat.eqb a b') eqn:Hc.
          + exfalso. apply Hb'ne. apply (proj1 (Nat.eqb_eq a b')) in Hc. symmetry in Hc. exact Hc.
          + reflexivity. }
        rewrite (agent_label_add_agent N a b' lbl Heq') in Hlb.
        exact (Hpb lb Hlb).
    + (* rwf_ports: no new links *)
      exact Hinject.
    + (* rwf_canonical: no new links *)
      exact Hcanon.
    + (* rwf_ends: no new links *)
      exact Hends.
  - (* nok_puamo: no new links *)
    exact Hpuamo.
  - (* nok_npu: no new links *)
    exact Hnpu.
  - (* nok_ids: id range [k, S a) *)
    intros a' Ha'.
    destruct (Nat.eqb a' a) eqn:Heq.
    + (* a' = a *)
      apply (proj1 (Nat.eqb_eq a' a)) in Heq.
      split; [lia | lia].
    + (* a' <> a: an agent of N *)
      assert (Heq' : Nat.eqb a a' = false).
      { rewrite <- Nat.eqb_sym. exact Heq. }
      assert (Hha : has_agent lam_agent N a').
      { unfold has_agent.
        rewrite <- (agent_label_add_agent N a a' lbl Heq').
        exact Ha'. }
      assert (Hrange' : k <= a' < k').
      { apply (Hids a'). exact Hha. }
      split.
      * exact (proj1 Hrange').
      * lia.
  - (* nok_kle: [k <= S a] from [k <= k'] and [k' <= a] *)
    lia.
  - (* nok_ctxport: links unchanged *)
    intros a' b' p' q' Hin Hna'.
    assert (Hna : ~ has_agent lam_agent N a').
    { intro Hh.
      apply Hna'.
      exact (add_agent_preserves_has N a a' lbl Hh). }
    exact (Hctxp a' b' p' q' Hin Hna).
  - (* nok_ctxport': symmetric *)
    intros a' b' p' q' Hin Hnb'.
    assert (Hnb : ~ has_agent lam_agent N b').
    { intro Hh.
      apply Hnb'.
      exact (add_agent_preserves_has N a b' lbl Hh). }
    exact (Hctxp' a' b' p' q' Hin Hnb).
Qed.

(** [add_link] does not change the agents of a net, so a link's validity
    ([link_wf]) is unaffected by adding another link. *)
Lemma add_link_preserves_link_wf (N : Net lam_agent) (ctx : list port_ref)
    (l : port_ref * port_ref) (a b : nat) (p q : nat) :
  link_wf N ctx a b p q -> link_wf (add_link N l) ctx a b p q.
Proof.
  intro H.
  split.
  { destruct (lwf_a N ctx a b p q H) as [Ha | Ha].
    { left. exact Ha. }
    { right. exact Ha. } }
  { destruct (lwf_b N ctx a b p q H) as [Hb | Hb].
    { left. exact Hb. }
    { right. exact Hb. } }
  { intros la Hla. exact (lwf_pa N ctx a b p q H la Hla). }
  { intros lb Hlb. exact (lwf_pb N ctx a b p q H lb Hlb). }
Qed.

(** Adding a link whose two ends are fresh (unused) and valid preserves
    [net_ok], provided the link does not touch the output port. [Hends] states
    the two ends are present-or-context agents with in-range ports; [Hfree]
    that neither end is already used; [Hcanon] the canonical orientation;
    [Hdiff] the ends are distinct; [Hout] the link avoids the output port. *)
Lemma add_link_net_ok (N : Net lam_agent) (ctx : list port_ref) (out : port_ref)
    (k k' : nat) (e1 e2 : port_ref)
    (Hok : net_ok N ctx out k k')
    (Hends : link_wf N ctx (fst e1) (fst e2) (snd e1) (snd e2))
    (Hfree : ~ port_used lam_agent N e1 /\ ~ port_used lam_agent N e2)
    (Hcanon : (e1, e2) = mk_link e1 e2)
    (Hdiff : e1 <> e2)
    (Hout : ~ link_end (e1, e2) out) :
  net_ok (add_link N (e1, e2)) ctx out k k'.
Proof.
  destruct Hok as [Hrel Hpuamo Hnpu Hids Hkle Hctxp Hctxp'].
  destruct Hrel as [Hnodup Hlinks Hinject Hcanon0 Hends0].
  split.
  - (* rel_wf *)
    split.
    + exact Hnodup.
    + (* links: [add_link] does not change agents, so [link_wf] is unchanged *)
      intros a b p q Hin.
      simpl in Hin.
      destruct Hin as [Heq | Hin'].
      * (* new link (e1, e2): its endpoints are exactly [e1], [e2] *)
        assert (Hap : e1 = (a, p)). { exact (f_equal (fun l : port_ref * port_ref => fst l) Heq). }
        assert (Hbq : e2 = (b, q)). { exact (f_equal (fun l : port_ref * port_ref => snd l) Heq). }
        assert (Ha : fst e1 = a). { exact (f_equal (fun l : port_ref => fst l) Hap). }
        assert (Hp : snd e1 = p). { exact (f_equal (fun l : port_ref => snd l) Hap). }
        assert (Hb : fst e2 = b). { exact (f_equal (fun l : port_ref => fst l) Hbq). }
        assert (Hq : snd e2 = q). { exact (f_equal (fun l : port_ref => snd l) Hbq). }
        subst a p b q.
        exact (add_link_preserves_link_wf N ctx (e1, e2) (fst e1) (fst e2) (snd e1) (snd e2) Hends).
      * (* old link *)
        exact (add_link_preserves_link_wf N ctx (e1, e2) a b p q (Hlinks a b p q Hin')).
    + (* port-injectivity *)
      intros pr l1 l2 Hl1 Hl2 Hne.
      intro Hboth.
      destruct Hl1 as [Hl1eq | Hl1in]; destruct Hl2 as [Hl2eq | Hl2in].
      { (* l1 = l2 = (e1, e2) *)
        exfalso. apply Hne.
        rewrite <- Hl1eq.
        exact Hl2eq. }
      { (* l1 = (e1, e2) new, l2 old *)
        destruct Hboth as [Hl1end Hl2end].
        rewrite <- Hl1eq in Hl1end.
        simpl in Hl1end.
        destruct Hl1end as [Heq1 | Heq2].
        { exfalso. apply (proj1 Hfree). exists l2. split.
          { exact Hl2in. }
          { rewrite <- Heq1 in Hl2end. exact Hl2end. } }
        { exfalso. apply (proj2 Hfree). exists l2. split.
          { exact Hl2in. }
          { rewrite <- Heq2 in Hl2end. exact Hl2end. } } }
      { (* l1 old, l2 = (e1, e2) new *)
        destruct Hboth as [Hl1end Hl2end].
        rewrite <- Hl2eq in Hl2end.
        simpl in Hl2end.
        destruct Hl2end as [Heq1 | Heq2].
        { exfalso. apply (proj1 Hfree). exists l1. split.
          { exact Hl1in. }
          { rewrite <- Heq1 in Hl1end. exact Hl1end. } }
        { exfalso. apply (proj2 Hfree). exists l1. split.
          { exact Hl1in. }
          { rewrite <- Heq2 in Hl1end. exact Hl1end. } } }
      { (* l1, l2 both old *)
        apply (Hinject pr l1 l2 Hl1in Hl2in).
        { exact Hne. }
        { exact Hboth. } }
    + (* canonical *)
      intros l Hl.
      simpl in Hl.
      destruct Hl as [Hl' | Hl'].
      { (* new link *)
        rewrite <- Hl'.
        simpl.
        exact Hcanon. }
      { (* old link *)
        exact (Hcanon0 l Hl'). }
    + (* distinct ends *)
      intros l Hl.
      simpl in Hl.
      destruct Hl as [Hl' | Hl'].
      { (* new link *)
        rewrite <- Hl'.
        simpl.
        exact Hdiff. }
      { (* old link *)
        exact (Hends0 l Hl'). }
   - (* context ports used at most once *)
     intros pr Hpr.
     intros l1 l2 Hl1 Hl2 Hl1end Hl2end.
     destruct Hl1 as [Hl1eq | Hl1in]; destruct Hl2 as [Hl2eq | Hl2in].
     { (* l1 = l2 = (e1, e2) *)
        rewrite <- Hl1eq.
        exact Hl2eq. }
      { (* l1 = (e1, e2) new, l2 old *)
        exfalso.
        rewrite <- Hl1eq in Hl1end.
        simpl in Hl1end.
        destruct Hl1end as [Heq1 | Heq2].
        { apply (proj1 Hfree). exists l2. split.
          { exact Hl2in. }
          { rewrite <- Heq1 in Hl2end. exact Hl2end. } }
        { apply (proj2 Hfree). exists l2. split.
          { exact Hl2in. }
          { rewrite <- Heq2 in Hl2end. exact Hl2end. } } }
      { (* l1 old, l2 = (e1, e2) new *)
        exfalso.
        rewrite <- Hl2eq in Hl2end.
        simpl in Hl2end.
        destruct Hl2end as [Heq1 | Heq2].
        { apply (proj1 Hfree). exists l1. split.
          { exact Hl1in. }
          { rewrite <- Heq1 in Hl1end. exact Hl1end. } }
        { apply (proj2 Hfree). exists l1. split.
          { exact Hl1in. }
          { rewrite <- Heq2 in Hl1end. exact Hl1end. } } }
     { (* l1, l2 both old *)
       exact (Hpuamo pr Hpr l1 l2 Hl1in Hl2in Hl1end Hl2end). }
   - (* output port free *)
     intro Hpu.
     destruct Hpu as [l' Hl'].
     destruct Hl' as [Hlin Hlend].
     simpl in Hlin.
     destruct Hlin as [Hl'eq | Hl'in].
     { (* l' = (e1, e2) *)
       exfalso. apply Hout.
       subst l'.
       exact Hlend. }
     { (* l' old *)
       exfalso. apply Hnpu. exists l'. split.
       { exact Hl'in. }
       { exact Hlend. } }
   - (* id range: agents unchanged *)
    exact Hids.
    - (* nok_kle: unchanged *)
     exact Hkle.
    - (* nok_ctxport: for the new link, [Hends.lwf_a] gives the context port;
         for old links, unchanged *)
      intros a' b' p' q' Hin Hna'.
      simpl in Hin.
      destruct Hin as [Hineq | Hin'].
      { (* new link (e1, e2) *)
        assert (Hap : e1 = (a', p')). { exact (f_equal (fun l : port_ref * port_ref => fst l) Hineq). }
        assert (Ha : fst e1 = a'). { exact (f_equal (fun l : port_ref => fst l) Hap). }
        assert (Hp : snd e1 = p'). { exact (f_equal (fun l : port_ref => snd l) Hap). }
        subst a' p'.
        destruct (lwf_a N ctx (fst e1) (fst e2) (snd e1) (snd e2) Hends) as [Ha0 | Ha0].
        { exfalso. apply Hna'. exact Ha0. }
        { exact Ha0. } }
      { (* old link *)
        exact (Hctxp a' b' p' q' Hin' Hna'). }
    - (* nok_ctxport': symmetric *)
      intros a' b' p' q' Hin Hnb'.
      simpl in Hin.
      destruct Hin as [Hineq | Hin'].
      { (* new link (e1, e2) *)
        assert (Hbq : e2 = (b', q')). { exact (f_equal (fun l : port_ref * port_ref => snd l) Hineq). }
        assert (Hb : fst e2 = b'). { exact (f_equal (fun l : port_ref => fst l) Hbq). }
        assert (Hq : snd e2 = q'). { exact (f_equal (fun l : port_ref => snd l) Hbq). }
        subst b' q'.
        destruct (lwf_b N ctx (fst e1) (fst e2) (snd e1) (snd e2) Hends) as [Hb0 | Hb0].
        { exfalso. apply Hnb'. exact Hb0. }
        { exact Hb0. } }
      { (* old link *)
        exact (Hctxp' a' b' p' q' Hin' Hnb'). }
Qed.

(** [net_ok] is insensitive to the choice of [out] port: only the [npu]
    field mentions [out], so any other free port works just as well. *)
Lemma net_ok_change_out (N : Net lam_agent) (ctx : list port_ref)
    (out out' : port_ref) (k k' : nat)
    (Hok : net_ok N ctx out k k')
    (Hfree : ~ port_used lam_agent N out') :
  net_ok N ctx out' k k'.
Proof.
  destruct Hok as [Hrel Hpuamo _ Hids Hkle Hctxp Hctxp'].
  split.
  - exact Hrel.
  - exact Hpuamo.
  - exact Hfree.
  - exact Hids.
  - exact Hkle.
  - exact Hctxp.
  - exact Hctxp'.
Qed.

(** Extending the context with a fresh port preserves [net_ok]: the new port
    is not used by [N] and is not already in [ctx], so all [net_ok] fields
    carry over. *)
Lemma net_ok_extend_ctx (N : Net lam_agent) (ctx : list port_ref)
    (p : port_ref) (out : port_ref) (k k' : nat)
    (Hok : net_ok N ctx out k k')
    (Hnotin : ~ In p ctx)
    (Hfree : ~ port_used lam_agent N p) :
  net_ok N (p :: ctx) out k k'.
Proof.
  destruct Hok as [Hrel Hpuamo Hnpu Hids Hkle Hctxp Hctxp'].
  destruct Hrel as [Hnodup Hlinks Hinject Hcanon Hends].
  split.
  - (* rel_wf N (p :: ctx) *)
    split.
    + exact Hnodup.
    + (* links *)
      intros a b p' q Hin.
      assert (Hlw : link_wf N ctx a b p' q).
      { exact (Hlinks a b p' q Hin). }
      split.
      { (* lwf_a *)
        destruct (lwf_a N ctx a b p' q Hlw) as [Ha | Ha].
        { left. exact Ha. }
        { right. simpl. right. exact Ha. } }
      { (* lwf_b *)
        destruct (lwf_b N ctx a b p' q Hlw) as [Ha | Ha].
        { left. exact Ha. }
        { right. simpl. right. exact Ha. } }
      { exact (lwf_pa N ctx a b p' q Hlw). }
      { exact (lwf_pb N ctx a b p' q Hlw). }
    + exact Hinject.
    + exact Hcanon.
    + exact Hends.
  - (* puamo *)
    intros pr Hin.
    cbn in Hin.
    destruct Hin as [Hpr | Hpr].
    { (* pr = p: not used by Hfree *)
      intros l1 l2 Hl1 Hl2 Hle1 Hle2.
      exfalso.
      apply Hfree.
      exists l1.
      split.
      { exact Hl1. }
      { rewrite <- Hpr in Hle1. exact Hle1. } }
    { exact (Hpuamo pr Hpr). }
  - exact Hnpu.
  - exact Hids.
  - exact Hkle.
  - (* ctxport *)
    intros a b p' q Hin Hna.
    assert (Hctx : In (a, p') ctx).
    { exact (Hctxp a b p' q Hin Hna). }
    right. exact Hctx.
  - (* ctxport' *)
    intros a b p' q Hin Hna.
    assert (Hctx : In (b, q) ctx).
    { exact (Hctxp' a b p' q Hin Hna). }
    right. exact Hctx.
Qed.

(** A context port [p] that is not in [ctx] and names an agent older than
    [k] is not used by [N]: every link of [N] ends at a port of [ctx] or at
    one of [N]'s own agents, all of which lie in [k .. k'). *)
Lemma net_ok_ctx_port_free (N : Net lam_agent) (ctx : list port_ref)
    (p : port_ref) (out : port_ref) (k k' : nat)
    (Hok : net_ok N ctx out k k')
    (Hnotin : ~ In p ctx)
    (Hfresh : fst p < k) :
  ~ port_used lam_agent N p.
Proof.
  destruct Hok as [Hrel Hpuamo Hnpu Hids Hkle Hctxp Hctxp'].
  destruct Hrel as [Hnodup Hlinks Hinject Hcanon Hends].
  intro Hused.
  destruct Hused as [l Hlin].
  destruct Hlin as [Hlin Hlend].
  destruct l as [[a pa] [b pb]].
  pose proof (Hlinks a b pa pb Hlin) as Hlw.
  destruct Hlend as [Hpe | Hpe].
  - (* p = (a, pa): the end is a present agent or a ctx port *)
    simpl in Hpe.
    destruct (lwf_a N ctx a b pa pb Hlw) as [Ha | Ha].
    { exfalso.
      apply (Hids a) in Ha.
      pose proof (f_equal (fun x => fst x) Hpe) as Hfp.
      simpl in Hfp.
      rewrite <- Hfp in Hfresh.
      lia. }
    { exfalso.
      apply Hnotin.
      rewrite Hpe in Ha.
      exact Ha. }
  - (* p = (b, pb): symmetric *)
    simpl in Hpe.
    destruct (lwf_b N ctx a b pa pb Hlw) as [Hb | Hb].
    { exfalso.
      apply (Hids b) in Hb.
      pose proof (f_equal (fun x => fst x) Hpe) as Hfp.
      simpl in Hfp.
      rewrite <- Hfp in Hfresh.
      lia. }
    { exfalso.
      apply Hnotin.
      rewrite Hpe in Hb.
      exact Hb. }
Qed.

(**************************************************************************)
(** ** Agent lookup through [join] *)

(** Looking up an agent in a concatenation searches the first list first: if
    it is found there the result is unchanged, otherwise it falls through to
    the second list. *)
Lemma agent_label_lookup_app (A : Type) (a : nat) (l1 l2 : list (nat * A)) :
  agent_label_lookup A a (l1 ++ l2) =
    match agent_label_lookup A a l1 with
    | None => agent_label_lookup A a l2
    | Some _ => agent_label_lookup A a l1
    end.
Proof.
  induction l1 as [| [id lbl] rest IH]; simpl.
  - reflexivity.
  - destruct (Nat.eqb id a) eqn:Heq.
    + simpl. reflexivity.
    + simpl. exact IH.
Qed.

(** An agent present in [N1] remains present in [join N1 N2] ([N1]'s agents
    form a prefix of the joined agent list). *)
Lemma has_agent_join_left (N1 N2 : Net lam_agent) (a : nat) :
  has_agent lam_agent N1 a -> has_agent lam_agent (join N1 N2) a.
Proof.
  intro H.
  apply (proj2 (has_agent_In _ _ a)).
  simpl.
  rewrite map_app.
  apply (proj2 (in_app_iff _ _ _)).
  left.
  exact (proj1 (has_agent_In _ _ a) H).
Qed.

(** An agent present in [N2] remains present in [join N1 N2]. *)
Lemma has_agent_join_right (N1 N2 : Net lam_agent) (a : nat) :
  has_agent lam_agent N2 a -> has_agent lam_agent (join N1 N2) a.
Proof.
  intro H.
  apply (proj2 (has_agent_In _ _ a)).
  simpl.
  rewrite map_app.
  apply (proj2 (in_app_iff _ _ _)).
  right.
  exact (proj1 (has_agent_In _ _ a) H).
Qed.

(** The label of an agent found in [N1] is preserved in [join N1 N2]. *)
Lemma agent_label_join_left (N1 N2 : Net lam_agent) (a : nat) (la : lam_agent) :
  agent_label lam_agent N1 a = Some la -> agent_label lam_agent (join N1 N2) a = Some la.
Proof.
  intro H.
  unfold agent_label in H.
  unfold agent_label, join.
  simpl.
  rewrite (agent_label_lookup_app lam_agent a (nt_agents N1) (nt_agents N2)).
  rewrite H.
  simpl.
  reflexivity.
Qed.

(** If [a] is absent from [N1], its label in [join N1 N2] is its label in
    [N2] (the lookup falls through to [N2]'s agents). *)
Lemma agent_label_join_right (N1 N2 : Net lam_agent) (a : nat) :
  agent_label lam_agent N1 a = None -> agent_label lam_agent (join N1 N2) a = agent_label lam_agent N2 a.
Proof.
  intro H.
  unfold agent_label in H.
  unfold agent_label, join.
  simpl.
  rewrite (agent_label_lookup_app lam_agent a (nt_agents N1) (nt_agents N2)).
  rewrite H.
  simpl.
  reflexivity.
Qed.

(** Prepending a fresh [D] at [dk] wired to context port [p] preserves
    [net_ok]: the result is [net_ok] over [p :: rest] with the id range
    extended to [S dk]. [p] must name an agent older than [k] (so the new
    link is canonical and its context end dangles), be unused by [dn], and
    [out] must be free in the result. *)
Lemma add_D_net_ok (dn : Net lam_agent) (rest : list port_ref) (p : port_ref)
    (out : port_ref) (k dk : nat)
    (Hih : net_ok dn rest out k dk)
    (Hfresh : forall pr, In pr (p :: rest) -> fst pr < k)
    (Hnotin : ~ In p rest)
    (Hfree_p : ~ port_used lam_agent dn p)
    (Hfree : ~ port_used lam_agent (join (mkNet ((dk, D) :: nil) (mk_link (dk, 0) p :: nil)) dn) out) :
  net_ok (join (mkNet ((dk, D) :: nil) (mk_link (dk, 0) p :: nil)) dn) (p :: rest) out k (S dk).
Proof.
  set (net_d := mkNet ((dk, D) :: nil) (mk_link (dk, 0) p :: nil)).
  set (Nj := join net_d dn).
  change (net_ok Nj (p :: rest) out k (S dk)).
  assert (Hcanon : mk_link (dk, 0) p = (p, (dk, 0))).
  { rewrite (mk_link_comm (dk, 0) p).
    apply (mk_link_leb_true p (dk, 0)).
    apply (proj2 (port_ref_leb_spec p (dk, 0))).
    destruct p as [a b].
    left.
    pose proof (nok_kle dn rest out k dk Hih) as Hkle0.
    assert (Hpin : In (a, b) ((a, b) :: rest)).
    { left. reflexivity. }
    apply Hfresh in Hpin.
    simpl in Hpin.
    lia. }
  destruct Hih as [Hrel Hpuamo Hnpu Hids Hkle Hctxp Hctxp'].
  destruct Hrel as [Hnodup Hlinks Hinject Hcanon2 Hends2].
  split.
  - (* rel_wf Nj (p :: rest) *)
    split.
    + (* NoDup (map fst ((dk, D) :: nt_agents dn)) *)
      simpl.
      apply NoDup_cons.
      { intro Hdk.
        exfalso.
        assert (Hha : has_agent lam_agent dn dk).
        { apply (proj2 (has_agent_In _ _ dk)).
          exact Hdk. }
        apply (Hids dk) in Hha.
        lia. }
      { exact Hnodup. }
    + (* links *)
      intros a b p' q Hin.
      simpl in Hin.
      destruct Hin as [Hnew | Hrest].
      { (* the new link: (a, p', (b, q)) = (p, (dk, 0)) *)
        rewrite Hcanon in Hnew.
        pose proof (f_equal (fun x => fst x) Hnew) as Haf.
        simpl in Haf.
        pose proof (f_equal (fun x => snd x) Hnew) as Hbf.
        simpl in Hbf.
        split.
        { (* lwf_a: (a, p') = p, a context port *)
          right.
          rewrite Haf.
          left.
          reflexivity. }
        { (* lwf_b: b = dk, the new D *)
          left.
          apply (proj2 (has_agent_In _ _ b)).
          pose proof (f_equal (fun x => fst x) Hbf) as Hb.
          simpl in Hb.
          subst b.
          simpl.
          left.
          reflexivity. }
        { (* lwf_pa: a = fst p < k, but every agent of Nj has id >= k *)
          intros la Hla.
          exfalso.
          assert (Hha : has_agent lam_agent Nj a).
          { unfold has_agent.
            intro Hnone.
            rewrite Hla in Hnone.
            discriminate Hnone. }
          apply (proj1 (has_agent_In _ _ a)) in Hha.
          simpl in Hha.
          destruct Hha as [Hdk | Hdn].
          { (* a = dk *)
            assert (Hpin : In p (p :: rest)).
            { left. reflexivity. }
            apply Hfresh in Hpin.
            simpl in Hpin.
            rewrite Haf in Hpin.
            simpl in Hpin.
            lia. }
          { (* a is an agent of dn: k <= a, but a = fst p < k *)
            assert (Hhad : has_agent lam_agent dn a).
            { apply (proj2 (has_agent_In _ _ a)).
              exact Hdn. }
            pose proof (Hids a Hhad) as Hrange.
            destruct Hrange as [Hle Hlt].
            assert (Hpin : In p (p :: rest)).
            { left. reflexivity. }
            apply Hfresh in Hpin.
            simpl in Hpin.
            rewrite Haf in Hpin.
            simpl in Hpin.
            lia. } }
        { (* lwf_pb: q = 0 <= any arity *)
          intros lb Hlb.
          pose proof (f_equal (fun x => snd x) Hbf) as Hq.
          simpl in Hq.
          subst q.
          lia. } }
      { (* a link of dn *)
        pose proof (Hlinks a b p' q Hrest) as Hlw.
        split.
        { (* lwf_a *)
          destruct (lwf_a dn rest a b p' q Hlw) as [Ha | Ha].
          { left. exact (has_agent_join_right net_d dn a Ha). }
          { right. right. exact Ha. } }
        { (* lwf_b *)
          destruct (lwf_b dn rest a b p' q Hlw) as [Hb | Hb].
          { left. exact (has_agent_join_right net_d dn b Hb). }
          { right. right. exact Hb. } }
        { (* lwf_pa: the label of a in Nj is its label in dn (a <> dk) *)
          intros la Hla.
          destruct (Nat.eqb dk a) eqn:Heq.
          - (* a = dk: impossible, a is an endpoint of a link of dn *)
            exfalso.
            destruct (lwf_a dn rest a b p' q Hlw) as [Had | Had].
            { apply (Hids a) in Had.
              pose proof (proj1 (Nat.eqb_eq dk a) Heq) as Heqa.
              lia. }
            { assert (Hpin : In (a, p') (p :: rest)).
              { right. exact Had. }
              apply Hfresh in Hpin.
              simpl in Hpin.
              pose proof (proj1 (Nat.eqb_eq dk a) Heq) as Heqa.
              lia. }
          - (* a <> dk *)
            assert (Hnotd : agent_label lam_agent net_d a = None).
            { unfold agent_label.
              unfold net_d.
              simpl.
              rewrite Heq.
              simpl.
              reflexivity. }
            unfold Nj in Hla.
            rewrite (agent_label_join_right net_d dn a Hnotd) in Hla.
            exact (lwf_pa dn rest a b p' q Hlw la Hla). }
        { (* lwf_pb: symmetric *)
          intros lb Hlb.
          destruct (Nat.eqb dk b) eqn:Heq.
          - (* b = dk: impossible, b is an endpoint of a link of dn *)
            exfalso.
            destruct (lwf_b dn rest a b p' q Hlw) as [Hbd | Hbd].
            { apply (Hids b) in Hbd.
              pose proof (proj1 (Nat.eqb_eq dk b) Heq) as Heqb.
              lia. }
            { assert (Hpin : In (b, q) (p :: rest)).
              { right. exact Hbd. }
              apply Hfresh in Hpin.
              simpl in Hpin.
              pose proof (proj1 (Nat.eqb_eq dk b) Heq) as Heqb.
              lia. }
          - (* b <> dk *)
            assert (Hnotd : agent_label lam_agent net_d b = None).
            { unfold agent_label.
              unfold net_d.
              simpl.
              rewrite Heq.
              simpl.
              reflexivity. }
            unfold Nj in Hlb.
            rewrite (agent_label_join_right net_d dn b Hnotd) in Hlb.
            exact (lwf_pb dn rest a b p' q Hlw lb Hlb). } }
    + (* ports: no port ends two distinct links *)
      intros pr l1 l2 Hl1 Hl2 Hne Hle.
      simpl in Hl1.
      simpl in Hl2.
      destruct Hle as [Hle1 Hle2].
      destruct Hl1 as [Hl1n | Hl1d].
      all: destruct Hl2 as [Hl2n | Hl2d].
      { (* both the new link: l1 = l2 *)
        apply Hne.
        rewrite <- Hl1n.
        rewrite <- Hl2n.
        reflexivity. }
      { (* l1 new, l2 in dn *)
        exfalso.
        rewrite <- Hl1n in Hle1.
        rewrite Hcanon in Hle1.
        simpl in Hle1.
        destruct Hle1 as [Hpr1 | Hpr2].
        { (* pr = p: l2 ends at p *)
          cbn in Hpr1.
          rewrite <- Hpr1 in Hle2.
          apply Hfree_p.
          exists l2.
          split.
          { exact Hl2d. }
          { exact Hle2. } }
        { (* pr = (dk, 0): l2 ends at (dk, 0) *)
          cbn in Hpr2.
          rewrite <- Hpr2 in Hle2.
          destruct l2 as [[a pa] [b pb]].
          pose proof (Hlinks a b pa pb Hl2d) as Hlw.
          destruct Hle2 as [Hend | Hend].
          - (* (a, pa) = (dk, 0): a = dk *)
            pose proof (f_equal (fun x => fst x) Hend) as Hfa.
            cbn in Hfa.
            destruct (lwf_a dn rest a b pa pb Hlw) as [Had | Had].
            { apply (Hids a) in Had.
              rewrite Hfa in Had.
              lia. }
            { assert (Hpin : In (a, pa) (p :: rest)).
              { right. exact Had. }
              apply Hfresh in Hpin.
              simpl in Hpin.
              lia. }
          - (* (b, pb) = (dk, 0): b = dk *)
            pose proof (f_equal (fun x => fst x) Hend) as Hfb.
            cbn in Hfb.
            destruct (lwf_b dn rest a b pa pb Hlw) as [Hbd | Hbd].
            { apply (Hids b) in Hbd.
              rewrite Hfb in Hbd.
              lia. }
            { assert (Hpin : In (b, pb) (p :: rest)).
              { right. exact Hbd. }
              apply Hfresh in Hpin.
              simpl in Hpin.
              lia. } } }
      { (* l1 in dn, l2 new: symmetric *)
        exfalso.
        rewrite <- Hl2n in Hle2.
        rewrite Hcanon in Hle2.
        simpl in Hle2.
        destruct Hle2 as [Hpr1 | Hpr2].
        { (* pr = p: l1 ends at p *)
          cbn in Hpr1.
          rewrite <- Hpr1 in Hle1.
          apply Hfree_p.
          exists l1.
          split.
          { exact Hl1d. }
          { exact Hle1. } }
        { (* pr = (dk, 0): l1 ends at (dk, 0) *)
          cbn in Hpr2.
          rewrite <- Hpr2 in Hle1.
          destruct l1 as [[a pa] [b pb]].
          pose proof (Hlinks a b pa pb Hl1d) as Hlw.
          destruct Hle1 as [Hend | Hend].
          - (* (a, pa) = (dk, 0): a = dk *)
            pose proof (f_equal (fun x => fst x) Hend) as Hfa.
            cbn in Hfa.
            destruct (lwf_a dn rest a b pa pb Hlw) as [Had | Had].
            { apply (Hids a) in Had.
              rewrite Hfa in Had.
              lia. }
            { assert (Hpin : In (a, pa) (p :: rest)).
              { right. exact Had. }
              apply Hfresh in Hpin.
              simpl in Hpin.
              lia. }
          - (* (b, pb) = (dk, 0): b = dk *)
            pose proof (f_equal (fun x => fst x) Hend) as Hfb.
            cbn in Hfb.
            destruct (lwf_b dn rest a b pa pb Hlw) as [Hbd | Hbd].
            { apply (Hids b) in Hbd.
              rewrite Hfb in Hbd.
              lia. }
            { assert (Hpin : In (b, pb) (p :: rest)).
              { right. exact Hbd. }
              apply Hfresh in Hpin.
              simpl in Hpin.
              lia. } } }
      { (* both in dn *)
        exfalso.
        apply (Hinject pr l1 l2 Hl1d Hl2d Hne).
        exact (conj Hle1 Hle2). }
    + (* canonical *)
      intros l Hin.
      simpl in Hin.
      destruct Hin as [Hnew | Hrest].
      { subst l.
        symmetry.
        exact (mk_link_idempotent (dk, 0) p). }
      { exact (Hcanon2 l Hrest). }
    + (* distinct ends *)
      intros l Hin.
      simpl in Hin.
      destruct Hin as [Hnew | Hrest].
      { subst l.
        rewrite Hcanon.
        cbn.
        intro Heq.
        pose proof (f_equal (fun x => fst x) Heq) as Hfa.
        cbn in Hfa.
        assert (Hpin : In p (p :: rest)).
        { left. reflexivity. }
        apply Hfresh in Hpin.
        simpl in Hpin.
        rewrite Hfa in Hpin.
        lia. }
      { exact (Hends2 l Hrest). }
  - (* puamo *)
    intros pr Hinpr.
    simpl in Hinpr.
    destruct Hinpr as [Hpp | Hpr].
    { (* pr = p *)
      intros l1 l2 Hl1 Hl2 Hle1 Hle2.
      simpl in Hl1.
      simpl in Hl2.
      destruct Hl1 as [Hl1n | Hl1d].
      all: destruct Hl2 as [Hl2n | Hl2d].
      { subst l1 l2.
        reflexivity. }
      { exfalso.
        rewrite <- Hpp in Hle2.
        apply Hfree_p.
        exists l2.
        split.
        { exact Hl2d. }
        { exact Hle2. } }
      { exfalso.
        rewrite <- Hpp in Hle1.
        apply Hfree_p.
        exists l1.
        split.
        { exact Hl1d. }
        { exact Hle1. } }
      { exfalso.
        rewrite <- Hpp in Hle1.
        apply Hfree_p.
        exists l1.
        split.
        { exact Hl1d. }
        { exact Hle1. } } }
    { (* pr in rest *)
      intros l1 l2 Hl1 Hl2 Hle1 Hle2.
      simpl in Hl1.
      simpl in Hl2.
      destruct Hl1 as [Hl1n | Hl1d].
      { (* l1 new: pr = p or pr = (dk, 0), neither in rest *)
        exfalso.
        rewrite <- Hl1n in Hle1.
        rewrite Hcanon in Hle1.
        simpl in Hle1.
        destruct Hle1 as [Hpr1 | Hpr2].
        { (* pr = p *)
          cbn in Hpr1.
          rewrite <- Hpr1 in Hpr.
          apply Hnotin in Hpr.
          exact Hpr. }
        { (* pr = (dk, 0) *)
          cbn in Hpr2.
          rewrite <- Hpr2 in Hpr.
          assert (Hpin : In (dk, 0) (p :: rest)).
          { right. exact Hpr. }
          apply Hfresh in Hpin.
          simpl in Hpin.
          lia. } }
      { (* l1 in dn *)
        destruct Hl2 as [Hl2n | Hl2d].
        { (* l2 new: symmetric *)
          exfalso.
          rewrite <- Hl2n in Hle2.
          rewrite Hcanon in Hle2.
          simpl in Hle2.
          destruct Hle2 as [Hpr1 | Hpr2].
          { (* pr = p *)
            cbn in Hpr1.
            rewrite <- Hpr1 in Hpr.
            apply Hnotin in Hpr.
            exact Hpr. }
          { (* pr = (dk, 0) *)
            cbn in Hpr2.
            rewrite <- Hpr2 in Hpr.
            assert (Hpin : In (dk, 0) (p :: rest)).
            { right. exact Hpr. }
            apply Hfresh in Hpin.
            simpl in Hpin.
            lia. } }
        { (* both in dn *)
          apply (Hpuamo pr Hpr).
          exact Hl1d.
          exact Hl2d.
          exact Hle1.
          exact Hle2. } } }
  - (* npu *)
    change (~ port_used lam_agent Nj out).
    exact Hfree.
  - (* ids *)
    intros a Ha.
    apply (proj1 (has_agent_In _ _ a)) in Ha.
    simpl in Ha.
    destruct Ha as [Hdk | Hdn].
    { subst a.
      split.
      { exact Hkle. }
      { lia. } }
    { assert (Hha : has_agent lam_agent dn a).
      { apply (proj2 (has_agent_In _ _ a)).
        exact Hdn. }
      pose proof (Hids a Hha) as Hrange.
      destruct Hrange as [Hle Hlt].
      split.
      { exact Hle. }
      { lia. } }
  - (* kle *)
    lia.
  - (* ctxport *)
    intros a b p' q Hin Hna.
    simpl in Hin.
    destruct Hin as [Hnew | Hrest].
    { (* the new link: (a, p') = p *)
      rewrite Hcanon in Hnew.
      pose proof (f_equal (fun x => fst x) Hnew) as Haf.
      simpl in Haf.
      rewrite Haf.
      left.
      reflexivity. }
    { right.
      apply (Hctxp a b p' q Hrest).
      intro Had.
      apply Hna.
      exact (has_agent_join_right net_d dn a Had). }
  - (* ctxport' *)
    intros a b p' q Hin Hnb.
    simpl in Hin.
    destruct Hin as [Hnew | Hrest].
    { (* the new link: (b, q) = (dk, 0), so b = dk is an agent *)
      exfalso.
      apply Hnb.
      apply (proj2 (has_agent_In _ _ b)).
      rewrite Hcanon in Hnew.
      pose proof (f_equal (fun x => snd x) Hnew) as Hbf.
      simpl in Hbf.
      pose proof (f_equal (fun x => fst x) Hbf) as Hb.
      simpl in Hb.
      rewrite <- Hb.
      simpl.
      left.
      reflexivity. }
    { right.
      apply (Hctxp' a b p' q Hrest).
      intro Hbd.
      apply Hnb.
      exact (has_agent_join_right net_d dn b Hbd). }
Qed.

(** The duplicator net is [net_ok] relative to the original context: its
    agents are [D]s with ids in [k .. ds_k), its links join each [D] to a
    distinct context port, and it leaves any port [out] free that is not one
    of those context ports or a [D] port. *)
Lemma ds_net_ok (ctx : list port_ref) (idx : nat) (f a : lambda) (k : nat)
    (Hfresh : forall pr, In pr ctx -> fst pr < k)
    (Hnodup : NoDup ctx)
    (out : port_ref)
    (Hfree : ~ port_used lam_agent (ds_net (prepare_Ds_rec ctx idx f a k)) out) :
  net_ok (ds_net (prepare_Ds_rec ctx idx f a k)) ctx out k (ds_k (prepare_Ds_rec ctx idx f a k)).
Proof.
  generalize dependent out.
  generalize dependent idx.
  induction ctx as [|p rest IH]; intros idx out Hfree; simpl.
  - (* ctx = nil: empty net *)
    simpl.
    split.
    { split.
      + constructor.
      + intros id1 id2 p' q' Hin. exfalso. apply Hin.
      + intros pr l1 l2 Hl1 Hl2 Hne Hle. exfalso. apply Hl1.
      + intros l Hin. exfalso. apply Hin.
      + intros l Hin. exfalso. apply Hin. }
    { intros pr Hin. exfalso. apply Hin. }
    { exact Hfree. }
    { intros id Hid. simpl in Hid. exfalso. apply Hid. reflexivity. }
    { lia. }
    { intros id1 id2 p' q' Hin Hna. exfalso. apply Hin. }
    { intros id1 id2 p' q' Hin Hna. exfalso. apply Hin. }
  - (* ctx = p :: rest *)
    set (dn := ds_net (prepare_Ds_rec rest (S idx) f a k)).
    set (dk := ds_k (prepare_Ds_rec rest (S idx) f a k)).
    simpl in Hfree.
    destruct (Nat.ltb 0 (use_count f idx)) eqn:Hf;
      destruct (Nat.ltb 0 (use_count a idx)) eqn:Ha.
    + (* both used: a D is added at dk *)
      change (net_ok (join (mkNet ((dk, D) :: nil) (mk_link (dk, 0) p :: nil)) dn)
                    (p :: rest) out k (S dk)).
      simpl in Hfree.
      assert (Hfree_dn : ~ port_used lam_agent dn out).
      { intro Hused.
        exfalso.
        apply Hfree.
        destruct Hused as [l Hlin].
        destruct Hlin as [Hlin Hlend].
        exists l.
        split.
        { simpl.
          right.
          exact Hlin. }
        { exact Hlend. } }
      assert (Hih : net_ok dn rest out k dk).
      { refine (IH _ _ (S idx) out Hfree_dn).
        - intros pr Hpr. apply Hfresh. right. exact Hpr.
        - exact (NoDup_cons_nodup _ _ _ Hnodup). }
      assert (Hnotin : ~ In p rest).
      { apply (NoDup_cons_notin _ _ _ Hnodup). }
      assert (Hfree_p : ~ port_used lam_agent dn p).
      { apply (net_ok_ctx_port_free dn rest p out k dk Hih Hnotin).
        apply Hfresh.
        left.
        reflexivity. }
      apply (add_D_net_ok dn rest p out k dk Hih).
      { exact Hfresh. }
      { exact Hnotin. }
      { exact Hfree_p. }
      { exact Hfree. }
    + (* not both used: pass through *)
      change (net_ok dn (p :: rest) out k dk).
      simpl in Hfree.
      assert (Hih : net_ok dn rest out k dk).
      { refine (IH _ _ (S idx) out Hfree).
        - intros pr Hpr. apply Hfresh. right. exact Hpr.
        - exact (NoDup_cons_nodup _ _ _ Hnodup). }
      assert (Hnotin : ~ In p rest).
      { apply (NoDup_cons_notin _ _ _ Hnodup). }
      assert (Hfree_p : ~ port_used lam_agent dn p).
      { apply (net_ok_ctx_port_free dn rest p out k dk Hih Hnotin).
        apply Hfresh.
        left.
        reflexivity. }
      apply (net_ok_extend_ctx dn rest p out k dk Hih Hnotin Hfree_p).
    + (* not both used: pass through *)
      change (net_ok dn (p :: rest) out k dk).
      simpl in Hfree.
      assert (Hih : net_ok dn rest out k dk).
      { refine (IH _ _ (S idx) out Hfree).
        - intros pr Hpr. apply Hfresh. right. exact Hpr.
        - exact (NoDup_cons_nodup _ _ _ Hnodup). }
      assert (Hnotin : ~ In p rest).
      { apply (NoDup_cons_notin _ _ _ Hnodup). }
      assert (Hfree_p : ~ port_used lam_agent dn p).
      { apply (net_ok_ctx_port_free dn rest p out k dk Hih Hnotin).
        apply Hfresh.
        left.
        reflexivity. }
      apply (net_ok_extend_ctx dn rest p out k dk Hih Hnotin Hfree_p).
    + (* not both used: pass through *)
      change (net_ok dn (p :: rest) out k dk).
      simpl in Hfree.
      assert (Hih : net_ok dn rest out k dk).
      { refine (IH _ _ (S idx) out Hfree).
        - intros pr Hpr. apply Hfresh. right. exact Hpr.
        - exact (NoDup_cons_nodup _ _ _ Hnodup). }
      assert (Hnotin : ~ In p rest).
      { apply (NoDup_cons_notin _ _ _ Hnodup). }
      assert (Hfree_p : ~ port_used lam_agent dn p).
      { apply (net_ok_ctx_port_free dn rest p out k dk Hih Hnotin).
        apply Hfresh.
        left.
        reflexivity. }
      apply (net_ok_extend_ctx dn rest p out k dk Hih Hnotin Hfree_p).
Qed.

(** Joining two [net_ok] fragments with contiguous id-ranges yields a
    [net_ok] fragment over the combined range. [N2]'s context [ctx2] may be
    finer than the outer context [ctx1]: each [ctx2] port is either a [ctx1]
    port or a valid port of an [N1] agent ([Hcover]), so it becomes internal
    (or stays dangling to [ctx1]) in the join. [Hctxport] says a link of [N2]
    whose end is not an [N2] agent uses exactly the context port it names.
    [Hfresh1] keeps [ctx1] ports disjoint from [N2]'s agents; [Hports] keeps
    the two fragments' port usage disjoint. *)
Lemma join_net_ok_contig (N1 N2 : Net lam_agent) (ctx1 ctx2 : list port_ref)
    (out : port_ref) (k k' k'' : nat)
    (H1 : net_ok N1 ctx1 out k k')
    (H2 : net_ok N2 ctx2 out k' k'')
    (Hkk' : k <= k')
    (Hfresh1 : forall pr, In pr ctx1 -> fst pr < k)
    (Hcover : forall pr, In pr ctx2 ->
               In pr ctx1 \/ (exists la, agent_label lam_agent N1 (fst pr) = Some la
                              /\ snd pr <= lam_arity la))
    (Hctxport : forall a b p q, In ((a, p), (b, q)) (nt_links N2)
                    -> ~ has_agent lam_agent N2 a -> In (a, p) ctx2)
    (Hctxport' : forall a b p q, In ((a, p), (b, q)) (nt_links N2)
                     -> ~ has_agent lam_agent N2 b -> In (b, q) ctx2)
    (Hports : forall pr, port_used lam_agent N1 pr -> ~ port_used lam_agent N2 pr) :
  net_ok (join N1 N2) ctx1 out k k''.
Proof.
  unfold join in *.
  destruct H1 as [Hrel1 Hpuamo1 Hnpu1 Hids1 Hkle1 Hctxp1 Hctxp1'].
  destruct H2 as [Hrel2 Hpuamo2 Hnpu2 Hids2 Hkle2 Hctxp2 Hctxp2'].
  destruct Hrel1 as [Hnodup1 Hlinks1 Hinject1 Hcanon1 Hends1].
  destruct Hrel2 as [Hnodup2 Hlinks2 Hinject2 Hcanon2 Hends2].
  split.
  - (* rel_wf (join N1 N2) ctx1 *)
    split.
    + (* NoDup (map fst (agents1 ++ agents2)) *)
      change (NoDup (map fst (nt_agents N1 ++ nt_agents N2))).
      rewrite map_app.
      apply NoDup_app.
      { exact Hnodup1. }
      { exact Hnodup2. }
      { intros a Ha Hb.
        assert (Hx1 : has_agent lam_agent N1 a).
        { apply (proj2 (has_agent_In _ _ a)). exact Ha. }
        assert (Hy2 : has_agent lam_agent N2 a).
        { apply (proj2 (has_agent_In _ _ a)). exact Hb. }
        assert (Hx1r : k <= a < k'). { apply (Hids1 a). exact Hx1. }
        assert (Hy2r : k' <= a < k''). { apply (Hids2 a). exact Hy2. }
        lia. }
    + (* links *)
      intros a b p q Hin.
      assert (Hin' : In (a, p, (b, q)) (nt_links N1)
                   \/ In (a, p, (b, q)) (nt_links N2)).
      { apply (proj1 (in_app_iff _ _ _)). exact Hin. }
      destruct Hin' as [Hin1 | Hin2].
      { (* link in N1 *)
        pose proof (Hlinks1 a b p q Hin1) as Hlw.
        split.
        { (* lwf_a *)
          destruct (lwf_a N1 ctx1 a b p q Hlw) as [Ha | Ha].
          { left. exact (has_agent_join_left N1 N2 a Ha). }
          { right. exact Ha. } }
        { (* lwf_b *)
          destruct (lwf_b N1 ctx1 a b p q Hlw) as [Hb | Hb].
          { left. exact (has_agent_join_left N1 N2 b Hb). }
          { right. exact Hb. } }
        { (* lwf_pa *)
          intros la Hla.
          destruct (agent_label lam_agent N1 a) eqn:Hlab.
          { (* a in N1: label preserved in the join *)
            assert (Hjoin : agent_label lam_agent (join N1 N2) a = Some l).
            { exact (agent_label_join_left N1 N2 a l Hlab). }
            unfold join in Hjoin.
            rewrite Hjoin in Hla.
            injection Hla. intros. subst l.
            exact (lwf_pa N1 ctx1 a b p q Hlw la Hlab). }
          { (* a not in N1: a is a ctx1 port, and not in N2 *)
            exfalso.
            assert (Hna : agent_label lam_agent N1 a = None). { exact Hlab. }
            change (agent_label lam_agent (join N1 N2) a = Some la) in Hla.
            rewrite (agent_label_join_right N1 N2 a Hna) in Hla.
            assert (Hha2 : has_agent lam_agent N2 a).
            { unfold has_agent. rewrite Hla. discriminate. }
            assert (Hid2 : k' <= a < k''). { apply (Hids2 a). exact Hha2. }
            assert (Hctx : In (a, p) ctx1).
            { destruct (lwf_a N1 ctx1 a b p q Hlw) as [Ha | Ha].
              { exfalso.
                unfold has_agent in Ha.
                apply Ha. exact Hna. }
              { exact Ha. } }
            assert (Hfresh : a < k). { apply (Hfresh1 (a, p)). exact Hctx. }
            lia. } }
        { (* lwf_pb *)
          intros lb Hlb.
          destruct (agent_label lam_agent N1 b) eqn:Hlbb.
          { (* b in N1: label preserved in the join *)
            assert (Hjoin : agent_label lam_agent (join N1 N2) b = Some l).
            { exact (agent_label_join_left N1 N2 b l Hlbb). }
            unfold join in Hjoin.
            rewrite Hjoin in Hlb.
            injection Hlb. intros. subst l.
            exact (lwf_pb N1 ctx1 a b p q Hlw lb Hlbb). }
          { (* b not in N1: b is a ctx1 port, and not in N2 *)
            exfalso.
            assert (Hnb : agent_label lam_agent N1 b = None). { exact Hlbb. }
            change (agent_label lam_agent (join N1 N2) b = Some lb) in Hlb.
            rewrite (agent_label_join_right N1 N2 b Hnb) in Hlb.
            assert (Hhb2 : has_agent lam_agent N2 b).
            { unfold has_agent. rewrite Hlb. discriminate. }
            assert (Hid2 : k' <= b < k''). { apply (Hids2 b). exact Hhb2. }
            assert (Hctx : In (b, q) ctx1).
            { destruct (lwf_b N1 ctx1 a b p q Hlw) as [Hb | Hb].
              { exfalso.
                unfold has_agent in Hb.
                apply Hb. exact Hnb. }
              { exact Hb. } }
            assert (Hfresh : b < k). { apply (Hfresh1 (b, q)). exact Hctx. }
            lia. } } }
      { (* link in N2 *)
        pose proof (Hlinks2 a b p q Hin2) as Hlw.
        split.
        { (* lwf_a *)
          destruct (lwf_a N2 ctx2 a b p q Hlw) as [Ha | Ha].
          { left. exact (has_agent_join_right N1 N2 a Ha). }
          { (* a is a ctx2 port: covered by ctx1 or an N1 agent *)
            destruct (Hcover (a, p) Ha) as [Ha1 | Ha1].
            { right. exact Ha1. }
            { destruct Ha1 as [la Hconj].
              destruct Hconj as [Hla Hq'ar].
              left.
              assert (Hha1 : has_agent lam_agent N1 a).
              { unfold has_agent.
                assert (Hla' : agent_label lam_agent N1 a = Some la).
                { change (agent_label lam_agent N1 (fst (a, p)) = Some la). exact Hla. }
                rewrite Hla'. discriminate. }
              exact (has_agent_join_left N1 N2 a Hha1). } } }
        { (* lwf_b *)
          destruct (lwf_b N2 ctx2 a b p q Hlw) as [Hb | Hb].
          { left. exact (has_agent_join_right N1 N2 b Hb). }
          { (* b is a ctx2 port: covered by ctx1 or an N1 agent *)
            destruct (Hcover (b, q) Hb) as [Hb1 | Hb1].
            { right. exact Hb1. }
            { destruct Hb1 as [lb Hconj].
              destruct Hconj as [Hlb Hq'ar].
              left.
              assert (Hhb1 : has_agent lam_agent N1 b).
              { unfold has_agent.
                assert (Hlb' : agent_label lam_agent N1 b = Some lb).
                { change (agent_label lam_agent N1 (fst (b, q)) = Some lb). exact Hlb. }
                rewrite Hlb'. discriminate. }
              exact (has_agent_join_left N1 N2 b Hhb1). } } }
        { (* lwf_pa *)
          intros la Hla.
          destruct (agent_label lam_agent N1 a) eqn:Hlab.
          { (* a in N1: the N2 link's end at a is a ctx2 port *)
            assert (Hjoin : agent_label lam_agent (join N1 N2) a = Some l).
            { exact (agent_label_join_left N1 N2 a l Hlab). }
            unfold join in Hjoin.
            rewrite Hjoin in Hla.
            injection Hla. intros. subst l.
            assert (Hna2 : ~ has_agent lam_agent N2 a).
            { intro Hh.
              assert (Hha1 : has_agent lam_agent N1 a).
              { unfold has_agent. rewrite Hlab. discriminate. }
              assert (Hid1 : k <= a < k'). { apply (Hids1 a). exact Hha1. }
              assert (Hid2 : k' <= a < k''). { apply (Hids2 a). exact Hh. }
              lia. }
            assert (Hctx2 : In (a, p) ctx2). { exact (Hctxport a b p q Hin2 Hna2). }
            destruct (Hcover (a, p) Hctx2) as [Ha1 | Ha1].
            { (* a in ctx1: contradicts a in N1 *)
              exfalso.
              assert (Hfresh : a < k). { apply (Hfresh1 (a, p)). exact Ha1. }
              assert (Hha1 : has_agent lam_agent N1 a).
              { unfold has_agent. rewrite Hlab. discriminate. }
              assert (Hid1 : k <= a < k'). { apply (Hids1 a). exact Hha1. }
              lia. }
            { (* a is an N1 agent with a valid port *)
              destruct Ha1 as [la' Hconj].
              destruct Hconj as [Hla' Hq'ar].
              assert (Heq : Some la = Some la'). { rewrite <- Hlab. exact Hla'. }
              injection Heq. intros. subst la'.
              exact Hq'ar. } }
          { (* a not in N1: label comes from N2 *)
            assert (Hna : agent_label lam_agent N1 a = None). { exact Hlab. }
            change (agent_label lam_agent (join N1 N2) a = Some la) in Hla.
            rewrite (agent_label_join_right N1 N2 a Hna) in Hla.
            exact (lwf_pa N2 ctx2 a b p q Hlw la Hla). } }
        { (* lwf_pb *)
          intros lb Hlb.
          destruct (agent_label lam_agent N1 b) eqn:Hlbb.
          { (* b in N1: the N2 link's end at b is a ctx2 port *)
            assert (Hjoin : agent_label lam_agent (join N1 N2) b = Some l).
            { exact (agent_label_join_left N1 N2 b l Hlbb). }
            unfold join in Hjoin.
            rewrite Hjoin in Hlb.
            injection Hlb. intros. subst l.
            assert (Hnb2 : ~ has_agent lam_agent N2 b).
            { intro Hh.
              assert (Hhb1 : has_agent lam_agent N1 b).
              { unfold has_agent. rewrite Hlbb. discriminate. }
              assert (Hid1 : k <= b < k'). { apply (Hids1 b). exact Hhb1. }
              assert (Hid2 : k' <= b < k''). { apply (Hids2 b). exact Hh. }
              lia. }
            assert (Hctx2 : In (b, q) ctx2). { exact (Hctxport' a b p q Hin2 Hnb2). }
            destruct (Hcover (b, q) Hctx2) as [Hb1 | Hb1].
            { (* b in ctx1: contradicts b in N1 *)
              exfalso.
              assert (Hfresh : b < k). { apply (Hfresh1 (b, q)). exact Hb1. }
              assert (Hhb1 : has_agent lam_agent N1 b).
              { unfold has_agent. rewrite Hlbb. discriminate. }
              assert (Hid1 : k <= b < k'). { apply (Hids1 b). exact Hhb1. }
              lia. }
            { (* b is an N1 agent with a valid port *)
              destruct Hb1 as [lb' Hconj].
              destruct Hconj as [Hlb' Hq'ar].
              assert (Heq : Some lb = Some lb'). { rewrite <- Hlbb. exact Hlb'. }
              injection Heq. intros. subst lb'.
              exact Hq'ar. } }
          { (* b not in N1: label comes from N2 *)
            assert (Hnb : agent_label lam_agent N1 b = None). { exact Hlbb. }
            change (agent_label lam_agent (join N1 N2) b = Some lb) in Hlb.
            rewrite (agent_label_join_right N1 N2 b Hnb) in Hlb.
            exact (lwf_pb N2 ctx2 a b p q Hlw lb Hlb). } } }
    + (* port-injectivity *)
      intros pr l1 l2 Hl1 Hl2 Hne.
      intro Hboth.
      assert (Hl1' : In l1 (nt_links N1) \/ In l1 (nt_links N2)).
      { apply (proj1 (in_app_iff _ _ _)). exact Hl1. }
      assert (Hl2' : In l2 (nt_links N1) \/ In l2 (nt_links N2)).
      { apply (proj1 (in_app_iff _ _ _)). exact Hl2. }
      destruct Hl1' as [Hl1a | Hl1b]; destruct Hl2' as [Hl2a | Hl2b].
      { (* both in N1 *)
        exfalso.
        apply (Hinject1 pr l1 l2 Hl1a Hl2a Hne).
        exact Hboth. }
      { (* l1 in N1, l2 in N2 *)
        exfalso.
        destruct Hboth as [Hl1end Hl2end].
        assert (Hpu1 : port_used lam_agent N1 pr).
        { exists l1. split; [exact Hl1a | exact Hl1end]. }
        assert (Hnpu2' : ~ port_used lam_agent N2 pr). { exact (Hports pr Hpu1). }
        apply Hnpu2'.
        exists l2. split; [exact Hl2b | exact Hl2end]. }
      { (* l1 in N2, l2 in N1 *)
        exfalso.
        destruct Hboth as [Hl1end Hl2end].
        assert (Hpu2 : port_used lam_agent N2 pr).
        { exists l1. split; [exact Hl1b | exact Hl1end]. }
        assert (Hpu1 : port_used lam_agent N1 pr).
        { exists l2. split; [exact Hl2a | exact Hl2end]. }
        apply (Hports pr Hpu1).
        exact Hpu2. }
      { (* both in N2 *)
        exfalso.
        apply (Hinject2 pr l1 l2 Hl1b Hl2b Hne).
        exact Hboth. }
    + (* canonical *)
      intros l Hl.
      assert (Hl' : In l (nt_links N1) \/ In l (nt_links N2)).
      { apply (proj1 (in_app_iff _ _ _)). exact Hl. }
      destruct Hl' as [Hl'' | Hl''].
      { exact (Hcanon1 l Hl''). }
      { exact (Hcanon2 l Hl''). }
    + (* distinct ends *)
      intros l Hl.
      assert (Hl' : In l (nt_links N1) \/ In l (nt_links N2)).
      { apply (proj1 (in_app_iff _ _ _)). exact Hl. }
      destruct Hl' as [Hl'' | Hl''].
      { exact (Hends1 l Hl''). }
      { exact (Hends2 l Hl''). }
  - (* context ports used at most once *)
    intros pr Hpr.
    intros l1 l2 Hl1 Hl2 Hl1end Hl2end.
    assert (Hl1' : In l1 (nt_links N1) \/ In l1 (nt_links N2)).
    { apply (proj1 (in_app_iff _ _ _)). exact Hl1. }
    assert (Hl2' : In l2 (nt_links N1) \/ In l2 (nt_links N2)).
    { apply (proj1 (in_app_iff _ _ _)). exact Hl2. }
    destruct Hl1' as [Hl1a | Hl1b]; destruct Hl2' as [Hl2a | Hl2b].
    { (* both in N1: [N1] already uses [pr] at most once *)
      exact (Hpuamo1 pr Hpr l1 l2 Hl1a Hl2a Hl1end Hl2end). }
    { (* l1 in N1, l2 in N2 *)
      exfalso.
      assert (Hpu1 : port_used lam_agent N1 pr).
      { exists l1. split; [exact Hl1a | exact Hl1end]. }
      apply (Hports pr Hpu1).
      exists l2. split; [exact Hl2b | exact Hl2end]. }
    { (* l1 in N2, l2 in N1 *)
      exfalso.
      assert (Hpu2 : port_used lam_agent N2 pr).
      { exists l1. split; [exact Hl1b | exact Hl1end]. }
      assert (Hpu1 : port_used lam_agent N1 pr).
      { exists l2. split; [exact Hl2a | exact Hl2end]. }
      apply (Hports pr Hpu1).
      exact Hpu2. }
    { (* both in N2 *)
      apply (link_eqb_true l1 l2).
      destruct (link_eqb l1 l2) eqn:Heq.
      { reflexivity. }
      { exfalso.
        apply (Hinject2 pr l1 l2 Hl1b Hl2b (link_eqb_false_neq l1 l2 Heq)).
        split; [exact Hl1end | exact Hl2end]. } }
  - (* output port free *)
    intro Hpu.
    destruct Hpu as [l' Hl'].
    destruct Hl' as [Hl'in Hl'end].
    assert (Hl'in' : In l' (nt_links N1) \/ In l' (nt_links N2)).
    { apply (proj1 (in_app_iff _ _ _)). exact Hl'in. }
    destruct Hl'in' as [Hl'a | Hl'b].
    { exfalso. apply Hnpu1. exists l'. split; [exact Hl'a | exact Hl'end]. }
    { exfalso. apply Hnpu2. exists l'. split; [exact Hl'b | exact Hl'end]. }
  - (* id range [k, k''): [k' <= k''] is derived from [H2]'s valid range *)
    assert (Hkk'' : k' <= k''). { exact Hkle2. }
    intros a' Ha'.
    apply (proj1 (has_agent_In _ _ a')) in Ha'.
    change (In a' (map fst (nt_agents N1 ++ nt_agents N2))) in Ha'.
    rewrite map_app in Ha'.
    assert (Ha'' : In a' (map fst (nt_agents N1))
                  \/ In a' (map fst (nt_agents N2))).
    { apply (proj1 (in_app_iff _ _ _)). exact Ha'. }
    destruct Ha'' as [Ha'a | Ha'b].
    { (* a' in N1: [k <= a' < k'] and [k' <= k''] *)
      assert (Hha1 : has_agent lam_agent N1 a').
      { apply (proj2 (has_agent_In _ _ a')). exact Ha'a. }
      apply (Hids1 a') in Hha1.
      lia. }
    { (* a' in N2: [k' <= a' < k''] and [k <= k'] *)
      assert (Hha2 : has_agent lam_agent N2 a').
      { apply (proj2 (has_agent_In _ _ a')). exact Ha'b. }
      apply (Hids2 a') in Hha2.
      lia. }
  - (* nok_kle: [k <= k''] from [k <= k'] and [k' <= k''] *)
    assert (Hkk'' : k' <= k''). { exact Hkle2. }
    lia.
  - (* nok_ctxport *)
    intros a' b' p' q' Hin Hna'.
    assert (Hin' : In ((a', p'), (b', q')) (nt_links N1)
                 \/ In ((a', p'), (b', q')) (nt_links N2)).
    { apply (proj1 (in_app_iff _ _ _)). exact Hin. }
    destruct Hin' as [Hin1 | Hin2].
    { (* link in N1 *)
      assert (Hna1 : ~ has_agent lam_agent N1 a').
      { intro Hh.
        apply Hna'.
        exact (has_agent_join_left N1 N2 a' Hh). }
      exact (Hctxp1 a' b' p' q' Hin1 Hna1). }
    { (* link in N2 *)
      assert (Hna2 : ~ has_agent lam_agent N2 a').
      { intro Hh.
        apply Hna'.
        exact (has_agent_join_right N1 N2 a' Hh). }
      assert (Hctx2 : In (a', p') ctx2).
      { exact (Hctxp2 a' b' p' q' Hin2 Hna2). }
      destruct (Hcover (a', p') Hctx2) as [Ha1 | Ha1].
      { exact Ha1. }
      { destruct Ha1 as [la Hconj].
        destruct Hconj as [Hla _].
        exfalso.
        assert (Hha1 : has_agent lam_agent N1 a').
        { unfold has_agent.
          change (agent_label lam_agent N1 (fst (a', p')) <> None).
          rewrite Hla. discriminate. }
        apply Hna'.
        exact (has_agent_join_left N1 N2 a' Hha1). } }
  - (* nok_ctxport': symmetric *)
    intros a' b' p' q' Hin Hnb'.
    assert (Hin' : In ((a', p'), (b', q')) (nt_links N1)
                 \/ In ((a', p'), (b', q')) (nt_links N2)).
    { apply (proj1 (in_app_iff _ _ _)). exact Hin. }
    destruct Hin' as [Hin1 | Hin2].
    { (* link in N1 *)
      assert (Hnb1 : ~ has_agent lam_agent N1 b').
      { intro Hh.
        apply Hnb'.
        exact (has_agent_join_left N1 N2 b' Hh). }
      exact (Hctxp1' a' b' p' q' Hin1 Hnb1). }
    { (* link in N2 *)
      assert (Hnb2 : ~ has_agent lam_agent N2 b').
      { intro Hh.
        apply Hnb'.
        exact (has_agent_join_right N1 N2 b' Hh). }
      assert (Hctx2 : In (b', q') ctx2).
      { exact (Hctxp2' a' b' p' q' Hin2 Hnb2). }
      destruct (Hcover (b', q') Hctx2) as [Hb1 | Hb1].
      { exact Hb1. }
      { destruct Hb1 as [lb Hconj].
        destruct Hconj as [Hlb _].
        exfalso.
        assert (Hhb1 : has_agent lam_agent N1 b').
        { unfold has_agent.
          change (agent_label lam_agent N1 (fst (b', q')) <> None).
          rewrite Hlb. discriminate. }
        apply Hnb'.
        exact (has_agent_join_left N1 N2 b' Hhb1). } }
Qed.

(**************************************************************************)
(** ** Label / presence tracking through net assembly *)

(** The agent just added by [add_agent] is present, and its label is the one
    supplied (the new entry is prepended, so the lookup finds it first). *)
Lemma add_agent_label (N : Net lam_agent) (a : nat) (lbl : lam_agent) :
  agent_label lam_agent (add_agent N a lbl) a = Some lbl.
Proof.
  unfold add_agent, agent_label.
  cbn.
  rewrite Nat.eqb_refl.
  reflexivity.
Qed.

Corollary add_agent_present (N : Net lam_agent) (a : nat) (lbl : lam_agent) :
  has_agent lam_agent (add_agent N a lbl) a.
Proof.
  unfold has_agent.
  rewrite add_agent_label.
  discriminate.
Qed.

(** [add_link] does not change the agents, hence not any agent's label. *)
Lemma add_link_agent_label (N : Net lam_agent) (l : port_ref * port_ref) (a : nat) :
  agent_label lam_agent (add_link N l) a = agent_label lam_agent N a.
Proof.
  unfold add_link, agent_label.
  reflexivity.
Qed.

(** Adding a *different* agent does not change an existing agent's label. *)
Lemma add_agent_other_label (N : Net lam_agent) (a b : nat) (lbl : lam_agent) :
  Nat.eqb a b = false ->
  agent_label lam_agent (add_agent N b lbl) a = agent_label lam_agent N a.
Proof.
  intros Heq.
  unfold add_agent, agent_label.
  cbn.
  (* the lookup compares [Nat.eqb b a]; [Heq] is about [Nat.eqb a b] *)
  rewrite Nat.eqb_sym in Heq.
  rewrite Heq.
  reflexivity.
Qed.

(** The output port of [encode_aux t ctx k] names a present-or-context agent,
    and if present, the port is in range. This is what lets a link be drawn to
    the output port while preserving [rel_wf]. For a [Ref] the output is a
    context port; for an [Abs] it is port [0] of the freshly-added [A] agent;
    for an [App] it is port [1] of the freshly-added [A] agent. *)
Lemma enc_out_valid (t : lambda) (ctx : list port_ref) (k : nat)
    (Hrange : in_range t (length ctx)) :
  let r := encode_aux t ctx k in
  (has_agent lam_agent (enc_net r) (fst (enc_out r))
   \/ In (enc_out r) ctx)
  /\ (forall la, agent_label lam_agent (enc_net r) (fst (enc_out r)) = Some la
        -> snd (enc_out r) <= lam_arity la).
Proof.
  destruct t as [i | body | f a]; simpl.
  - (* Ref i *)
    split.
    + right.
      apply nth_port_In.
      change (in_range (Ref i) (length ctx)) with (i < length ctx) in Hrange.
      exact Hrange.
    + intros la Hla.
      simpl in Hla.
      discriminate Hla.
  - (* Abs body: output (k, 0), the A agent's port 0 *)
    split.
    + left.
      simpl.
      destruct (Nat.eqb (use_count body 0) 0) eqn:Huc.
      * (* E branch: enc_net = net4 *)
        simpl.
        apply (proj2 (has_agent_In _ _ k)).
        simpl.
        right. left. reflexivity.
      * (* no-E branch: enc_net = net2 *)
        simpl.
        apply (proj2 (has_agent_In _ _ k)).
        simpl.
        left. reflexivity.
    + (* port bound: 0 <= lam_arity la for every label *)
      intros la Hla.
      (* [snd (enc_out r)] is [0] in both branches of the [if] *)
      set (r := encode_aux (Abs body) ctx k).
      change (snd (enc_out r) <= lam_arity la).
      assert (Hout : snd (enc_out r) = 0).
      { cbn. destruct (Nat.eqb (use_count body 0) 0); reflexivity. }
      rewrite Hout.
      apply Nat.le_0_l.
  - (* App f a: output (enc_k ra, 1), the A agent's port 1 *)
    split.
    + left.
      cbn.
      apply (proj2 (has_agent_In _ _ (enc_k (encode_aux a (ds_ctx_a (prepare_Ds_rec ctx 0 f a k))
                                                    (enc_k (encode_aux f (ds_ctx_f (prepare_Ds_rec ctx 0 f a k))
                                                     (ds_k (prepare_Ds_rec ctx 0 f a k)))))))).
      cbn.
      left. reflexivity.
    + (* port bound: the output agent is the freshly-added A agent, so la = A *)
      intros la Hla.
      (* the output agent [enc_k ra] is the freshly-added [A] agent: its label
         is [A] (the two [add_link]s do not change labels, and [add_agent]
         sets the label of the fresh agent to [A]) *)
      set (ra := encode_aux a (ds_ctx_a (prepare_Ds_rec ctx 0 f a k))
                       (enc_k (encode_aux f (ds_ctx_f (prepare_Ds_rec ctx 0 f a k))
                                            (ds_k (prepare_Ds_rec ctx 0 f a k))))).
      set (net4 := add_link (add_link (add_agent (join (join (ds_net (prepare_Ds_rec ctx 0 f a k)) (enc_net (encode_aux f (ds_ctx_f (prepare_Ds_rec ctx 0 f a k)) (ds_k (prepare_Ds_rec ctx 0 f a k))))) (enc_net ra)) (enc_k ra) A)
                             (mk_link ((enc_k ra), 0) (enc_out (encode_aux f (ds_ctx_f (prepare_Ds_rec ctx 0 f a k)) (ds_k (prepare_Ds_rec ctx 0 f a k))))))
                            (mk_link ((enc_k ra), 2) (enc_out ra))).
      change (agent_label lam_agent net4 (enc_k ra) = Some la) in Hla.
      assert (Hlab : agent_label lam_agent net4 (enc_k ra) = Some A).
      { unfold net4.
        rewrite add_link_agent_label.
        rewrite add_link_agent_label.
        exact (add_agent_label _ (enc_k ra) A). }
      rewrite Hlab in Hla.
      injection Hla as Heq.
      rewrite <- Heq.
      cbn.
      lia.
Qed.

(** The output port of an [Abs] encoding is always [(k, 0)], the port-0 of
    the freshly added [A] agent, in both branches of the [E]-insertion [if]. *)
Lemma enc_out_Ref (n : nat) (ctx : list port_ref) (k : nat) :
  enc_out (encode_aux (Ref n) ctx k) = nth_port ctx n.
Proof.
  cbn.
  reflexivity.
Qed.

Lemma enc_out_Abs (b : lambda) (ctx : list port_ref) (k : nat) :
  enc_out (encode_aux (Abs b) ctx k) = (k, 0).
Proof.
  cbn.
  destruct (Nat.eqb (use_count b 0) 0); reflexivity.
Qed.

(** The output port of an [App] encoding is [(enc_k ra, 1)], the port-1 of
    the freshly added [A] agent. *)
Lemma enc_out_App (f a : lambda) (ctx : list port_ref) (k : nat) :
  let rd := prepare_Ds_rec ctx 0 f a k in
  let rf := encode_aux f (ds_ctx_f rd) (ds_k rd) in
  let ra := encode_aux a (ds_ctx_a rd) (enc_k rf) in
  enc_out (encode_aux (App f a) ctx k) = (enc_k ra, 1).
Proof.
  cbn.
  reflexivity.
Qed.

(** The [enc_k] of an [App] encoding is [S (enc_k ra)], one past the
    freshly added [A] agent. *)
Lemma enc_k_App (f a : lambda) (ctx : list port_ref) (k : nat) :
  let rd := prepare_Ds_rec ctx 0 f a k in
  let rf := encode_aux f (ds_ctx_f rd) (ds_k rd) in
  let ra := encode_aux a (ds_ctx_a rd) (enc_k rf) in
  enc_k (encode_aux (App f a) ctx k) = S (enc_k ra).
Proof.
  cbn.
  reflexivity.
Qed.

 (** The agent id of the output port of an [App] encoding is at least [k]:
     the output is port-1 of the freshly added [A] agent, whose id is
     [enc_k ra >= k] (by the [D]-shifting chain). *)
 Lemma enc_out_App_fst_ge (f a : lambda) (ctx : list port_ref) (k : nat) :
   k <= fst (enc_out (encode_aux (App f a) ctx k)).
 Proof.
  set (rd := prepare_Ds_rec ctx 0 f a k).
  set (rf := encode_aux f (ds_ctx_f rd) (ds_k rd)).
  set (ra := encode_aux a (ds_ctx_a rd) (enc_k rf)).
  cbn.
  change (k <= enc_k ra).
  assert (H1 : k <= ds_k rd).
  { exact (ds_k_ge ctx 0 f a k). }
  assert (H2 : ds_k rd <= enc_k rf).
  { exact (enc_k_ge f (ds_ctx_f rd) (ds_k rd)). }
  assert (H3 : enc_k rf <= enc_k ra).
  { exact (enc_k_ge a (ds_ctx_a rd) (enc_k rf)). }
  lia.
 Qed.

 Lemma nat_eqb_refl (n : nat) : (n =? n) = true.
 Proof.
  induction n as [|n' IH].
  - simpl. reflexivity.
  - simpl. rewrite IH. reflexivity.
 Qed.

 (** If the output port of [encode_aux t ctx k] is a context port
     [nth_port ctx n], then [t] uses variable [n]: [use_count t n > 0].
     An [Abs] or [App] yields a fresh agent-port output (id [>= k]), never a
     context port (id [< k]); only a [Ref n] yields a context-port output,
     and it uses [n] once. *)
 Lemma enc_out_ctx_implies_used (t : lambda) (ctx : list port_ref) (k : nat) (n : nat)
     (Hfresh : forall pr, In pr ctx -> fst pr < k) (Hnodup : NoDup ctx)
     (Hrange : in_range t (length ctx)) (Hlen : n < length ctx) :
   enc_out (encode_aux t ctx k) = nth_port ctx n -> use_count t n > 0.
 Proof.
  destruct t as [i | body | f a].
  - (* Ref i: output [nth_port ctx i]; injectivity gives [i = n] *)
   intro Heq.
   rewrite (enc_out_Ref i ctx k) in Heq.
   change (in_range (Ref i) (length ctx)) with (i < length ctx) in Hrange.
   apply (nth_port_inj ctx Hnodup i n Hrange Hlen) in Heq.
   subst i.
   simpl.
   rewrite nat_eqb_refl.
   lia.
  - (* Abs body: output [(k, 0)], a fresh agent port, not a context port *)
   intro Heq.
   rewrite (enc_out_Abs body ctx k) in Heq.
   assert (Hfk : fst (nth_port ctx n) < k).
   { apply (Hfresh (nth_port ctx n)). apply nth_port_In. exact Hlen. }
   pose proof (f_equal fst Heq) as Haeq.
   rewrite <- Haeq in Hfk.
   simpl in Hfk.
   exfalso.
   exact (Nat.lt_irrefl k Hfk).
  - (* App f a: output [(enc_k ra, 1)], a fresh agent port, not a context port *)
   intro Heq.
   rewrite (enc_out_App f a ctx k) in Heq.
   assert (Hfk : fst (nth_port ctx n) < k).
   { apply (Hfresh (nth_port ctx n)). apply nth_port_In. exact Hlen. }
   assert (Hge : k <= fst (enc_out (encode_aux (App f a) ctx k))).
   { exact (enc_out_App_fst_ge f a ctx k). }
   rewrite (enc_out_App f a ctx k) in Hge.
   simpl in Hge.
   pose proof (f_equal fst Heq) as Haeq.
   rewrite <- Haeq in Hfk.
   simpl in Hfk.
   pose proof (Nat.lt_le_trans _ _ _ Hfk Hge) as Hlt.
   exfalso.
   exact (Nat.lt_irrefl _ Hlt).
 Qed.



(**************************************************************************)
(** ** Context absorption and output-port change *)

(** Adding a fresh agent [k] (label [lbl]) to a net whose context contains
    the port [(k, 2)] absorbs that context port: the resulting net is
    [net_ok] with the context port dropped. The port [2] must be in range
    for [lbl] (it is the only port of agent [k] that can appear in a link
    end, since all other context ports have agent id [< k]). *)
Lemma add_agent_absorb (N : Net lam_agent) (ctx : list port_ref) (out : port_ref)
    (k k' : nat) (lbl : lam_agent)
    (Hok : net_ok N ((k, 2) :: ctx) out (S k) k')
    (Hfresh : ~ has_agent lam_agent N k)
    (Hctxfresh : forall pr, In pr ctx -> fst pr < k)
    (Hport : 2 <= lam_arity lbl)
    : net_ok (add_agent N k lbl) ctx out k k'.
Proof.
  destruct Hok as [Hrel Hpuamo Hnpu Hids Hkle Hctxp Hctxp'].
  destruct Hrel as [Hnodup Hlinks Hinject Hcanon Hends].
  split.
  - (* rel_wf *)
    split.
    + (* rwf_ids *)
      cbn.
      apply NoDup_cons.
      { intro Hin.
        apply Hfresh.
        apply (proj2 (has_agent_In _ _ k)).
        exact Hin. }
      { exact Hnodup. }
    + (* rwf_links *)
      intros a b p q Hin.
      assert (Hin0 : In ((a, p), (b, q)) (nt_links N)). { exact Hin. }
      apply (Hlinks a b p q) in Hin.
      destruct Hin as [Ha Hb Hpa Hpb].
      split.
      * (* lwf_a *)
        destruct Ha as [Ha0 | Ha0].
        { left. exact (add_agent_preserves_has N k a lbl Ha0). }
        { (* (a, p) in ((k, 2) :: ctx) *)
          destruct Ha0 as [Heq | Heq].
          { (* (a, p) = (k, 2): a = k, the fresh agent is present *)
            assert (Ha'k : a = k). { symmetry. exact (f_equal (fun pr : port_ref => fst pr) Heq). }
            subst a.
            left.
            apply (proj2 (has_agent_In _ _ k)).
            cbn. left. reflexivity. }
          { (* (a, p) in ctx *)
            right. exact Heq. } }
      * (* lwf_b *)
        destruct Hb as [Hb0 | Hb0].
        { left. exact (add_agent_preserves_has N k b lbl Hb0). }
        { destruct Hb0 as [Heq | Heq].
          { (* (b, q) = (k, 2): b = k, the fresh agent is present *)
            assert (Hb'k : b = k). { symmetry. exact (f_equal (fun pr : port_ref => fst pr) Heq). }
            subst b.
            left.
            apply (proj2 (has_agent_In _ _ k)).
            cbn. left. reflexivity. }
          { (* (b, q) in ctx *)
            right. exact Heq. } }
      * (* lwf_pa *)
        intros la Hla.
        destruct (Nat.eqb a k) eqn:Heq.
        { (* a = k: the fresh agent, label [lbl], port [p] must be [2] *)
          apply (proj1 (Nat.eqb_eq a k)) in Heq.
          rewrite Heq in Hin0.
          subst a.
          assert (Hctx : In (k, p) ((k, 2) :: ctx)).
          { exact (Hctxp k b p q Hin0 Hfresh). }
          destruct Hctx as [Heq2 | Heq2].
          { (* (k, p) = (k, 2): p = 2 *)
            assert (Hp : p = 2). { symmetry. exact (f_equal (fun pr : port_ref => snd pr) Heq2). }
            subst p.
            rewrite add_agent_label in Hla.
            injection Hla as ->.
            exact Hport. }
          { (* (k, p) in ctx: contradicts Hctxfresh *)
            exfalso.
            assert (Hcontra : k < k). { apply (Hctxfresh (k, p)). exact Heq2. }
            lia. } }
        { (* a <> k: label unchanged *)
          assert (Heq' : Nat.eqb k a = false).
          { rewrite <- Nat.eqb_sym. exact Heq. }
          rewrite (agent_label_add_agent N k a lbl Heq') in Hla.
          exact (Hpa la Hla). }
      * (* lwf_pb *)
        intros lb Hlb.
        destruct (Nat.eqb b k) eqn:Heq.
        { (* b = k *)
          apply (proj1 (Nat.eqb_eq b k)) in Heq.
          rewrite Heq in Hin0.
          subst b.
          assert (Hctx : In (k, q) ((k, 2) :: ctx)).
          { exact (Hctxp' a k p q Hin0 Hfresh). }
          destruct Hctx as [Heq2 | Heq2].
          { assert (Hq : q = 2). { symmetry. exact (f_equal (fun pr : port_ref => snd pr) Heq2). }
            subst q.
            rewrite add_agent_label in Hlb.
            injection Hlb as ->.
            exact Hport. }
          { exfalso.
            assert (Hcontra : k < k). { apply (Hctxfresh (k, q)). exact Heq2. }
            lia. } }
        { (* b <> k *)
          assert (Heq' : Nat.eqb k b = false).
          { rewrite <- Nat.eqb_sym. exact Heq. }
          rewrite (agent_label_add_agent N k b lbl Heq') in Hlb.
          exact (Hpb lb Hlb). }
    + (* rwf_ports: no new links *)
      exact Hinject.
    + (* rwf_canonical: no new links *)
      exact Hcanon.
    + (* rwf_ends: no new links *)
      exact Hends.
  - (* nok_puamo: no new links; [In pr ctx] implies [In pr ((k, 2) :: ctx)] *)
    intros pr Hpr.
    apply Hpuamo.
    right. exact Hpr.
  - (* nok_npu: no new links *)
    exact Hnpu.
  - (* nok_ids: [k <= a' < k'] *)
    intros a' Ha'.
    destruct (Nat.eqb a' k) eqn:Heq.
    { (* a' = k *)
      apply (proj1 (Nat.eqb_eq a' k)) in Heq.
      subst a'.
      split; [lia | lia]. }
    { (* a' <> k: an agent of N *)
      assert (Heq' : Nat.eqb k a' = false).
      { rewrite <- Nat.eqb_sym. exact Heq. }
      assert (Hha : has_agent lam_agent N a').
      { unfold has_agent.
        rewrite <- (agent_label_add_agent N k a' lbl Heq').
        exact Ha'. }
      assert (Hrange' : S k <= a' < k').
      { apply (Hids a'). exact Hha. }
      split.
      * lia.
      * exact (proj2 Hrange'). }
  - (* nok_kle: [k <= k'] from [S k <= k'] *)
    lia.
  - (* nok_ctxport *)
    intros a' b' p' q' Hin Hna'.
    assert (Hna : ~ has_agent lam_agent N a').
    { intro Hh.
      apply Hna'.
      exact (add_agent_preserves_has N k a' lbl Hh). }
    assert (Hctx : In (a', p') ((k, 2) :: ctx)).
    { exact (Hctxp a' b' p' q' Hin Hna). }
    destruct Hctx as [Heq | Heq].
    { (* (a', p') = (k, 2): a' = k, contradicts Hna' *)
      exfalso.
      assert (Ha'k : a' = k). { symmetry. exact (f_equal (fun pr : port_ref => fst pr) Heq). }
      subst a'.
      apply Hna'.
      apply (proj2 (has_agent_In _ _ k)).
      cbn. left. reflexivity. }
    { (* (a', p') in ctx *)
      exact Heq. }
  - (* nok_ctxport': symmetric *)
    intros a' b' p' q' Hin Hnb'.
    assert (Hnb : ~ has_agent lam_agent N b').
    { intro Hh.
      apply Hnb'.
      exact (add_agent_preserves_has N k b' lbl Hh). }
    assert (Hctx : In (b', q') ((k, 2) :: ctx)).
    { exact (Hctxp' a' b' p' q' Hin Hnb). }
    destruct Hctx as [Heq | Heq].
    { exfalso.
      assert (Hb'k : b' = k). { symmetry. exact (f_equal (fun pr : port_ref => fst pr) Heq). }
      subst b'.
      apply Hnb'.
      apply (proj2 (has_agent_In _ _ k)).
      cbn. left. reflexivity. }
    { exact Heq. }
Qed.

(** Adding a link whose two ends are fresh and valid, while *changing* the
    output port from [out] to [out'], preserves [net_ok]. The new output port
    [out'] must be free in [N] and not touched by the new link. *)
Lemma add_link_change_out (N : Net lam_agent) (ctx : list port_ref)
    (out out' : port_ref) (k k' : nat) (e1 e2 : port_ref)
    (Hok : net_ok N ctx out k k')
    (Hends : link_wf N ctx (fst e1) (fst e2) (snd e1) (snd e2))
    (Hfree : ~ port_used lam_agent N e1 /\ ~ port_used lam_agent N e2)
    (Hdiff : e1 <> e2)
    (Hout' : ~ link_end (mk_link e1 e2) out')
    (Hout'_free : ~ port_used lam_agent N out')
    : net_ok (add_link N (mk_link e1 e2)) ctx out' k k'.
Proof.
  destruct Hok as [Hrel Hpuamo Hnpu Hids Hkle Hctxp Hctxp'].
  destruct Hrel as [Hnodup Hlinks Hinject Hcanon0 Hends0].
  split.
  - (* rel_wf *)
    split.
    + exact Hnodup.
    + intros a b p q Hin.
      simpl in Hin.
      destruct Hin as [Heq | Hin'].
      { (* new link: mk_link e1 e2 = (a, p, (b, q)) *)
        destruct (PortRefOrder.leb e1 e2) eqn:Hord.
        { (* e1 <= e2: mk_link e1 e2 = (e1, e2) *)
          unfold mk_link in Heq. rewrite Hord in Heq. simpl in Heq.
          assert (Hap : e1 = (a, p)). { exact (f_equal (fun l : port_ref * port_ref => fst l) Heq). }
          assert (Hbq : e2 = (b, q)). { exact (f_equal (fun l : port_ref * port_ref => snd l) Heq). }
          assert (Ha : fst e1 = a). { exact (f_equal (fun l : port_ref => fst l) Hap). }
          assert (Hp : snd e1 = p). { exact (f_equal (fun l : port_ref => snd l) Hap). }
          assert (Hb : fst e2 = b). { exact (f_equal (fun l : port_ref => fst l) Hbq). }
          assert (Hq : snd e2 = q). { exact (f_equal (fun l : port_ref => snd l) Hbq). }
          subst a p b q.
          exact (add_link_preserves_link_wf N ctx (mk_link e1 e2) (fst e1) (fst e2) (snd e1) (snd e2) Hends). }
        { (* e2 < e1: mk_link e1 e2 = (e2, e1) *)
          unfold mk_link in Heq. rewrite Hord in Heq. simpl in Heq.
          assert (Hap : e2 = (a, p)). { exact (f_equal (fun l : port_ref * port_ref => fst l) Heq). }
          assert (Hbq : e1 = (b, q)). { exact (f_equal (fun l : port_ref * port_ref => snd l) Heq). }
          assert (Ha : fst e2 = a). { exact (f_equal (fun l : port_ref => fst l) Hap). }
          assert (Hp : snd e2 = p). { exact (f_equal (fun l : port_ref => snd l) Hap). }
          assert (Hb : fst e1 = b). { exact (f_equal (fun l : port_ref => fst l) Hbq). }
          assert (Hq : snd e1 = q). { exact (f_equal (fun l : port_ref => snd l) Hbq). }
          subst a p b q.
          assert (Hends_sw : link_wf N ctx (fst e2) (fst e1) (snd e2) (snd e1)).
          { destruct Hends as [Hla Hlb Hpa Hpb].
            split.
            { exact Hlb. }
            { exact Hla. }
            { exact Hpb. }
            { exact Hpa. } }
          exact (add_link_preserves_link_wf N ctx (mk_link e1 e2) (fst e2) (fst e1) (snd e2) (snd e1) Hends_sw). } }
      { exact (add_link_preserves_link_wf N ctx (mk_link e1 e2) a b p q (Hlinks a b p q Hin')). }
    + intros pr l1 l2 Hl1 Hl2 Hne.
      intro Hboth.
      destruct Hl1 as [Hl1eq | Hl1in]; destruct Hl2 as [Hl2eq | Hl2in].
      { exfalso. apply Hne. rewrite <- Hl1eq. exact Hl2eq. }
      { (* l1 = mk_link e1 e2: the new link touches pr *)
        destruct Hboth as [Hl1end Hl2end].
        rewrite <- Hl1eq in Hl1end.
        (* link_end (mk_link e1 e2) pr means pr = e1 or pr = e2 *)
        assert (Hpr : pr = e1 \/ pr = e2).
        { unfold link_end in Hl1end.
          destruct Hl1end as [H | H].
          { change (fst (if PortRefOrder.leb e1 e2 then (e1, e2) else (e2, e1)) = pr) in H.
            destruct (PortRefOrder.leb e1 e2) eqn:Hord.
            { simpl in H.
              left. symmetry. exact H. }
            { simpl in H.
              right. symmetry. exact H. } }
          { change (snd (if PortRefOrder.leb e1 e2 then (e1, e2) else (e2, e1)) = pr) in H.
            destruct (PortRefOrder.leb e1 e2) eqn:Hord.
            { simpl in H.
              right. symmetry. exact H. }
            { simpl in H.
              left. symmetry. exact H. } } }
        destruct Hpr as [Hpr | Hpr].
        { exfalso. apply (proj1 Hfree). exists l2. split.
          { exact Hl2in. }
          { rewrite Hpr in Hl2end. exact Hl2end. } }
        { exfalso. apply (proj2 Hfree). exists l2. split.
          { exact Hl2in. }
          { rewrite Hpr in Hl2end. exact Hl2end. } } }
      { (* l2 = mk_link e1 e2: the new link touches pr *)
        destruct Hboth as [Hl1end Hl2end].
        rewrite <- Hl2eq in Hl2end.
        assert (Hpr : pr = e1 \/ pr = e2).
        { unfold link_end in Hl2end.
          destruct Hl2end as [H | H].
          { change (fst (if PortRefOrder.leb e1 e2 then (e1, e2) else (e2, e1)) = pr) in H.
            destruct (PortRefOrder.leb e1 e2) eqn:Hord.
            { simpl in H.
              left. symmetry. exact H. }
            { simpl in H.
              right. symmetry. exact H. } }
          { change (snd (if PortRefOrder.leb e1 e2 then (e1, e2) else (e2, e1)) = pr) in H.
            destruct (PortRefOrder.leb e1 e2) eqn:Hord.
            { simpl in H.
              right. symmetry. exact H. }
            { simpl in H.
              left. symmetry. exact H. } } }
        destruct Hpr as [Hpr | Hpr].
        { exfalso. apply (proj1 Hfree). exists l1. split.
          { exact Hl1in. }
          { rewrite Hpr in Hl1end. exact Hl1end. } }
        { exfalso. apply (proj2 Hfree). exists l1. split.
          { exact Hl1in. }
          { rewrite Hpr in Hl1end. exact Hl1end. } } }
      { apply (Hinject pr l1 l2 Hl1in Hl2in).
        { exact Hne. }
        { exact Hboth. } }
    + intros l Hl.
      simpl in Hl.
      destruct Hl as [Hl' | Hl'].
      { rewrite <- Hl'. symmetry. exact (mk_link_idempotent e1 e2). }
      { exact (Hcanon0 l Hl'). }
    + intros l Hl.
      simpl in Hl.
      destruct Hl as [Hl' | Hl'].
      { rewrite <- Hl'.
        intro Heq.
        change (fst (if PortRefOrder.leb e1 e2 then (e1, e2) else (e2, e1)) =
                snd (if PortRefOrder.leb e1 e2 then (e1, e2) else (e2, e1))) in Heq.
        destruct (PortRefOrder.leb e1 e2) eqn:Hord.
        { simpl in Heq.
          exfalso. apply Hdiff. exact Heq. }
        { simpl in Heq.
          exfalso. apply Hdiff. symmetry. exact Heq. } }
      { exact (Hends0 l Hl'). }
  - (* nok_puamo *)
    intros pr Hpr.
    intros l1 l2 Hl1 Hl2 Hl1end Hl2end.
    destruct Hl1 as [Hl1eq | Hl1in]; destruct Hl2 as [Hl2eq | Hl2in].
    { rewrite <- Hl1eq. exact Hl2eq. }
    { exfalso.
      rewrite <- Hl1eq in Hl1end.
      assert (Hpr2 : pr = e1 \/ pr = e2).
      { unfold link_end in Hl1end.
        destruct Hl1end as [H | H].
        { change (fst (if PortRefOrder.leb e1 e2 then (e1, e2) else (e2, e1)) = pr) in H.
          destruct (PortRefOrder.leb e1 e2) eqn:Hord.
          { simpl in H.
            left. symmetry. exact H. }
          { simpl in H.
            right. symmetry. exact H. } }
        { change (snd (if PortRefOrder.leb e1 e2 then (e1, e2) else (e2, e1)) = pr) in H.
          destruct (PortRefOrder.leb e1 e2) eqn:Hord.
          { simpl in H.
            right. symmetry. exact H. }
          { simpl in H.
            left. symmetry. exact H. } } }
      destruct Hpr2 as [Hpr2 | Hpr2].
      { rewrite Hpr2 in Hl2end.
        apply (proj1 Hfree). exists l2. split.
        { exact Hl2in. }
        { exact Hl2end. } }
      { rewrite Hpr2 in Hl2end.
        apply (proj2 Hfree). exists l2. split.
        { exact Hl2in. }
        { exact Hl2end. } } }
    { exfalso.
      rewrite <- Hl2eq in Hl2end.
      assert (Hpr2 : pr = e1 \/ pr = e2).
      { unfold link_end in Hl2end.
        destruct Hl2end as [H | H].
        { change (fst (if PortRefOrder.leb e1 e2 then (e1, e2) else (e2, e1)) = pr) in H.
          destruct (PortRefOrder.leb e1 e2) eqn:Hord.
          { simpl in H.
            left. symmetry. exact H. }
          { simpl in H.
            right. symmetry. exact H. } }
        { change (snd (if PortRefOrder.leb e1 e2 then (e1, e2) else (e2, e1)) = pr) in H.
          destruct (PortRefOrder.leb e1 e2) eqn:Hord.
          { simpl in H.
            right. symmetry. exact H. }
          { simpl in H.
            left. symmetry. exact H. } } }
      destruct Hpr2 as [Hpr2 | Hpr2].
      { rewrite Hpr2 in Hl1end.
        apply (proj1 Hfree). exists l1. split.
        { exact Hl1in. }
        { exact Hl1end. } }
      { rewrite Hpr2 in Hl1end.
        apply (proj2 Hfree). exists l1. split.
        { exact Hl1in. }
        { exact Hl1end. } } }
    { exact (Hpuamo pr Hpr l1 l2 Hl1in Hl2in Hl1end Hl2end). }
  - (* nok_npu: [out'] is free in [N] and not touched by the new link *)
    intro Hpu.
    destruct Hpu as [l' Hl'].
    destruct Hl' as [Hl'in Hl'end].
    simpl in Hl'in.
    destruct Hl'in as [Hl'eq | Hl'in'].
    { exfalso. apply Hout'. subst l'. exact Hl'end. }
    { exfalso. apply Hout'_free. exists l'. split.
      { exact Hl'in'. }
      { exact Hl'end. } }
  - (* nok_ids: agents unchanged *)
    exact Hids.
  - (* nok_kle: unchanged *)
    exact Hkle.
  - (* nok_ctxport *)
    intros a' b' p' q' Hin Hna'.
    simpl in Hin.
    destruct Hin as [Hineq | Hin'].
    { (* new link: mk_link e1 e2 = (a', p') *)
      destruct (PortRefOrder.leb e1 e2) eqn:Hord.
      { (* e1 <= e2: mk_link e1 e2 = (e1, e2) *)
        unfold mk_link in Hineq. rewrite Hord in Hineq. simpl in Hineq.
        assert (Hap : e1 = (a', p')). { exact (f_equal (fun l : port_ref * port_ref => fst l) Hineq). }
        assert (Ha : fst e1 = a'). { exact (f_equal (fun l : port_ref => fst l) Hap). }
        assert (Hp : snd e1 = p'). { exact (f_equal (fun l : port_ref => snd l) Hap). }
        subst a' p'.
        destruct (lwf_a N ctx (fst e1) (fst e2) (snd e1) (snd e2) Hends) as [Ha0 | Ha0].
        { exfalso. apply Hna'. exact Ha0. }
        { exact Ha0. } }
      { (* e2 < e1: mk_link e1 e2 = (e2, e1) *)
        unfold mk_link in Hineq. rewrite Hord in Hineq. simpl in Hineq.
        assert (Hap : e2 = (a', p')). { exact (f_equal (fun l : port_ref * port_ref => fst l) Hineq). }
        assert (Ha : fst e2 = a'). { exact (f_equal (fun l : port_ref => fst l) Hap). }
        assert (Hp : snd e2 = p'). { exact (f_equal (fun l : port_ref => snd l) Hap). }
        subst a' p'.
        destruct (lwf_b N ctx (fst e1) (fst e2) (snd e1) (snd e2) Hends) as [Ha0 | Ha0].
        { exfalso. apply Hna'. exact Ha0. }
        { exact Ha0. } } }
    { exact (Hctxp a' b' p' q' Hin' Hna'). }
  - (* nok_ctxport': symmetric *)
    intros a' b' p' q' Hin Hnb'.
    simpl in Hin.
    destruct Hin as [Hineq | Hin'].
    { (* new link: mk_link e1 e2 = (b', q') [snd side] *)
      destruct (PortRefOrder.leb e1 e2) eqn:Hord.
      { (* e1 <= e2: mk_link e1 e2 = (e1, e2), so snd = e2 *)
        unfold mk_link in Hineq. rewrite Hord in Hineq. simpl in Hineq.
        assert (Hbq : e2 = (b', q')). { exact (f_equal (fun l : port_ref * port_ref => snd l) Hineq). }
        assert (Hb : fst e2 = b'). { exact (f_equal (fun l : port_ref => fst l) Hbq). }
        assert (Hq : snd e2 = q'). { exact (f_equal (fun l : port_ref => snd l) Hbq). }
        subst b' q'.
        destruct (lwf_b N ctx (fst e1) (fst e2) (snd e1) (snd e2) Hends) as [Hb0 | Hb0].
        { exfalso. apply Hnb'. exact Hb0. }
        { exact Hb0. } }
      { (* e2 < e1: mk_link e1 e2 = (e2, e1), so snd = e1 *)
        unfold mk_link in Hineq. rewrite Hord in Hineq. simpl in Hineq.
        assert (Hbq : e1 = (b', q')). { exact (f_equal (fun l : port_ref * port_ref => snd l) Hineq). }
        assert (Hb : fst e1 = b'). { exact (f_equal (fun l : port_ref => fst l) Hbq). }
        assert (Hq : snd e1 = q'). { exact (f_equal (fun l : port_ref => snd l) Hbq). }
        subst b' q'.
        destruct (lwf_a N ctx (fst e1) (fst e2) (snd e1) (snd e2) Hends) as [Hb0 | Hb0].
        { exfalso. apply Hnb'. exact Hb0. }
        { exact Hb0. } } }
    { exact (Hctxp' a' b' p' q' Hin' Hnb'). }
Qed.

(**************************************************************************)

(**************************************************************************)
(** ** D-net structural lemmas (for the App case) *)

(** Every agent in the D-net with id in [k .. ds_k) is a [D] agent. *)
Lemma ds_D_label (ctx : list port_ref) (idx : nat) (f a : lambda) (k : nat)
    (d : nat) (H : k <= d < ds_k (prepare_Ds_rec ctx idx f a k)) :
  agent_label lam_agent (ds_net (prepare_Ds_rec ctx idx f a k)) d = Some D.
Proof.
  revert d H.
  generalize dependent idx.
  induction ctx as [|p rest IH]; intros idx d H.
  - exfalso. cbn in H. destruct H as [Hlo Hhi]. lia.
  - set (dn := ds_net (prepare_Ds_rec rest (S idx) f a k)).
    set (dk := ds_k (prepare_Ds_rec rest (S idx) f a k)).
    set (net_d := mkNet ((dk, D) :: nil) (mk_link (dk, 0) p :: nil)).
    simpl.
    destruct (Nat.ltb 0 (use_count f idx)) eqn:Hf;
      destruct (Nat.ltb 0 (use_count a idx)) eqn:Ha.
    + (* both used: head D at dk *)
      simpl in H.
      rewrite Hf in H. rewrite Ha in H. simpl in H. simpl.
      destruct H as [Hlo Hhi].
      assert (Hd : d <= dk). { lia. }
      destruct (Nat.eqb d dk) eqn:Hdeq.
      { (* d = dk: the new D agent *)
        pose proof (proj1 (Nat.eqb_eq d dk) Hdeq) as Hdeq2.
        subst d.
        change (agent_label lam_agent (join net_d dn) dk = Some D).
        unfold agent_label.
        simpl.
        assert (Hlab : agent_label lam_agent net_d dk = Some D).
        { unfold agent_label. simpl.
          rewrite (nat_eqb_refl dk). reflexivity. }
        exact (agent_label_join_left net_d dn dk D Hlab). }
      { (* d <> dk: d < dk, apply IH via join_right *)
        assert (Hne : d <> dk).
        { apply Nat.eqb_neq. exact Hdeq. }
        assert (Hhi' : d < dk).
        { lia. }
        change (agent_label lam_agent (join net_d dn) d = Some D).
        assert (Hnotd : agent_label lam_agent net_d d = None).
        { unfold agent_label. simpl.
          rewrite (Nat.eqb_sym dk d).
          destruct (Nat.eqb d dk) eqn:Hdq.
          - exfalso. apply Hne. apply Nat.eqb_eq. exact Hdq.
          - simpl. reflexivity. }
        rewrite (agent_label_join_right net_d dn d Hnotd).
        exact (IH (S idx) d (conj Hlo Hhi')). }
    + (* not both: no new D *)
      change (agent_label lam_agent dn d = Some D).
      destruct H as [Hlo Hhi].
      simpl in Hhi.
      rewrite Hf in Hhi. rewrite Ha in Hhi. simpl in Hhi.
      exact (IH (S idx) d (conj Hlo Hhi)).
    + (* not both: no new D *)
      change (agent_label lam_agent dn d = Some D).
      destruct H as [Hlo Hhi].
      simpl in Hhi.
      rewrite Hf in Hhi. rewrite Ha in Hhi. simpl in Hhi.
      exact (IH (S idx) d (conj Hlo Hhi)).
    + (* not both: no new D *)
      change (agent_label lam_agent dn d = Some D).
      destruct H as [Hlo Hhi].
      simpl in Hhi.
      rewrite Hf in Hhi. rewrite Ha in Hhi. simpl in Hhi.
      exact (IH (S idx) d (conj Hlo Hhi)).
Qed.

(** Every [D] agent id in [k .. ds_k) is present in the [D]-net. *)
Lemma ds_net_agent_range (ctx : list port_ref) (idx : nat) (f a : lambda) (k : nat)
    (d : nat) (H : k <= d < ds_k (prepare_Ds_rec ctx idx f a k)) :
  has_agent lam_agent (ds_net (prepare_Ds_rec ctx idx f a k)) d.
Proof.
  unfold has_agent.
  rewrite (ds_D_label ctx idx f a k d H).
  discriminate.
Qed.

(** Every link of the [D]-net is of the form [mk_link (d, 0) p]: one end is
    the input port [0] of a [D] agent [d] (id in [k .. ds_k)), the other is a
    context port [p] (the shared variable the [D] fans out). This is the
    structural fact behind the [E]/[D] bookkeeping: the [D]-net only touches
    its own [D] input ports and the shared context ports. *)
Lemma ds_net_link_char (ctx : list port_ref) (idx : nat) (f a : lambda) (k : nat)
    (l : port_ref * port_ref)
    (H : In l (nt_links (ds_net (prepare_Ds_rec ctx idx f a k)))) :
  exists d p, k <= d < ds_k (prepare_Ds_rec ctx idx f a k)
    /\ In p ctx
    /\ l = mk_link (d, 0) p.
Proof.
  revert l H.
  generalize dependent idx.
  induction ctx as [|p rest IH]; intros idx l H.
  - simpl in H.
    exfalso. apply H.
  - set (dn := ds_net (prepare_Ds_rec rest (S idx) f a k)).
    set (dk := ds_k (prepare_Ds_rec rest (S idx) f a k)).
    destruct (Nat.ltb 0 (use_count f idx) && Nat.ltb 0 (use_count a idx)) eqn:Hboth.
    + (* both used: the head link is [mk_link (dk, 0) p] *)
      cbn [prepare_Ds_rec].
      rewrite Hboth.
      cbn.
      cbn [prepare_Ds_rec] in H.
      rewrite Hboth in H.
      cbn in H.
      simpl in H.
      destruct H as [Heq | Hrest].
      { subst l.
        exists dk, p.
        split.
        { split.
          - exact (ds_k_ge rest (S idx) f a k).
          - lia. }
        { split.
          - left. reflexivity.
          - reflexivity. } }
      { specialize (IH (S idx) l Hrest) as [d Hbody].
        destruct Hbody as [Hd Hconj].
        destruct Hconj as [Hrange Hlconj].
        destruct Hlconj as [Hin Hl].
        destruct Hrange as [Hlo Hhi].
        exists d, Hd.
        split.
        { split.
          - exact Hlo.
          - lia. }
        { split.
          - right. exact Hin.
          - exact Hl. } }
    + (* not both: no new link, the D-net is the recursive one *)
      cbn [prepare_Ds_rec].
      rewrite Hboth.
      cbn.
      cbn [prepare_Ds_rec] in H.
      rewrite Hboth in H.
      cbn in H.
      simpl in H.
      specialize (IH (S idx) l H) as [d Hbody].
      destruct Hbody as [Hd Hconj].
      destruct Hconj as [Hrange Hlconj].
      destruct Hlconj as [Hin Hl].
      exists d, Hd.
      split.
      { split.
        - exact (proj1 Hrange).
        - exact (proj2 Hrange). }
      { split.
        - right. exact Hin.
        - exact Hl. }
Qed.

(** A context port that appears as the far end of a [D]-net link is a shared
    variable: its slot in the [f]-prepared context is replaced by a [D] output
    port, so the original port does not occur in [ds_ctx_f]. This is the fact
    that keeps the function encoding's output away from the [D]-net. *)
Lemma ds_net_link_notin_f (ctx : list port_ref) (idx : nat) (f a : lambda) (k : nat)
    (Hfresh : forall pr, In pr ctx -> fst pr < k) (Hnodup : NoDup ctx)
    (d : nat) (p : port_ref)
    (Hlink : In (mk_link (d, 0) p) (nt_links (ds_net (prepare_Ds_rec ctx idx f a k))))
    (Hp : In p ctx) :
  ~ In p (ds_ctx_f (prepare_Ds_rec ctx idx f a k)).
Proof.
  revert d p Hlink Hp.
  generalize dependent idx.
  induction ctx as [|p' rest IH]; intros idx d p Hlink Hp.
  - exfalso. apply Hlink.
  - set (rd' := prepare_Ds_rec rest (S idx) f a k).
    set (dn' := ds_net rd').
    set (dk' := ds_k rd').
    destruct (Nat.ltb 0 (use_count f idx) && Nat.ltb 0 (use_count a idx)) eqn:Hboth.
    + (* head shared: D-net = [mk_link (dk', 0) p'] ++ dn', ctx_f = [(dk', 1)] ++ ctx_f' *)
      cbn [prepare_Ds_rec] in Hlink.
      rewrite Hboth in Hlink.
      cbn in Hlink.
      simpl in Hlink.
      intro Hin.
      cbn [prepare_Ds_rec] in Hin.
      rewrite Hboth in Hin.
      cbn in Hin.
      simpl in Hin.
      destruct Hlink as [Heq | Hrest].
      { (* the head link: [mk_link (dk', 0) p' = mk_link (d, 0) p] *)
        destruct (mk_link_eq_cases (dk', 0) p' (d, 0) p Heq) as [Hc1 | Hc2].
        { (* [p = p'] *)
          destruct Hc1 as [_ Hpp]. subst p.
          destruct Hin as [Heq2 | Hrest'].
          { (* [p' = (dk', 1)]: agent id too large for a context port *)
            exfalso.
            assert (Hpk : fst p' < k). { apply Hfresh. left. reflexivity. }
            subst p'.
            change (dk' < k) in Hpk.
            assert (Hdk : k <= dk'). { exact (ds_k_ge rest (S idx) f a k). }
            lia. }
          { (* [In p' (ds_ctx_f rd')] *)
            destruct (ds_ctx_f_elem rest (S idx) f a k p' Hrest') as [Hpc | Hd1].
            { exfalso. apply (NoDup_cons_notin _ _ _ Hnodup). exact Hpc. }
            { exfalso.
              destruct Hd1 as [d'' Hc]. destruct Hc as [Hrange Heqd].
              assert (Hpk : fst p' < k). { apply Hfresh. left. reflexivity. }
              subst p'.
              change (d'' < k) in Hpk.
              assert (Hlo : k <= d''). { exact (proj1 Hrange). }
              lia. } } }
        { (* [p = (dk', 0)] *)
          destruct Hc2 as [Hdp _]. subst p.
          destruct Hin as [Heq2 | Hrest'].
          { (* [(dk', 0) = (dk', 1)] *)
            pose proof (f_equal snd Heq2) as Hs. simpl in Hs. discriminate Hs. }
          { (* [In (dk', 0) (ds_ctx_f rd')] *)
            destruct (ds_ctx_f_elem rest (S idx) f a k (dk', 0) Hrest') as [Hpc | Hd1].
            { exfalso.
              assert (Hpc' : In (dk', 0) (p' :: rest)). { right. exact Hpc. }
              apply Hfresh in Hpc'.
              change (dk' < k) in Hpc'.
              assert (Hdk : k <= dk'). { exact (ds_k_ge rest (S idx) f a k). }
              lia. }
            { exfalso.
              destruct Hd1 as [d'' Hc]. destruct Hc as [Hrange Heqd].
              pose proof (f_equal snd Heqd) as Hs2. simpl in Hs2. lia. } } } }
      { (* a link of the recursive D-net *)
        destruct Hp as [Heqp | Hprestr].
        { (* [p = p'] *)
          subst p.
          destruct Hin as [Heq2 | Hrest'].
          { (* [p' = (dk', 1)] *)
            exfalso.
            assert (Hpk : fst p' < k). { apply Hfresh. left. reflexivity. }
            subst p'.
            change (dk' < k) in Hpk.
            assert (Hdk : k <= dk'). { exact (ds_k_ge rest (S idx) f a k). }
            lia. }
          { (* [In p' (ds_ctx_f rd')] *)
            destruct (ds_ctx_f_elem rest (S idx) f a k p' Hrest') as [Hpc | Hd1].
            { exfalso. apply (NoDup_cons_notin _ _ _ Hnodup). exact Hpc. }
            { exfalso.
              destruct Hd1 as [d'' Hc]. destruct Hc as [Hrange Heqd].
              assert (Hpk : fst p' < k). { apply Hfresh. left. reflexivity. }
              subst p'.
              change (d'' < k) in Hpk.
              assert (Hlo : k <= d''). { exact (proj1 Hrange). }
              lia. } } }
        { (* [In p rest] *)
          assert (Hfresh_r : forall pr, In pr rest -> fst pr < k).
          { intros pr Hpr. apply (Hfresh pr). right. exact Hpr. }
          specialize (IH Hfresh_r (NoDup_cons_nodup _ _ _ Hnodup)
                         (S idx) d p Hrest Hprestr) as Hih.
          destruct Hin as [Heq2 | Hrest'].
          { (* [p = (dk', 1)] *)
            exfalso.
            assert (Hpf : fst p < k). { apply Hfresh. right. exact Hprestr. }
            subst p.
            change (dk' < k) in Hpf.
            assert (Hdk : k <= dk'). { exact (ds_k_ge rest (S idx) f a k). }
            lia. }
          { (* [In p (ds_ctx_f rd')] *)
            apply Hih. exact Hrest'. } } }
    + (* head not shared: D-net = dn', ctx_f = [p'] ++ ctx_f' *)
      cbn [prepare_Ds_rec] in Hlink.
      rewrite Hboth in Hlink.
      cbn in Hlink.
      simpl in Hlink.
      intro Hin.
      cbn [prepare_Ds_rec] in Hin.
      rewrite Hboth in Hin.
      cbn in Hin.
      simpl in Hin.
      destruct Hp as [Heqp | Hprestr].
      { (* [p = p']: a non-shared head cannot be a D-link far end *)
        exfalso.
        subst p.
        apply (NoDup_cons_notin _ _ _ Hnodup).
        pose proof (ds_net_link_char rest (S idx) f a k (mk_link (d, 0) p') Hlink) as Hchar.
        destruct Hchar as [d2 Hinner].
        destruct Hinner as [p2 Hc].
        destruct Hc as [Hd2 Hc2]. destruct Hc2 as [Hp2 Hl2].
        destruct (mk_link_eq_cases (d, 0) p' (d2, 0) p2 Hl2) as [Hc1 | Hc2'].
        { destruct Hc1 as [_ Hpp2]. subst p'. exact Hp2. }
        { exfalso.
          pose proof (f_equal fst (proj2 Hc2')) as Hf2. simpl in Hf2.
          assert (Hpk : fst p' < k). { apply Hfresh. left. reflexivity. }
          assert (Hd2k : k <= d2). { exact (proj1 Hd2). }
          lia. } }
      { (* [In p rest] *)
        assert (Hfresh_r : forall pr, In pr rest -> fst pr < k).
        { intros pr Hpr. apply (Hfresh pr). right. exact Hpr. }
        specialize (IH Hfresh_r (NoDup_cons_nodup _ _ _ Hnodup)
                       (S idx) d p Hlink Hprestr) as Hih.
        destruct Hin as [Heq | Hrest'].
        { (* [p = p'] *)
          exfalso.
          subst p.
          apply (NoDup_cons_notin _ _ _ Hnodup).
          exact Hprestr. }
        { (* [In p (ds_ctx_f rd')] *)
          apply Hih. exact Hrest'. } }
Qed.

(** Mirror of [ds_net_link_notin_f] for the argument context: a D-link far end
    [p] (with [In p ctx]) is a *shared* index, and shared indices carry the
    D-output port [(d, 2)] in [ds_ctx_a], never the original port. *)
Lemma ds_net_link_notin_a (ctx : list port_ref) (idx : nat) (f a : lambda) (k : nat)
    (Hfresh : forall pr, In pr ctx -> fst pr < k) (Hnodup : NoDup ctx)
    (d : nat) (p : port_ref)
    (Hlink : In (mk_link (d, 0) p) (nt_links (ds_net (prepare_Ds_rec ctx idx f a k))))
    (Hp : In p ctx) :
  ~ In p (ds_ctx_a (prepare_Ds_rec ctx idx f a k)).
Proof.
  revert d p Hlink Hp.
  generalize dependent idx.
  induction ctx as [|p' rest IH]; intros idx d p Hlink Hp.
  - exfalso. apply Hlink.
  - set (rd' := prepare_Ds_rec rest (S idx) f a k).
    set (dn' := ds_net rd').
    set (dk' := ds_k rd').
    destruct (Nat.ltb 0 (use_count f idx) && Nat.ltb 0 (use_count a idx)) eqn:Hboth.
    + (* head shared: D-net = [mk_link (dk', 0) p'] ++ dn', ctx_a = [(dk', 2)] ++ ctx_a' *)
      cbn [prepare_Ds_rec] in Hlink.
      rewrite Hboth in Hlink.
      cbn in Hlink.
      simpl in Hlink.
      intro Hin.
      cbn [prepare_Ds_rec] in Hin.
      rewrite Hboth in Hin.
      cbn in Hin.
      simpl in Hin.
      destruct Hlink as [Heq | Hrest].
      { (* the head link: [mk_link (dk', 0) p' = mk_link (d, 0) p] *)
        destruct (mk_link_eq_cases (dk', 0) p' (d, 0) p Heq) as [Hc1 | Hc2].
        { (* [p = p'] *)
          destruct Hc1 as [_ Hpp]. subst p.
          destruct Hin as [Heq2 | Hrest'].
          { (* [p' = (dk', 2)]: agent id too large for a context port *)
            exfalso.
            assert (Hpk : fst p' < k). { apply Hfresh. left. reflexivity. }
            subst p'.
            change (dk' < k) in Hpk.
            assert (Hdk : k <= dk'). { exact (ds_k_ge rest (S idx) f a k). }
            lia. }
          { (* [In p' (ds_ctx_a rd')] *)
            destruct (ds_ctx_a_elem rest (S idx) f a k p' Hrest') as [Hpc | Hd1].
            { exfalso. apply (NoDup_cons_notin _ _ _ Hnodup). exact Hpc. }
            { exfalso.
              destruct Hd1 as [d'' Hc]. destruct Hc as [Hrange Heqd].
              assert (Hpk : fst p' < k). { apply Hfresh. left. reflexivity. }
              subst p'.
              change (d'' < k) in Hpk.
              assert (Hlo : k <= d''). { exact (proj1 Hrange). }
              lia. } } }
        { (* [p = (dk', 0)] *)
          destruct Hc2 as [Hdp _]. subst p.
          destruct Hin as [Heq2 | Hrest'].
          { (* [(dk', 0) = (dk', 2)] *)
            pose proof (f_equal snd Heq2) as Hs. simpl in Hs. discriminate Hs. }
          { (* [In (dk', 0) (ds_ctx_a rd')] *)
            destruct (ds_ctx_a_elem rest (S idx) f a k (dk', 0) Hrest') as [Hpc | Hd1].
            { exfalso.
              assert (Hpc' : In (dk', 0) (p' :: rest)). { right. exact Hpc. }
              apply Hfresh in Hpc'.
              change (dk' < k) in Hpc'.
              assert (Hdk : k <= dk'). { exact (ds_k_ge rest (S idx) f a k). }
              lia. }
            { exfalso.
              destruct Hd1 as [d'' Hc]. destruct Hc as [Hrange Heqd].
              pose proof (f_equal snd Heqd) as Hs2. simpl in Hs2. lia. } } } }
      { (* a link of the recursive D-net *)
        destruct Hp as [Heqp | Hprestr].
        { (* [p = p'] *)
          subst p.
          destruct Hin as [Heq2 | Hrest'].
          { (* [p' = (dk', 2)] *)
            exfalso.
            assert (Hpk : fst p' < k). { apply Hfresh. left. reflexivity. }
            subst p'.
            change (dk' < k) in Hpk.
            assert (Hdk : k <= dk'). { exact (ds_k_ge rest (S idx) f a k). }
            lia. }
          { (* [In p' (ds_ctx_a rd')] *)
            destruct (ds_ctx_a_elem rest (S idx) f a k p' Hrest') as [Hpc | Hd1].
            { exfalso. apply (NoDup_cons_notin _ _ _ Hnodup). exact Hpc. }
            { exfalso.
              destruct Hd1 as [d'' Hc]. destruct Hc as [Hrange Heqd].
              assert (Hpk : fst p' < k). { apply Hfresh. left. reflexivity. }
              subst p'.
              change (d'' < k) in Hpk.
              assert (Hlo : k <= d''). { exact (proj1 Hrange). }
              lia. } } }
        { (* [In p rest] *)
          assert (Hfresh_r : forall pr, In pr rest -> fst pr < k).
          { intros pr Hpr. apply (Hfresh pr). right. exact Hpr. }
          specialize (IH Hfresh_r (NoDup_cons_nodup _ _ _ Hnodup)
                         (S idx) d p Hrest Hprestr) as Hih.
          destruct Hin as [Heq2 | Hrest'].
          { (* [p = (dk', 2)] *)
            exfalso.
            assert (Hpf : fst p < k). { apply Hfresh. right. exact Hprestr. }
            subst p.
            change (dk' < k) in Hpf.
            assert (Hdk : k <= dk'). { exact (ds_k_ge rest (S idx) f a k). }
            lia. }
          { (* [In p (ds_ctx_a rd')] *)
            apply Hih. exact Hrest'. } } }
    + (* head not shared: D-net = dn', ctx_a = [p'] ++ ctx_a' *)
      cbn [prepare_Ds_rec] in Hlink.
      rewrite Hboth in Hlink.
      cbn in Hlink.
      simpl in Hlink.
      intro Hin.
      cbn [prepare_Ds_rec] in Hin.
      rewrite Hboth in Hin.
      cbn in Hin.
      simpl in Hin.
      destruct Hp as [Heqp | Hprestr].
      { (* [p = p']: a non-shared head cannot be a D-link far end *)
        exfalso.
        subst p.
        apply (NoDup_cons_notin _ _ _ Hnodup).
        pose proof (ds_net_link_char rest (S idx) f a k (mk_link (d, 0) p') Hlink) as Hchar.
        destruct Hchar as [d2 Hinner].
        destruct Hinner as [p2 Hc].
        destruct Hc as [Hd2 Hc2]. destruct Hc2 as [Hp2 Hl2].
        destruct (mk_link_eq_cases (d, 0) p' (d2, 0) p2 Hl2) as [Hc1 | Hc2'].
        { destruct Hc1 as [_ Hpp2]. subst p'. exact Hp2. }
        { exfalso.
          pose proof (f_equal fst (proj2 Hc2')) as Hf2. simpl in Hf2.
          assert (Hpk : fst p' < k). { apply Hfresh. left. reflexivity. }
          assert (Hd2k : k <= d2). { exact (proj1 Hd2). }
          lia. } }
      { (* [In p rest] *)
        assert (Hfresh_r : forall pr, In pr rest -> fst pr < k).
        { intros pr Hpr. apply (Hfresh pr). right. exact Hpr. }
        specialize (IH Hfresh_r (NoDup_cons_nodup _ _ _ Hnodup)
                       (S idx) d p Hlink Hprestr) as Hih.
        destruct Hin as [Heq | Hrest'].
        { (* [p = p'] *)
          exfalso.
          subst p.
          apply (NoDup_cons_notin _ _ _ Hnodup).
          exact Hprestr. }
        { (* [In p (ds_ctx_a rd')] *)
          apply Hih. exact Hrest'. } }
Qed.

(** A port used by a [net_ok] net names either a present agent or a context
    port: every link end of a well-formed fragment is present-or-context. *)
Lemma net_ok_port_char (N : Net lam_agent) (ctx : list port_ref) (out : port_ref)
    (k k' : nat) (Hok : net_ok N ctx out k k') (pr : port_ref)
    (Hpu : port_used lam_agent N pr) :
  has_agent lam_agent N (fst pr) \/ In pr ctx.
Proof.
  destruct Hpu as [l Hlin].
  destruct Hlin as [Hlin Hlend].
  destruct l as [[a p] [b q]].
  destruct Hok as [Hrel _ _ _ _ _ _].
  destruct Hrel as [_ Hlinks _ _ _].
  pose proof (Hlinks a b p q Hlin) as Hlw.
  destruct Hlend as [Heq | Heq].
  { subst pr.
    destruct (lwf_a N ctx a b p q Hlw) as [Ha | Ha].
    { left. exact Ha. }
    { right. exact Ha. } }
  { subst pr.
    destruct (lwf_b N ctx a b p q Hlw) as [Hb | Hb].
    { left. exact Hb. }
    { right. exact Hb. } }
Qed.

(** Every port of [ds_ctx_f] is either an original context port or a D-agent
    output port [(d, 1)]; in the latter case the D-agent is present in the
    D-net with label [D] (arity 2), so the port is covered when joining. *)
Lemma ds_net_join_cover (ctx : list port_ref) (idx : nat) (f a : lambda) (k : nat) :
  forall pr, In pr (ds_ctx_f (prepare_Ds_rec ctx idx f a k)) ->
    In pr ctx
    \/ (exists la, agent_label lam_agent (ds_net (prepare_Ds_rec ctx idx f a k)) (fst pr) = Some la
               /\ snd pr <= lam_arity la).
Proof.
  intro pr.
  intro Hpr.
  destruct (ds_ctx_f_elem ctx idx f a k pr Hpr) as [Hc | Hd].
  { left. exact Hc. }
  { destruct Hd as [d Hc].
    destruct Hc as [Hd Hpr'].
    subst pr.
    right.
    exists D.
    split.
    { exact (ds_D_label ctx idx f a k d Hd). }
    { simpl. lia. } }
Qed.

(** No port used by the D-net is used by a net whose agents lie at or above
    [ds_k] and whose context is [ds_ctx_f]: the D-net's D-input ports [(d, 0)]
    and its shared context ports are absent from such a net. *)
Lemma ds_net_ports_disjoint (ctx : list port_ref) (idx : nat) (f a : lambda) (k : nat)
    (Hfresh : forall pr, In pr ctx -> fst pr < k)
    (Hnodup : NoDup ctx)
    (N2 : Net lam_agent) (out : port_ref) (k'' : nat)
    (H2 : net_ok N2 (ds_ctx_f (prepare_Ds_rec ctx idx f a k)) out
             (ds_k (prepare_Ds_rec ctx idx f a k)) k'') :
  forall pr, port_used lam_agent (ds_net (prepare_Ds_rec ctx idx f a k)) pr
             -> ~ port_used lam_agent N2 pr.
Proof.
  intro pr.
  intro Hpu.
  intro Hpu2.
  exfalso.
  destruct Hpu as [l Hlin].
  destruct Hlin as [Hlin Hlend].
  pose proof (ds_net_link_char ctx idx f a k l Hlin) as Hchar.
  destruct Hchar as [d Hinner].
  destruct Hinner as [p Hc].
  destruct Hc as [Hd Hc2].
  destruct Hc2 as [Hp Hl].
  rewrite Hl in Hlin.
  rewrite Hl in Hlend.
  apply (mk_link_end_cases (d, 0) p pr) in Hlend.
  destruct Hlend as [Heq1 | Heq2].
  { (* [pr = (d, 0)] *)
    subst pr.
    pose proof (net_ok_port_char N2 (ds_ctx_f (prepare_Ds_rec ctx idx f a k)) out
                     (ds_k (prepare_Ds_rec ctx idx f a k)) k'' H2 (d, 0) Hpu2) as Hch.
    destruct Hch as [Ha | Hc].
    { (* [d] is a D-agent, below [ds_k], not an agent of [N2] *)
      destruct H2 as [_ _ _ Hids _ _ _].
      pose proof (Hids d Ha) as Hidsd.
      destruct Hidsd as [Hlo Hhi].
      destruct Hd as [Hdlo Hdhi].
      lia. }
    { (* [(d, 0)] is not a context port of [N2] *)
      destruct (ds_ctx_f_elem ctx idx f a k (d, 0) Hc) as [Hpc | Hd1].
      { (* [In (d, 0) ctx]: but context ports have agent id [< k] *)
        assert (Hfk : d < k). { apply (Hfresh (d, 0)). exact Hpc. }
        destruct Hd as [Hdlo _].
        lia. }
      { (* [(d, 0) = (d', 1)]: port 0 <> 1 *)
        destruct Hd1 as [d' Hc'].
        destruct Hc' as [Hd' Heq].
        pose proof (f_equal snd Heq) as Hs. simpl in Hs. discriminate Hs. } } }
  { (* [pr = p]: a shared context port *)
    subst pr.
    pose proof (net_ok_port_char N2 (ds_ctx_f (prepare_Ds_rec ctx idx f a k)) out
                     (ds_k (prepare_Ds_rec ctx idx f a k)) k'' H2 p Hpu2) as Hch.
    destruct Hch as [Ha | Hc].
    { (* [fst p < k <= ds_k], not an agent of [N2] *)
      destruct H2 as [_ _ _ Hids _ _ _].
      pose proof (Hids (fst p) Ha) as Hidsp.
      destruct Hidsp as [Hlo Hhi].
      assert (Hfk : fst p < k). { apply (Hfresh p). exact Hp. }
      assert (Hdk : k <= ds_k (prepare_Ds_rec ctx idx f a k)).
      { exact (ds_k_ge ctx idx f a k). }
      lia. }
    { (* [p] is a D-link far end, hence not in [ds_ctx_f] *)
      apply (ds_net_link_notin_f ctx idx f a k Hfresh Hnodup d p Hlin Hp) in Hc.
      exact Hc. } }
Qed.


(**************************************************************************)
(** ** The encoding invariant *)

(** [encode_ok_thm] is the induction invariant of the encoding: for a
    well-scoped term [t] in a context [ctx] whose ports all name agents
    below [k] and are pairwise distinct, the fragment [encode_aux t ctx k]
    satisfies [net_ok] and leaves unused context ports untouched. *)
Theorem encode_ok_thm (t : lambda) (ctx : list port_ref) (k : nat)
    (Hfresh : forall pr, In pr ctx -> fst pr < k)
    (Hnodup : NoDup ctx)
    (Hrange : in_range t (length ctx)) :
  encode_ok t ctx k Hfresh Hnodup Hrange.
Proof.
  revert Hrange.
  revert Hnodup.
  revert Hfresh.
  revert k.
  revert ctx.
  induction t as [i | body IHb | tf IHtf ta IHa]; intros ctx k Hfresh Hnodup Hrange.
  - (* Ref i: empty net, output is the context port *)
    unfold encode_ok.
    change (net_ok (mkNet nil nil) ctx (nth_port ctx i) k k
            /\ (forall n, n < length ctx -> use_count (Ref i) n = 0
                 -> ~ port_used lam_agent (mkNet nil nil) (nth_port ctx n))).
    split.
    { split.
      { split.
        { cbn. apply NoDup_nil. }
        { intros a b p q Hin. inversion Hin. }
        { intros pr l1 l2 Hl1 Hl2 Hne. inversion Hl1. }
        { intros l Hl. inversion Hl. }
        { intros l Hl. inversion Hl. } }
      { intros pr Hpr l1 l2 Hl1 Hl2 Hl1end Hl2end. inversion Hl1. }
      { intro Hpu. destruct Hpu as [l' [Hin _]]. inversion Hin. }
      { intros a' Ha'. exfalso. apply Ha'. reflexivity. }
      { lia. }
      { intros a' b' p' q' Hin Hna'. inversion Hin. }
      { intros a' b' p' q' Hin Hnb'. inversion Hin. } }
    { intros n Hn Huc Hpu. destruct Hpu as [l' [Hin _]]. inversion Hin. }
  - (* Abs body *)
    set (rb := encode_aux body ((k, 2) :: ctx) (S k)).
    assert (Hfresh' : forall pr, In pr ((k, 2) :: ctx) -> fst pr < S k).
    { intros pr Hpr.
      destruct Hpr as [Heq | Hpr'].
      { subst pr. change (S k <= S k). apply Nat.le_refl. }
      { assert (Hf : fst pr < k). { apply Hfresh. exact Hpr'. }
        change (S (fst pr) <= S k). apply (Nat.le_trans _ _ _ Hf).
        apply le_S. apply le_n. } }
    assert (Hnodup' : NoDup ((k, 2) :: ctx)).
    { apply NoDup_cons.
      { intro H. apply (Hfresh (k, 2)) in H. exact (Nat.lt_irrefl _ H). }
      { exact Hnodup. } }
    assert (Hrange' : in_range body (S (length ctx))).
    { change (in_range (Abs body) (length ctx)) in Hrange.
      cbn in Hrange. exact Hrange. }
    specialize (IHb ((k, 2) :: ctx) (S k) Hfresh' Hnodup' Hrange').
    cbn in IHb.
    destruct IHb as [HIH_net HIH_uc].
    set (net1 := add_agent (enc_net rb) k A).
    assert (Hnet1 : net_ok net1 ctx (enc_out rb) k (enc_k rb)).
    { apply (add_agent_absorb (enc_net rb) ctx (enc_out rb) k (enc_k rb) A).
      { exact HIH_net. }
      { intro Hh.
        destruct HIH_net as [_ _ _ Hids _ _ _].
        apply (Hids k) in Hh. lia. }
      { exact Hfresh. }
      { simpl. lia. } }
    set (net2 := add_link net1 (mk_link (k, 1) (enc_out rb))).
    assert (Hout_valid :
      (has_agent lam_agent (enc_net rb) (fst (enc_out rb))
       \/ In (enc_out rb) ((k, 2) :: ctx))
      /\ (forall la, agent_label lam_agent (enc_net rb) (fst (enc_out rb)) = Some la
            -> snd (enc_out rb) <= lam_arity la)).
    { exact (enc_out_valid body ((k, 2) :: ctx) (S k) Hrange'). }
    destruct Hout_valid as [Hout_pres Hout_bound].
    assert (Hnet2 : net_ok net2 ctx (k, 0) k (enc_k rb)).
    { apply (add_link_change_out net1 ctx (enc_out rb) (k, 0) k (enc_k rb)
           (k, 1) (enc_out rb)).
      { exact Hnet1. }
      { split.
        { (* lwf_a: agent [k] is present in [net1] *)
          left.
          apply (proj2 (has_agent_In lam_agent net1 k)).
          unfold net1.
          simpl.
          left. reflexivity. }
        { (* lwf_b: [enc_out rb] is present in [enc_net rb] or is a context port *)
          destruct Hout_pres as [Hpres | Hctx].
          { left.
            apply (add_agent_preserves_has (enc_net rb) k (fst (enc_out rb)) A).
            exact Hpres. }
          { destruct Hctx as [Heq | Heq].
            { (* [enc_out rb] = (k, 2): agent [k] is present in [net1] *)
              left.
              assert (Hk : k = fst (enc_out rb)).
              { exact (f_equal (fun pr : port_ref => fst pr) Heq). }
              rewrite <- Hk.
              apply (proj2 (has_agent_In lam_agent net1 k)).
              unfold net1.
              simpl.
              left. reflexivity. }
            { (* [enc_out rb] in [ctx]: the specific port is in [ctx] *)
              right.
              assert (Heta : (fst (enc_out rb), snd (enc_out rb)) = enc_out rb).
              { destruct (enc_out rb); reflexivity. }
              rewrite Heta.
              exact Heq. } } }
        { (* lwf_pa: port 1 of agent [k] (label [A], arity 2) *)
          intros la Hla.
          unfold net1 in Hla.
          rewrite add_agent_label in Hla.
          inversion Hla.
          simpl. lia. }
        { intros lb Hlb.
          destruct Hout_pres as [Hpres | Hctx].
          { assert (Hneq : Nat.eqb k (fst (enc_out rb)) = false).
            { destruct (Nat.eqb k (fst (enc_out rb))) eqn:Hb.
              { apply (proj1 (Nat.eqb_eq k (fst (enc_out rb)))) in Hb.
                rewrite <- Hb in Hpres.
                destruct HIH_net as [_ _ _ Hids _ _ _].
                apply (Hids k) in Hpres.
                lia. }
              { reflexivity. } }
            assert (Hla' : agent_label lam_agent (enc_net rb) (fst (enc_out rb)) = Some lb).
            { unfold net1 in Hlb.
              rewrite (agent_label_add_agent (enc_net rb) k (fst (enc_out rb)) A Hneq) in Hlb.
              exact Hlb. }
            exact (Hout_bound lb Hla'). }
          { (* context port: not present in [net1], so [Hlb] is vacuous *)
            destruct Hctx as [Heq | Heq].
            { (* [enc_out rb] = (k, 2): the output agent is [k], label [A] *)
              assert (Hk : k = fst (enc_out rb)).
              { exact (f_equal (fun pr : port_ref => fst pr) Heq). }
              assert (Hp : 2 = snd (enc_out rb)).
              { exact (f_equal (fun pr : port_ref => snd pr) Heq). }
              rewrite <- Hk in Hlb.
              rewrite <- Hp.
              unfold net1 in Hlb.
              rewrite add_agent_label in Hlb.
              inversion Hlb.
              simpl. lia. }
            { (* [enc_out rb] in [ctx]: use [Hout_bound] directly *)
              assert (Hneq : Nat.eqb k (fst (enc_out rb)) = false).
              { destruct (Nat.eqb k (fst (enc_out rb))) eqn:Hb.
                { apply (proj1 (Nat.eqb_eq k (fst (enc_out rb)))) in Hb.
                  assert (Hlt : fst (enc_out rb) < k).
                  { exact (Hfresh (enc_out rb) Heq). }
                  rewrite Hb in Hlt.
                  exfalso.
                  exact (Nat.lt_irrefl _ Hlt). }
                { reflexivity. } }
              unfold net1 in Hlb.
              rewrite (agent_label_add_agent (enc_net rb) k (fst (enc_out rb)) A Hneq) in Hlb.
              exact (Hout_bound lb Hlb). } } } }
      { (* Hfree: (k, 1) and [enc_out rb] are free in [net1] *)
        split.
        { intro Hpu.
          destruct Hpu as [l' Hl'].
          destruct Hl' as [Hl'in Hl'end].
          destruct l' as [[a p] [b q]].
          (* [l'] is a link of [enc_net rb] ([add_agent] preserves links) *)
          unfold net1 in Hl'in.
          simpl in Hl'in.
          simpl in Hl'end.
          destruct Hl'end as [Hl'end | Hl'end].
          { (* (a, p) = (k, 1) *)
            inversion Hl'end.
            subst a p.
            destruct HIH_net as [Hrel _ _ Hids _ _ _].
            destruct Hrel as [_ Hlinks _ _ _].
            destruct (Hlinks k b 1 q Hl'in) as [Hwa _ _ _].
            destruct Hwa as [Hh | Hc].
            { apply (Hids k) in Hh. lia. }
            { destruct Hc as [Hc | Hc].
              { inversion Hc. }
              { apply (Hfresh (k, 1)) in Hc.
                exact (Nat.lt_irrefl _ Hc). } } }
          { (* (b, q) = (k, 1) *)
            inversion Hl'end.
            subst b q.
            destruct HIH_net as [Hrel _ _ Hids _ _ _].
            destruct Hrel as [_ Hlinks _ _ _].
            destruct (Hlinks a k p 1 Hl'in) as [_ Hwb _ _].
            destruct Hwb as [Hh | Hc].
            { apply (Hids k) in Hh. lia. }
            { destruct Hc as [Hc | Hc].
              { inversion Hc. }
              { apply (Hfresh (k, 1)) in Hc.
                exact (Nat.lt_irrefl _ Hc). } } } }
        { intro Hpu.
          destruct HIH_net as [_ _ Hnpu _ _ _ _].
          apply Hnpu.
          unfold net1 in Hpu.
          simpl in Hpu.
          exact Hpu. } }
      { (* Hdiff: (k, 1) <> [enc_out rb] *)
        intro Heq.
        destruct (enc_out rb) as [a p].
        inversion Heq.
        subst a p.
        destruct Hout_pres as [Hpres | Hctx].
        { exfalso.
          destruct HIH_net as [_ _ _ Hids _ _ _].
          apply (Hids k) in Hpres.
          lia. }
        { destruct Hctx as [Hctx | Hctx].
          { inversion Hctx. }
          { apply (Hfresh (k, 1)) in Hctx.
            exact (Nat.lt_irrefl _ Hctx). } } }
      { (* Hout': (k, 0) is not an end of the new link *)
        intro Htouch.
        unfold link_end in Htouch.
        destruct Htouch as [Ht | Ht].
        { (* fst (mk_link (k, 1) (enc_out rb)) = (k, 0) *)
          unfold mk_link in Ht.
          destruct (PortRefOrder.leb (k, 1) (enc_out rb)) eqn:Hord.
          { simpl in Ht. inversion Ht. }
          { simpl in Ht.
            destruct (enc_out rb) as [a p].
            inversion Ht.
            subst a p.
            destruct Hout_pres as [Hpres | Hctx].
            { exfalso.
              destruct HIH_net as [_ _ _ Hids _ _ _].
              apply (Hids k) in Hpres.
              lia. }
            { destruct Hctx as [Hctx | Hctx].
              { inversion Hctx. }
              { apply (Hfresh (k, 0)) in Hctx.
                exact (Nat.lt_irrefl _ Hctx). } } } }
        { (* snd (mk_link (k, 1) (enc_out rb)) = (k, 0) *)
          unfold mk_link in Ht.
          destruct (PortRefOrder.leb (k, 1) (enc_out rb)) eqn:Hord.
          { simpl in Ht.
            destruct (enc_out rb) as [a p].
            inversion Ht.
            subst a p.
            destruct Hout_pres as [Hpres | Hctx].
            { exfalso.
              destruct HIH_net as [_ _ _ Hids _ _ _].
              apply (Hids k) in Hpres.
              lia. }
            { destruct Hctx as [Hctx | Hctx].
              { inversion Hctx. }
              { apply (Hfresh (k, 0)) in Hctx.
                exact (Nat.lt_irrefl _ Hctx). } } }
          { simpl in Ht. inversion Ht. } } }
      { (* Hout'_free: (k, 0) is free in [net1] *)
        intro Hpu.
        destruct Hpu as [l' Hl'].
        destruct Hl' as [Hl'in Hl'end].
        destruct l' as [[a p] [b q]].
        unfold net1 in Hl'in.
        simpl in Hl'in.
        simpl in Hl'end.
        destruct Hl'end as [Hl'end | Hl'end].
        { inversion Hl'end.
          subst a p.
          destruct HIH_net as [Hrel _ _ Hids _ _ _].
          destruct Hrel as [_ Hlinks _ _ _].
          destruct (Hlinks k b 0 q Hl'in) as [Hwa _ _ _].
          destruct Hwa as [Hh | Hc].
          { apply (Hids k) in Hh. lia. }
          { destruct Hc as [Hc | Hc].
            { inversion Hc. }
            { apply (Hfresh (k, 0)) in Hc.
              exact (Nat.lt_irrefl _ Hc). } } }
        { inversion Hl'end.
          subst b q.
          destruct HIH_net as [Hrel _ _ Hids _ _ _].
          destruct Hrel as [_ Hlinks _ _ _].
          destruct (Hlinks a k p 0 Hl'in) as [_ Hwb _ _].
          destruct Hwb as [Hh | Hc].
          { apply (Hids k) in Hh. lia. }
          { destruct Hc as [Hc | Hc].
            { inversion Hc. }
            { apply (Hfresh (k, 0)) in Hc.
              exact (Nat.lt_irrefl _ Hc). } } } } }
    destruct (Nat.eqb (use_count body 0) 0) eqn:Huc.
    { (* E branch *)
      set (net3 := add_agent net2 (enc_k rb) E).
      set (net4 := add_link net3 (mk_link (k, 2) ((enc_k rb), 0))).
      assert (Hnet3 : net_ok net3 ctx (k, 0) k (S (enc_k rb))).
      { apply (add_agent_above net2 ctx (k, 0) k (enc_k rb) (enc_k rb) E).
        { exact Hnet2. }
        { destruct Hnet2 as [_ _ _ _ Hkle _ _]. exact Hkle. }
        { intro Hh.
          destruct Hnet2 as [_ _ _ Hids _ _ _].
          apply (Hids (enc_k rb)) in Hh. lia. }
        { intro Hhc.
          destruct Hhc as [q Hq].
          assert (Hf : enc_k rb < k). { apply (Hfresh (enc_k rb, q)). exact Hq. }
          destruct Hnet2 as [_ _ _ _ Hkle _ _].
          lia. }
        { exact (Nat.le_refl (enc_k rb)). } }
      assert (Hnet4 : net_ok net4 ctx (k, 0) k (S (enc_k rb))).
      { (* [net4] adds the canonical link; [add_link_net_ok] states its
           conclusion with the raw pair, so bridge the two orientations.
           Since [S k <= enc_k rb], [(k, 2)] precedes [(enc_k rb), 0] in
           [PortRefOrder], so the canonical orientation is the raw one. *)
        assert (Hnet4raw : net_ok (add_link net3 ((k, 2), ((enc_k rb), 0)))
               ctx (k, 0) k (S (enc_k rb))).
        { apply (add_link_net_ok net3 ctx (k, 0) k (S (enc_k rb))
               (k, 2) ((enc_k rb), 0)).
          { exact Hnet3. }
          { split.
            { (* lwf_a: agent [k] is present in [net3] *)
              left.
              apply (proj2 (has_agent_In lam_agent net3 k)).
              unfold net3, net2, net1.
              simpl.
              right. left. reflexivity. }
            { (* lwf_b: agent [enc_k rb] is present in [net3] *)
              left.
              apply (proj2 (has_agent_In lam_agent net3 (enc_k rb))).
              unfold net3, net2, net1.
              simpl.
              left. reflexivity. }
            { (* lwf_pa: port 2 of agent [k] (label [A], arity 2) *)
              intros la Hla.
              assert (Hneq : Nat.eqb k (enc_k rb) = false).
              { destruct (Nat.eqb k (enc_k rb)) eqn:Hb.
                { apply (proj1 (Nat.eqb_eq k (enc_k rb))) in Hb.
                  assert (Hge : S k <= enc_k rb).
                  { exact (enc_k_ge body ((k, 2) :: ctx) (S k)). }
                  rewrite Hb in Hge.
                  lia. }
                { reflexivity. } }
              change (agent_label lam_agent (add_agent net2 (enc_k rb) E) k
                     = Some la) in Hla.
              rewrite (add_agent_other_label net2 k (enc_k rb) E Hneq) in Hla.
              change (agent_label lam_agent
                     (add_link net1 (mk_link (k, 1) (enc_out rb))) k
                     = Some la) in Hla.
              rewrite add_link_agent_label in Hla.
              change (agent_label lam_agent (add_agent (enc_net rb) k A) k
                     = Some la) in Hla.
              rewrite add_agent_label in Hla.
              inversion Hla.
              simpl. lia. }
            { (* lwf_pb: port 0 of agent [enc_k rb] (label [E], arity 0) *)
              intros lb Hlb.
              change (agent_label lam_agent (add_agent net2 (enc_k rb) E)
                     (enc_k rb) = Some lb) in Hlb.
              rewrite add_agent_label in Hlb.
              inversion Hlb.
              simpl. lia. } }
          { split.
            { (* (k, 2) is free in [net3]: its links are the new link
                 (k, 1) - (enc_out rb) followed by the links of [enc_net rb] *)
              intro Hpu.
              destruct Hpu as [l' Hl'].
              destruct Hl' as [Hl'in Hl'end].
              assert (Huc0 : use_count body 0 = 0).
              { exact (proj1 (Nat.eqb_eq (use_count body 0) 0) Huc). }
              (* [enc_out rb] is not the fresh port [(k, 2)]: as an agent
                 port its agent id is [>= S k]; as a context port it is
                 [(k, 2)] only when [body] is [Ref 0], which contradicts
                 [use_count body 0 = 0]. *)
              assert (Hout_neq : enc_out rb <> (k, 2)).
              { intro Heq.
                destruct body as [n | b2 | f2 a2].
                { (* body = Ref n: [enc_out rb] = [nth_port ((k, 2) :: ctx) n] *)
                  change (nth_port ((k, 2) :: ctx) n = (k, 2)) in Heq.
                  destruct n as [ | n'].
                  { (* n = 0: [body] uses variable 0 *)
                    exfalso.
                    change (use_count (Ref 0) 0 = 0) in Huc0.
                    simpl in Huc0.
                    discriminate Huc0. }
                  { (* n = S n': the port is [nth_port ctx n'], an older
                       context port with agent id [< k] *)
                    rewrite nth_port_consS in Heq.
                    assert (Hlen : n' < length ctx).
                    { cbn in Hrange'. lia. }
                    set (Hnin := nth_port_In ctx n' Hlen).
                    rewrite Heq in Hnin.
                    apply (Hfresh (k, 2)) in Hnin.
                    exact (Nat.lt_irrefl _ Hnin). } }
                { (* body = Abs b2: [enc_out rb] = [(S k, 0)] in both
                     branches of the [E]-insertion [if]; [(S k, 0)] <>
                     [(k, 2)] on the first component *)
                  unfold rb in Heq.
                  rewrite (enc_out_Abs b2 ((k, 2) :: ctx) (S k)) in Heq.
                  inversion Heq. }
                { (* body = App f2 a2: [enc_out rb] = [(enc_k ra, 1)];
                     [(enc_k ra, 1)] <> [(k, 2)] on the second component *)
                  set (rd := prepare_Ds_rec ((k, 2) :: ctx) 0 f2 a2 (S k)).
                  set (rf := encode_aux f2 (ds_ctx_f rd) (ds_k rd)).
                  set (ra := encode_aux a2 (ds_ctx_a rd) (enc_k rf)).
                  change ((enc_k ra, 1) = (k, 2)) in Heq.
                  inversion Heq. } }
              assert (Hnotin : ~ port_used lam_agent (enc_net rb) (k, 2)).
              { apply (HIH_uc 0).
                { simpl. lia. }
                { exact Huc0. } }
              cbn in Hl'in.
              destruct Hl'in as [Hl'eq | Hl'in'].
              { (* l' = mk_link (k, 1) (enc_out rb) *)
                exfalso.
                subst l'.
                unfold mk_link in Hl'end.
                destruct (PortRefOrder.leb (k, 1) (enc_out rb)) eqn:Hord.
                { cbn in Hl'end.
                  destruct Hl'end as [Heq1 | Heq2].
                  { inversion Heq1. }
                  { apply Hout_neq. exact Heq2. } }
                { cbn in Hl'end.
                  destruct Hl'end as [Heq1 | Heq2].
                  { apply Hout_neq. exact Heq1. }
                  { inversion Heq2. } } }
              { (* l' in the links of [enc_net rb] *)
                exfalso.
                apply Hnotin.
                exists l'.
                split.
                { exact Hl'in'. }
                { exact Hl'end. } } }
            { (* (enc_k rb, 0) is free in [net3]: agent [enc_k rb] is fresh
                 (its id is the exclusive upper bound of the ids of
                 [enc_net rb], and it enters the net only as [E] in [net3]) *)
              intro Hpu.
              destruct Hpu as [l' Hl'].
              destruct Hl' as [Hl'in Hl'end].
              cbn in Hl'in.
              destruct Hl'in as [Hl'eq | Hl'in'].
              { (* l' = mk_link (k, 1) (enc_out rb) *)
                exfalso.
                subst l'.
                unfold mk_link in Hl'end.
                destruct (PortRefOrder.leb (k, 1) (enc_out rb)) eqn:Hord.
                { cbn in Hl'end.
                  destruct Hl'end as [Heq1 | Heq2].
                  { (* (k, 1) = (enc_k rb, 0): impossible, 1 <> 0 *)
                    inversion Heq1. }
                  { (* enc_out rb = (enc_k rb, 0) *)
                    destruct (enc_out rb) as [a p].
                    change ((a, p) = ((enc_k rb), 0)) in Heq2.
                    pose proof (f_equal (fun x => fst x) Heq2) as Ha.
                    simpl in Ha.
                    subst a.
                    destruct Hout_pres as [Hpres | Hctx].
                    { destruct HIH_net as [_ _ _ Hids _ _ _].
                      apply (Hids (enc_k rb)) in Hpres.
                      destruct Hpres as [_ Hlt].
                      change (enc_k rb < enc_k rb) in Hlt.
                      exact (Nat.lt_irrefl _ Hlt). }
                    { destruct Hctx as [Hc | Hc].
                      { (* enc_out rb = (k, 2) *)
                        pose proof (f_equal (fun x => fst x) Hc) as Hk.
                        simpl in Hk.
                        assert (Hge : S k <= enc_k rb).
                        { exact (enc_k_ge body ((k, 2) :: ctx) (S k)). }
                        rewrite Hk in Hge.
                        lia. }
                      { apply (Hfresh (enc_k rb, p)) in Hc.
                        simpl in Hc.
                        assert (Hge : S k <= enc_k rb).
                        { exact (enc_k_ge body ((k, 2) :: ctx) (S k)). }
                        lia. } } } }
                { cbn in Hl'end.
                  destruct Hl'end as [Heq1 | Heq2].
                  { (* enc_out rb = (enc_k rb, 0) *)
                    destruct (enc_out rb) as [a p].
                    change ((a, p) = ((enc_k rb), 0)) in Heq1.
                    pose proof (f_equal (fun x => fst x) Heq1) as Ha.
                    simpl in Ha.
                    subst a.
                    destruct Hout_pres as [Hpres | Hctx].
                    { destruct HIH_net as [_ _ _ Hids _ _ _].
                      apply (Hids (enc_k rb)) in Hpres.
                      destruct Hpres as [_ Hlt].
                      change (enc_k rb < enc_k rb) in Hlt.
                      exact (Nat.lt_irrefl _ Hlt). }
                    { destruct Hctx as [Hc | Hc].
                      { (* enc_out rb = (k, 2) *)
                        pose proof (f_equal (fun x => fst x) Hc) as Hk.
                        simpl in Hk.
                        assert (Hge : S k <= enc_k rb).
                        { exact (enc_k_ge body ((k, 2) :: ctx) (S k)). }
                        rewrite Hk in Hge.
                        lia. }
                      { apply (Hfresh (enc_k rb, p)) in Hc.
                        simpl in Hc.
                        assert (Hge : S k <= enc_k rb).
                        { exact (enc_k_ge body ((k, 2) :: ctx) (S k)). }
                        lia. } } }
                  { (* (k, 1) = (enc_k rb, 0): impossible, 1 <> 0 *)
                    inversion Heq2. } } }
              { (* l' in the links of [enc_net rb] *)
                exfalso.
                destruct l' as [[a p] [b q]].
                cbn in Hl'end.
                destruct Hl'end as [Heqa | Heqb].
                { (* (a, p) = (enc_k rb, 0) *)
                  pose proof (f_equal (fun x => fst x) Heqa) as Ha.
                  simpl in Ha.
                  subst a.
                  destruct HIH_net as [Hrel _ _ Hids _ _ _].
                  destruct Hrel as [_ Hlinks _ _ _].
                  destruct (Hlinks (enc_k rb) b p q Hl'in') as [Hwa _ _ _].
                  destruct Hwa as [Hh | Hc].
                  { apply (Hids (enc_k rb)) in Hh.
                    destruct Hh as [_ Hlt].
                    change (enc_k rb < enc_k rb) in Hlt.
                    exact (Nat.lt_irrefl _ Hlt). }
                  { destruct Hc as [Hc | Hc].
                    { (* (enc_k rb, p) = (k, 2) *)
                      pose proof (f_equal (fun x => fst x) Hc) as Hk.
                      simpl in Hk.
                      assert (Hge : S k <= enc_k rb).
                      { exact (enc_k_ge body ((k, 2) :: ctx) (S k)). }
                      rewrite Hk in Hge.
                      lia. }
                    { apply (Hfresh (enc_k rb, p)) in Hc.
                      simpl in Hc.
                      assert (Hge : S k <= enc_k rb).
                      { exact (enc_k_ge body ((k, 2) :: ctx) (S k)). }
                      lia. } } }
                { (* (b, q) = (enc_k rb, 0) *)
                  pose proof (f_equal (fun x => fst x) Heqb) as Hb.
                  simpl in Hb.
                  subst b.
                  destruct HIH_net as [Hrel _ _ Hids _ _ _].
                  destruct Hrel as [_ Hlinks _ _ _].
                  destruct (Hlinks a (enc_k rb) p q Hl'in') as [_ Hwb _ _].
                  destruct Hwb as [Hh | Hc].
                  { apply (Hids (enc_k rb)) in Hh.
                    destruct Hh as [_ Hlt].
                    change (enc_k rb < enc_k rb) in Hlt.
                    exact (Nat.lt_irrefl _ Hlt). }
                  { destruct Hc as [Hc | Hc].
                    { (* (enc_k rb, q) = (k, 2) *)
                      pose proof (f_equal (fun x => fst x) Hc) as Hk.
                      simpl in Hk.
                      assert (Hge : S k <= enc_k rb).
                      { exact (enc_k_ge body ((k, 2) :: ctx) (S k)). }
                      rewrite Hk in Hge.
                      lia. }
                    { apply (Hfresh (enc_k rb, q)) in Hc.
                      simpl in Hc.
                      assert (Hge : S k <= enc_k rb).
                      { exact (enc_k_ge body ((k, 2) :: ctx) (S k)). }
                      lia. } } } } } }
          { (* Hcanon: [(k, 2), (enc_k rb, 0)] is already canonical, since
               [S k <= enc_k rb] *)
            assert (Htrue : PortRefOrder.leb (k, 2) ((enc_k rb), 0) = true).
            { apply (proj2 (PortRefOrder.leb_rel k 2 (enc_k rb) 0)).
              left.
              assert (Hge : S k <= enc_k rb).
              { exact (enc_k_ge body ((k, 2) :: ctx) (S k)). }
              lia. }
            unfold mk_link.
            rewrite Htrue.
            simpl.
            reflexivity. }
          { intro Heq.
            change ((k, 2) = ((enc_k rb), 0)) in Heq.
            pose proof (f_equal (fun x => fst x) Heq) as Hk.
            simpl in Hk.
            assert (Hge : S k <= enc_k rb).
            { exact (enc_k_ge body ((k, 2) :: ctx) (S k)). }
            rewrite Hk in Hge.
            lia. }
          { intro Htouch.
            destruct Htouch as [Ht | Ht].
            { change ((k, 2) = (k, 0)) in Ht. inversion Ht. }
            { change (((enc_k rb), 0) = (k, 0)) in Ht.
              pose proof (f_equal (fun x => fst x) Ht) as Hk.
              simpl in Hk.
              assert (Hge : S k <= enc_k rb).
              { exact (enc_k_ge body ((k, 2) :: ctx) (S k)). }
              rewrite Hk in Hge.
              lia. } } }
        assert (Heq : net4 = add_link net3 ((k, 2), ((enc_k rb), 0))).
        { unfold net4, mk_link.
          assert (Htrue : PortRefOrder.leb (k, 2) ((enc_k rb), 0) = true).
          { apply (proj2 (PortRefOrder.leb_rel k 2 (enc_k rb) 0)).
            left.
            assert (Hge : S k <= enc_k rb).
            { exact (enc_k_ge body ((k, 2) :: ctx) (S k)). }
            lia. }
          rewrite Htrue.
          simpl.
          reflexivity. }
        rewrite <- Heq in Hnet4raw.
        exact Hnet4raw. }
      split.
      { (* the goal's [encode_aux] is stuck on the [E]-insertion [if];
           [Huc] selects the [E] branch, which is exactly [net4] *)
        simpl.
        rewrite Huc.
        simpl.
        exact Hnet4. }
      { intros n Hn Huc'.
        change (use_count (Abs body) n = 0) in Huc'.
        change (use_count body (S n) = 0) in Huc'.
        (* Reduce the goal's stuck [encode_aux] using [Huc] *)
        simpl.
        rewrite Huc.
        simpl.
        intro Hl'.
        destruct Hl' as [l' Hl'].
        destruct Hl' as [Hl'in Hl'end].
        (* [simpl] unfolded the let-bound nets; [cbn] reduces the
           [nt_links (add_link ...)] chain to a cons-list *)
        cbn in Hl'in.
        destruct Hl'in as [Hl'eq | Hl'in'].
        { (* l' = mk_link (k, 2) (enc_k rb, 0) *)
          subst l'.
          apply mk_link_end_cases in Hl'end.
          destruct Hl'end as [Heq1 | Heq2].
          { (* nth_port ctx n = (k, 2) *)
            exfalso.
            assert (Hin0 : In (nth_port ctx n) ctx).
            { apply nth_port_In. exact Hn. }
            rewrite Heq1 in Hin0.
            apply (Hfresh (k, 2)) in Hin0.
            exact (Nat.lt_irrefl _ Hin0). }
          { (* nth_port ctx n = (enc_k rb, 0) *)
            exfalso.
            assert (Hin0 : In (nth_port ctx n) ctx).
            { apply nth_port_In. exact Hn. }
            rewrite Heq2 in Hin0.
            apply (Hfresh (enc_k rb, 0)) in Hin0.
            simpl in Hin0.
            assert (Hge : S k <= enc_k rb).
            { exact (enc_k_ge body ((k, 2) :: ctx) (S k)). }
            lia. } }
        { (* l' in the remaining links *)
          destruct Hl'in' as [Hl'eq2 | Hl'in''].
          { (* l' = mk_link (k, 1) (enc_out rb) *)
            subst l'.
            apply mk_link_end_cases in Hl'end.
            destruct Hl'end as [Heq1 | Heq2].
            { (* nth_port ctx n = (k, 1) *)
              exfalso.
              assert (Hin0 : In (nth_port ctx n) ctx).
              { apply nth_port_In. exact Hn. }
              rewrite Heq1 in Hin0.
              apply (Hfresh (k, 1)) in Hin0.
              exact (Nat.lt_irrefl _ Hin0). }
            { (* nth_port ctx n = enc_out rb *)
              assert (Hin0 : In (nth_port ctx n) ctx).
              { apply nth_port_In. exact Hn. }
              rewrite Heq2 in Hin0.
              apply (Hfresh (enc_out rb)) in Hin0.
              simpl in Hin0.
              (* Hin0 : fst (enc_out rb) < k *)
              destruct Hout_pres as [Hpres | Hctx].
              { (* enc_out rb is an agent in enc_net rb *)
                exfalso.
                destruct HIH_net as [Hrel _ _ Hids _ _ _].
                assert (Hge : S k <= fst (enc_out rb)).
                { exact (proj1 (Hids (fst (enc_out rb)) Hpres)). }
                lia. }
              { (* enc_out rb is a context port in ((k,2) :: ctx) *)
                destruct Hctx as [Heq3 | Hctx'].
                { (* enc_out rb = (k, 2) *)
                  exfalso.
                  rewrite <- Heq3 in Hin0.
                  simpl in Hin0.
                  exact (Nat.lt_irrefl _ Hin0). }
                { (* In (enc_out rb) ctx *)
                  destruct body as [m | b2 | f2 a2].
                  { (* body = Ref m *)
                    exfalso.
                    rewrite (enc_out_Ref m ((k, 2) :: ctx) (S k)) in Heq2.
                    destruct m as [|m'].
                    { (* m = 0: enc_out rb = (k, 2) *)
                      simpl in Heq2.
                      assert (Hin1 : In (nth_port ctx n) ctx).
                      { apply nth_port_In. exact Hn. }
                      rewrite Heq2 in Hin1.
                      apply (Hfresh (k, 2)) in Hin1.
                      exact (Nat.lt_irrefl _ Hin1). }
                    { (* m = S m' *)
                      simpl in Heq2.
                      assert (Hlen : m' < length ctx).
                      { cbn in Hrange'. lia. }
                      assert (Hmn : m' = n).
                      { apply (nth_port_inj ctx Hnodup m' n Hlen Hn).
                        symmetry. exact Heq2. }
                      rewrite Hmn in Huc'.
                      cbn in Huc'.
                      rewrite (nat_eqb_refl n) in Huc'.
                      simpl in Huc'.
                      discriminate Huc'. } }
                  { (* body = Abs b2 *)
                    exfalso.
                    assert (Hout : enc_out rb = (S k, 0)).
                    { unfold rb.
                      exact (enc_out_Abs b2 ((k, 2) :: ctx) (S k)). }
                    rewrite Hout in Hin0.
                    simpl in Hin0.
                    lia. }
                  { (* body = App f2 a2 *)
                    exfalso.
                    assert (Hge : S k <= fst (enc_out rb)).
                    { unfold rb.
                      exact (enc_out_App_fst_ge f2 a2 ((k, 2) :: ctx) (S k)). }
                    lia. } } } }
          }
          { (* l' in the links of [enc_net rb] *)
            apply (HIH_uc (S n)).
            { simpl. lia. }
            { exact Huc'. }
            exists l'.
            split.
            { exact Hl'in''. }
            { rewrite <- (nth_port_consS (k, 2) ctx n) in Hl'end.
              exact Hl'end. } }
        }
      } }
    { (* no-E branch *)
      split.
      { (* the goal's [encode_aux] is stuck on the [E]-insertion [if];
           [Huc] selects the no-[E] branch, which is exactly [net2] *)
        simpl.
        rewrite Huc.
        simpl.
        exact Hnet2. }
      { intros n Hn Huc'.
        change (use_count (Abs body) n = 0) in Huc'.
        change (use_count body (S n) = 0) in Huc'.
        (* Reduce the goal's stuck [encode_aux] using [Huc] *)
        simpl.
        rewrite Huc.
        simpl.
        intro Hl'.
        destruct Hl' as [l' Hl'].
        destruct Hl' as [Hl'in Hl'end].
        (* [simpl] unfolded the let-bound nets; [cbn] reduces the
           [nt_links (add_link ...)] chain to a cons-list *)
        cbn in Hl'in.
        destruct Hl'in as [Hl'eq | Hl'in'].
        { (* l' = mk_link (k, 1) (enc_out rb) *)
          subst l'.
          apply mk_link_end_cases in Hl'end.
          destruct Hl'end as [Heq1 | Heq2].
          { (* nth_port ctx n = (k, 1) *)
            exfalso.
            assert (Hin0 : In (nth_port ctx n) ctx).
            { apply nth_port_In. exact Hn. }
            rewrite Heq1 in Hin0.
            apply (Hfresh (k, 1)) in Hin0.
            exact (Nat.lt_irrefl _ Hin0). }
          { (* nth_port ctx n = enc_out rb *)
            assert (Hin0 : In (nth_port ctx n) ctx).
            { apply nth_port_In. exact Hn. }
            rewrite Heq2 in Hin0.
            apply (Hfresh (enc_out rb)) in Hin0.
            simpl in Hin0.
            (* Hin0 : fst (enc_out rb) < k *)
            destruct Hout_pres as [Hpres | Hctx].
            { (* enc_out rb is an agent in enc_net rb *)
              exfalso.
              destruct HIH_net as [Hrel _ _ Hids _ _ _].
              assert (Hge : S k <= fst (enc_out rb)).
              { exact (proj1 (Hids (fst (enc_out rb)) Hpres)). }
              lia. }
            { (* enc_out rb is a context port in ((k,2) :: ctx) *)
              destruct Hctx as [Heq3 | Hctx'].
              { (* enc_out rb = (k, 2) *)
                exfalso.
                rewrite <- Heq3 in Hin0.
                simpl in Hin0.
                exact (Nat.lt_irrefl _ Hin0). }
              { (* In (enc_out rb) ctx *)
                destruct body as [m | b2 | f2 a2].
                { (* body = Ref m *)
                  exfalso.
                  rewrite (enc_out_Ref m ((k, 2) :: ctx) (S k)) in Heq2.
                  destruct m as [|m'].
                  { (* m = 0: enc_out rb = (k, 2) *)
                    simpl in Heq2.
                    assert (Hin1 : In (nth_port ctx n) ctx).
                    { apply nth_port_In. exact Hn. }
                    rewrite Heq2 in Hin1.
                    apply (Hfresh (k, 2)) in Hin1.
                    exact (Nat.lt_irrefl _ Hin1). }
                  { (* m = S m' *)
                    simpl in Heq2.
                    assert (Hlen : m' < length ctx).
                    { cbn in Hrange'. lia. }
                    assert (Hmn : m' = n).
                    { apply (nth_port_inj ctx Hnodup m' n Hlen Hn).
                      symmetry. exact Heq2. }
                    rewrite Hmn in Huc'.
                    cbn in Huc'.
                    rewrite (nat_eqb_refl n) in Huc'.
                    simpl in Huc'.
                    discriminate Huc'. } }
                { (* body = Abs b2 *)
                  exfalso.
                  assert (Hout : enc_out rb = (S k, 0)).
                  { unfold rb.
                    exact (enc_out_Abs b2 ((k, 2) :: ctx) (S k)). }
                  rewrite Hout in Hin0.
                  simpl in Hin0.
                  lia. }
                { (* body = App f2 a2 *)
                  exfalso.
                  assert (Hge : S k <= fst (enc_out rb)).
                  { unfold rb.
                    exact (enc_out_App_fst_ge f2 a2 ((k, 2) :: ctx) (S k)). }
                  lia. } } } }
        }
        { (* l' in the links of [enc_net rb] *)
          apply (HIH_uc (S n)).
          { simpl. lia. }
          { exact Huc'. }
          exists l'.
          split.
          { exact Hl'in'. }
          { rewrite <- (nth_port_consS (k, 2) ctx n) in Hl'end.
            exact Hl'end. } } } }
  - (* App tf ta *)
    destruct Hrange as [Hrf Hra].
    set (rd := prepare_Ds_rec ctx 0 tf ta k).
    set (rf := encode_aux tf (ds_ctx_f rd) (ds_k rd)).
    set (ra := encode_aux ta (ds_ctx_a rd) (enc_k rf)).
    set (net1 := join (join (ds_net rd) (enc_net rf)) (enc_net ra)).
    set (net2 := add_agent net1 (enc_k ra) A).
    set (net3 := add_link net2 (mk_link ((enc_k ra), 0) (enc_out rf))).
    set (net4 := add_link net3 (mk_link ((enc_k ra), 2) (enc_out ra))).
    split.
    { (* net_ok net4 ctx ((enc_k ra), 1) k (S (enc_k ra)) *)
      (* Step 1: net_ok for the function encoding *)
      assert (Hlen_f : length (ds_ctx_f rd) = length ctx).
      { exact (proj1 (prepare_Ds_len ctx 0 tf ta k)). }
      assert (Hrange_f : in_range tf (length (ds_ctx_f rd))).
      { rewrite Hlen_f. exact Hrf. }
      assert (Henc_tf : encode_ok tf (ds_ctx_f rd) (ds_k rd)
                          (fun pr Hpr => ds_ctx_f_fresh ctx 0 tf ta k Hfresh pr Hpr)
                          (ds_ctx_f_nodup ctx 0 tf ta k Hfresh Hnodup)
                          Hrange_f).
      { exact (IHtf (ds_ctx_f rd) (ds_k rd)
                     (fun pr Hpr => ds_ctx_f_fresh ctx 0 tf ta k Hfresh pr Hpr)
                     (ds_ctx_f_nodup ctx 0 tf ta k Hfresh Hnodup)
                     Hrange_f). }
      destruct Henc_tf as [Hrf_net Hrf_uc].
      assert (Hids_rf : forall a, has_agent lam_agent (enc_net rf) a
                        -> ds_k rd <= a < enc_k rf).
      { exact (nok_ids (enc_net rf) (ds_ctx_f rd) (enc_out rf) (ds_k rd)
                     (enc_k rf) Hrf_net). }
      (* Step 2: net_ok for the D-net, with out = enc_out rf *)
      assert (Hfree_rd : ~ port_used lam_agent (ds_net rd) (enc_out rf)).
      {
        intro Hused.
        destruct Hused as [l Hbody].
        destruct Hbody as [Hlin Hlend].
        (* Every link in the D-net is [mk_link (d, 0) p] with [k <= d < ds_k rd]
           and [In p ctx]. Show this link cannot end at [enc_out rf]. *)
        pose proof (ds_net_link_char ctx 0 tf ta k l Hlin) as Hchar.
        destruct Hchar as [d Hinner].
        destruct Hinner as [p Hc].
        destruct Hc as [Hd Hc2].
        destruct Hc2 as [Hp Hl].
        rewrite Hl in Hlin.
        rewrite Hl in Hlend.
        apply (mk_link_end_cases (d, 0) p (enc_out rf)) in Hlend.
        destruct Hlend as [Heq1 | Heq2].
        { (* [enc_out rf = (d, 0)] *)
          destruct (proj1 (enc_out_valid tf (ds_ctx_f rd) (ds_k rd) Hrange_f)) as [Hagent | Hctx].
          { (* agent port: id >= ds_k rd, but d < ds_k rd *)
            exfalso.
            assert (Hids : ds_k rd <= fst (enc_out rf)).
            { exact (proj1 (Hids_rf (fst (enc_out rf)) Hagent)). }
            rewrite Heq1 in Hids.
            cbn in Hids.
            destruct Hd as [Hlo Hhi].
            unfold rd in Hids, Hhi.
            destruct Hids as [_ | Heq].
            { lia. }
            { subst. lia. } }
          { (* context port *)
            exfalso.
            destruct (ds_ctx_f_elem ctx 0 tf ta k (enc_out rf) Hctx) as [Hpc | Hd1].
            { (* In (enc_out rf) ctx: fst < k, but d >= k *)
              assert (Hfk : fst (enc_out rf) < k). { apply Hfresh. exact Hpc. }
              rewrite Heq1 in Hfk.
              cbn in Hfk.
              destruct Hd as [Hlo _].
              lia. }
            { (* enc_out rf = (d', 1): port 1 != 0 *)
              destruct Hd1 as [d'' Hc].
              destruct Hc as [Hrange Heq].
              rewrite Heq1 in Heq.
              pose proof (f_equal snd Heq) as Hs. simpl in Hs. discriminate Hs. } } }
        { (* [enc_out rf = p] *)
          destruct (proj1 (enc_out_valid tf (ds_ctx_f rd) (ds_k rd) Hrange_f)) as [Hagent | Hctx].
          { (* agent port: id >= ds_k rd >= k, but fst p < k *)
            exfalso.
            assert (Hids : ds_k rd <= fst (enc_out rf)).
            { exact (proj1 (Hids_rf (fst (enc_out rf)) Hagent)). }
            rewrite Heq2 in Hids.
            cbn in Hids.
            assert (Hfk : fst p < k). { apply Hfresh. exact Hp. }
            assert (Hdk : k <= ds_k rd). { exact (ds_k_ge ctx 0 tf ta k). }
            cbn in Hdk.
            lia. }
          { (* context port: p in ds_ctx_f and In p ctx, but p is a D-link far end *)
            exfalso.
            assert (Hctxp : In p (ds_ctx_f rd)).
            { rewrite <- Heq2. exact Hctx. }
            apply (ds_net_link_notin_f ctx 0 tf ta k Hfresh Hnodup d p Hlin Hp) in Hctxp.
            exact Hctxp. } }
      }
      assert (Hrd : net_ok (ds_net rd) ctx (enc_out rf) k (ds_k rd)).
      { exact (ds_net_ok ctx 0 tf ta k Hfresh Hnodup (enc_out rf) Hfree_rd). }
      (* Step 3: join D-net and function encoding *)
      assert (Hjoin1 : net_ok (join (ds_net rd) (enc_net rf)) ctx (enc_out rf) k (enc_k rf)).
      { apply (join_net_ok_contig (ds_net rd) (enc_net rf) ctx (ds_ctx_f rd)
                     (enc_out rf) k (ds_k rd) (enc_k rf)).
        { exact Hrd. }
        { exact Hrf_net. }
        { exact (ds_k_ge ctx 0 tf ta k). }
        { exact Hfresh. }
        { exact (ds_net_join_cover ctx 0 tf ta k). }
        { exact (nok_ctxport (enc_net rf) (ds_ctx_f rd) (enc_out rf) (ds_k rd) (enc_k rf) Hrf_net). }
        { exact (nok_ctxport' (enc_net rf) (ds_ctx_f rd) (enc_out rf) (ds_k rd) (enc_k rf) Hrf_net). }
        { exact (ds_net_ports_disjoint ctx 0 tf ta k Hfresh Hnodup (enc_net rf) (enc_out rf) (enc_k rf) Hrf_net). } }
      (* Step 4: net_ok for the argument encoding *)
      assert (Hlen_a : length (ds_ctx_a rd) = length ctx).
      { exact (proj2 (prepare_Ds_len ctx 0 tf ta k)). }
      assert (Hrange_a : in_range ta (length (ds_ctx_a rd))).
      { rewrite Hlen_a. exact Hra. }
      assert (Hdk_le_enc_k_rf : ds_k rd <= enc_k rf).
      { exact (enc_k_ge tf (ds_ctx_f rd) (ds_k rd)). }
      assert (Henc_ta : encode_ok ta (ds_ctx_a rd) (enc_k rf)
                          (fun pr Hpr => Nat.lt_le_trans _ _ _ (ds_ctx_a_fresh ctx 0 tf ta k Hfresh pr Hpr) Hdk_le_enc_k_rf)
                          (ds_ctx_a_nodup ctx 0 tf ta k Hfresh Hnodup)
                          Hrange_a).
      { exact (IHa (ds_ctx_a rd) (enc_k rf)
                     (fun pr Hpr => Nat.lt_le_trans _ _ _ (ds_ctx_a_fresh ctx 0 tf ta k Hfresh pr Hpr) Hdk_le_enc_k_rf)
                     (ds_ctx_a_nodup ctx 0 tf ta k Hfresh Hnodup)
                     Hrange_a). }
      destruct Henc_ta as [Hra_net Hra_uc].
      assert (Hids_ra : forall a, has_agent lam_agent (enc_net ra) a
                        -> enc_k rf <= a < enc_k ra).
      { exact (nok_ids (enc_net ra) (ds_ctx_a rd) (enc_out ra) (enc_k rf)
                     (enc_k ra) Hra_net). }
      (* Step 5: the argument output is free in the joined D-net + function net *)
      assert (Hfree_ra : ~ port_used lam_agent (join (ds_net rd) (enc_net rf)) (enc_out ra)).
      {
        intro Hused.
        apply (port_used_join_split (ds_net rd) (enc_net rf) (enc_out ra)) in Hused.
        destruct Hused as [Hds | Hrfu].
        - (* [Hds : port_used (ds_net rd) (enc_out ra)]: a D-link ends at enc_out ra *)
          destruct Hds as [l Hbody].
          destruct Hbody as [Hlin Hlend].
          pose proof (ds_net_link_char ctx 0 tf ta k l Hlin) as Hchar.
          destruct Hchar as [d Hinner].
          destruct Hinner as [p Hc].
          destruct Hc as [Hd Hc2].
          destruct Hc2 as [Hp Hl].
          rewrite Hl in Hlin.
          rewrite Hl in Hlend.
          apply (mk_link_end_cases (d, 0) p (enc_out ra)) in Hlend.
          destruct Hlend as [Heq1 | Heq2].
          { (* [enc_out ra = (d, 0)] *)
            destruct (proj1 (enc_out_valid ta (ds_ctx_a rd) (enc_k rf) Hrange_a)) as [Hagent | Hctx].
            { (* agent port: id >= enc_k rf >= ds_k rd > d *)
              exfalso.
              assert (Hids : enc_k rf <= fst (enc_out ra) < enc_k ra).
              { exact (Hids_ra (fst (enc_out ra)) Hagent). }
              rewrite Heq1 in Hids.
              cbn in Hids.
              destruct Hids as [Hids1 _].
              destruct Hd as [Hlo Hhi].
              unfold rd in Hhi.
              assert (Hdk : ds_k rd <= enc_k rf). { exact Hdk_le_enc_k_rf. }
              unfold rf, rd in Hids1, Hdk.
              cbn in Hdk.
              lia. }
            { (* context port: (d,0) has port 0, but ds_ctx_a carries (d,2) for shared *)
              exfalso.
              destruct (ds_ctx_a_elem ctx 0 tf ta k (enc_out ra) Hctx) as [Hpc | Hd1].
              { (* In (enc_out ra) ctx: fst < k, but d >= k *)
                assert (Hfk : fst (enc_out ra) < k). { apply Hfresh. exact Hpc. }
                rewrite Heq1 in Hfk.
                cbn in Hfk.
                destruct Hd as [Hlo _].
                lia. }
              { (* enc_out ra = (d', 2): port 2 != 0 *)
                destruct Hd1 as [d'' Hc].
                destruct Hc as [Hrange Heq].
                rewrite Heq1 in Heq.
                pose proof (f_equal snd Heq) as Hs. simpl in Hs. discriminate Hs. } } }
          { (* [enc_out ra = p] *)
            destruct (proj1 (enc_out_valid ta (ds_ctx_a rd) (enc_k rf) Hrange_a)) as [Hagent | Hctx].
            { (* agent port: id >= enc_k rf >= ds_k rd >= k, but fst p < k *)
              exfalso.
              assert (Hids : enc_k rf <= fst (enc_out ra)).
              { exact (proj1 (Hids_ra (fst (enc_out ra)) Hagent)). }
              rewrite Heq2 in Hids.
              cbn in Hids.
              assert (Hfk : fst p < k). { apply Hfresh. exact Hp. }
              assert (Hdk : k <= ds_k rd). { exact (ds_k_ge ctx 0 tf ta k). }
              cbn in Hdk.
              assert (Hek : ds_k rd <= enc_k rf). { exact Hdk_le_enc_k_rf. }
              lia. }
            { (* context port: p in ds_ctx_a and In p ctx, but p is a D-link far end *)
              exfalso.
              assert (Hctxp : In p (ds_ctx_a rd)).
              { rewrite <- Heq2. exact Hctx. }
              apply (ds_net_link_notin_a ctx 0 tf ta k Hfresh Hnodup d p Hlin Hp) in Hctxp.
              exact Hctxp. } }
        - (* [Hrfu : port_used (enc_net rf) (enc_out ra)] *)
          pose proof Hrfu as Hrfu_pu.
          apply (net_ok_port_char (enc_net rf) (ds_ctx_f rd) (enc_out rf) (ds_k rd) (enc_k rf) Hrf_net) in Hrfu.
          destruct Hrfu as [Hag | Hctxf].
          { (* [has_agent (enc_net rf) (fst (enc_out ra))] *)
            destruct (proj1 (enc_out_valid ta (ds_ctx_a rd) (enc_k rf) Hrange_a)) as [Hagent | Hctx].
            { (* agent port: id in [enc_k rf, enc_k ra), but Hids_rf gives [ds_k rd, enc_k rf) *)
              exfalso.
              assert (Hids : ds_k rd <= fst (enc_out ra) < enc_k rf).
              { exact (Hids_rf (fst (enc_out ra)) Hag). }
              assert (Hids_ra2 : enc_k rf <= fst (enc_out ra) < enc_k ra).
              { exact (Hids_ra (fst (enc_out ra)) Hagent). }
              lia. }
            { (* context port: In (enc_out ra) (ds_ctx_a rd), fst < ds_k rd, but Hids_rf gives fst >= ds_k rd *)
              exfalso.
              assert (Hids : ds_k rd <= fst (enc_out ra) < enc_k rf).
              { exact (Hids_rf (fst (enc_out ra)) Hag). }
              assert (Hctxa : fst (enc_out ra) < ds_k rd).
              { destruct (ds_ctx_a_elem ctx 0 tf ta k (enc_out ra) Hctx) as [Hpc | Hd1].
                { assert (Hfk : fst (enc_out ra) < k). { apply Hfresh. exact Hpc. }
                  assert (Hdk : k <= ds_k rd). { exact (ds_k_ge ctx 0 tf ta k). }
                  lia. }
                { destruct Hd1 as [d'' Hc]. destruct Hc as [Hrange Heq].
                  rewrite Heq. cbn.
                  exact (proj2 Hrange). } }
              lia. } }
          { (* [In (enc_out ra) (ds_ctx_f rd)] *)
            destruct (proj1 (enc_out_valid ta (ds_ctx_a rd) (enc_k rf) Hrange_a)) as [Hagent | Hctx].
            { (* agent port: id >= enc_k rf >= ds_k rd, but In (enc_out ra) (ds_ctx_f rd) gives fst < ds_k rd *)
              exfalso.
              assert (Hids_ra3 : enc_k rf <= fst (enc_out ra)).
              { exact (proj1 (Hids_ra (fst (enc_out ra)) Hagent)). }
              assert (Hctxf_b : fst (enc_out ra) < ds_k rd).
              { destruct (ds_ctx_f_elem ctx 0 tf ta k (enc_out ra) Hctxf) as [Hpc | Hd1].
                { assert (Hfk : fst (enc_out ra) < k). { apply Hfresh. exact Hpc. }
                  assert (Hdk : k <= ds_k rd). { exact (ds_k_ge ctx 0 tf ta k). }
                  lia. }
                { destruct Hd1 as [d'' Hc]. destruct Hc as [Hrange Heq].
                  rewrite Heq. cbn.
                  exact (proj2 Hrange). } }
              assert (Hdk : ds_k rd <= enc_k rf). { exact Hdk_le_enc_k_rf. }
              lia. }
            { (* context port: In (enc_out ra) (ds_ctx_f rd) and In (enc_out ra) (ds_ctx_a rd) *)
              destruct (ds_ctx_f_elem ctx 0 tf ta k (enc_out ra) Hctxf) as [Hpc | Hd1].
              { (* In (enc_out ra) ctx: original context port *)
                destruct (ds_ctx_a_elem ctx 0 tf ta k (enc_out ra) Hctx) as [Hpc2 | Hd2].
                { (* In (enc_out ra) ctx in both: not-shared slot *)
                  exfalso.
                  (* Find n such that enc_out ra = nth_port (ds_ctx_f rd) n *)
                  pose proof (In_nth_port (ds_ctx_f rd) (enc_out ra) Hctxf) as Hnth.
                  destruct Hnth as [n [Hn Heqn]].
                  assert (Hlen : n < length ctx).
                  { rewrite <- (proj1 (prepare_Ds_len ctx 0 tf ta k)).
                    exact Hn. }
                  (* The slot is not shared: a shared slot would put a D-input
                     (d,1) with d >= k at position n, but enc_out ra is in ctx *)
                  assert (Hnotshared : ~ (Nat.ltb 0 (use_count tf n) = true
                                          /\ Nat.ltb 0 (use_count ta n) = true)).
                  { intro Hsh.
                    pose proof (prepare_Ds_shared ctx 0 tf ta k n Hlen Hsh) as Hsh_nth.
                    destruct Hsh_nth as [d Hc].
                    destruct Hc as [Hd Hc2].
                    destruct Hc2 as [Hpr _].
                    assert (Hpr' : enc_out ra = (d, 1)).
                    { exact (eq_trans Heqn Hpr). }
                    apply Hfresh in Hpc.
                    rewrite Hpr' in Hpc.
                    cbn in Hpc.
                    destruct Hd as [Hlo _].
                    lia. }
                  (* Not shared: nth_port (ds_ctx_f rd) n = nth_port ctx n
                     = nth_port (ds_ctx_a rd) n *)
                  pose proof (prepare_Ds_nonshared ctx 0 tf ta k n Hlen Hnotshared) as Hns_nth.
                  destruct Hns_nth as [Hnf Hna].
                  (* enc_out ra = nth_port ctx n = nth_port (ds_ctx_a rd) n *)
                  assert (Hout_a : enc_out ra = nth_port (ds_ctx_a rd) n).
                  { transitivity (nth_port ctx n).
                    { transitivity (nth_port (ds_ctx_f rd) n).
                      { exact Heqn. }
                      { exact Hnf. } }
                    { rewrite <- Hna. reflexivity. } }
                  (* enc_out ra is a context port of ds_ctx_a rd and equals
                     nth_port (ds_ctx_a rd) n, so ta = Ref n. The facts that
                     mention [ta] are saved before destructing it. *)
                  assert (Hta_ref : ta = Ref n).
                  { pose proof (ds_ctx_a_nodup ctx 0 tf ta k Hfresh Hnodup) as Hnodup_a.
                    pose proof (ds_ctx_a_elem ctx 0 tf ta k) as Helem_a.
                    pose proof (ds_k_ge ctx 0 tf ta k) as Hdk_ge.
                    assert (Hlena' : n < length (ds_ctx_a rd)).
                    { rewrite <- Hlen_a in Hlen. exact Hlen. }
                    destruct ta as [i | b | f1 f2].
                    { (* Ref i: show i = n via nth_port_inj *)
                      assert (Hi : i = n).
                      { apply (nth_port_inj (ds_ctx_a rd) Hnodup_a i n).
                        { cbn in Hrange_a. exact Hrange_a. }
                        { exact Hlena'. }
                        { assert (Hout_i : enc_out ra = nth_port (ds_ctx_a rd) i).
                          { unfold ra. exact (enc_out_Ref i (ds_ctx_a rd) (enc_k rf)). }
                          rewrite Hout_i in Hout_a.
                          exact Hout_a. } }
                      rewrite Hi. reflexivity. }
                    { exfalso.
                      (* enc_out ra = (enc_k rf, 0) = nth_port (ds_ctx_a rd) n,
                         so fst (nth_port (ds_ctx_a rd) n) = enc_k rf *)
                      unfold ra in Hout_a.
                      rewrite enc_out_Abs in Hout_a.
                      assert (Hfk : fst (nth_port (ds_ctx_a rd) n) < ds_k rd).
                      { destruct (Helem_a (nth_port (ds_ctx_a rd) n)
                           (nth_port_In (ds_ctx_a rd) n Hlena')) as [Hpcx | Hdx].
                        { assert (Hfk' : fst (nth_port ctx n) < k).
                          { apply Hfresh. exact (nth_port_In ctx n Hlen). }
                          rewrite <- Hna in Hfk'.
                          exact (Nat.lt_le_trans _ _ _ Hfk' Hdk_ge). }
                        { destruct Hdx as [d'' Hc].
                          destruct Hc as [Hrng Heqd].
                          rewrite Heqd.
                          cbn.
                          exact (proj2 Hrng). } }
                      rewrite <- Hout_a in Hfk.
                      cbn in Hfk.
                      lia. }
                    { exfalso.
                      (* enc_out ra = (enc_k ra', 1) with enc_k ra' >= enc_k rf,
                         so fst (nth_port (ds_ctx_a rd) n) >= enc_k rf *)
                      assert (Hfk : fst (nth_port (ds_ctx_a rd) n) < ds_k rd).
                      { destruct (Helem_a (nth_port (ds_ctx_a rd) n)
                           (nth_port_In (ds_ctx_a rd) n Hlena')) as [Hpcx | Hdx].
                        { assert (Hfk' : fst (nth_port ctx n) < k).
                          { apply Hfresh. exact (nth_port_In ctx n Hlen). }
                          rewrite <- Hna in Hfk'.
                          exact (Nat.lt_le_trans _ _ _ Hfk' Hdk_ge). }
                        { destruct Hdx as [d'' Hc].
                          destruct Hc as [Hrng Heqd].
                          rewrite Heqd.
                          cbn.
                          exact (proj2 Hrng). } }
                      assert (Hge : enc_k rf <= fst (enc_out ra)).
                      { exact (enc_out_App_fst_ge f1 f2 (ds_ctx_a rd) (enc_k rf)). }
                      rewrite Hout_a in Hge.
                      lia. } }
                  (* ta = Ref n, so use_count ta n = 1 > 0 *)
                  assert (Huc_ta : use_count ta n > 0).
                  { subst ta. simpl.
                    assert (Heq : Nat.eqb n n = true).
                    { apply (proj2 (Nat.eqb_eq n n)). reflexivity. }
                    rewrite Heq. lia. }
                  (* Not shared and use_count ta n > 0, so use_count tf n = 0 *)
                  assert (Huc_tf : use_count tf n = 0).
                  { assert (Hnotpos : ~ (0 < use_count tf n)).
                    { intro Hpos.
                      apply Hnotshared. split.
                      { apply (proj2 (Nat.ltb_lt 0 (use_count tf n))). exact Hpos. }
                      { apply (proj2 (Nat.ltb_lt 0 (use_count ta n))). exact Huc_ta. } }
                    lia. }
                  (* By the unused-variable property, enc_net rf does not use
                     nth_port (ds_ctx_f rd) n = enc_out ra *)
                  apply (Hrf_uc n Hn Huc_tf).
                  rewrite <- Heqn.
                  exact Hrfu_pu. }
                { (* enc_out ra = (d, 2): D-output, but In (enc_out ra) ctx gives fst < k *)
                  exfalso.
                  destruct Hd2 as [d'' Hc]. destruct Hc as [Hrange Heq].
                  assert (Hfk : fst (enc_out ra) < k). { apply Hfresh. exact Hpc. }
                  rewrite Heq in Hfk.
                  cbn in Hfk.
                  destruct Hrange as [Hlo _].
                  lia. } }
              { (* enc_out ra = (d, 1): D-input *)
                destruct (ds_ctx_a_elem ctx 0 tf ta k (enc_out ra) Hctx) as [Hpc | Hd2].
                { (* In (enc_out ra) ctx: original, but (d,1) has fst = d >= k *)
                  exfalso.
                  destruct Hd1 as [d'' Hc]. destruct Hc as [Hrange Heq].
                  assert (Hfk : fst (enc_out ra) < k). { apply Hfresh. exact Hpc. }
                  rewrite Heq in Hfk.
                  cbn in Hfk.
                  destruct Hrange as [Hlo _].
                  lia. }
                { (* enc_out ra = (d, 1) and enc_out ra = (d', 2): port 1 != 2 *)
                  exfalso.
                  destruct Hd1 as [d1 Hc1]. destruct Hc1 as [Hr1 Heq1].
                  destruct Hd2 as [d2 Hc2]. destruct Hc2 as [Hr2 Heq2].
                  rewrite Heq1 in Heq2.
                  pose proof (f_equal snd Heq2) as Hs.
                  simpl in Hs. discriminate Hs. } } } }
      }
      (* Step 6: change the output of the D+rf join from [enc_out rf] to [enc_out ra] *)
      assert (Hjoin1' : net_ok (join (ds_net rd) (enc_net rf)) ctx (enc_out ra) k (enc_k rf)).
      { apply (net_ok_change_out (join (ds_net rd) (enc_net rf)) ctx (enc_out rf) (enc_out ra) k (enc_k rf) Hjoin1).
        exact Hfree_ra. }
      (* Step 7: every [ds_ctx_a rd] port is a [ctx] port or a D-output port of the D+rf net *)
      assert (Hcover_a : forall pr, In pr (ds_ctx_a rd) ->
          In pr ctx \/ (exists la, agent_label lam_agent (join (ds_net rd) (enc_net rf)) (fst pr) = Some la
                       /\ snd pr <= lam_arity la)).
      { intros pr Hpr.
        destruct (ds_ctx_a_elem ctx 0 tf ta k pr Hpr) as [Hc | Hd].
        { left. exact Hc. }
        { destruct Hd as [d Hc]. destruct Hc as [Hd Hpr'].
          subst pr. right. exists D. split.
          { exact (agent_label_join_left (ds_net rd) (enc_net rf) d D (ds_D_label ctx 0 tf ta k d Hd)). }
          { simpl. lia. } } }
      (* Step 8: the D+rf net and the argument net use disjoint ports *)
      assert (Hports_a : forall pr, port_used lam_agent (join (ds_net rd) (enc_net rf)) pr
          -> ~ port_used lam_agent (enc_net ra) pr).
      { intros pr Hpu.
        intro Hpu_ra.
        exfalso.
        destruct (port_used_join_split (ds_net rd) (enc_net rf) pr Hpu) as [Hpu_ds | Hpu_rf].
        { (* [pr] used by the D-net: [pr] is [(d, 0)] or a shared context port [p] *)
          destruct Hpu_ds as [l Hlin]. destruct Hlin as [Hlin Hlend].
          pose proof (ds_net_link_char ctx 0 tf ta k l Hlin) as Hchar.
          destruct Hchar as [d Hinner]. destruct Hinner as [p Hc].
          destruct Hc as [Hd Hc2]. destruct Hc2 as [Hp Hl].
          rewrite Hl in Hlin. rewrite Hl in Hlend.
          apply (mk_link_end_cases (d, 0) p pr) in Hlend.
          destruct Hlend as [Heq1 | Heq2].
          { (* [pr = (d, 0)] *)
            subst pr.
            pose proof (net_ok_port_char (enc_net ra) (ds_ctx_a rd) (enc_out ra) (enc_k rf) (enc_k ra) Hra_net (d, 0) Hpu_ra) as Hch.
            destruct Hch as [Ha | Hc].
            { (* [d] a D-agent, below [ds_k rd <= enc_k rf], not an agent of [enc_net ra] *)
              pose proof (Hids_ra d Ha) as Hidsd. destruct Hidsd as [Hlo Hhi].
              destruct Hd as [Hdlo Hdhi].
              pose proof (Nat.le_trans _ _ _ Hdk_le_enc_k_rf Hlo) as Hle.
              pose proof (Nat.lt_le_trans _ _ _ Hdhi Hle) as Hlt.
              exact (Nat.lt_irrefl d Hlt). }
            { (* [(d, 0)] not a context port of [enc_net ra] *)
              destruct (ds_ctx_a_elem ctx 0 tf ta k (d, 0) Hc) as [Hpc | Hd1].
              { assert (Hfk : d < k). { apply (Hfresh (d, 0)). exact Hpc. }
                destruct Hd as [Hdlo _]. lia. }
              { (* [(d, 0) = (d', 2)]: port 0 <> 2 *)
                destruct Hd1 as [d' Hc']. destruct Hc' as [Hd' Heq].
                pose proof (f_equal snd Heq) as Hs. simpl in Hs. discriminate Hs. } } }
          { (* [pr = p]: a shared context port *)
            subst pr.
            pose proof (net_ok_port_char (enc_net ra) (ds_ctx_a rd) (enc_out ra) (enc_k rf) (enc_k ra) Hra_net p Hpu_ra) as Hch.
            destruct Hch as [Ha | Hc].
            { (* [fst p < k <= enc_k rf], not an agent of [enc_net ra] *)
              pose proof (Hids_ra (fst p) Ha) as Hidsp. destruct Hidsp as [Hlo Hhi].
              assert (Hfk : fst p < k). { apply (Hfresh p). exact Hp. }
              assert (Hdk : k <= enc_k rf).
              { exact (Nat.le_trans _ _ _ (ds_k_ge ctx 0 tf ta k) Hdk_le_enc_k_rf). }
              pose proof (Nat.le_trans _ _ _ Hdk Hlo) as Hle.
              pose proof (Nat.lt_le_trans _ _ _ Hfk Hle) as Hlt.
              exact (Nat.lt_irrefl (fst p) Hlt). }
            { (* [p] a D-link far end, hence not in [ds_ctx_a rd] *)
              apply (ds_net_link_notin_a ctx 0 tf ta k Hfresh Hnodup d p Hlin Hp) in Hc.
              exact Hc. } } }
        { (* [pr] used by [enc_net rf] *)
          pose proof (net_ok_port_char (enc_net rf) (ds_ctx_f rd) (enc_out rf) (ds_k rd) (enc_k rf) Hrf_net pr Hpu_rf) as Hch.
          destruct Hch as [Ha | Hcf].
          { (* [pr] an agent port of [enc_net rf]: [fst pr] in [ds_k rd, enc_k rf) *)
            pose proof (Hids_rf (fst pr) Ha) as Hidsr. destruct Hidsr as [Hlo Hhi].
            pose proof (net_ok_port_char (enc_net ra) (ds_ctx_a rd) (enc_out ra) (enc_k rf) (enc_k ra) Hra_net pr Hpu_ra) as Hch2.
            destruct Hch2 as [Ha2 | Hca].
            { (* [fst pr] an agent of [enc_net ra]: [fst pr] in [enc_k rf, enc_k ra) *)
              pose proof (Hids_ra (fst pr) Ha2) as Hidsr2. destruct Hidsr2 as [Hlo2 Hhi2].
              pose proof (Nat.lt_le_trans _ _ _ Hhi Hlo2) as Hlt.
              exact (Nat.lt_irrefl (fst pr) Hlt). }
            { (* [pr] in [ds_ctx_a rd] *)
              destruct (ds_ctx_a_elem ctx 0 tf ta k pr Hca) as [Hpc | Hd1].
              { (* [pr] in [ctx]: [fst pr < k <= ds_k rd], but [fst pr >= ds_k rd] *)
                assert (Hfk : fst pr < k). { apply Hfresh. exact Hpc. }
                assert (Hdk : k <= ds_k rd). { exact (ds_k_ge ctx 0 tf ta k). }
                pose proof (Nat.le_trans _ _ _ Hdk Hlo) as Hle.
                pose proof (Nat.lt_le_trans _ _ _ Hfk Hle) as Hlt.
                exact (Nat.lt_irrefl (fst pr) Hlt). }
              { (* [pr = (d', 2)]: [fst pr = d' < ds_k rd], but [fst pr >= ds_k rd] *)
                destruct Hd1 as [d' Hc']. destruct Hc' as [Hd' Heq].
                pose proof (f_equal fst Heq) as Hf. simpl in Hf.
                destruct Hd' as [Hdlo Hdhi].
                rewrite Hf in Hlo.
                pose proof (Nat.lt_le_trans _ _ _ Hdhi Hlo) as Hlt.
                exact (Nat.lt_irrefl d' Hlt). } } }
          { (* [pr] in [ds_ctx_f rd] *)
            destruct (ds_ctx_f_elem ctx 0 tf ta k pr Hcf) as [Hpc | Hd1].
            { (* [pr] an original context port *)
              pose proof (net_ok_port_char (enc_net ra) (ds_ctx_a rd) (enc_out ra) (enc_k rf) (enc_k ra) Hra_net pr Hpu_ra) as Hch2.
              destruct Hch2 as [Ha2 | Hca].
              { (* [fst pr] an agent of [enc_net ra]: [fst pr >= enc_k rf], but [fst pr < k <= enc_k rf] *)
                pose proof (Hids_ra (fst pr) Ha2) as Hidsr2. destruct Hidsr2 as [Hlo2 Hhi2].
                assert (Hfk : fst pr < k). { apply Hfresh. exact Hpc. }
                assert (Hdk : k <= enc_k rf).
                { exact (Nat.le_trans _ _ _ (ds_k_ge ctx 0 tf ta k) Hdk_le_enc_k_rf). }
                pose proof (Nat.le_trans _ _ _ Hdk Hlo2) as Hle.
                pose proof (Nat.lt_le_trans _ _ _ Hfk Hle) as Hlt.
                exact (Nat.lt_irrefl (fst pr) Hlt). }
              { (* [pr] in [ds_ctx_a rd] too: used by both encodings, so the slot is
                   shared, but a shared slot has no original port *)
                pose proof (In_nth_port (ds_ctx_f rd) pr Hcf) as Hnth.
                destruct Hnth as [n [Hn Heqn]].
                assert (Hlen : n < length ctx).
                { rewrite <- (proj1 (prepare_Ds_len ctx 0 tf ta k)). exact Hn. }
                assert (Htf_pos : use_count tf n > 0).
                { assert (Hneq : use_count tf n <> 0).
                  { intro Hzero.
                    apply (Hrf_uc n Hn Hzero).
                    rewrite <- Heqn.
                    exact Hpu_rf. }
                  lia. }
                assert (Hnotshared : ~ (Nat.ltb 0 (use_count tf n) = true
                                            /\ Nat.ltb 0 (use_count ta n) = true)).
                { intro Hsh.
                  pose proof (prepare_Ds_shared ctx 0 tf ta k n Hlen Hsh) as Hsh_nth.
                  destruct Hsh_nth as [d Hc]. destruct Hc as [Hd Hc2]. destruct Hc2 as [Hpr _].
                  assert (Hpr' : pr = (d, 1)).
                  { transitivity (nth_port (ds_ctx_f rd) n).
                    { exact Heqn. }
                    { exact Hpr. } }
                  rewrite Hpr' in Hpc.
                  apply Hfresh in Hpc. cbn in Hpc.
                  destruct Hd as [Hlo _]. lia. }
                assert (Hta_zero : use_count ta n = 0).
                { assert (Hnotpos : ~ (0 < use_count ta n)).
                  { intro Hpos.
                    apply Hnotshared. split.
                    { apply (proj2 (Nat.ltb_lt 0 (use_count tf n))). exact Htf_pos. }
                    { apply (proj2 (Nat.ltb_lt 0 (use_count ta n))). exact Hpos. } }
                  lia. }
                assert (Hpr_a : pr = nth_port (ds_ctx_a rd) n).
                { pose proof (prepare_Ds_nonshared ctx 0 tf ta k n Hlen Hnotshared) as Hns.
                  destruct Hns as [Hnf Hna].
                  transitivity (nth_port ctx n).
                  { transitivity (nth_port (ds_ctx_f rd) n).
                    { exact Heqn. }
                    { exact Hnf. } }
                  { symmetry. exact Hna. } }
                assert (Hlen_a' : n < length (ds_ctx_a rd)).
                { rewrite Hlen_a.
                  rewrite <- Hlen_f.
                  exact Hn. }
                apply (Hra_uc n Hlen_a' Hta_zero).
                rewrite <- Hpr_a.
                exact Hpu_ra. } }
            { (* [pr = (d', 1)]: a D-output for the function *)
              pose proof (net_ok_port_char (enc_net ra) (ds_ctx_a rd) (enc_out ra) (enc_k rf) (enc_k ra) Hra_net pr Hpu_ra) as Hch2.
              destruct Hch2 as [Ha2 | Hca].
              { (* [fst pr = d'] an agent of [enc_net ra]: [d' >= enc_k rf], but [d' < ds_k rd <= enc_k rf] *)
                pose proof (Hids_ra (fst pr) Ha2) as Hidsr2. destruct Hidsr2 as [Hlo2 Hhi2].
                destruct Hd1 as [d' Hc']. destruct Hc' as [Hd' Heq].
                pose proof (f_equal fst Heq) as Hf. simpl in Hf.
                destruct Hd' as [_ Hdhi].
                assert (Hdk : ds_k rd <= enc_k rf). { exact Hdk_le_enc_k_rf. }
                rewrite Hf in Hlo2.
                pose proof (Nat.le_trans _ _ _ Hdk Hlo2) as Hle.
                pose proof (Nat.lt_le_trans _ _ _ Hdhi Hle) as Hlt.
                exact (Nat.lt_irrefl d' Hlt). }
              { (* [pr = (d', 1)] in [ds_ctx_a rd]: impossible *)
                destruct Hd1 as [d' Hc']. destruct Hc' as [Hd' Heq].
                destruct (ds_ctx_a_elem ctx 0 tf ta k pr Hca) as [Hpc | Hd2].
                { (* [pr] in [ctx]: [fst pr = d' >= k], but context ports have [fst < k] *)
                  assert (Hfk : fst pr < k). { apply Hfresh. exact Hpc. }
                  pose proof (f_equal fst Heq) as Hf. simpl in Hf.
                  destruct Hd' as [Hdlo _]. lia. }
                { (* [pr = (d'', 2)]: port 1 <> 2 *)
                  destruct Hd2 as [d'' Hc'']. destruct Hc'' as [Hd'' Heq2].
                  rewrite Heq in Heq2.
                  pose proof (f_equal snd Heq2) as Hs. simpl in Hs. discriminate Hs. } } } } } }
      (* Step 9: join the D+rf net with the argument net to obtain [net1] *)
      assert (Hnet1 : net_ok net1 ctx (enc_out ra) k (enc_k ra)).
      { apply (join_net_ok_contig (join (ds_net rd) (enc_net rf)) (enc_net ra) ctx (ds_ctx_a rd)
                   (enc_out ra) k (enc_k rf) (enc_k ra)).
        { exact Hjoin1'. }
        { exact Hra_net. }
        { exact (Nat.le_trans _ _ _ (ds_k_ge ctx 0 tf ta k) Hdk_le_enc_k_rf). }
        { exact Hfresh. }
        { exact Hcover_a. }
        { exact (nok_ctxport (enc_net ra) (ds_ctx_a rd) (enc_out ra) (enc_k rf) (enc_k ra) Hra_net). }
        { exact (nok_ctxport' (enc_net ra) (ds_ctx_a rd) (enc_out ra) (enc_k rf) (enc_k ra) Hra_net). }
        { exact Hports_a. } }
      (* Step 10: add the [A] agent at [enc_k ra] *)
      assert (Hnet2 : net_ok net2 ctx (enc_out ra) k (S (enc_k ra))).
      { apply (add_agent_above net1 ctx (enc_out ra) k (enc_k ra) (enc_k ra) A).
        { exact Hnet1. }
        { destruct Hnet1 as [_ _ _ _ Hkle _ _]. exact Hkle. }
        { intro Hh.
          destruct Hnet1 as [_ _ _ Hids _ _ _].
          apply (Hids (enc_k ra)) in Hh. lia. }
        { intro Hhc.
          destruct Hhc as [q Hq].
          assert (Hf : enc_k ra < k). { apply (Hfresh (enc_k ra, q)). exact Hq. }
          destruct Hnet1 as [_ _ _ _ Hkle _ _].
          lia. }
        { exact (Nat.le_refl (enc_k ra)). } }
      (* Step 11: link the [A] agent's port 0 to the function output [enc_out rf] *)
      assert (Hekf_le_ekra : enc_k rf <= enc_k ra).
      { exact (enc_k_ge ta (ds_ctx_a rd) (enc_k rf)). }
      (* [enc_out rf] is free in [net2] *)
      assert (Hfree_rf2 : ~ port_used lam_agent net2 (enc_out rf)).
      { intro Hpu.
        destruct Hpu as [l [Hlin Hlend]].
        change (In l (nt_links net1)) in Hlin.
        assert (Hpu1 : port_used lam_agent net1 (enc_out rf)).
        { exists l. split. { exact Hlin. } { exact Hlend. } }
        destruct (port_used_join_split (join (ds_net rd) (enc_net rf)) (enc_net ra) (enc_out rf) Hpu1)
          as [Hpu_j | Hpu_ra].
        { (* used in [join (ds_net rd) (enc_net rf)] *)
          destruct (port_used_join_split (ds_net rd) (enc_net rf) (enc_out rf) Hpu_j)
            as [Hpu_ds | Hpu_rf].
          { exfalso. apply Hfree_rd. exact Hpu_ds. }
          { exfalso.
            destruct Hrf_net as [_ _ Hnpu _ _ _ _].
            apply Hnpu. exact Hpu_rf. } }
        { (* used in [enc_net ra] *)
          pose proof Hpu_ra as Hpu_ra_pu.
          apply (net_ok_port_char (enc_net ra) (ds_ctx_a rd) (enc_out ra) (enc_k rf) (enc_k ra) Hra_net (enc_out rf)) in Hpu_ra.
          destruct Hpu_ra as [Hag | Hctx].
          { (* an agent port of [enc_net ra]: id in [enc_k rf, enc_k ra), but
               [fst (enc_out rf) < enc_k rf] *)
            exfalso.
            pose proof (Hids_ra (fst (enc_out rf)) Hag) as Hids.
            destruct Hids as [Hlo Hhi].
            assert (Hlt : fst (enc_out rf) < enc_k rf).
            { destruct (proj1 (enc_out_valid tf (ds_ctx_f rd) (ds_k rd) Hrange_f)) as [Hagf | Hctxf].
              { exact (proj2 (Hids_rf (fst (enc_out rf)) Hagf)). }
              { destruct (ds_ctx_f_elem ctx 0 tf ta k (enc_out rf) Hctxf) as [Hpc | Hd].
                { assert (Hfk : fst (enc_out rf) < k). { apply Hfresh. exact Hpc. }
                  assert (Hdk : k <= ds_k rd). { exact (ds_k_ge ctx 0 tf ta k). }
                  exact (Nat.lt_le_trans _ _ _ Hfk (Nat.le_trans _ _ _ Hdk Hdk_le_enc_k_rf)). }
                { destruct Hd as [d Hc]. destruct Hc as [Hd Heq].
                  destruct Hd as [Hdlo Hdhi].
                  pose proof (f_equal fst Heq) as Hf. simpl in Hf.
                  rewrite <- Hf in Hdhi.
                  exact (Nat.lt_le_trans _ _ _ Hdhi Hdk_le_enc_k_rf). } } }
            exact (Nat.lt_irrefl (fst (enc_out rf)) (Nat.lt_le_trans _ _ _ Hlt Hlo)). }
          { (* a context port of [ds_ctx_a rd] *)
            exfalso.
            destruct (ds_ctx_a_elem ctx 0 tf ta k (enc_out rf) Hctx) as [Hpc | Hd].
            { (* an original context port *)
              destruct (proj1 (enc_out_valid tf (ds_ctx_f rd) (ds_k rd) Hrange_f)) as [Hagf | Hctxf].
              { (* an agent port of [enc_net rf]: id >= ds_k rd, but a ctx port has id < k *)
                pose proof (Hids_rf (fst (enc_out rf)) Hagf) as Hids.
                destruct Hids as [Hlo Hhi].
                assert (Hfk : fst (enc_out rf) < k). { apply Hfresh. exact Hpc. }
                assert (Hdk : k <= ds_k rd). { exact (ds_k_ge ctx 0 tf ta k). }
                exact (Nat.lt_irrefl (fst (enc_out rf))
                       (Nat.lt_le_trans _ _ _ Hfk (Nat.le_trans _ _ _ Hdk Hlo))). }
              { (* in [ds_ctx_f rd] as well: a non-shared slot [n] with
                   [enc_out rf = nth_port ctx n]; [tf] uses [n], so [ta] does
                   not, and the argument encoding leaves the port free *)
                pose proof (In_nth_port ctx (enc_out rf) Hpc) as Hnth.
                destruct Hnth as [n [Hn Hnth]].
                assert (Hns : ~ (Nat.ltb 0 (use_count tf (0 + n)) = true
                                 /\ Nat.ltb 0 (use_count ta (0 + n)) = true)).
                { intro Hsh.
                  apply (prepare_Ds_shared_notin_a ctx 0 tf ta k Hfresh Hnodup n Hn Hsh).
                  rewrite <- Hnth.
                  exact Hctx. }
                assert (Hused : use_count tf n > 0).
                { apply (enc_out_ctx_implies_used tf (ds_ctx_f rd) (ds_k rd) n
                         (ds_ctx_f_fresh ctx 0 tf ta k Hfresh)
                         (ds_ctx_f_nodup ctx 0 tf ta k Hfresh Hnodup)
                         Hrange_f).
                  { rewrite Hlen_f. exact Hn. }
                  { change (nth_port (ds_ctx_f rd) n)
                        with (nth_port (ds_ctx_f (prepare_Ds_rec ctx 0 tf ta k)) n).
                    rewrite (proj1 (prepare_Ds_nonshared ctx 0 tf ta k n Hn Hns)).
                    exact Hnth. } }
                assert (Huta : use_count ta n = 0).
                { destruct (Nat.ltb 0 (use_count ta n)) eqn:Hta.
                  { (* true: [ta] uses [n]; with [tf] using [n] that is a shared slot *)
                    exfalso.
                    assert (Hltf : Nat.ltb 0 (use_count tf n) = true).
                    { apply (proj2 (Nat.ltb_lt 0 (use_count tf n))). exact Hused. }
                    apply Hns.
                    split.
                    { change (use_count tf (0 + n)) with (use_count tf n). exact Hltf. }
                    { change (use_count ta (0 + n)) with (use_count ta n). exact Hta. } }
                  { (* false: [ta] does not use [n] *)
                    assert (Hnot : ~ (0 < use_count ta n)).
                    { exact (proj1 (Nat.ltb_nlt 0 (use_count ta n)) Hta). }
                    lia. } }
                assert (Hfree_n : ~ port_used lam_agent (enc_net ra) (nth_port (ds_ctx_a rd) n)).
                { apply Hra_uc.
                  { rewrite Hlen_a. exact Hn. }
                  { exact Huta. } }
                assert (Hsame : nth_port (ds_ctx_a rd) n = enc_out rf).
                { rewrite Hnth.
                  exact (proj2 (prepare_Ds_nonshared ctx 0 tf ta k n Hn Hns)). }
                rewrite Hsame in Hfree_n.
                apply Hfree_n.
                exact Hpu_ra_pu. } }
            { (* [enc_out rf = (d, 2)]: a D-output for the argument, but the
                 function output is an agent port or [(d', 1)], never [(d, 2)] *)
              destruct Hd as [d Hc]. destruct Hc as [Hd Heq].
              assert (Hinf : In (enc_out rf) (ds_ctx_f rd)).
              { destruct (proj1 (enc_out_valid tf (ds_ctx_f rd) (ds_k rd) Hrange_f)) as [Hagf | Hc].
                { exfalso.
                  pose proof (Hids_rf (fst (enc_out rf)) Hagf) as Hids.
                  destruct Hids as [Hlo Hhi].
                  pose proof (f_equal fst Heq) as Hf. simpl in Hf.
                  destruct Hd as [Hdlo Hdhi].
                  rewrite Hf in Hlo.
                  exact (Nat.lt_irrefl d (Nat.lt_le_trans _ _ _ Hdhi Hlo)). }
                { exact Hc. } }
              destruct (ds_ctx_f_elem ctx 0 tf ta k (enc_out rf) Hinf) as [Hpc2 | Hd2].
              { exfalso.
                pose proof (f_equal fst Heq) as Hf. simpl in Hf.
                assert (Hfk : fst (enc_out rf) < k). { apply Hfresh. exact Hpc2. }
                rewrite Hf in Hfk.
                destruct Hd as [Hdlo _].
                exact (Nat.lt_irrefl d (Nat.lt_le_trans _ _ _ Hfk Hdlo)). }
              { destruct Hd2 as [d2 Hc2]. destruct Hc2 as [Hd2 Heq2].
                rewrite Heq in Heq2.
                pose proof (f_equal snd Heq2) as Hs. simpl in Hs. discriminate Hs. } } } }
      }
       (* [fst (enc_out rf) < enc_k ra]: the function output precedes the [A] agent *)
       assert (Hfo_lt : fst (enc_out rf) < enc_k ra).
       { destruct (proj1 (enc_out_valid tf (ds_ctx_f rd) (ds_k rd) Hrange_f)) as [Hagf | Hctxf].
         { pose proof (Hids_rf (fst (enc_out rf)) Hagf) as Hids.
           destruct Hids as [Hlo Hhi].
           exact (Nat.lt_le_trans _ _ _ Hhi Hekf_le_ekra). }
         { destruct (ds_ctx_f_elem ctx 0 tf ta k (enc_out rf) Hctxf) as [Hpc | Hd].
           { assert (Hfk : fst (enc_out rf) < k). { apply Hfresh. exact Hpc. }
             assert (Hdk : k <= ds_k rd). { exact (ds_k_ge ctx 0 tf ta k). }
             exact (Nat.lt_le_trans _ _ _ Hfk
                    (Nat.le_trans _ _ _ Hdk
                     (Nat.le_trans _ _ _ Hdk_le_enc_k_rf Hekf_le_ekra))). }
           { destruct Hd as [d Hc]. destruct Hc as [Hd Heq].
             destruct Hd as [Hdlo Hdhi].
             pose proof (f_equal fst Heq) as Hf. simpl in Hf.
             assert (Hlt : fst (enc_out rf) < ds_k rd). { rewrite Hf. exact Hdhi. }
             exact (Nat.lt_le_trans _ _ _ Hlt
                    (Nat.le_trans _ _ _ Hdk_le_enc_k_rf Hekf_le_ekra)). } } }
       (* [fst (enc_out ra) < enc_k ra]: the argument output precedes the [A] agent *)
       assert (Hfoa_fst : fst (enc_out ra) < enc_k ra).
       { destruct (proj1 (enc_out_valid ta (ds_ctx_a rd) (enc_k rf) Hrange_a)) as [Haga | Hctxa].
         { pose proof (Hids_ra (fst (enc_out ra)) Haga) as Hids.
           destruct Hids as [Hlo Hhi].
           exact Hhi. }
         { destruct (ds_ctx_a_elem ctx 0 tf ta k (enc_out ra) Hctxa) as [Hpc | Hd].
           { assert (Hfk : fst (enc_out ra) < k). { apply Hfresh. exact Hpc. }
             assert (Hdk : k <= ds_k rd). { exact (ds_k_ge ctx 0 tf ta k). }
             exact (Nat.lt_le_trans _ _ _ Hfk
                    (Nat.le_trans _ _ _ Hdk
                     (Nat.le_trans _ _ _ Hdk_le_enc_k_rf Hekf_le_ekra))). }
           { destruct Hd as [d Hc]. destruct Hc as [Hd Heq].
             destruct Hd as [Hdlo Hdhi].
             pose proof (f_equal fst Heq) as Hf. simpl in Hf.
             assert (Hlt : fst (enc_out ra) < ds_k rd). { rewrite Hf. exact Hdhi. }
             exact (Nat.lt_le_trans _ _ _ Hlt
                    (Nat.le_trans _ _ _ Hdk_le_enc_k_rf Hekf_le_ekra)). } } }
       (* [enc_out rf <> enc_out ra]: the two outputs are distinct *)
       assert (Hfo_neq : enc_out rf <> enc_out ra).
       { intro Heq.
         destruct (proj1 (enc_out_valid tf (ds_ctx_f rd) (ds_k rd) Hrange_f)) as [Hagf | Hctxf].
         { destruct (proj1 (enc_out_valid ta (ds_ctx_a rd) (enc_k rf) Hrange_a)) as [Haga | Hctxa].
           { pose proof (Hids_rf (fst (enc_out rf)) Hagf) as Hidsf.
             pose proof (Hids_ra (fst (enc_out ra)) Haga) as Hidsa.
             destruct Hidsf as [Hlof Hhif].
             destruct Hidsa as [Hloa _].
             pose proof (f_equal fst Heq) as Hf. simpl in Hf.
             rewrite <- Hf in Hloa.
             exfalso.
             exact (Nat.lt_irrefl (fst (enc_out rf)) (Nat.lt_le_trans _ _ _ Hhif Hloa)). }
           { destruct (ds_ctx_a_elem ctx 0 tf ta k (enc_out ra) Hctxa) as [Hpc | Hd].
             { assert (Hfk : fst (enc_out ra) < k). { apply Hfresh. exact Hpc. }
               assert (Hdk : k <= ds_k rd). { exact (ds_k_ge ctx 0 tf ta k). }
               pose proof (Hids_rf (fst (enc_out rf)) Hagf) as Hidsf.
               destruct Hidsf as [Hlof _].
               pose proof (f_equal fst Heq) as Hf. simpl in Hf.
               rewrite Hf in Hlof.
               exfalso.
               exact (Nat.lt_irrefl (fst (enc_out ra))
                      (Nat.lt_le_trans _ _ _ Hfk (Nat.le_trans _ _ _ Hdk Hlof))). }
             { destruct Hd as [d Hc]. destruct Hc as [Hd Heqd].
               destruct Hd as [_ Hdhi].
               pose proof (f_equal fst Heqd) as Hf. simpl in Hf.
               pose proof (Hids_rf (fst (enc_out rf)) Hagf) as Hidsf.
               destruct Hidsf as [Hlof _].
               pose proof (f_equal fst Heq) as Hf2. simpl in Hf2.
               rewrite Hf2 in Hlof.
               rewrite Hf in Hlof.
               exfalso.
               exact (Nat.lt_irrefl d (Nat.lt_le_trans _ _ _ Hdhi Hlof)). } } }
         { destruct (proj1 (enc_out_valid ta (ds_ctx_a rd) (enc_k rf) Hrange_a)) as [Haga | Hctxa].
           { destruct (ds_ctx_f_elem ctx 0 tf ta k (enc_out rf) Hctxf) as [Hpc | Hd].
             { assert (Hfk : fst (enc_out rf) < k). { apply Hfresh. exact Hpc. }
               assert (Hdk : k <= ds_k rd). { exact (ds_k_ge ctx 0 tf ta k). }
               pose proof (Hids_ra (fst (enc_out ra)) Haga) as Hidsa.
               destruct Hidsa as [Hloa _].
               pose proof (f_equal fst Heq) as Hf. simpl in Hf.
               rewrite <- Hf in Hloa.
               exfalso.
               exact (Nat.lt_irrefl (fst (enc_out rf))
                      (Nat.lt_le_trans _ _ _ Hfk
                       (Nat.le_trans _ _ _ Hdk
                        (Nat.le_trans _ _ _ Hdk_le_enc_k_rf Hloa)))). }
             { destruct Hd as [d Hc]. destruct Hc as [Hd Heqd].
               destruct Hd as [_ Hdhi].
               pose proof (f_equal fst Heqd) as Hf. simpl in Hf.
               pose proof (Hids_ra (fst (enc_out ra)) Haga) as Hidsa.
               destruct Hidsa as [Hloa _].
               pose proof (f_equal fst Heq) as Hf2. simpl in Hf2.
               rewrite <- Hf2 in Hloa.
               rewrite Hf in Hloa.
               exfalso.
               exact (Nat.lt_irrefl d (Nat.lt_le_trans _ _ _ Hdhi
                       (Nat.le_trans _ _ _ Hdk_le_enc_k_rf Hloa))). } }
            { pose proof (ds_ctx_a_elem ctx 0 tf ta k (enc_out ra) Hctxa) as Hae.
              pose proof (ds_ctx_f_elem ctx 0 tf ta k (enc_out rf) Hctxf) as Hfe.
              refine (match Hae with
                | or_introl Hpca => match Hfe with
                    | or_introl Hpcf => _
                    | or_intror Hdf => _
                  end
                | or_intror Hda => match Hfe with
                    | or_introl Hpcf => _
                    | or_intror Hdf => _
                  end
                end).
              { (* both original context ports: same port used by both, shared slot *)
                pose proof (In_nth_port ctx (enc_out rf) Hpcf) as Hnth.
                destruct Hnth as [n [Hn Hnth]].
                assert (Hns : ~ (Nat.ltb 0 (use_count tf (0 + n)) = true
                                 /\ Nat.ltb 0 (use_count ta (0 + n)) = true)).
                { intro Hsh.
                  apply (prepare_Ds_shared_notin_f ctx 0 tf ta k Hfresh Hnodup n Hn Hsh).
                  rewrite <- Hnth.
                  exact Hctxf. }
                assert (Husedf : use_count tf n > 0).
                { apply (enc_out_ctx_implies_used tf (ds_ctx_f rd) (ds_k rd) n
                         (ds_ctx_f_fresh ctx 0 tf ta k Hfresh)
                         (ds_ctx_f_nodup ctx 0 tf ta k Hfresh Hnodup)
                         Hrange_f).
                  { rewrite Hlen_f. exact Hn. }
                  { change (nth_port (ds_ctx_f rd) n)
                        with (nth_port (ds_ctx_f (prepare_Ds_rec ctx 0 tf ta k)) n).
                    rewrite (proj1 (prepare_Ds_nonshared ctx 0 tf ta k n Hn Hns)).
                    exact Hnth. } }
                assert (Hfresh_a : forall pr, In pr (ds_ctx_a rd) -> fst pr < enc_k rf).
                { intros pr Hpr.
                  pose proof (ds_ctx_a_fresh ctx 0 tf ta k Hfresh pr Hpr) as Hlt.
                  exact (Nat.lt_le_trans _ _ _ Hlt Hdk_le_enc_k_rf). }
                assert (Huseda : use_count ta n > 0).
                { apply (enc_out_ctx_implies_used ta (ds_ctx_a rd) (enc_k rf) n
                         Hfresh_a
                         (ds_ctx_a_nodup ctx 0 tf ta k Hfresh Hnodup)
                         Hrange_a).
                  { rewrite Hlen_a. exact Hn. }
                  { change (nth_port (ds_ctx_a rd) n)
                        with (nth_port (ds_ctx_a (prepare_Ds_rec ctx 0 tf ta k)) n).
                    rewrite (proj2 (prepare_Ds_nonshared ctx 0 tf ta k n Hn Hns)).
                    rewrite Heq in Hnth.
                    exact Hnth. } }
                exfalso.
                apply Hns.
                split.
                { apply (proj2 (Nat.ltb_lt 0 (use_count tf n))). exact Husedf. }
                { apply (proj2 (Nat.ltb_lt 0 (use_count ta n))). exact Huseda. } }
              { (* rf = (d, 1), ra original: [fst (enc_out ra) = d >= k] but [< k] *)
                destruct Hdf as [d Hc]. destruct Hc as [Hd Heqd].
                destruct Hd as [Hdlo _].
                assert (Hfk : fst (enc_out ra) < k). { apply Hfresh. exact Hpca. }
                rewrite Heqd in Heq.
                pose proof (f_equal fst Heq) as Hf. simpl in Hf.
                exfalso.
                rewrite <- Hf in Hfk.
                exact (Nat.lt_irrefl d (Nat.lt_le_trans _ _ _ Hfk Hdlo)). }
              { (* rf original, ra = (d, 2): [fst (enc_out rf) = d >= k] but [< k] *)
                destruct Hda as [d Hc]. destruct Hc as [Hd Heqd].
                destruct Hd as [Hdlo _].
                rewrite Heqd in Heq.
                pose proof (f_equal fst Heq) as Hf. simpl in Hf.
                assert (Hfk : fst (enc_out rf) < k). { apply Hfresh. exact Hpcf. }
                exfalso.
                rewrite Hf in Hfk.
                exact (Nat.lt_irrefl d (Nat.lt_le_trans _ _ _ Hfk Hdlo)). }
              { (* rf = (d, 1), ra = (d', 2): 1 <> 2 *)
                destruct Hdf as [d Hc]. destruct Hc as [Hd Heqd].
                destruct Hda as [d' Hc']. destruct Hc' as [Hd' Heqd'].
                rewrite Heqd in Heq.
                rewrite Heqd' in Heq.
                inversion Heq. } } } }
       (* Step 11: add the link [(enc_out rf) - ((enc_k ra), 0)] to [net2].
          Since [fst (enc_out rf) < enc_k ra], the canonical orientation of
          [mk_link ((enc_k ra), 0) (enc_out rf)] is the raw pair
          [(enc_out rf), ((enc_k ra), 0)], so [net3] is exactly
          [add_link net2 (enc_out rf, ((enc_k ra), 0))]. *)
       assert (Hnet3 : net_ok net3 ctx (enc_out ra) k (S (enc_k ra))).
       { assert (Hnet3raw : net_ok (add_link net2 (enc_out rf, ((enc_k ra), 0)))
              ctx (enc_out ra) k (S (enc_k ra))).
         { apply (add_link_net_ok net2 ctx (enc_out ra) k (S (enc_k ra))
                (enc_out rf) ((enc_k ra), 0)).
           { exact Hnet2. }
           { (* Hends: link_wf net2 ctx (fst (enc_out rf)) (enc_k ra)
                  (snd (enc_out rf)) 0 *)
             split.
             { (* lwf_a: [enc_out rf] is a present-or-context port of [net2] *)
               destruct (proj1 (enc_out_valid tf (ds_ctx_f rd) (ds_k rd) Hrange_f))
                 as [Hagf | Hctxf].
               { left.
                 apply (add_agent_preserves_has net1 (enc_k ra) (fst (enc_out rf)) A).
                 apply (has_agent_join_left (join (ds_net rd) (enc_net rf))
                        (enc_net ra) (fst (enc_out rf))).
                 apply (has_agent_join_right (ds_net rd) (enc_net rf)
                        (fst (enc_out rf))).
                 exact Hagf. }
               { destruct (ds_ctx_f_elem ctx 0 tf ta k (enc_out rf) Hctxf)
                   as [Hpc | Hd].
                 { right.
                   assert (Het : (fst (enc_out rf), snd (enc_out rf))
                          = enc_out rf).
                   { destruct (enc_out rf) as [x y]. simpl. reflexivity. }
                   rewrite Het.
                   exact Hpc. }
                 { left.
                   destruct Hd as [d Hc]. destruct Hc as [Hd Heqd].
                   destruct Hd as [Hdlo Hdhi].
                   pose proof (f_equal fst Heqd) as Hf. simpl in Hf.
                   rewrite Hf.
                   apply (add_agent_preserves_has net1 (enc_k ra) d A).
                   apply (has_agent_join_left (join (ds_net rd) (enc_net rf))
                          (enc_net ra) d).
                   apply (has_agent_join_left (ds_net rd) (enc_net rf) d).
                   exact (ds_net_agent_range ctx 0 tf ta k d (conj Hdlo Hdhi)). } } }
             { (* lwf_b: agent [enc_k ra] (label [A]) is present in [net2] *)
               left.
               exact (add_agent_present net1 (enc_k ra) A). }
             { (* lwf_pa: port [snd (enc_out rf)] is in range for the agent at
                  [fst (enc_out rf)] *)
               intros la Hla.
               set (a := fst (enc_out rf)).
               change (agent_label lam_agent net2 a = Some la) in Hla.
               destruct (proj1 (enc_out_valid tf (ds_ctx_f rd) (ds_k rd) Hrange_f))
                 as [Hagf | Hctxf].
               { (* a is an agent of [enc_net rf]: transport the label *)
                 assert (Hneq : Nat.eqb (enc_k ra) a = false).
                 { destruct (Nat.eqb (enc_k ra) a) eqn:Hb.
                   { apply (proj1 (Nat.eqb_eq (enc_k ra) a)) in Hb.
                     rewrite Hb in Hfo_lt.
                     exfalso.
                     exact (Nat.lt_irrefl _ Hfo_lt). }
                   { reflexivity. } }
                 unfold net2 in Hla.
                 assert (Hnotds : agent_label lam_agent (ds_net rd) a = None).
                 { destruct (agent_label lam_agent (ds_net rd) a) eqn:Hl.
                   { exfalso.
                     assert (Hha : has_agent lam_agent (ds_net rd) a).
                     { unfold has_agent. rewrite Hl. discriminate. }
                     destruct Hrd as [_ _ _ Hids _ _ _].
                     pose proof (Hids a Hha) as Hidsds.
                     destruct Hidsds as [_ Hhi].
                     pose proof (Hids_rf a Hagf) as Hidsf.
                     destruct Hidsf as [Hlof _].
                     exact (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ Hhi Hlof)). }
                   { reflexivity. } }
                 assert (Hnotra : agent_label lam_agent (enc_net ra) a = None).
                 { destruct (agent_label lam_agent (enc_net ra) a) eqn:Hl.
                   { exfalso.
                     assert (Hha : has_agent lam_agent (enc_net ra) a).
                     { unfold has_agent. rewrite Hl. discriminate. }
                     pose proof (Hids_ra a Hha) as Hidsa.
                     destruct Hidsa as [Hloa _].
                     pose proof (Hids_rf a Hagf) as Hidsf.
                     destruct Hidsf as [_ Hhif].
                     exact (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ Hhif Hloa)). }
                   { reflexivity. } }
                 (* Transport: agent_label net2 a = agent_label (enc_net rf) a *)
                 assert (Hlbl_rf : agent_label lam_agent (enc_net rf) a = Some la).
                 { unfold net2 in Hla.
                   rewrite (agent_label_add_agent net1 (enc_k ra) a A Hneq) in Hla.
                   unfold net1 in Hla.
                   destruct (agent_label lam_agent (join (ds_net rd) (enc_net rf)) a) eqn:Hn1.
                   { (* N1 a = Some l: then net1 a = N1 a, so N1 a = Some la *)
                     rewrite (agent_label_join_left (join (ds_net rd) (enc_net rf))
                            (enc_net ra) a _ Hn1) in Hla.
                     (* Hla : Some l = Some la *)
                     inversion Hla. subst l.
                     (* Hn1 : agent_label (join (ds_net rd) (enc_net rf)) a = Some la *)
                     destruct (agent_label lam_agent (ds_net rd) a) eqn:Hnds.
                     { (* ds_net rd a = Some _: contradicts Hnotds *)
                       exfalso.
                       rewrite Hnotds in Hnds.
                       discriminate. }
                     { (* ds_net rd a = None: N1 a = enc_net rf a *)
                       rewrite (agent_label_join_right (ds_net rd) (enc_net rf) a Hnds)
                         in Hn1.
                       exact Hn1. } }
                   { (* N1 a = None: then net1 a = enc_net ra a, contradicting Hnotra *)
                     exfalso.
                     rewrite (agent_label_join_right (join (ds_net rd) (enc_net rf))
                            (enc_net ra) a Hn1) in Hla.
                     rewrite Hnotra in Hla.
                     discriminate. } }
                 exact (proj2 (enc_out_valid tf (ds_ctx_f rd) (ds_k rd) Hrange_f)
                        la Hlbl_rf). }
               { (* a is a context port of [ds_ctx_f rd] *)
                 destruct (ds_ctx_f_elem ctx 0 tf ta k (enc_out rf) Hctxf)
                   as [Hpc | Hd].
                 { (* In (enc_out rf) ctx: [a < k], but an agent of [net2]
                      has id [>= k] *)
                   exfalso.
                   assert (Hfk : a < k). { apply Hfresh. exact Hpc. }
                   assert (Hha : has_agent lam_agent net2 a).
                   { unfold has_agent. rewrite Hla. discriminate. }
                   destruct Hnet2 as [_ _ _ Hids _ _ _].
                   pose proof (Hids a Hha) as Hge.
                   destruct Hge as [Hlo _].
                   exact (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ Hfk Hlo)). }
                 { (* enc_out rf = (d, 1): the agent at [a = d] is the [D]-agent *)
                   destruct Hd as [d Hc]. destruct Hc as [Hd Heqd].
                   destruct Hd as [Hdlo Hdhi].
                   pose proof (f_equal fst Heqd) as Hf. simpl in Hf.
                   unfold a in Hla.
                   rewrite Hf in Hla.
                   (* Hla : agent_label net2 d = Some la *)
                   assert (Hlbl : agent_label lam_agent net2 d = Some D).
                   { assert (Hneq : Nat.eqb (enc_k ra) d = false).
                     { destruct (Nat.eqb (enc_k ra) d) eqn:Hb.
                       { apply (proj1 (Nat.eqb_eq (enc_k ra) d)) in Hb.
                         rewrite <- Hb in Hdhi.
                         exfalso.
                         exact (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ Hdhi
                                (Nat.le_trans _ _ _ Hdk_le_enc_k_rf Hekf_le_ekra))). }
                       { reflexivity. } }
                     unfold net2.
                     rewrite (agent_label_add_agent net1 (enc_k ra) d A Hneq).
                     apply (agent_label_join_left (join (ds_net rd) (enc_net rf))
                            (enc_net ra) d D).
                     apply (agent_label_join_left (ds_net rd) (enc_net rf) d D).
                     exact (ds_D_label ctx 0 tf ta k d (conj Hdlo Hdhi)). }
                   rewrite Hlbl in Hla.
                   injection Hla as Hla2. subst la.
                   pose proof (f_equal snd Heqd) as Hs. simpl in Hs.
                   rewrite Hs.
                   simpl. lia. } } }
             { (* lwf_pb: port 0 of agent [enc_k ra] (label [A], arity 2) *)
               intros lb Hlb.
               unfold net2 in Hlb.
               rewrite add_agent_label in Hlb.
               inversion Hlb.
               simpl. lia. } }
           { (* Hfree: neither end is used in [net2] *)
             split.
             { exact Hfree_rf2. }
             { (* ((enc_k ra), 0) is free in [net2] *)
               intro Hpu.
               destruct Hpu as [l [Hlin Hlend]].
               change (In l (nt_links net1)) in Hlin.
               destruct Hnet1 as [Hrel1 Hpuamo1 Hnpu1 Hids1 Hkle1 Hctxp1 Hctxp1'].
               destruct Hrel1 as [Hnd Hlinks1 Hinject1 Hcanon01 Hends01].
               destruct l as [[a p] [b q]].
               simpl in Hlend.
               destruct Hlend as [Hl1 | Hl2].
               { inversion Hl1. subst a p.
                 assert (Hwf : link_wf net1 ctx (enc_k ra) b 0 q).
                 { exact (Hlinks1 (enc_k ra) b 0 q Hlin). }
                 destruct Hwf as [Hwa _ _ _].
                 destruct Hwa as [Hha | Hhc].
                 { apply (Hids1 (enc_k ra)) in Hha. lia. }
                 { assert (Hfk : enc_k ra < k). { exact (Hfresh (enc_k ra, 0) Hhc). }
                   exact (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ Hfk Hkle1)). } }
               { inversion Hl2. subst b q.
                 assert (Hwf : link_wf net1 ctx a (enc_k ra) p 0).
                 { exact (Hlinks1 a (enc_k ra) p 0 Hlin). }
                 destruct Hwf as [_ Hwb _ _].
                 destruct Hwb as [Hhb | Hhc].
                 { apply (Hids1 (enc_k ra)) in Hhb. lia. }
                 { assert (Hfk : enc_k ra < k). { exact (Hfresh (enc_k ra, 0) Hhc). }
                   exact (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ Hfk Hkle1)). } } } }
           { (* Hcanon: the raw pair is already canonical *)
             unfold mk_link.
             assert (Htrue : PortRefOrder.leb (enc_out rf) ((enc_k ra), 0) = true).
             { assert (Heta : enc_out rf = (fst (enc_out rf), snd (enc_out rf))).
               { exact (surjective_pairing (enc_out rf)). }
               rewrite Heta.
               apply (proj2 (PortRefOrder.leb_rel (fst (enc_out rf)) (snd (enc_out rf))
                          (enc_k ra) 0)).
               left. exact Hfo_lt. }
             rewrite Htrue. simpl. reflexivity. }
           { (* Hdiff: the two ends are distinct *)
             intro Heq.
             pose proof (f_equal fst Heq) as Hf. simpl in Hf.
             rewrite Hf in Hfo_lt.
             exact (Nat.lt_irrefl _ Hfo_lt). }
           { (* Hout: the link does not touch [enc_out ra] *)
             intro Htouch.
             destruct Htouch as [Ht | Ht].
             { apply Hfo_neq. exact Ht. }
             { pose proof (f_equal fst Ht) as Hf. simpl in Hf.
               rewrite Hf in Hfoa_fst.
               exact (Nat.lt_irrefl _ Hfoa_fst). } } }
         (* Bridge: [net3 = add_link net2 (enc_out rf, ((enc_k ra), 0))] *)
         assert (Heq : net3 = add_link net2 (enc_out rf, ((enc_k ra), 0))).
         { unfold net3, mk_link.
           destruct (PortRefOrder.leb ((enc_k ra), 0) (enc_out rf)) eqn:Hord.
           { exfalso.
             assert (Heta : enc_out rf = (fst (enc_out rf), snd (enc_out rf))).
             { exact (surjective_pairing (enc_out rf)). }
             rewrite Heta in Hord.
             apply (proj1 (PortRefOrder.leb_rel (enc_k ra) 0
                    (fst (enc_out rf)) (snd (enc_out rf)))) in Hord.
             destruct Hord as [Hlt | Heq2].
             { exact (Nat.lt_irrefl (fst (enc_out rf))
                    (Nat.lt_trans _ _ _ Hfo_lt Hlt)). }
             { destruct Heq2 as [Ha _].
               rewrite Ha in Hfo_lt.
               exact (Nat.lt_irrefl _ Hfo_lt). } }
           { simpl. reflexivity. } }
         rewrite <- Heq in Hnet3raw.
         exact Hnet3raw. }
        (* Step 12: add the link [((enc_k ra), 2) - (enc_out ra)] to [net3],
           changing the output port from [enc_out ra] to [((enc_k ra), 1)].
           [add_link_change_out] states the conclusion with the canonical
           [mk_link], which is exactly [net4]. *)
        assert (Hnet4 : net_ok net4 ctx ((enc_k ra), 1) k (S (enc_k ra))).
        { apply (add_link_change_out net3 ctx (enc_out ra) ((enc_k ra), 1)
               k (S (enc_k ra)) ((enc_k ra), 2) (enc_out ra)).
          { exact Hnet3. }
          { (* Hends: link_wf net3 ctx (enc_k ra) (fst (enc_out ra)) 2
                 (snd (enc_out ra)) *)
            split.
            { (* lwf_a: agent [enc_k ra] (label [A]) is present in [net3] *)
              left.
              unfold has_agent, net3.
              rewrite add_link_agent_label.
              unfold net2.
              rewrite add_agent_label.
              intro H. discriminate H. }
            { (* lwf_b: [enc_out ra] is a present-or-context port of [net3] *)
              destruct (proj1 (enc_out_valid ta (ds_ctx_a rd) (enc_k rf) Hrange_a))
                as [Hagra | Hctxa].
              { (* fst (enc_out ra) is an agent of [enc_net ra] *)
                left.
                unfold has_agent, net3.
                rewrite add_link_agent_label.
                apply (add_agent_preserves_has net1 (enc_k ra)
                       (fst (enc_out ra)) A).
                apply (has_agent_join_right (join (ds_net rd) (enc_net rf))
                       (enc_net ra) (fst (enc_out ra))).
                exact Hagra. }
              { (* enc_out ra is a context port of [ds_ctx_a rd] *)
                destruct (ds_ctx_a_elem ctx 0 tf ta k (enc_out ra) Hctxa)
                  as [Hpc | Hd].
                { (* In (enc_out ra) ctx *)
                  right.
                  assert (Het : (fst (enc_out ra), snd (enc_out ra))
                         = enc_out ra).
                  { destruct (enc_out ra) as [x y]. simpl. reflexivity. }
                  rewrite Het.
                  exact Hpc. }
                { (* enc_out ra = (d, 2): the agent at [d] is a [D]-agent *)
                  left.
                  destruct Hd as [d Hc]. destruct Hc as [Hd Heqd].
                  destruct Hd as [Hdlo Hdhi].
                  pose proof (f_equal fst Heqd) as Hf. simpl in Hf.
                  rewrite Hf.
                  unfold has_agent, net3.
                  rewrite add_link_agent_label.
                  apply (add_agent_preserves_has net1 (enc_k ra) d A).
                  apply (has_agent_join_left (join (ds_net rd) (enc_net rf))
                         (enc_net ra) d).
                  apply (has_agent_join_left (ds_net rd) (enc_net rf) d).
                  exact (ds_net_agent_range ctx 0 tf ta k d (conj Hdlo Hdhi)). } } }
            { (* lwf_pa: port 2 of agent [enc_k ra] (label [A], arity 2) *)
              intros la Hla.
              unfold net3 in Hla.
              rewrite add_link_agent_label in Hla.
              unfold net2 in Hla.
              rewrite add_agent_label in Hla.
              inversion Hla.
              simpl. lia. }
            { (* lwf_pb: port [snd (enc_out ra)] is in range for the agent at
                   [fst (enc_out ra)] *)
              intros la Hla.
              destruct (proj1 (enc_out_valid ta (ds_ctx_a rd) (enc_k rf) Hrange_a))
                as [Hagra | Hctxa].
              { (* fst (enc_out ra) is an agent of [enc_net ra] *)
                assert (Hneq : Nat.eqb (enc_k ra) (fst (enc_out ra)) = false).
                { destruct (Nat.eqb (enc_k ra) (fst (enc_out ra))) eqn:Hb.
                  { apply (proj1 (Nat.eqb_eq (enc_k ra) (fst (enc_out ra)))) in Hb.
                    rewrite Hb in Hfoa_fst.
                    exfalso.
                    exact (Nat.lt_irrefl _ Hfoa_fst). }
                  { reflexivity. } }
                unfold net3 in Hla.
                rewrite add_link_agent_label in Hla.
                unfold net2 in Hla.
                rewrite (agent_label_add_agent net1 (enc_k ra) (fst (enc_out ra)) A Hneq)
                  in Hla.
                unfold net1 in Hla.
                assert (Hlbl : agent_label lam_agent (enc_net ra) (fst (enc_out ra))
                       = Some la).
                { destruct (agent_label lam_agent (join (ds_net rd) (enc_net rf))
                           (fst (enc_out ra))) eqn:Hn1b.
                  { (* Some branch: contradicts id ranges *)
                    exfalso.
                    assert (Hnotds : agent_label lam_agent (ds_net rd)
                           (fst (enc_out ra)) = None).
                    { destruct (agent_label lam_agent (ds_net rd)
                           (fst (enc_out ra))) eqn:Hl.
                      { exfalso.
                        assert (Hha : has_agent lam_agent (ds_net rd)
                               (fst (enc_out ra))).
                        { unfold has_agent. rewrite Hl. discriminate. }
                        destruct Hrd as [_ _ _ Hids _ _ _].
                        pose proof (Hids (fst (enc_out ra)) Hha) as Hidsds.
                        destruct Hidsds as [_ Hhi].
                        pose proof (Hids_ra (fst (enc_out ra)) Hagra) as Hidsa.
                        destruct Hidsa as [Hloa _].
                        exact (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ Hhi
                               (Nat.le_trans _ _ _ Hdk_le_enc_k_rf Hloa))). }
                      { reflexivity. } }
                    assert (Hnotrf : agent_label lam_agent (enc_net rf)
                           (fst (enc_out ra)) = None).
                    { destruct (agent_label lam_agent (enc_net rf)
                           (fst (enc_out ra))) eqn:Hl.
                      { exfalso.
                        assert (Hha : has_agent lam_agent (enc_net rf)
                               (fst (enc_out ra))).
                        { unfold has_agent. rewrite Hl. discriminate. }
                        pose proof (Hids_rf (fst (enc_out ra)) Hha) as Hidsf.
                        destruct Hidsf as [_ Hhif].
                        pose proof (Hids_ra (fst (enc_out ra)) Hagra) as Hidsa.
                        destruct Hidsa as [Hloa _].
                        exact (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ Hhif Hloa)). }
                      { reflexivity. } }
                    rewrite (agent_label_join_right (ds_net rd) (enc_net rf)
                           (fst (enc_out ra)) Hnotds) in Hn1b.
                    rewrite Hnotrf in Hn1b.
                    discriminate. }
                  { (* None branch: net1 label = enc_net ra label *)
                    rewrite (agent_label_join_right (join (ds_net rd) (enc_net rf))
                           (enc_net ra) (fst (enc_out ra)) Hn1b) in Hla.
                    exact Hla. } }
                exact (proj2 (enc_out_valid ta (ds_ctx_a rd) (enc_k rf) Hrange_a)
                       la Hlbl). }
              { (* enc_out ra is a context port of [ds_ctx_a rd] *)
                destruct (ds_ctx_a_elem ctx 0 tf ta k (enc_out ra) Hctxa)
                  as [Hpc | Hd].
                { (* In (enc_out ra) ctx: [fst (enc_out ra) < k], but an agent
                     of [net3] has id [>= k] *)
                  exfalso.
                  assert (Hfk : fst (enc_out ra) < k).
                  { exact (Hfresh (enc_out ra) Hpc). }
                  assert (Hha : has_agent lam_agent net3 (fst (enc_out ra))).
                  { unfold has_agent. rewrite Hla. discriminate. }
                  unfold has_agent in Hha.
                  unfold net3 in Hha.
                  rewrite add_link_agent_label in Hha.
                  destruct Hnet3 as [_ _ _ Hids _ _ _].
                  pose proof (Hids (fst (enc_out ra)) Hha) as Hge.
                  destruct Hge as [Hlo _].
                  exact (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ Hfk Hlo)). }
                { (* enc_out ra = (d, 2): the agent at [d] is the [D]-agent *)
                  destruct Hd as [d Hc]. destruct Hc as [Hd Heqd].
                  destruct Hd as [Hdlo Hdhi].
                  pose proof (f_equal fst Heqd) as Hf. simpl in Hf.
                  rewrite Hf in Hla.
                  (* Hla : agent_label net3 d = Some la *)
                  assert (Hlbl : agent_label lam_agent net3 d = Some D).
                  { unfold net3.
                    rewrite add_link_agent_label.
                    unfold net2.
                    assert (Hneq : Nat.eqb (enc_k ra) d = false).
                    { destruct (Nat.eqb (enc_k ra) d) eqn:Hb.
                      { apply (proj1 (Nat.eqb_eq (enc_k ra) d)) in Hb.
                        rewrite <- Hb in Hdhi.
                        exfalso.
                        exact (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ Hdhi
                               (Nat.le_trans _ _ _ Hdk_le_enc_k_rf Hekf_le_ekra))). }
                      { reflexivity. } }
                    rewrite (agent_label_add_agent net1 (enc_k ra) d A Hneq).
                    unfold net1.
                    apply (agent_label_join_left (join (ds_net rd) (enc_net rf))
                           (enc_net ra) d D).
                    apply (agent_label_join_left (ds_net rd) (enc_net rf) d D).
                    exact (ds_D_label ctx 0 tf ta k d (conj Hdlo Hdhi)). }
                  rewrite Hlbl in Hla.
                  inversion Hla. subst la.
                  pose proof (f_equal snd Heqd) as Hs. simpl in Hs.
                  rewrite Hs.
                  simpl. lia. } } } }
          { (* Hfree: neither end is used in [net3]. The only link of
               [net3] not in [net2] is [mk_link ((enc_k ra), 0) (enc_out rf)],
               whose ends are [enc_out rf] and [((enc_k ra), 0)]; neither is
               [((enc_k ra), 2)] nor [enc_out ra]. *)
            split.
            { (* ((enc_k ra), 2) is free in [net3] *)
              intro Hpu.
              destruct Hpu as [l [Hlin Hlend]].
              cbn in Hlin.
              destruct Hlin as [Hl1 | Hl2].
              { (* l = mk_link ((enc_k ra), 0) (enc_out rf) *)
                subst l.
                unfold mk_link in Hlend.
                destruct (PortRefOrder.leb ((enc_k ra), 0) (enc_out rf))
                  eqn:Hord.
                { (* canonical: ((enc_k ra), 0) <= enc_out rf *)
                  destruct Hlend as [Ht1 | Ht2].
                  { (* ((enc_k ra), 0) = ((enc_k ra), 2) *)
                    pose proof (f_equal snd Ht1) as Hs. cbn in Hs. discriminate Hs. }
                  { (* enc_out rf = ((enc_k ra), 2) *)
                    pose proof (f_equal fst Ht2) as Hf. simpl in Hf.
                    rewrite Hf in Hfo_lt.
                    exact (Nat.lt_irrefl _ Hfo_lt). } }
                { (* reversed: enc_out rf < ((enc_k ra), 0) *)
                  destruct Hlend as [Ht1 | Ht2].
                  { (* enc_out rf = ((enc_k ra), 2) *)
                    pose proof (f_equal fst Ht1) as Hf. simpl in Hf.
                    rewrite Hf in Hfo_lt.
                    exact (Nat.lt_irrefl _ Hfo_lt). }
                  { (* ((enc_k ra), 0) = ((enc_k ra), 2) *)
                    pose proof (f_equal snd Ht2) as Hs. cbn in Hs. discriminate Hs. } } }
              { (* l is an old link of [net2] *)
                exfalso.
                assert (Hpu2 : port_used lam_agent net2 ((enc_k ra), 2)).
                { exists l. split. { exact Hl2. } { exact Hlend. } }
                change (port_used lam_agent net1 ((enc_k ra), 2)) in Hpu2.
                destruct Hpu2 as [l' [Hl'in Hl'end]].
                destruct l' as [[a p] [b q]].
                simpl in Hl'end.
                destruct Hl'end as [Hl1' | Hl2'].
                { inversion Hl1'. subst a p.
                  destruct Hnet1 as [Hrel1 Hpuamo1 Hnpu1 Hids1 Hkle1 Hctxp1 Hctxp1'].
                  destruct Hrel1 as [Hnd Hlinks1 Hinject1 Hcanon01 Hends01].
                  assert (Hwf : link_wf net1 ctx (enc_k ra) b 2 q).
                  { exact (Hlinks1 (enc_k ra) b 2 q Hl'in). }
                  destruct Hwf as [Hwa _ _ _].
                  destruct Hwa as [Hha | Hhc].
                  { apply (Hids1 (enc_k ra)) in Hha. lia. }
                  { assert (Hfk : enc_k ra < k).
                    { exact (Hfresh (enc_k ra, 2) Hhc). }
                    exact (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ Hfk Hkle1)). } }
                { inversion Hl2'. subst b q.
                  destruct Hnet1 as [Hrel1 Hpuamo1 Hnpu1 Hids1 Hkle1 Hctxp1 Hctxp1'].
                  destruct Hrel1 as [Hnd Hlinks1 Hinject1 Hcanon01 Hends01].
                  assert (Hwf : link_wf net1 ctx a (enc_k ra) p 2).
                  { exact (Hlinks1 a (enc_k ra) p 2 Hl'in). }
                  destruct Hwf as [_ Hwb _ _].
                  destruct Hwb as [Hhb | Hhc].
                  { apply (Hids1 (enc_k ra)) in Hhb. lia. }
                  { assert (Hfk : enc_k ra < k).
                    { exact (Hfresh (enc_k ra, 2) Hhc). }
                    exact (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ Hfk Hkle1)). } } } }
            { (* enc_out ra is free in [net3] *)
              intro Hpu.
              destruct Hpu as [l [Hlin Hlend]].
              cbn in Hlin.
              destruct Hlin as [Hl1 | Hl2].
              { (* l = mk_link ((enc_k ra), 0) (enc_out rf) *)
                subst l.
                unfold mk_link in Hlend.
                destruct (PortRefOrder.leb ((enc_k ra), 0) (enc_out rf))
                  eqn:Hord.
                { destruct Hlend as [Ht1 | Ht2].
                  { (* ((enc_k ra), 0) = enc_out ra *)
                    pose proof (f_equal fst Ht1) as Hf. simpl in Hf.
                    rewrite Hf in Hfoa_fst.
                    exact (Nat.lt_irrefl _ Hfoa_fst). }
                  { (* enc_out rf = enc_out ra *)
                    apply Hfo_neq. exact Ht2. } }
                { destruct Hlend as [Ht1 | Ht2].
                  { (* enc_out ra = enc_out rf *)
                    apply Hfo_neq. exact Ht1. }
                  { (* enc_out ra = ((enc_k ra), 0) *)
                    pose proof (f_equal fst Ht2) as Hf. simpl in Hf.
                    rewrite Hf in Hfoa_fst.
                    exact (Nat.lt_irrefl _ Hfoa_fst). } } }
              { (* l is an old link of [net2] *)
                exfalso.
                assert (Hpu2 : port_used lam_agent net2 (enc_out ra)).
                { exists l. split. { exact Hl2. } { exact Hlend. } }
                change (port_used lam_agent net1 (enc_out ra)) in Hpu2.
                destruct Hnet1 as [_ _ Hnpu _ _ _ _].
                apply Hnpu. exact Hpu2. } } }
          { (* Hdiff: the two ends are distinct *)
            intro Heq.
            pose proof (f_equal fst Heq) as Hf. simpl in Hf.
            rewrite Hf in Hfoa_fst.
            exact (Nat.lt_irrefl _ Hfoa_fst). }
          { (* Hout': the link does not touch [((enc_k ra), 1)] *)
            intro Htouch.
            apply mk_link_end_cases in Htouch.
            destruct Htouch as [Ht | Ht].
            { (* ((enc_k ra), 1) = ((enc_k ra), 2) *)
              pose proof (f_equal snd Ht) as Hs. cbn in Hs. discriminate Hs. }
            { (* ((enc_k ra), 1) = enc_out ra *)
              pose proof (f_equal fst Ht) as Hf. simpl in Hf.
              rewrite Hf in Hfoa_fst.
              exact (Nat.lt_irrefl _ Hfoa_fst). } }
          { (* Hout'_free: [((enc_k ra), 1)] is free in [net3] *)
            intro Hpu.
            destruct Hpu as [l [Hlin Hlend]].
            cbn in Hlin.
            destruct Hlin as [Hl1 | Hl2].
            { (* l is the new link: mk_link ((enc_k ra), 0) (enc_out rf) *)
              subst l.
              apply mk_link_end_cases in Hlend.
              destruct Hlend as [Ht1 | Ht2].
              { (* ((enc_k ra), 1) = ((enc_k ra), 0) *)
                pose proof (f_equal snd Ht1) as Hs. cbn in Hs. discriminate Hs. }
              { (* ((enc_k ra), 1) = enc_out rf *)
                pose proof (f_equal fst Ht2) as Hf. simpl in Hf.
                rewrite Hf in Hfo_lt.
                exact (Nat.lt_irrefl _ Hfo_lt). } }
            { (* l is an old link of [net2] *)
              exfalso.
              assert (Hpu2 : port_used lam_agent net2 ((enc_k ra), 1)).
              { exists l. split. { exact Hl2. } { exact Hlend. } }
              change (port_used lam_agent net1 ((enc_k ra), 1)) in Hpu2.
              destruct Hpu2 as [l' [Hl'in Hl'end]].
              destruct l' as [[a p] [b q]].
              simpl in Hl'end.
              destruct Hl'end as [Hl1' | Hl2'].
              { inversion Hl1'. subst a p.
                destruct Hnet1 as [Hrel1 Hpuamo1 Hnpu1 Hids1 Hkle1 Hctxp1 Hctxp1'].
                destruct Hrel1 as [Hnd Hlinks1 Hinject1 Hcanon01 Hends01].
                assert (Hwf : link_wf net1 ctx (enc_k ra) b 1 q).
                { exact (Hlinks1 (enc_k ra) b 1 q Hl'in). }
                destruct Hwf as [Hwa _ _ _].
                destruct Hwa as [Hha | Hhc].
                { apply (Hids1 (enc_k ra)) in Hha. lia. }
                { assert (Hfk : enc_k ra < k).
                  { exact (Hfresh (enc_k ra, 1) Hhc). }
                  exact (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ Hfk Hkle1)). } }
              { inversion Hl2'. subst b q.
                destruct Hnet1 as [Hrel1 Hpuamo1 Hnpu1 Hids1 Hkle1 Hctxp1 Hctxp1'].
                destruct Hrel1 as [Hnd Hlinks1 Hinject1 Hcanon01 Hends01].
                assert (Hwf : link_wf net1 ctx a (enc_k ra) p 1).
                { exact (Hlinks1 a (enc_k ra) p 1 Hl'in). }
                destruct Hwf as [_ Hwb _ _].
                destruct Hwb as [Hhb | Hhc].
                { apply (Hids1 (enc_k ra)) in Hhb. lia. }
                { assert (Hfk : enc_k ra < k).
                  { exact (Hfresh (enc_k ra, 1) Hhc). }
                  exact (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ Hfk Hkle1)). } } } } }
        exact Hnet4.
       }
    { (* unused-variable property *)
      intros n Hn Huc.
      simpl in Huc.
      (* [Huc : use_count tf n + use_count ta n = 0] *)
      assert (Hucf : use_count tf n = 0). { lia. }
      assert (Hucat : use_count ta n = 0). { lia. }
      (* Slot [n] is not shared: sharing would mean both [tf] and [ta] use
         it, contradicting [Huc]. *)
      assert (Hns : ~ (Nat.ltb 0 (use_count tf (0 + n)) = true
                /\ Nat.ltb 0 (use_count ta (0 + n)) = true)).
      { intro Hsh.
        rewrite Nat.add_0_l in Hsh.
        destruct Hsh as [Htf _].
        apply (proj1 (Nat.ltb_lt 0 (use_count tf n))) in Htf.
        rewrite Hucf in Htf.
        lia. }
      (* Non-shared slots pass through unchanged in both prepared contexts. *)
      assert (Hsame_f : nth_port (ds_ctx_f rd) n = nth_port ctx n).
      { exact (proj1 (prepare_Ds_nonshared ctx 0 tf ta k n Hn Hns)). }
      assert (Hsame_a : nth_port (ds_ctx_a rd) n = nth_port ctx n).
      { exact (proj2 (prepare_Ds_nonshared ctx 0 tf ta k n Hn Hns)). }
      assert (Hlen_f : length (ds_ctx_f rd) = length ctx).
      { exact (proj1 (prepare_Ds_len ctx 0 tf ta k)). }
      assert (Hlen_a : length (ds_ctx_a rd) = length ctx).
      { exact (proj2 (prepare_Ds_len ctx 0 tf ta k)). }
      assert (Hn_f : n < length (ds_ctx_f rd)). { rewrite Hlen_f. exact Hn. }
      assert (Hn_a : n < length (ds_ctx_a rd)). { rewrite Hlen_a. exact Hn. }
      assert (Hrange_f : in_range tf (length (ds_ctx_f rd))).
      { rewrite Hlen_f. exact Hrf. }
      assert (Hrange_a : in_range ta (length (ds_ctx_a rd))).
      { rewrite Hlen_a. exact Hra. }
      (* The sub-encodings leave unused context ports free. *)
      assert (Henc_tf : encode_ok tf (ds_ctx_f rd) (ds_k rd)
                          (fun pr Hpr => ds_ctx_f_fresh ctx 0 tf ta k Hfresh pr Hpr)
                          (ds_ctx_f_nodup ctx 0 tf ta k Hfresh Hnodup)
                          Hrange_f).
      { exact (IHtf (ds_ctx_f rd) (ds_k rd)
                     (fun pr Hpr => ds_ctx_f_fresh ctx 0 tf ta k Hfresh pr Hpr)
                     (ds_ctx_f_nodup ctx 0 tf ta k Hfresh Hnodup)
                     Hrange_f). }
      destruct Henc_tf as [_ Hrf_uc].
      assert (Hdk_le_enc_k_rf : ds_k rd <= enc_k rf).
      { exact (enc_k_ge tf (ds_ctx_f rd) (ds_k rd)). }
      assert (Henc_ta : encode_ok ta (ds_ctx_a rd) (enc_k rf)
                          (fun pr Hpr => Nat.lt_le_trans _ _ _ (ds_ctx_a_fresh ctx 0 tf ta k Hfresh pr Hpr) Hdk_le_enc_k_rf)
                          (ds_ctx_a_nodup ctx 0 tf ta k Hfresh Hnodup)
                          Hrange_a).
      { exact (IHa (ds_ctx_a rd) (enc_k rf)
                     (fun pr Hpr => Nat.lt_le_trans _ _ _ (ds_ctx_a_fresh ctx 0 tf ta k Hfresh pr Hpr) Hdk_le_enc_k_rf)
                     (ds_ctx_a_nodup ctx 0 tf ta k Hfresh Hnodup)
                     Hrange_a). }
      destruct Henc_ta as [_ Hra_uc].
      (* Agent ids only grow: [k <= ds_k rd <= enc_k rf <= enc_k ra]. *)
      assert (Hkle_ra : k <= enc_k ra).
      { exact (Nat.le_trans _ _ _
                 (Nat.le_trans _ _ _ (ds_k_ge ctx 0 tf ta k)
                                   (enc_k_ge tf (ds_ctx_f rd) (ds_k rd)))
                 (enc_k_ge ta (ds_ctx_a rd) (enc_k rf))). }
      intro Hpu.
      destruct Hpu as [l [Hlin Hlend]].
      change (In l (nt_links net4)) in Hlin.
      cbn in Hlin.
      destruct Hlin as [Hl4 | Hl3].
      { (* l is the link [mk_link ((enc_k ra), 2) (enc_out ra)] added last *)
        subst l.
        apply (mk_link_end_cases ((enc_k ra), 2) (enc_out ra) (nth_port ctx n))
          in Hlend.
        destruct Hlend as [Ht1 | Ht2].
        { (* nth_port ctx n = ((enc_k ra), 2): id [enc_k ra >= k] but context
             ports have id [< k] *)
          pose proof (f_equal fst Ht1) as Hf. simpl in Hf.
          assert (Hfk : fst (nth_port ctx n) < k).
          { exact (Hfresh (nth_port ctx n) (nth_port_In ctx n Hn)). }
          rewrite Hf in Hfk.
          exact (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ Hfk Hkle_ra)). }
        { (* nth_port ctx n = enc_out ra: then [ta] uses variable [n] *)
          symmetry in Ht2.
          rewrite <- Hsame_a in Ht2.
          pose proof (enc_out_ctx_implies_used ta (ds_ctx_a rd) (enc_k rf) n
                     (fun pr Hpr => Nat.lt_le_trans _ _ _ (ds_ctx_a_fresh ctx 0 tf ta k Hfresh pr Hpr) Hdk_le_enc_k_rf)
                     (ds_ctx_a_nodup ctx 0 tf ta k Hfresh Hnodup)
                     Hrange_a Hn_a) as Himp.
          apply Himp in Ht2.
          lia. } }
      { (* l is a link of [net3] *)
        cbn in Hl3.
        destruct Hl3 as [Hl3' | Hl2].
        { (* l is the link [mk_link ((enc_k ra), 0) (enc_out rf)] *)
          subst l.
          apply (mk_link_end_cases ((enc_k ra), 0) (enc_out rf) (nth_port ctx n))
            in Hlend.
          destruct Hlend as [Ht1 | Ht2].
          { (* nth_port ctx n = ((enc_k ra), 0) *)
            pose proof (f_equal fst Ht1) as Hf. simpl in Hf.
            assert (Hfk : fst (nth_port ctx n) < k).
            { exact (Hfresh (nth_port ctx n) (nth_port_In ctx n Hn)). }
            rewrite Hf in Hfk.
            exact (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ Hfk Hkle_ra)). }
          { (* nth_port ctx n = enc_out rf: then [tf] uses variable [n] *)
            symmetry in Ht2.
            rewrite <- Hsame_f in Ht2.
            pose proof (enc_out_ctx_implies_used tf (ds_ctx_f rd) (ds_k rd) n
                       (fun pr Hpr => ds_ctx_f_fresh ctx 0 tf ta k Hfresh pr Hpr)
                       (ds_ctx_f_nodup ctx 0 tf ta k Hfresh Hnodup)
                       Hrange_f Hn_f) as Himp.
            apply Himp in Ht2.
            lia. } }
        { (* l is a link of [net2], hence of [net1] *)
          change (In l (nt_links net1)) in Hl2.
          assert (Hpu1 : port_used lam_agent net1 (nth_port ctx n)).
          { exists l. split. { exact Hl2. } { exact Hlend. } }
          destruct (port_used_join_split (join (ds_net rd) (enc_net rf))
                 (enc_net ra) (nth_port ctx n) Hpu1) as [Hpu12 | Hpu_ra].
          { destruct (port_used_join_split (ds_net rd) (enc_net rf)
                 (nth_port ctx n) Hpu12) as [Hpu_ds | Hpu_rf].
            { (* the link is in the [D]-net *)
              destruct Hpu_ds as [l' [Hl'in Hl'end]].
              pose proof (ds_net_link_char ctx 0 tf ta k l' Hl'in) as Hchar.
              destruct Hchar as [d Hinner].
              destruct Hinner as [p Hc].
              destruct Hc as [Hd Hc2].
              destruct Hc2 as [Hp Hl].
              rewrite Hl in Hl'end.
              apply (mk_link_end_cases (d, 0) p (nth_port ctx n)) in Hl'end.
              destruct Hl'end as [Heq1 | Heq2].
              { (* nth_port ctx n = (d, 0): [k <= d] but context ports
                   have id [< k] *)
                pose proof (f_equal fst Heq1) as Hf. simpl in Hf.
                assert (Hfk : fst (nth_port ctx n) < k).
                { exact (Hfresh (nth_port ctx n) (nth_port_In ctx n Hn)). }
                rewrite Hf in Hfk.
                destruct Hd as [Hdlo _].
                exact (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ Hfk Hdlo)). }
              { (* nth_port ctx n = p: a [D]-net link end cannot be a
                   [ds_ctx_f] port *)
                symmetry in Heq2.
                subst p.
                rewrite Hl in Hl'in.
                assert (Hinf : In (nth_port ctx n) (ds_ctx_f rd)).
                { rewrite <- Hsame_f. apply nth_port_In. exact Hn_f. }
                apply (ds_net_link_notin_f ctx 0 tf ta k Hfresh Hnodup d
                       (nth_port ctx n) Hl'in Hp) in Hinf.
                exact Hinf. } }
            { (* the link is in [enc_net rf] *)
              pose proof (Hrf_uc n Hn_f Hucf) as Hnpu_rf.
              apply Hnpu_rf.
              rewrite <- Hsame_f in Hpu_rf.
              exact Hpu_rf. } }
          { (* the link is in [enc_net ra] *)
            pose proof (Hra_uc n Hn_a Hucat) as Hnpu_ra.
            apply Hnpu_ra.
            rewrite <- Hsame_a in Hpu_ra.
            exact Hpu_ra. } } }
    }
Qed.
