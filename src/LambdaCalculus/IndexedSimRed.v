(**
 * IndexedSimRed — one indexed beta step, decoded.
 *
 * Proves [beta_sim_decode_idx]: firing the [IA |><| IA] rule on the
 * encoding of [App (Abs M) N] yields a net whose [decode] is
 * [subst N M] (the [Huet.Terms.subst], argument first).
 *
 * **Scope.** This is a single-rule result, and only a decode equality.
 * The net after the step shares the encoding of [N] between every use
 * of the bound variable and carries stale [ID] tags, so it is not a
 * fresh encoding of [subst N M]; no round-trip claim is made for it.
 * The proof works in an ambient net: [idx_decode_subst] decodes the
 * body [M] in a net extending its encoding except for the two agents
 * of the redex, with the binder port [(b, 2)] rewired to the argument
 * output, and [idx_splice_subst_decode_aux] discharges that ambient
 * statement for the actual splice at the empty context. The argument
 * [N] is decoded by [idx_decode_lift], the lift-generalisation of
 * [idx_decode_aux].
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Lists.List.
Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.micromega.Lia.
Require Import LamaGraph.INet.Net.
Require Import LamaGraph.INet.Agent.
Require Import LamaGraph.INet.NetIso.
Require Import LamaGraph.INet.Freshen.
Require Import LamaGraph.INet.Boundary.
Require Import LamaGraph.INet.WireResolve.
Require Import LamaGraph.INet.WireResolveProps.
Require Import LamaGraph.INet.Rewire.
Require Import LamaGraph.INet.RawSplice.
Require Import LamaGraph.INet.SpliceWf.
Require Import LamaGraph.INet.Step.
Require Import LamaGraph.LambdaCalculus.Huet.Terms.
Require Import LamaGraph.LambdaCalculus.IndexedAgents.
Require Import LamaGraph.LambdaCalculus.IndexedEncode.
Require Import LamaGraph.LambdaCalculus.IndexedDecode.

Open Scope type_scope.
Open Scope nat_scope.

Arguments mkNet {A} _ _.

(**************************************************************************)
(** ** Small computational facts about [subst_rec] and [lift_rec] *)

(** [relocate i 0 m] is [m + i]. *)
Lemma relocate_0 : forall i m, relocate i 0 m = m + i.
Proof.
  intros i m. unfold relocate.
  destruct (Test.test 0 i) as [Hle | Hgt].
  - simpl. lia.
  - exfalso. lia.
Qed.

(** [lift_rec N 0 m] sends [Ref i] to [Ref (m + i)]. *)
Lemma lift_rec_ref_0 : forall i m, lift_rec (Ref i) 0 m = Ref (m + i).
Proof. intros i m. simpl. rewrite relocate_0. reflexivity. Qed.

(** [subst_rec (Ref i) N depth] for [i < depth] is [Ref i]. *)
Lemma subst_rec_ref_lt : forall i N depth, i < depth ->
  subst_rec (Ref i) N depth = Ref i.
Proof.
  intros i N depth Hi. simpl. unfold insert_Ref.
  destruct (Test.compare depth i) as [[Hlt | Heq] | Hgt].
  - exfalso. lia.
  - exfalso. lia.
  - reflexivity.
Qed.

(** [subst_rec (Ref i) N depth] for [depth < i] is [Ref (pred i)]. *)
Lemma subst_rec_ref_gt : forall i N depth, depth < i ->
  subst_rec (Ref i) N depth = Ref (pred i).
Proof.
  intros i N depth Hi. simpl. unfold insert_Ref.
  destruct (Test.compare depth i) as [[Hlt | Heq] | Hgt].
  - reflexivity.
  - exfalso. lia.
  - exfalso. lia.
Qed.

(** [subst_rec (Ref depth) N depth] is [lift_rec N 0 depth]. *)
Lemma subst_rec_ref_eq : forall depth N,
  subst_rec (Ref depth) N depth = lift_rec N 0 depth.
Proof.
  intros depth N. simpl. unfold insert_Ref.
  destruct (Test.compare depth depth) as [[Hlt | Heq] | Hgt].
  - exfalso. lia.
  - reflexivity.
  - exfalso. lia.
Qed.

(**************************************************************************)
(** ** Agent ids in an encoding *)

(** Every agent of [encode_aux t ctx k lvl] has id in [[k, enc_k)). *)
Lemma idx_encode_aux_agent_range : forall t ctx k lvl a lbl,
  In (a, lbl) (nt_agents (enc_net (encode_aux t ctx k lvl))) ->
  k <= a /\ a < enc_k (encode_aux t ctx k lvl).
Proof.
  induction t as [i0 | body IH | f IHf a0 IHa]; intros ctx k lvl a lbl Hin.
  - simpl in Hin. contradiction.
  - cbn [encode_aux] in Hin |- *.
    destruct (length (occ_levels body 0 lvl)) as [|[| m]] eqn:Hlen; simpl in Hin.
    + destruct (encode_aux body (nil :: ctx) (S k) lvl) as [netb outb ctxb kb] eqn:Hb.
      simpl in Hin.
      destruct Hin as [Hin | [Hin | Hin]].
      * injection Hin as Ha _. subst a. simpl.
        pose proof (idx_enc_k_ge body (nil :: ctx) (S k) lvl) as Hge. rewrite Hb in Hge. simpl in Hge.
        split; lia.
      * injection Hin as Ha _. subst a. simpl.
        pose proof (idx_enc_k_ge body (nil :: ctx) (S k) lvl) as Hge. rewrite Hb in Hge. simpl in Hge.
        split; lia.
      * destruct (IH (nil :: ctx) (S k) lvl a lbl) as [H1 H2].
        { rewrite Hb. simpl. exact Hin. }
        rewrite Hb in H2. simpl in H2. simpl. split; lia.
    + destruct (encode_aux body (((k, 2) :: nil) :: ctx) (S k) lvl) as
        [netb outb ctxb kb] eqn:Hb.
      simpl in Hin.
      destruct Hin as [Hin | Hin]; [|].
      * injection Hin as Ha _. subst a. simpl.
        pose proof (idx_enc_k_ge body (((k, 2) :: nil) :: ctx) (S k) lvl) as Hge.
        rewrite Hb in Hge. simpl in Hge. split; lia.
      * destruct (IH (((k, 2) :: nil) :: ctx) (S k) lvl a lbl) as [H1 H2].
        { rewrite Hb. simpl. exact Hin. }
        rewrite Hb in H2. simpl in H2. simpl. split; lia.
    + destruct (build_tree (occ_levels body 0 lvl) (S k) lvl) as
        [oo | tnet troot tports tk] eqn:Htree; simpl in Hin.
      * destruct (encode_aux body (((k, 2) :: nil) :: ctx) (S k) lvl) as
          [netb outb ctxb kb] eqn:Hb.
        simpl in Hin.
        destruct Hin as [Hin | Hin]; [|].
        -- injection Hin as Ha _. subst a. simpl.
           pose proof (idx_enc_k_ge body (((k, 2) :: nil) :: ctx) (S k) lvl) as Hge.
           rewrite Hb in Hge. simpl in Hge. split; lia.
        -- destruct (IH (((k, 2) :: nil) :: ctx) (S k) lvl a lbl) as [H1 H2].
           { rewrite Hb. simpl. exact Hin. }
           rewrite Hb in H2. simpl in H2. simpl. split; lia.
      * destruct (encode_aux body (tports :: ctx) tk lvl) as
          [netb outb ctxb kb] eqn:Hb.
        simpl in Hin.
        destruct Hin as [Hin | Hin].
        -- injection Hin as Ha _. subst a. simpl.
           pose proof (build_tree_id_range (occ_levels body 0 lvl) (S k) lvl
                       tnet troot tports tk ltac:(rewrite Hlen; lia) Htree) as [_ [Hk _]].
           pose proof (idx_enc_k_ge body (tports :: ctx) tk lvl) as Hge.
           rewrite Hb in Hge. simpl in Hge. split; lia.
        -- apply in_app_or in Hin. destruct Hin as [Hin | Hin].
           ++ pose proof (build_tree_id_range (occ_levels body 0 lvl) (S k) lvl
                           tnet troot tports tk ltac:(rewrite Hlen; lia) Htree) as [Hag [Hk _]].
              specialize (Hag a lbl Hin).
              pose proof (idx_enc_k_ge body (tports :: ctx) tk lvl) as Hge.
              rewrite Hb in Hge. simpl in Hge. simpl. split; lia.
           ++ destruct (IH (tports :: ctx) tk lvl a lbl) as [H1 H2].
              { rewrite Hb. simpl. exact Hin. }
              rewrite Hb in H2. simpl in H2.
              pose proof (build_tree_id_range (occ_levels body 0 lvl) (S k) lvl
                          tnet troot tports tk ltac:(rewrite Hlen; lia) Htree) as [_ [Hk _]].
              simpl. split; lia.
  - cbn [encode_aux] in Hin |- *.
    destruct (encode_aux f ctx k lvl) as [netf outf ctxf kf] eqn:Hf.
    destruct (encode_aux a0 ctxf kf (S lvl)) as [neta outa ctxa ka] eqn:Ha.
    simpl in Hin.
    destruct Hin as [Hin | Hin]; [|].
    + injection Hin as Ha' _. subst a. rewrite Ha. simpl.
      pose proof (idx_enc_k_ge f ctx k lvl) as H1. rewrite Hf in H1. simpl in H1.
      pose proof (idx_enc_k_ge a0 ctxf kf (S lvl)) as Hge. rewrite Ha in Hge. simpl in Hge.
      rewrite Ha. simpl. split; lia.
    + apply in_app_or in Hin. destruct Hin as [Hin | Hin].
      * destruct (IHf ctx k lvl a lbl) as [H1 H2].
        { rewrite Hf. simpl. exact Hin. }
        rewrite Hf in H2. simpl in H2. simpl. rewrite Ha. simpl.
        pose proof (idx_enc_k_ge a0 ctxf kf (S lvl)) as Hge. rewrite Ha in Hge. simpl in Hge. split; lia.
      * destruct (IHa ctxf kf (S lvl) a lbl) as [H1 H2].
        { rewrite Ha. simpl. rewrite Ha in Hin. simpl in Hin. exact Hin. }
        rewrite Ha in H2. simpl in H2. simpl. rewrite Ha. simpl.
        pose proof (idx_enc_k_ge f ctx k lvl) as Hkf. rewrite Hf in Hkf. simpl in Hkf.
        split; lia.
Qed.

(**************************************************************************)
(** ** The binder rewire and splice extension *)

(** [binder_rewire b arg_out p] sends the binder port [(b, 2)] to
    [arg_out] and fixes every other port. *)
Definition binder_rewire (b : nat) (arg_out : port_ref) (p : port_ref) : port_ref :=
  if Net.port_ref_eqb p (b, 2) then arg_out else p.

Lemma binder_rewire_self : forall b arg_out,
  binder_rewire b arg_out (b, 2) = arg_out.
Proof.
  intros b arg_out. unfold binder_rewire.
  rewrite (proj2 (Net.port_ref_eqb_spec (b, 2) (b, 2)) eq_refl). reflexivity.
Qed.

Lemma binder_rewire_neq : forall b arg_out p, p <> (b, 2) ->
  binder_rewire b arg_out p = p.
Proof.
  intros b arg_out p Hp. unfold binder_rewire.
  destruct (Net.port_ref_eqb p (b, 2)) eqn:Heq.
  - apply (port_ref_eqb_true p (b, 2)) in Heq. exfalso. apply Hp. exact Heq.
  - reflexivity.
Qed.

(** [idx_splice_extends Nsp M b ka arg_out] says the ambient net [Nsp]
    has the agents of [M] (except those of the redex agents [b] and
    [ka]) with the same labels, and that a link of [M] whose queried
    end avoids [b] and [ka] is present in [Nsp] with its far end
    rewired by [binder_rewire b arg_out]. This is the form of
    extension the splice actually satisfies: links incident to [b]
    or [ka] are dropped or rejoined by the wire, not preserved. *)
Definition idx_splice_extends (Nsp M : Net idx_agent) (b ka : nat)
    (arg_out : port_ref) : Prop :=
  (forall a lbl, In (a, lbl) (nt_agents M) -> a <> b -> a <> ka ->
     agent_label idx_agent Nsp a = Some lbl) /\
  (forall pr q, (exists l, In l (nt_links M) /\ link_end l pr /\ (fst l = q \/ snd l = q)) ->
     pr <> q -> fst pr <> b -> fst pr <> ka ->
     link_partner Nsp pr = Some (binder_rewire b arg_out q)).

Lemma idx_splice_extends_add_agent : forall Nsp M a lbl b ka arg_out,
  idx_splice_extends Nsp (idx_add_agent M a lbl) b ka arg_out ->
  idx_splice_extends Nsp M b ka arg_out.
Proof.
  intros Nsp M a0 lbl b ka arg_out [Hlab Hlink]. split.
  - intros x lx Hin Hx1 Hx2. apply (Hlab x lx). simpl. right. exact Hin. exact Hx1. exact Hx2.
  - intros pr q Hlink' Hprq H1 H2. apply (Hlink pr q); [exact Hlink' | exact Hprq | exact H1 | exact H2].
Qed.

Lemma idx_splice_extends_add_link : forall Nsp M l b ka arg_out,
  idx_splice_extends Nsp (idx_add_link M l) b ka arg_out ->
  idx_splice_extends Nsp M b ka arg_out.
Proof.
  intros Nsp M l b ka arg_out [Hlab Hlink]. split.
  - intros x lx Hin H1 H2. apply (Hlab x lx). exact Hin. exact H1. exact H2.
  - intros pr q Hlink' Hprq H1 H2. apply (Hlink pr q).
    + destruct Hlink' as [l' [Hin [He Heq]]]. exists l'. split; [simpl; right; exact Hin | split; assumption].
    + exact Hprq.
    + exact H1.
    + exact H2.
Qed.

Lemma idx_splice_extends_join_left : forall Nsp M1 M2 b ka arg_out,
  idx_splice_extends Nsp (idx_join M1 M2) b ka arg_out ->
  idx_splice_extends Nsp M1 b ka arg_out.
Proof.
  intros Nsp M1 M2 b ka arg_out [Hlab Hlink]. split.
  - intros x lx Hin H1 H2. apply (Hlab x lx). simpl. apply in_or_app. left. exact Hin. exact H1. exact H2.
  - intros pr q Hlink' Hprq H1 H2. apply (Hlink pr q).
    + destruct Hlink' as [l' [Hin [He Heq]]]. exists l'. split; [simpl; apply in_or_app; left; exact Hin | split; assumption].
    + exact Hprq.
    + exact H1.
    + exact H2.
Qed.

Lemma idx_splice_extends_join_right : forall Nsp M1 M2 b ka arg_out,
  idx_splice_extends Nsp (idx_join M1 M2) b ka arg_out ->
  idx_splice_extends Nsp M2 b ka arg_out.
Proof.
  intros Nsp M1 M2 b ka arg_out [Hlab Hlink]. split.
  - intros x lx Hin H1 H2. apply (Hlab x lx). simpl. apply in_or_app. right. exact Hin. exact H1. exact H2.
  - intros pr q Hlink' Hprq H1 H2. apply (Hlink pr q).
    + destruct Hlink' as [l' [Hin [He Heq]]]. exists l'. split; [simpl; apply in_or_app; right; exact Hin | split; assumption].
    + exact Hprq.
    + exact H1.
    + exact H2.
Qed.

(** A duplication chain in the sub-net [M] transfers to [Nsp], with
    both ends rewired. The first end of a non-trivial chain is an
    [ID] output, hence is never [(b, 2)] (every agent of [M] has id
    at least [k] and [b < k]), and the partner of [(d, 0)] in [Nsp]
    is the rewired partner in [M] by [idx_splice_extends]. *)
Lemma link_partner_rec_neq : forall (ls : list (port_ref * port_ref)) (pr q : port_ref),
  (forall l, In l ls -> fst l <> snd l) ->
  link_partner_rec pr ls = Some q -> pr <> q.
Proof.
  induction ls as [| [x y] rest IH]; intros pr q Hne Hrec; simpl in Hrec.
  - discriminate.
  - destruct (Net.port_ref_eqb x pr) eqn:Ex.
    + apply port_ref_eqb_true in Ex. subst x. injection Hrec as Hrec. subst y.
      exact (Hne (pr, q) (or_introl eq_refl)).
    + destruct (Net.port_ref_eqb y pr) eqn:Ey.
      * apply port_ref_eqb_true in Ey. subst y. injection Hrec as Hrec. subst x.
        intro Hc. apply (Hne (q, pr) (or_introl eq_refl)). symmetry. exact Hc.
      * apply (IH pr q); [intros l Hl; apply Hne; right; exact Hl | exact Hrec].
Qed.

Lemma link_partner_neq : forall (N : Net idx_agent)
    (Hwf : well_formed idx_agent idx_arity N) (pr q : port_ref),
  link_partner N pr = Some q -> pr <> q.
Proof.
  intros N Hwf pr q H. unfold link_partner in H.
  apply (link_partner_rec_neq (nt_links N) pr q); [| exact H].
  intros l Hin. apply (wf_ends Hwf l Hin).
Qed.

Lemma dup_chain_transfer : forall (Nsp M : Net idx_agent) (b ka : nat)
    (arg_out : port_ref) (k : nat),
  b < k ->
  well_formed idx_agent idx_arity M ->
  idx_splice_extends Nsp M b ka arg_out ->
  (forall a lbl, In (a, lbl) (nt_agents M) -> k <= a < ka) ->
  forall p q l, dup_chain_len M p q l ->
  dup_chain_len Nsp (binder_rewire b arg_out p)
                     (binder_rewire b arg_out q) l.
Proof.
  intros Nsp M b ka arg_out k Hbk HwfM Hext Hag p q l Hchain.
  induction Hchain as [p0 | d q' l' p q Hp Hlabd Hlp Hsub IH].
  - apply dcl_zero.
  - destruct Hlabd as [l0d [d1 [d2 HlabM]]].
    assert (Hd_in : In (d, ID l0d d1 d2) (nt_agents M)).
    { apply (agent_label_Some_In idx_agent M d (ID l0d d1 d2)). exact HlabM. }
    destruct (Hag d (ID l0d d1 d2) Hd_in) as [Hdk Hdk2].
    assert (Hdb : d <> b) by lia.
    assert (Hdk_ka : d <> ka) by lia.
    assert (HlabN : agent_label idx_agent Nsp d = Some (ID l0d d1 d2)).
    { apply (proj1 Hext d (ID l0d d1 d2)); [exact Hd_in | exact Hdb | exact Hdk_ka]. }
    assert (Hex : exists l, In l (nt_links M) /\ link_end l (d, 0) /\
                       (fst l = q' \/ snd l = q')).
    { destruct (link_partner_sound M (d, 0) q' Hlp) as [ll [Hin [He Heq]]].
      exists ll. split; [exact Hin | split; assumption]. }
    assert (Hpartner : link_partner Nsp (d, 0) =
                       Some (binder_rewire b arg_out q')).
    { apply (proj2 Hext (d, 0) q'); [exact Hex |
        exact (link_partner_neq M HwfM (d, 0) q' Hlp) | simpl; exact Hdb | simpl; exact Hdk_ka]. }
    assert (Hp_ne : p <> (b, 2)).
    { destruct Hp as [Hp | Hp]; subst p; intro Heq;
      pose proof (f_equal fst Heq) as Heq1; simpl in Heq1; lia. }
    rewrite (binder_rewire_neq b arg_out p Hp_ne).
    apply (dcl_step Nsp d (binder_rewire b arg_out q') l' p
             (binder_rewire b arg_out q)).
    + exact Hp.
    + exists l0d, d1, d2. exact HlabN.
    + exact Hpartner.
    + exact IH.
Qed.

(**************************************************************************)
(** ** Decoding with a lifted decoder context *)

(** Decoding an [Abs] under a decoder context [pref ++ dctx0], where
    [depth] counts the binders introduced inside the term and
    [length pref - depth] is the number of external binders already
    pushed. The induction hypothesis is for the body with one more
    binder pushed. *)
Lemma idx_decode_lift_Abs : forall (body : lambda) (ctx : list (list port_ref))
  (k lvl : nat) (N : Net idx_agent) (pref dctx0 : list port_ref)
  (depth f c : nat),
  (forall (ctx' : list (list port_ref)) (k' lvl' : nat) (N' : Net idx_agent)
     (pref' dctx0' : list port_ref) (depth' f' c' : nat),
     well_formed idx_agent idx_arity N' ->
     idx_extends N' (enc_net (encode_aux body ctx' k' lvl')) ->
     length ctx' = depth' + length dctx0' -> depth' <= length pref' ->
     NoDup (pref' ++ dctx0') ->
     (forall r, In r (pref' ++ dctx0') -> fst r < k') ->
     (forall r, In r (pref' ++ dctx0') -> forall l0 d1 d2,
        agent_label idx_agent N' (fst r) = Some (ID l0 d1 d2) -> False) ->
     (forall i p, In p (nth_entry ctx' i) -> i < depth' ->
        exists l, l <= c' /\ dup_chain_len N' p (nth_port (pref' ++ dctx0') i) l) ->
     (forall i p, In p (nth_entry ctx' i) -> depth' <= i ->
        exists l, l <= c' /\ dup_chain_len N' p (nth_port dctx0' (i - depth')) l) ->
     idx_ctx_fresh ctx' k' -> idx_ctx_nodup ctx' ->
     ctx_adequate body ctx' -> idx_in_range body (length ctx') ->
     length (nt_links (enc_net (encode_aux body ctx' k' lvl'))) + c' <= f' ->
     decode_port_fuel f' N' (enc_out (encode_aux body ctx' k' lvl'))
       (pref' ++ dctx0') = Some (lift_rec body depth' (length pref' - depth'))) ->
  well_formed idx_agent idx_arity N ->
  idx_extends N (enc_net (encode_aux (Abs body) ctx k lvl)) ->
  length ctx = depth + length dctx0 -> depth <= length pref ->
  NoDup (pref ++ dctx0) ->
  (forall r, In r (pref ++ dctx0) -> fst r < k) ->
  (forall r, In r (pref ++ dctx0) -> forall l0 d1 d2,
     agent_label idx_agent N (fst r) = Some (ID l0 d1 d2) -> False) ->
  (forall i p, In p (nth_entry ctx i) -> i < depth ->
     exists l, l <= c /\ dup_chain_len N p (nth_port (pref ++ dctx0) i) l) ->
  (forall i p, In p (nth_entry ctx i) -> depth <= i ->
     exists l, l <= c /\ dup_chain_len N p (nth_port dctx0 (i - depth)) l) ->
  idx_ctx_fresh ctx k -> idx_ctx_nodup ctx ->
  ctx_adequate (Abs body) ctx -> idx_in_range (Abs body) (length ctx) ->
  length (nt_links (enc_net (encode_aux (Abs body) ctx k lvl))) + c <= f ->
  decode_port_fuel f N (enc_out (encode_aux (Abs body) ctx k lvl))
    (pref ++ dctx0) = Some (lift_rec (Abs body) depth (length pref - depth)).
Proof.
  intros body ctx k lvl N pref dctx0 depth f c IHbody Hwf Hext Hlenctx
         Hdepth Hnd Hdfresh HnotID Hchain_lt Hchain_ge Hfresh Hndctx
         Hadequate Hrange Hfuel.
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
    assert (Hio : index_of (k, 0) (pref ++ dctx0) = None).
    { apply index_of_not_In. intro Hin. specialize (Hdfresh _ Hin). simpl in Hdfresh. lia. }
    assert (Hcl : classify N (k, 0) (pref ++ dctx0) = Some (PC_Abs k))
      by (apply (classify_Abs_of N (pref ++ dctx0) k Hio Hlab)).
    assert (Hlp : link_partner N (k, 1) = Some outb).
    { apply (idx_link_partner_mk N _ (k, 1) outb Hwf Hext).
      - simpl. right. left. reflexivity.
      - assert (Hneq : (k, 1) <> enc_out (encode_aux body (nil :: ctx) (S k) lvl)).
        { apply (idx_abs_body_out_neq body ctx k lvl nil (S k)); try assumption.
          + lia.
          + intros p Hin. contradiction. }
        rewrite Hb in Hneq. simpl in Hneq. exact Hneq. }
    destruct f as [| f']; [lia |].
    rewrite (decode_port_fuel_compute (S f') N (k, 0) (pref ++ dctx0)
               (Some (PC_Abs k)) Hcl).
    rewrite Hlp.
    assert (Hbdec : decode_port_fuel f' N
               (enc_out (encode_aux body (nil :: ctx) (S k) lvl))
               ((k, 2) :: (pref ++ dctx0))
               = Some (lift_rec body (S depth) (length ((k, 2) :: pref) - S depth))).
    { apply (IHbody (nil :: ctx) (S k) lvl N ((k, 2) :: pref) dctx0 (S depth) f' c).
      - exact Hwf.
      - rewrite Hb. exact Hextb.
      - simpl. lia.
      - simpl. lia.
      - change ((k, 2) :: pref ++ dctx0) with (((k, 2) :: pref) ++ dctx0).
        apply NoDup_cons.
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
      - intros i p Hi Hi_lt. destruct i as [| i'].
        + simpl in Hi. contradiction.
        + change (nth_entry (nil :: ctx) (S i')) with (nth_entry ctx i') in Hi.
          change (nth_port (((k, 2) :: pref) ++ dctx0) (S i'))
            with (nth_port (pref ++ dctx0) i').
          exact (Hchain_lt i' p Hi ltac:(lia)).
      - intros i p Hi Hi_ge. destruct i as [| i'].
        + simpl in Hi. contradiction.
        + change (nth_entry (nil :: ctx) (S i')) with (nth_entry ctx i') in Hi.
          change (S i' - S depth) with (i' - depth).
          exact (Hchain_ge i' p Hi ltac:(lia)).
      - exact Hfr.
      - exact Hnd'.
      - exact Hadequate'.
      - exact Hrange'.
      - rewrite Hb. simpl. lia. }
    rewrite Hb in Hbdec. simpl in Hbdec.
    rewrite Hbdec.
    simpl. reflexivity.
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
    assert (Hio : index_of (k, 0) (pref ++ dctx0) = None).
    { apply index_of_not_In. intro Hin. specialize (Hdfresh _ Hin). simpl in Hdfresh. lia. }
    assert (Hcl : classify N (k, 0) (pref ++ dctx0) = Some (PC_Abs k))
      by (apply (classify_Abs_of N (pref ++ dctx0) k Hio Hlab)).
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
    rewrite (decode_port_fuel_compute (S f') N (k, 0) (pref ++ dctx0)
               (Some (PC_Abs k)) Hcl).
    rewrite Hlp.
    assert (Hbdec : decode_port_fuel f' N
               (enc_out (encode_aux body (((k, 2) :: nil) :: ctx) (S k) lvl))
               ((k, 2) :: (pref ++ dctx0))
               = Some (lift_rec body (S depth) (length ((k, 2) :: pref) - S depth))).
    { apply (IHbody (((k, 2) :: nil) :: ctx) (S k) lvl N ((k, 2) :: pref) dctx0
             (S depth) f' c).
      - exact Hwf.
      - rewrite Hb. exact Hextb.
      - simpl. lia.
      - simpl. lia.
      - change ((k, 2) :: pref ++ dctx0) with (((k, 2) :: pref) ++ dctx0).
        apply NoDup_cons.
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
      - intros i p Hi Hi_lt. destruct i as [| i'].
        + change (nth_entry (((k, 2) :: nil) :: ctx) 0) with ((k, 2) :: nil) in Hi.
          simpl in Hi. destruct Hi as [Heq | Hi]; [subst p | contradiction].
          change (nth_port (((k, 2) :: pref) ++ dctx0) 0) with (k, 2).
          exists 0. split; [lia | apply dcl_zero].
        + change (nth_entry (((k, 2) :: nil) :: ctx) (S i'))
            with (nth_entry ctx i') in Hi.
          change (nth_port (((k, 2) :: pref) ++ dctx0) (S i'))
            with (nth_port (pref ++ dctx0) i').
          exact (Hchain_lt i' p Hi ltac:(lia)).
      - intros i p Hi Hi_ge. destruct i as [| i'].
        + change (nth_entry (((k, 2) :: nil) :: ctx) 0) with ((k, 2) :: nil) in Hi.
          simpl in Hi. destruct Hi as [Heq | Hi]; [subst p | contradiction].
          lia.
        + change (nth_entry (((k, 2) :: nil) :: ctx) (S i'))
            with (nth_entry ctx i') in Hi.
          change (S i' - S depth) with (i' - depth).
          exact (Hchain_ge i' p Hi ltac:(lia)).
      - exact Hfr.
      - exact Hnd'.
      - exact Hadequate'.
      - exact Hrange'.
      - rewrite Hb. simpl. lia. }
    rewrite Hb in Hbdec. simpl in Hbdec.
    rewrite Hbdec.
    simpl. reflexivity.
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
      assert (Hio : index_of (k, 0) (pref ++ dctx0) = None).
      { apply index_of_not_In. intro Hin. specialize (Hdfresh _ Hin). simpl in Hdfresh. lia. }
      assert (Hcl : classify N (k, 0) (pref ++ dctx0) = Some (PC_Abs k))
        by (apply (classify_Abs_of N (pref ++ dctx0) k Hio Hlab)).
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
      rewrite (decode_port_fuel_compute (S f') N (k, 0) (pref ++ dctx0)
                 (Some (PC_Abs k)) Hcl).
      rewrite Hlp.
      assert (Hbdec : decode_port_fuel f' N
                 (enc_out (encode_aux body (tports :: ctx) tk lvl))
                 ((k, 2) :: (pref ++ dctx0))
                 = Some (lift_rec body (S depth)
                           (length ((k, 2) :: pref) - S depth))).
      { apply (IHbody (tports :: ctx) tk lvl N ((k, 2) :: pref) dctx0
                (S depth) f' (c + length (nt_links tnet) + 1)).
        - exact Hwf.
        - rewrite Hb. exact Hextb.
        - simpl. lia.
        - simpl. lia.
        - change ((k, 2) :: pref ++ dctx0) with (((k, 2) :: pref) ++ dctx0).
          apply NoDup_cons.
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
        - intros i p Hi Hi_lt. destruct i as [| i'].
          + change (nth_entry (tports :: ctx) 0) with tports in Hi.
            change (nth_port (((k, 2) :: pref) ++ dctx0) 0) with (k, 2).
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
            change (nth_port (((k, 2) :: pref) ++ dctx0) (S i'))
              with (nth_port (pref ++ dctx0) i').
            destruct (Hchain_lt i' p Hi ltac:(lia)) as [l [Hl Hch]].
            exists l. split; [lia | exact Hch].
        - intros i p Hi Hi_ge. destruct i as [| i'].
          + change (nth_entry (tports :: ctx) 0) with tports in Hi.
            lia.
          + change (nth_entry (tports :: ctx) (S i')) with (nth_entry ctx i') in Hi.
            change (S i' - S depth) with (i' - depth).
            destruct (Hchain_ge i' p Hi ltac:(lia)) as [l [Hl Hch]].
            exists l. split; [lia | exact Hch].
        - exact Hfr.
        - exact Hnd'.
        - exact Hadequate'.
        - exact Hrange'.
        - rewrite Hb. simpl. rewrite app_length in Hfuel. lia. }
      rewrite Hb in Hbdec. simpl in Hbdec.
        rewrite Hbdec.
      simpl. reflexivity.
Qed.

(**************************************************************************)
(** ** Decoding with a lifted decoder context *)

Lemma relocate_lt : forall i k m, i < k -> relocate i k m = i.
Proof.
  intros i k m Hi. unfold relocate.
  destruct (Test.test k i) as [Hle | Hgt]; [exfalso; lia | reflexivity].
Qed.

Lemma relocate_ge : forall i k m, k <= i -> relocate i k m = m + i.
Proof.
  intros i k m Hi. unfold relocate.
  destruct (Test.test k i) as [Hle | Hgt]; [reflexivity | exfalso; lia].
Qed.

Lemma nodup_app_r : forall (l1 l2 : list port_ref),
  NoDup (l1 ++ l2) -> NoDup l2.
Proof.
  induction l1 as [|a l1 IH]; intros l2 Hnd; simpl in Hnd.
  - exact Hnd.
  - apply IH. apply (NoDup_cons_nodup _ _ _ Hnd).
Qed.

Lemma index_of_app_of : forall (q : port_ref) (pref dctx0 : list port_ref) (j : nat),
  NoDup (pref ++ dctx0) -> index_of q dctx0 = Some j ->
  index_of q (pref ++ dctx0) = Some (length pref + j).
Proof.
  intros q pref. induction pref as [|a pref IH]; intros dctx0 j Hnd Hio.
  - simpl. rewrite Hio. reflexivity.
  - simpl. destruct (Net.port_ref_eqb a q) eqn:Heq.
    + exfalso.
      apply (port_ref_eqb_true a q) in Heq. subst q.
      pose proof (index_of_some_In a dctx0 j Hio) as Hin.
      assert (Hin' : In a (pref ++ dctx0)) by (apply in_or_app; right; exact Hin).
      apply (NoDup_cons_notin _ _ _ Hnd) in Hin'. exact Hin'.
    + rewrite (IH dctx0 j (NoDup_cons_nodup _ _ _ Hnd) Hio). reflexivity.
Qed.

(** Decoding [t] against [ctx] in an ambient net, with decoder context
    [pref ++ dctx0]: the first [depth] entries of [ctx] are read
    against [pref ++ dctx0], the remaining entries against [dctx0]
    alone, and the result is [t] lifted by [length pref - depth]. *)
Lemma idx_decode_lift : forall (t : lambda) (ctx : list (list port_ref))
  (k lvl : nat) (N : Net idx_agent) (pref dctx0 : list port_ref)
  (depth f c : nat),
  well_formed idx_agent idx_arity N ->
  idx_extends N (enc_net (encode_aux t ctx k lvl)) ->
  length ctx = depth + length dctx0 -> depth <= length pref ->
  NoDup (pref ++ dctx0) ->
  (forall r, In r (pref ++ dctx0) -> fst r < k) ->
  (forall r, In r (pref ++ dctx0) -> forall l0 d1 d2,
     agent_label idx_agent N (fst r) = Some (ID l0 d1 d2) -> False) ->
  (forall i p, In p (nth_entry ctx i) -> i < depth ->
     exists l, l <= c /\ dup_chain_len N p (nth_port (pref ++ dctx0) i) l) ->
  (forall i p, In p (nth_entry ctx i) -> depth <= i ->
     exists l, l <= c /\ dup_chain_len N p (nth_port dctx0 (i - depth)) l) ->
  idx_ctx_fresh ctx k -> idx_ctx_nodup ctx ->
  ctx_adequate t ctx -> idx_in_range t (length ctx) ->
  length (nt_links (enc_net (encode_aux t ctx k lvl))) + c <= f ->
  decode_port_fuel f N (enc_out (encode_aux t ctx k lvl)) (pref ++ dctx0)
    = Some (lift_rec t depth (length pref - depth)).
Proof.
  induction t as [n | body IHbody | fct IHf a IHa];
    intros ctx k lvl N pref dctx0 depth f c
    Hwf Hext Hlenctx Hdepth Hnd Hdfresh HnotID Hchain_lt Hchain_ge
    Hfresh Hndctx Hadequate Hrange Hfuel.
  - simpl.
    assert (Hne : nth_entry ctx n <> nil).
    { intro Heq. specialize (Hadequate n Hrange). rewrite Heq in Hadequate.
      simpl in Hadequate. rewrite Nat.eqb_refl in Hadequate. lia. }
    destruct (nth_entry ctx n) as [| h rest] eqn:E; [contradiction |].
    simpl.
    destruct (Nat.lt_ge_cases n depth) as [Hlt | Hge].
    + destruct (Hchain_lt n h ltac:(rewrite E; left; reflexivity) Hlt)
        as [l [Hl Hch]].
      rewrite (dup_chain_decode l N h (nth_port (pref ++ dctx0) n)
                 (pref ++ dctx0) f Hch ltac:(lia) HnotID).
      assert (Hio : index_of (nth_port (pref ++ dctx0) n) (pref ++ dctx0) = Some n).
      { apply (index_of_nth (pref ++ dctx0) n Hnd). rewrite app_length. lia. }
      rewrite (decode_port_fuel_compute (f - l) N (nth_port (pref ++ dctx0) n)
                 (pref ++ dctx0) (Some (PC_Ref n))
                 (index_classify_ref N _ _ n Hio)).
      simpl. rewrite (relocate_lt n depth (length pref - depth) Hlt).
      reflexivity.
    + destruct (Hchain_ge n h ltac:(rewrite E; left; reflexivity) Hge)
        as [l [Hl Hch]].
      rewrite (dup_chain_decode l N h (nth_port dctx0 (n - depth))
                 (pref ++ dctx0) f Hch ltac:(lia) HnotID).
      assert (Hio0 : index_of (nth_port dctx0 (n - depth)) dctx0 = Some (n - depth)).
      { apply (index_of_nth dctx0 (n - depth) (nodup_app_r pref dctx0 Hnd)).
        simpl in Hrange. lia. }
      assert (Hio : index_of (nth_port dctx0 (n - depth)) (pref ++ dctx0)
                   = Some (length pref + (n - depth))).
      { apply (index_of_app_of _ _ _ _ Hnd Hio0). }
      rewrite (decode_port_fuel_compute (f - l) N (nth_port dctx0 (n - depth))
                 (pref ++ dctx0) (Some (PC_Ref (length pref + (n - depth))))
                 (index_classify_ref N _ _ _ Hio)).
      simpl. rewrite (relocate_ge n depth (length pref - depth) Hge).
      f_equal. f_equal. lia.
  - apply (idx_decode_lift_Abs body ctx k lvl N pref dctx0 depth f c IHbody);
      assumption.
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
    assert (Hio : index_of (ka, 1) (pref ++ dctx0) = None).
    { apply index_of_not_In. intro Hin. specialize (Hdfresh _ Hin).
      simpl in Hdfresh. lia. }
    assert (Hlab : agent_label idx_agent N ka = Some IA).
    { apply (idx_extends_agent_label N _ Hwf Hext). simpl. left. reflexivity. }
    assert (Hcl : classify N (ka, 1) (pref ++ dctx0) = Some (PC_App ka))
      by (apply (classify_App_of N (pref ++ dctx0) ka Hio Hlab)).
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
    assert (Hdecf : decode_port_fuel f' N outf (pref ++ dctx0)
               = Some (lift_rec fct depth (length pref - depth))).
    { assert (Hdec : decode_port_fuel f' N (enc_out (encode_aux fct ctx k lvl))
                   (pref ++ dctx0)
                   = Some (lift_rec fct depth (length pref - depth))).
      { apply (IHf ctx k lvl N pref dctx0 depth f' c); try assumption.
        - try rewrite Hf. simpl. exact Hextf.
        - exact (ctx_adequate_app_left fct a ctx Hadequate).
        - exact (proj1 Hrange).
        - try rewrite Hf. simpl. rewrite app_length in Hfuel. lia. }
      rewrite Hf in Hdec. simpl in Hdec. exact Hdec. }
    assert (Hdeca : decode_port_fuel f' N outa (pref ++ dctx0)
               = Some (lift_rec a depth (length pref - depth))).
    { assert (Hdec : decode_port_fuel f' N
                   (enc_out (encode_aux a (enc_ctx (encode_aux fct ctx k lvl))
                                   (enc_k (encode_aux fct ctx k lvl)) (S lvl)))
                   (pref ++ dctx0)
                   = Some (lift_rec a depth (length pref - depth))).
      { apply (IHa (enc_ctx (encode_aux fct ctx k lvl))
                (enc_k (encode_aux fct ctx k lvl)) (S lvl) N pref dctx0 depth f' c).
        - exact Hwf.
        - rewrite Hf. simpl. rewrite Ha. exact Hexta.
        - rewrite (idx_encode_aux_ctx_length fct ctx k lvl). lia.
        - exact Hdepth.
        - exact Hnd.
        - intros r Hr. specialize (Hdfresh r Hr).
          pose proof (idx_enc_k_ge fct ctx k lvl) as Hkg. lia.
        - exact HnotID.
        - intros i p Hi.
          exact (Hchain_lt i p (idx_enc_ctx_entry_subset fct ctx k lvl i p Hi)).
        - intros i p Hi.
          exact (Hchain_ge i p (idx_enc_ctx_entry_subset fct ctx k lvl i p Hi)).
        - exact (idx_ctx_fresh_enc fct ctx k lvl Hfresh).
        - exact (idx_ctx_nodup_enc fct ctx k lvl Hfresh Hndctx).
        - exact (ctx_adequate_app_arg fct a ctx k lvl Hadequate).
        - rewrite (idx_encode_aux_ctx_length fct ctx k lvl). exact (proj2 Hrange).
        - rewrite Hf. simpl. rewrite Ha. simpl. rewrite app_length in Hfuel. lia. }
      rewrite Hf in Hdec. simpl in Hdec. rewrite Ha in Hdec. simpl in Hdec.
      exact Hdec. }
    rewrite Hdecf. rewrite Hdeca. simpl. reflexivity.
Qed.

(**************************************************************************)
(** ** Duplication chains through a replicator tree, under a splice *)

(** Stripping a splice extension of a tree node to its left child. *)
Lemma idx_splice_extends_left_of_node : forall (Nsp : Net idx_agent)
  (start lvl : nat) (left right : TreeRes) (b ka : nat) (arg_out : port_ref),
  idx_splice_extends Nsp
    (mkNet ((start, ID (Z.of_nat (lvl + 1)) (tree_res_delta left lvl)
                  (tree_res_delta right lvl)) ::
            (nt_agents (tree_res_net left) ++ nt_agents (tree_res_net right)))
           (tree_res_link left (start, 1) ++
            tree_res_link right (start, 2) ++
            nt_links (tree_res_net left) ++ nt_links (tree_res_net right)))
    b ka arg_out ->
  idx_splice_extends Nsp (tree_res_net left) b ka arg_out.
Proof.
  intros Nsp start lvl left right b ka arg_out [Hag Hlk].
  destruct left as [o | netL rootL portsL kL]; simpl; split.
  - intros a lbl Hin H1 H2. contradiction.
  - intros pr q [l [Hin _]] H1 H2. contradiction.
  - intros x lx Hin H1 H2. apply (Hag x lx); [right; apply in_or_app; left; exact Hin | exact H1 | exact H2].
  - intros pr q Hex H1 H2. apply (Hlk pr q); [| exact H1 | exact H2].
    destruct Hex as [l [Hin [He Heq]]]. exists l.
    split; [apply in_or_app; right; apply in_or_app; right; apply in_or_app; left; exact Hin | split; assumption].
Qed.

(** Stripping a splice extension of a tree node to its right child. *)
Lemma idx_splice_extends_right_of_node : forall (Nsp : Net idx_agent)
  (start lvl : nat) (left right : TreeRes) (b ka : nat) (arg_out : port_ref),
  idx_splice_extends Nsp
    (mkNet ((start, ID (Z.of_nat (lvl + 1)) (tree_res_delta left lvl)
                  (tree_res_delta right lvl)) ::
            (nt_agents (tree_res_net left) ++ nt_agents (tree_res_net right)))
           (tree_res_link left (start, 1) ++
            tree_res_link right (start, 2) ++
            nt_links (tree_res_net left) ++ nt_links (tree_res_net right)))
    b ka arg_out ->
  idx_splice_extends Nsp (tree_res_net right) b ka arg_out.
Proof.
  intros Nsp start lvl left right b ka arg_out [Hag Hlk].
  destruct right as [o | netR rootR portsR kR]; simpl; split.
  - intros a lbl Hin H1 H2. contradiction.
  - intros pr q [l [Hin _]] H1 H2. contradiction.
  - intros x lx Hin H1 H2. apply (Hag x lx); [right; apply in_or_app; right; exact Hin | exact H1 | exact H2].
  - intros pr q Hex H1 H2. apply (Hlk pr q); [| exact H1 | exact H2].
    destruct Hex as [l [Hin [He Heq]]]. exists l.
    split; [apply in_or_app; right; apply in_or_app; right; apply in_or_app; right; exact Hin | split; assumption].
Qed.

(** The root agent of a node tree is an [ID] agent in the splice net. *)
Lemma splice_tree_child_ID : forall fuel occs start lvl (Nsp : Net idx_agent)
  (b ka : nat) (arg_out : port_ref),
  b < start ->
  idx_splice_extends Nsp (tree_res_net (build_tree_aux fuel occs start lvl))
    b ka arg_out ->
  (forall a lbl, In (a, lbl) (nt_agents (tree_res_net (build_tree_aux fuel occs start lvl))) -> a < ka) ->
  1 <= length occs -> length occs <= fuel ->
  match build_tree_aux fuel occs start lvl with
  | LeafRes _ => True
  | NodeRes _ _ _ _ => exists l0 d1 d2,
      agent_label idx_agent Nsp start = Some (ID l0 d1 d2)
  end.
Proof.
  intros fuel occs start lvl Nsp b ka arg_out Hb Hext Hag_ka H1 Hle.
  pose proof (idx_tree_root_agent fuel occs start lvl H1 Hle) as Hroot.
  pose proof (idx_tree_agents_ID fuel occs start lvl H1 Hle) as HID.
  destruct (build_tree_aux fuel occs start lvl) as [o | net root ports k] eqn:E.
  - exact I.
  - simpl in Hext, Hag_ka, Hroot, HID.
    destruct Hroot as [lbl Hin].
    destruct (HID start lbl Hin) as [l0 [d1 [d2 Hlbl]]]. subst lbl.
    exists l0, d1, d2.
    apply (proj1 Hext start (ID l0 d1 d2)); [exact Hin | lia |].
    specialize (Hag_ka start (ID l0 d1 d2) Hin). lia.
Qed.

(** A child root linked from a parent port: the partner in the splice
    net is the parent port, the rewire being the identity there. *)
Lemma splice_tree_parent_link : forall (Nsp M : Net idx_agent)
  (b ka : nat) (arg_out : port_ref) (parent child : port_ref),
  idx_splice_extends Nsp M b ka arg_out ->
  In (mk_link parent child) (nt_links M) ->
  fst parent <> b -> fst child <> b -> fst child <> ka -> child <> parent ->
  link_partner Nsp child = Some parent.
Proof.
  intros Nsp M b ka arg_out parent child Hext Hin Hpb Hcb1 Hcb2 Hne.
  assert (Hrew : binder_rewire b arg_out parent = parent).
  { apply binder_rewire_neq. intro Heq. apply Hpb. rewrite Heq. reflexivity. }
  rewrite <- Hrew.
  apply (proj2 Hext child parent); [| exact Hne | exact Hcb1 | exact Hcb2].
  exists (mk_link parent child). split; [exact Hin | split].
  - apply (proj2 (mk_link_ends parent child)).
  - unfold mk_link. destruct (PortRefOrder.leb parent child); simpl; [left | right]; reflexivity.
Qed.

(** [splice_tree_child_ID] for an already destructed tree result. *)
Lemma splice_tree_child_ID_of : forall fuel occs start lvl (Nsp : Net idx_agent)
  (b ka : nat) (arg_out : port_ref) (r : TreeRes),
  build_tree_aux fuel occs start lvl = r ->
  b < start ->
  idx_splice_extends Nsp (tree_res_net r) b ka arg_out ->
  (forall a lbl, In (a, lbl) (nt_agents (tree_res_net r)) -> a < ka) ->
  1 <= length occs -> length occs <= fuel ->
  match r with
  | LeafRes _ => True
  | NodeRes _ _ _ _ => exists l0 d1 d2,
      agent_label idx_agent Nsp start = Some (ID l0 d1 d2)
  end.
Proof.
  intros fuel occs start lvl Nsp b ka arg_out r Heqr Hb Hext Hag_ka H1 Hle.
  pose proof (idx_tree_root_agent fuel occs start lvl H1 Hle) as Hroot.
  pose proof (idx_tree_agents_ID fuel occs start lvl H1 Hle) as HID.
  rewrite Heqr in Hroot, HID.
  destruct r as [o | net root ports k]; simpl in *.
  - exact I.
  - destruct Hroot as [lbl Hin].
    destruct (HID start lbl Hin) as [l0 [d1 [d2 Hlbl]]]. subst lbl.
    exists l0, d1, d2.
    apply (proj1 Hext start (ID l0 d1 d2)); [exact Hin | lia |].
    specialize (Hag_ka start (ID l0 d1 d2) Hin). lia.
Qed.

Lemma tree_root_of : forall fuel occs start lvl (r : TreeRes),
  build_tree_aux fuel occs start lvl = r ->
  1 <= length occs -> length occs <= fuel ->
  match r with
  | LeafRes _ => True
  | NodeRes _ root _ _ => root = (start, 0)
  end.
Proof.
  intros fuel occs start lvl r Heqr H1 Hle.
  pose proof (idx_tree_child_root fuel occs start lvl H1 Hle) as Hr.
  rewrite Heqr in Hr. exact Hr.
Qed.

Lemma tree_root_agent_of : forall fuel occs start lvl (r : TreeRes),
  build_tree_aux fuel occs start lvl = r ->
  1 <= length occs -> length occs <= fuel ->
  match r with
  | LeafRes _ => True
  | NodeRes net _ _ _ => exists lbl, In (start, lbl) (nt_agents net)
  end.
Proof.
  intros fuel occs start lvl r Heqr H1 Hle.
  pose proof (idx_tree_root_agent fuel occs start lvl H1 Hle) as Hr.
  rewrite Heqr in Hr. exact Hr.
Qed.

Lemma idx_tree_main_linked_splice : forall fuel occs start lvl
  (Nsp : Net idx_agent) (b ka : nat) (arg_out : port_ref),
  b < start ->
  idx_splice_extends Nsp (tree_res_net (build_tree_aux fuel occs start lvl))
    b ka arg_out ->
  (forall a lbl, In (a, lbl) (nt_agents (tree_res_net (build_tree_aux fuel occs start lvl))) -> a < ka) ->
  1 <= length occs -> length occs <= fuel ->
  match build_tree_aux fuel occs start lvl with
  | LeafRes _ => forall pp, dup_chain_len Nsp pp pp 0
  | NodeRes _ _ ports _ => forall p, In p ports ->
      exists l, l <= length (nt_links (tree_res_net (build_tree_aux fuel occs start lvl))) /\
        (dup_chain_len Nsp p (start, 1) l \/ dup_chain_len Nsp p (start, 2) l)
  end.
Proof.
  induction fuel as [| fuel' IH]; intros occs start lvl Nsp b ka arg_out Hb Hext Hag_ka H1 Hle.
  - exfalso. lia.
  - destruct occs as [| o [| o2 rest]].
    + exfalso. simpl in H1. lia.
    + intro pp. apply dcl_zero.
    + assert (Hlen2 : 2 <= length (o :: o2 :: rest)) by (simpl; lia).
      destruct (split_half nat (o :: o2 :: rest)) as [lo hi] eqn:Hsplit.
      cbn [build_tree_aux]. rewrite Hsplit. cbn.
      cbn [build_tree_aux] in Hext, Hag_ka. rewrite Hsplit in Hext, Hag_ka.
      simpl in Hag_ka.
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
                      ltac:(discriminate)) as Hb2. lia. }
      assert (Hlo_fuel : length lo <= fuel').
      { pose proof (split_half_lt nat (o :: o2 :: rest) Hlen2) as Hlt.
        rewrite Hsplit in Hlt. simpl in Hlt. lia. }
      assert (Hhi_fuel : length hi <= fuel').
      { pose proof (split_half_lt nat (o :: o2 :: rest) Hlen2) as Hlt.
        rewrite Hsplit in Hlt. simpl in Hlt. lia. }
      simpl in Hag_ka.
      assert (Hag_kaL : forall a lbl, In (a, lbl)
                  (nt_agents (tree_res_net (build_tree_aux fuel' lo (S start) lvl))) -> a < ka).
      { intros a lbl Hin. apply (Hag_ka a lbl). right. apply in_or_app. left. exact Hin. }
      assert (Hag_kaR : forall a lbl, In (a, lbl)
                  (nt_agents (tree_res_net (build_tree_aux fuel' hi
                    (tree_res_next (build_tree_aux fuel' lo (S start) lvl) (S start)) lvl))) -> a < ka).
      { intros a lbl Hin. apply (Hag_ka a lbl). right. apply in_or_app. right. exact Hin. }
      assert (HextL : idx_splice_extends Nsp
                (tree_res_net (build_tree_aux fuel' lo (S start) lvl)) b ka arg_out).
      { destruct (build_tree_aux fuel' lo (S start) lvl) as [lo_occ | netL rootL portsL kL] eqn:Eleft.
        - exact (idx_splice_extends_left_of_node Nsp start lvl (LeafRes lo_occ)
                   (build_tree_aux fuel' hi (tree_res_next (LeafRes lo_occ) (S start)) lvl)
                   b ka arg_out Hext).
        - exact (idx_splice_extends_left_of_node Nsp start lvl (NodeRes netL rootL portsL kL)
                   (build_tree_aux fuel' hi (tree_res_next (NodeRes netL rootL portsL kL) (S start)) lvl)
                   b ka arg_out Hext). }
      assert (HextR : idx_splice_extends Nsp
                (tree_res_net (build_tree_aux fuel' hi
                  (tree_res_next (build_tree_aux fuel' lo (S start) lvl) (S start)) lvl))
                b ka arg_out).
      { destruct (build_tree_aux fuel' lo (S start) lvl) as [lo_occ | netL rootL portsL kL] eqn:Eleft.
        - exact (idx_splice_extends_right_of_node Nsp start lvl (LeafRes lo_occ)
                   (build_tree_aux fuel' hi (tree_res_next (LeafRes lo_occ) (S start)) lvl)
                   b ka arg_out Hext).
        - exact (idx_splice_extends_right_of_node Nsp start lvl (NodeRes netL rootL portsL kL)
                   (build_tree_aux fuel' hi (tree_res_next (NodeRes netL rootL portsL kL) (S start)) lvl)
                   b ka arg_out Hext). }
      assert (Hnext : S start <= tree_res_next (build_tree_aux fuel' lo (S start) lvl) (S start)).
      { destruct (build_tree_aux fuel' lo (S start) lvl) as [o0 | net0 root0 ports0 k0] eqn:E0.
        - simpl. lia.
        - pose proof (build_tree_aux_spec fuel' lo (S start) lvl Hlo1 Hlo_fuel) as Hspec.
          rewrite E0 in Hspec. destruct Hspec as [_ [_ [_ [Hk _]]]]. simpl. lia. }
      pose proof (IH lo (S start) lvl Nsp b ka arg_out ltac:(lia) HextL Hag_kaL
                    Hlo1 Hlo_fuel) as HL.
      pose proof (IH hi (tree_res_next (build_tree_aux fuel' lo (S start) lvl) (S start))
                    lvl Nsp b ka arg_out ltac:(lia) HextR Hag_kaR Hhi1 Hhi_fuel) as HR.
      destruct (build_tree_aux fuel' lo (S start) lvl) as
        [lo_occ | netL rootL portsL kL] eqn:Eleft.
      * destruct (build_tree_aux fuel' hi
                    (tree_res_next (LeafRes lo_occ) (S start)) lvl)
          as [hi_occ | netR rootR portsR kR] eqn:Eright.
        -- intros p Hin. simpl in Hext, Hag_ka, Hin |- *.
           destruct Hin as [Heq | [Heq | []]]; subst p.
           ++ exists 0. split; [lia | left; apply dcl_zero].
           ++ exists 0. split; [lia | right; apply dcl_zero].
        -- intros p Hin. simpl in Hext, Hag_ka, Hin |- *.
           destruct Hin as [Heq | Hin]; [subst p |].
           ++ exists 0. split; [lia | left; apply dcl_zero].
           ++ destruct (HR p Hin) as [l1 [Hl1 Hch]].
              assert (Hlab : exists l0 d1 d2,
                    agent_label idx_agent Nsp (S start) = Some (ID l0 d1 d2)).
              { pose proof (splice_tree_child_ID_of fuel' hi (S start) lvl Nsp b ka arg_out
                              (NodeRes netR rootR portsR kR) Eright ltac:(lia)
                              HextR Hag_kaR Hhi1 Hhi_fuel) as Hlab0.
                simpl in Hlab0. exact Hlab0. }
              assert (Hroot : rootR = (S start, 0)).
              { pose proof (tree_root_of fuel' hi (S start) lvl
                              (NodeRes netR rootR portsR kR) Eright Hhi1 Hhi_fuel)
                    as Hr0. simpl in Hr0. exact Hr0. }
              assert (Hka : S start < ka).
              { pose proof (tree_root_agent_of fuel' hi (S start) lvl
                    (NodeRes netR rootR portsR kR) Eright Hhi1 Hhi_fuel)
                    as [lbl Hinr]. simpl in Hinr.
                pose proof (Hag_kaR (S start) lbl Hinr). lia. }
              assert (Hlp : link_partner Nsp (S start, 0) = Some (start, 2)).
              { assert (Hrew : binder_rewire b arg_out (start, 2) = (start, 2)).
                { apply binder_rewire_neq. intro Heq. apply (f_equal fst) in Heq.
                  simpl in Heq. lia. }
                rewrite <- Hrew.
                apply (proj2 Hext (S start, 0) (start, 2)); [| intro Hc; pose proof (f_equal fst Hc) as Hc1; simpl in Hc1; lia | simpl; lia | simpl; lia].
                exists (mk_link (start, 2) (S start, 0)). split.
                - rewrite <- Hroot. left. reflexivity.
                - split.
                  + apply (proj2 (mk_link_ends (start, 2) (S start, 0))).
                  + unfold mk_link. destruct (PortRefOrder.leb (start, 2) (S start, 0));
                      simpl; [left | right]; reflexivity. }
              try rewrite app_length in *; try rewrite app_nil_r in *.
              simpl in Hch, Hl1. destruct Hch as [Hch | Hch].
              ** exists (S l1). split; [lia | right].
                 eapply (dup_chain_len_extend Nsp p _ l1 (S start) (start, 2) Hch);
                   [left; reflexivity | exact Hlab | exact Hlp].
              ** exists (S l1). split; [lia | right].
                 eapply (dup_chain_len_extend Nsp p _ l1 (S start) (start, 2) Hch);
                   [right; reflexivity | exact Hlab | exact Hlp].
      * destruct (build_tree_aux fuel' hi
                    (tree_res_next (NodeRes netL rootL portsL kL) (S start)) lvl)
          as [hi_occ | netR rootR portsR kR] eqn:Eright.
        -- intros p Hin. simpl in Hext, Hag_ka |- *.
           apply in_app_or in Hin. destruct Hin as [Hin | Hin].
           ++ destruct (HL p Hin) as [l1 [Hl1 Hch]].
              assert (Hlab : exists l0 d1 d2,
                    agent_label idx_agent Nsp (S start) = Some (ID l0 d1 d2)).
              { pose proof (splice_tree_child_ID_of fuel' lo (S start) lvl Nsp b ka arg_out
                              (NodeRes netL rootL portsL kL) Eleft ltac:(lia)
                              HextL Hag_kaL Hlo1 Hlo_fuel) as Hlab0.
                simpl in Hlab0. exact Hlab0. }
              assert (Hroot : rootL = (S start, 0)).
              { pose proof (tree_root_of fuel' lo (S start) lvl
                              (NodeRes netL rootL portsL kL) Eleft Hlo1 Hlo_fuel)
                    as Hr0. simpl in Hr0. exact Hr0. }
              assert (Hka : S start < ka).
              { pose proof (tree_root_agent_of fuel' lo (S start) lvl
                    (NodeRes netL rootL portsL kL) Eleft Hlo1 Hlo_fuel)
                    as [lbl Hinl]. simpl in Hinl.
                pose proof (Hag_kaL (S start) lbl Hinl). lia. }
              assert (Hlp : link_partner Nsp (S start, 0) = Some (start, 1)).
              { assert (Hrew : binder_rewire b arg_out (start, 1) = (start, 1)).
                { apply binder_rewire_neq. intro Heq. apply (f_equal fst) in Heq.
                  simpl in Heq. lia. }
                rewrite <- Hrew.
                apply (proj2 Hext (S start, 0) (start, 1)); [| intro Hc; pose proof (f_equal fst Hc) as Hc1; simpl in Hc1; lia | simpl; lia | simpl; lia].
                exists (mk_link (start, 1) (S start, 0)). split.
                - rewrite <- Hroot. left. reflexivity.
                - split.
                  + apply (proj2 (mk_link_ends (start, 1) (S start, 0))).
                  + unfold mk_link. destruct (PortRefOrder.leb (start, 1) (S start, 0));
                      simpl; [left | right]; reflexivity. }
              try rewrite app_length in *; try rewrite app_nil_r in *.
              simpl in Hch, Hl1. destruct Hch as [Hch | Hch].
              ** exists (S l1). split; [lia | left].
                 eapply (dup_chain_len_extend Nsp p _ l1 (S start) (start, 1) Hch);
                   [left; reflexivity | exact Hlab | exact Hlp].
              ** exists (S l1). split; [lia | left].
                 eapply (dup_chain_len_extend Nsp p _ l1 (S start) (start, 1) Hch);
                   [right; reflexivity | exact Hlab | exact Hlp].
           ++ destruct Hin as [Heq | []]. subst p.
              exists 0. split; [lia | right; apply dcl_zero].
        -- intros p Hin. simpl in Hext, Hag_ka |- *.
           apply in_app_or in Hin. destruct Hin as [Hin | Hin].
           ++ destruct (HL p Hin) as [l1 [Hl1 Hch]].
              assert (Hlab : exists l0 d1 d2,
                    agent_label idx_agent Nsp (S start) = Some (ID l0 d1 d2)).
              { pose proof (splice_tree_child_ID_of fuel' lo (S start) lvl Nsp b ka arg_out
                              (NodeRes netL rootL portsL kL) Eleft ltac:(lia)
                              HextL Hag_kaL Hlo1 Hlo_fuel) as Hlab0.
                simpl in Hlab0. exact Hlab0. }
              assert (Hroot : rootL = (S start, 0)).
              { pose proof (tree_root_of fuel' lo (S start) lvl
                              (NodeRes netL rootL portsL kL) Eleft Hlo1 Hlo_fuel)
                    as Hr0. simpl in Hr0. exact Hr0. }
              assert (Hka : S start < ka).
              { pose proof (tree_root_agent_of fuel' lo (S start) lvl
                    (NodeRes netL rootL portsL kL) Eleft Hlo1 Hlo_fuel)
                    as [lbl Hinl]. simpl in Hinl.
                pose proof (Hag_kaL (S start) lbl Hinl). lia. }
              assert (Hlp : link_partner Nsp (S start, 0) = Some (start, 1)).
              { assert (Hrew : binder_rewire b arg_out (start, 1) = (start, 1)).
                { apply binder_rewire_neq. intro Heq. apply (f_equal fst) in Heq.
                  simpl in Heq. lia. }
                rewrite <- Hrew.
                apply (proj2 Hext (S start, 0) (start, 1)); [| intro Hc; pose proof (f_equal fst Hc) as Hc1; simpl in Hc1; lia | simpl; lia | simpl; lia].
                exists (mk_link (start, 1) (S start, 0)). split.
                - rewrite <- Hroot. left. reflexivity.
                - split.
                  + apply (proj2 (mk_link_ends (start, 1) (S start, 0))).
                  + unfold mk_link. destruct (PortRefOrder.leb (start, 1) (S start, 0));
                      simpl; [left | right]; reflexivity. }
              try rewrite app_length in *; try rewrite app_nil_r in *.
              simpl in Hch, Hl1. destruct Hch as [Hch | Hch].
              ** exists (S l1). split; [lia | left].
                 eapply (dup_chain_len_extend Nsp p _ l1 (S start) (start, 1) Hch);
                   [left; reflexivity | exact Hlab | exact Hlp].
              ** exists (S l1). split; [lia | left].
                 eapply (dup_chain_len_extend Nsp p _ l1 (S start) (start, 1) Hch);
                   [right; reflexivity | exact Hlab | exact Hlp].
           ++ destruct (HR p Hin) as [l1 [Hl1 Hch]].
              assert (HkL_b : b < kL).
              { pose proof (build_tree_aux_spec fuel' lo (S start) lvl
                              Hlo1 Hlo_fuel) as Hspec.
                rewrite Eleft in Hspec.
                destruct Hspec as [_ [_ [_ [Hk _]]]]. lia. }
              assert (Hlab : exists l0 d1 d2,
                    agent_label idx_agent Nsp kL = Some (ID l0 d1 d2)).
              { pose proof (splice_tree_child_ID_of fuel' hi kL lvl Nsp b ka arg_out
                              (NodeRes netR rootR portsR kR) Eright ltac:(lia)
                              HextR Hag_kaR Hhi1 Hhi_fuel) as Hlab0.
                simpl in Hlab0. exact Hlab0. }
              assert (Hroot : rootR = (kL, 0)).
              { pose proof (tree_root_of fuel' hi kL lvl
                              (NodeRes netR rootR portsR kR) Eright Hhi1 Hhi_fuel)
                    as Hr0. simpl in Hr0. exact Hr0. }
              assert (Hka : kL < ka).
              { pose proof (tree_root_agent_of fuel' hi kL lvl
                    (NodeRes netR rootR portsR kR) Eright Hhi1 Hhi_fuel)
                    as [lbl Hinr]. simpl in Hinr.
                pose proof (Hag_kaR kL lbl Hinr). lia. }
              assert (Hlp : link_partner Nsp (kL, 0) = Some (start, 2)).
              { assert (Hrew : binder_rewire b arg_out (start, 2) = (start, 2)).
                { apply binder_rewire_neq. intro Heq. apply (f_equal fst) in Heq.
                  simpl in Heq. lia. }
                rewrite <- Hrew.
                apply (proj2 Hext (kL, 0) (start, 2)); [| intro Hc; pose proof (f_equal fst Hc) as Hc1; simpl in Hc1; cbn [tree_res_next] in Hnext; lia | simpl; lia | simpl; lia].
                exists (mk_link (start, 2) (kL, 0)). split.
                - rewrite <- Hroot. right. left. reflexivity.
                - split.
                  + apply (proj2 (mk_link_ends (start, 2) (kL, 0))).
                  + unfold mk_link. destruct (PortRefOrder.leb (start, 2) (kL, 0));
                      simpl; [left | right]; reflexivity. }
              try rewrite app_length in *; try rewrite app_nil_r in *.
              simpl in Hch, Hl1. destruct Hch as [Hch | Hch].
              ** exists (S l1). split; [lia | right].
                 eapply (dup_chain_len_extend Nsp p _ l1 kL (start, 2) Hch);
                   [left; reflexivity | exact Hlab | exact Hlp].
              ** exists (S l1). split; [lia | right].
                 eapply (dup_chain_len_extend Nsp p _ l1 kL (start, 2) Hch);
                   [right; reflexivity | exact Hlab | exact Hlp].
Qed.

(**************************************************************************)
(** ** Decoding a substituted body in a splice-extended net *)

(** [binder_rewire] is the identity on ports whose agent id exceeds [b]. *)
Lemma binder_rewire_neq_fst : forall b arg_out p, b < fst p ->
  binder_rewire b arg_out p = p.
Proof.
  intros b arg_out p Hbp. apply binder_rewire_neq. intro Heq.
  pose proof (f_equal fst Heq) as Heq1. simpl in Heq1. lia.
Qed.

(** A link of [M] with a queried end avoiding [b] and [ka] is present
    in [Nsp] with its far end rewired. *)
Lemma enc_out_fst_lt : forall (t : lambda) (ctx : list (list port_ref)) (k lvl : nat),
  idx_ctx_fresh ctx k -> idx_ctx_nodup ctx -> ctx_adequate t ctx ->
  idx_in_range t (length ctx) ->
  fst (enc_out (encode_aux t ctx k lvl)) < enc_k (encode_aux t ctx k lvl).
Proof.
  intros t ctx k lvl Hfresh Hnd Hadequate Hrange.
  pose proof (idx_encode_aux_net_ok t ctx k lvl Hfresh Hnd Hadequate Hrange) as Hok.
  cbn zeta in Hok.
  destruct (proj1 (nok_out_valid _ _ _ _ _ _ _ _ Hok)) as [Hha | Hin].
  - pose proof (nok_ids _ _ _ _ _ _ _ _ Hok _ Hha) as [_ Hlt]. exact Hlt.
  - pose proof (Hfresh _ Hin) as Hlt.
    pose proof (idx_enc_k_ge t ctx k lvl) as Hge. lia.
Qed.

Lemma idx_splice_extends_link_mk : forall (Nsp M : Net idx_agent)
  (b ka : nat) (arg_out : port_ref) (pr q : port_ref),
  idx_splice_extends Nsp M b ka arg_out ->
  In (mk_link pr q) (nt_links M) ->
  pr <> q -> fst pr <> b -> fst pr <> ka ->
  link_partner Nsp pr = Some (binder_rewire b arg_out q).
Proof.
  intros Nsp M b ka arg_out pr q Hext Hin Hprq H1 H2.
  apply (proj2 Hext pr q); [| exact Hprq | exact H1 | exact H2].
  exists (mk_link pr q). split; [exact Hin | split].
  - apply (proj1 (mk_link_ends pr q)).
  - unfold mk_link. destruct (PortRefOrder.leb pr q); simpl;
      [right | left]; reflexivity.
Qed.

(** The [Ref] case: [i < depth] reads the decoder context, [i = depth]
    reads the argument (through the rewired binder port), and
    [i > depth] reads the decoder context at [pred i]. *)
Lemma idx_decode_subst_Ref : forall (n : nat) (N : lambda)
  (ctx ctxN : list (list port_ref)) (k kN lvl lvlN depth : nat)
  (Nsp : Net idx_agent) (b ka : nat) (arg_out : port_ref)
  (pref dctx0 : list port_ref) (f c B : nat),
  length pref = depth ->
  S (length (pref ++ dctx0)) = length ctx ->
  NoDup (pref ++ dctx0) ->
  (forall r, In r (pref ++ dctx0) -> fst r < k) ->
  k <= kN ->
  arg_out = enc_out (encode_aux N ctxN kN lvlN) ->
  (forall i p, In p (nth_entry ctx i) -> i < depth ->
     exists l, l <= c /\ dup_chain_len Nsp p (nth_port (pref ++ dctx0) i) l) ->
  (forall i p, In p (nth_entry ctx i) -> i = depth ->
     exists l, l <= c /\ (p = (b, 2) \/ dup_chain_len Nsp p arg_out l)) ->
  (forall i p, In p (nth_entry ctx i) -> depth < i ->
     exists l, l <= c /\ dup_chain_len Nsp p (nth_port (pref ++ dctx0) (pred i)) l) ->
  (forall i p, In p (nth_entry ctx i) -> i <> depth -> p <> (b, 2)) ->
  (forall r, In r (pref ++ dctx0) -> forall l0 d1 d2,
     agent_label idx_agent Nsp (fst r) = Some (ID l0 d1 d2) -> False) ->
  ctx_adequate (Ref n) ctx -> idx_in_range (Ref n) (length ctx) ->
  (forall (pref' : list port_ref) (f' : nat),
     NoDup (pref' ++ dctx0) ->
     (forall r, In r (pref' ++ dctx0) -> fst r < kN) ->
     (forall r, In r (pref' ++ dctx0) -> forall l0 d1 d2,
        agent_label idx_agent Nsp (fst r) = Some (ID l0 d1 d2) -> False) ->
     length (nt_links (enc_net (encode_aux N ctxN kN lvlN))) + B <= f' ->
     decode_port_fuel f' Nsp (enc_out (encode_aux N ctxN kN lvlN)) (pref' ++ dctx0)
       = Some (lift_rec N 0 (length pref'))) ->
  length (nt_links (enc_net (encode_aux (Ref n) ctx k lvl))) +
  length (nt_links (enc_net (encode_aux N ctxN kN lvlN))) + c + B <= f ->
  decode_port_fuel f Nsp (binder_rewire b arg_out (enc_out (encode_aux (Ref n) ctx k lvl)))
    (pref ++ dctx0) = Some (subst_rec (Ref n) N depth).
Proof.
  intros n N ctx ctxN k kN lvl lvlN depth Nsp b ka arg_out pref dctx0 f c B
    Hlenpref Hlenctx Hnd Hfresh HkkN Harg_out
    Hchain_lt Hchain_eq Hchain_gt Hnot_binder HnotID
    Hadequate Hrange Harg Hfuel.
  simpl.
  assert (Hne : nth_entry ctx n <> nil).
  { intro Heq. specialize (Hadequate n Hrange). rewrite Heq in Hadequate.
    simpl in Hadequate. rewrite Nat.eqb_refl in Hadequate. lia. }
  destruct (nth_entry ctx n) as [| h rest] eqn:E; [contradiction |].
  simpl.
  destruct (Nat.lt_ge_cases n depth) as [Hlt | Hge].
  - unfold insert_Ref. destruct (Test.compare depth n) as [[Hc | Hc] | Hc];
      try (exfalso; lia).
    rewrite (binder_rewire_neq b arg_out h
               (Hnot_binder n h ltac:(rewrite E; left; reflexivity)
                  ltac:(lia))).
    destruct (Hchain_lt n h ltac:(rewrite E; left; reflexivity) Hlt)
      as [l [Hl Hch]].
    rewrite (dup_chain_decode l Nsp h (nth_port (pref ++ dctx0) n)
               (pref ++ dctx0) f Hch ltac:(lia) HnotID).
    assert (Hio : index_of (nth_port (pref ++ dctx0) n) (pref ++ dctx0) = Some n).
    { apply (index_of_nth (pref ++ dctx0) n Hnd).
      rewrite app_length. lia. }
    rewrite (decode_port_fuel_compute (f - l) Nsp (nth_port (pref ++ dctx0) n)
               (pref ++ dctx0) (Some (PC_Ref n))
               (index_classify_ref Nsp _ _ n Hio)).
    reflexivity.
  - destruct (Nat.eq_dec n depth) as [Heq | Hne2].
    + subst n. unfold insert_Ref.
      destruct (Test.compare depth depth) as [[Hc | Hc] | Hc];
        try (exfalso; lia). unfold lift.
      destruct (Net.port_ref_eqb h (b, 2)) eqn:Heq2.
      * apply (port_ref_eqb_true h (b, 2)) in Heq2. subst h.
        rewrite (binder_rewire_self b arg_out). rewrite Harg_out.
        rewrite <- Hlenpref.
        apply (Harg pref f); try assumption.
        -- intros r Hr. specialize (Hfresh r Hr). lia.
        -- lia.
      * assert (Hh : h <> (b, 2)).
        { intro Heq3. apply (proj2 (Net.port_ref_eqb_spec h (b, 2))) in Heq3.
          rewrite Heq3 in Heq2. discriminate. }
        rewrite (binder_rewire_neq b arg_out h Hh).
        destruct (Hchain_eq depth h ltac:(rewrite E; left; reflexivity)
                    ltac:(reflexivity)) as [l [Hl Hch]].
        destruct Hch as [Hch | Hch]; [contradiction |].
        rewrite (dup_chain_decode l Nsp h arg_out (pref ++ dctx0) f Hch
                   ltac:(lia) HnotID).
        rewrite Harg_out. rewrite <- Hlenpref.
        apply (Harg pref (f - l)); try assumption.
        -- intros r Hr. specialize (Hfresh r Hr). lia.
        -- lia.
    + assert (Hgt : depth < n) by lia.
      unfold insert_Ref. destruct (Test.compare depth n) as [[Hc | Hc] | Hc];
        try (exfalso; lia).
      rewrite (binder_rewire_neq b arg_out h
                 (Hnot_binder n h ltac:(rewrite E; left; reflexivity)
                    ltac:(lia))).
      destruct (Hchain_gt n h ltac:(rewrite E; left; reflexivity) Hgt)
        as [l [Hl Hch]].
      rewrite (dup_chain_decode l Nsp h (nth_port (pref ++ dctx0) (pred n))
                 (pref ++ dctx0) f Hch ltac:(lia) HnotID).
      assert (Hio : index_of (nth_port (pref ++ dctx0) (pred n))
                    (pref ++ dctx0) = Some (pred n)).
      { apply (index_of_nth (pref ++ dctx0) (pred n) Hnd).
        simpl in Hrange. lia. }
      rewrite (decode_port_fuel_compute (f - l) Nsp
                 (nth_port (pref ++ dctx0) (pred n))
                 (pref ++ dctx0) (Some (PC_Ref (pred n)))
                 (index_classify_ref Nsp _ _ (pred n) Hio)).
      reflexivity.
Qed.

(** The [Abs] case of [idx_decode_subst]: the new binder agent
    [k] survives the splice, its port [1] hands off to the rewired
    body output, and the body is decoded at [S depth] against the
    pushed decoder context. *)
Lemma idx_decode_subst_Abs : forall (body : lambda)
  (IHbody : forall (N : lambda) (ctx ctxN : list (list port_ref))
    (k kN lvl lvlN depth : nat) (Nsp : Net idx_agent) (b ka : nat)
    (arg_out : port_ref) (pref dctx0 : list port_ref) (f c B : nat),
    well_formed idx_agent idx_arity Nsp ->
    idx_splice_extends Nsp (enc_net (encode_aux body ctx k lvl)) b ka arg_out ->
    length pref = depth ->
    S (length (pref ++ dctx0)) = length ctx ->
    NoDup (pref ++ dctx0) ->
    (forall r, In r (pref ++ dctx0) -> fst r < k) ->
    b < k -> k <= ka -> k <= kN ->
    enc_k (encode_aux body ctx k lvl) <= ka ->
    enc_k (encode_aux body ctx k lvl) <= kN ->
    arg_out = enc_out (encode_aux N ctxN kN lvlN) ->
    (forall i p, In p (nth_entry ctx i) -> i < depth ->
       exists l, l <= c /\ dup_chain_len Nsp p (nth_port (pref ++ dctx0) i) l) ->
    (forall i p, In p (nth_entry ctx i) -> i = depth ->
       exists l, l <= c /\ (p = (b, 2) \/ dup_chain_len Nsp p arg_out l)) ->
    (forall i p, In p (nth_entry ctx i) -> depth < i ->
       exists l, l <= c /\ dup_chain_len Nsp p (nth_port (pref ++ dctx0) (pred i)) l) ->
    (forall i p, In p (nth_entry ctx i) -> i <> depth -> p <> (b, 2)) ->
    (forall r, In r (pref ++ dctx0) -> forall l0 d1 d2,
       agent_label idx_agent Nsp (fst r) = Some (ID l0 d1 d2) -> False) ->
    idx_ctx_fresh ctx k -> idx_ctx_nodup ctx ->
    ctx_adequate body ctx -> idx_in_range body (length ctx) ->
    (forall i p, In p (nth_entry ctxN i) ->
       exists l, l <= B /\ dup_chain_len Nsp p (nth_port dctx0 i) l) ->
    idx_ctx_fresh ctxN kN -> idx_ctx_nodup ctxN ->
    ctx_adequate N ctxN -> idx_in_range N (length ctxN) ->
    (forall (pref' : list port_ref) (f' : nat),
       NoDup (pref' ++ dctx0) ->
       (forall r, In r (pref' ++ dctx0) -> fst r < kN) ->
       (forall r, In r (pref' ++ dctx0) -> forall l0 d1 d2,
          agent_label idx_agent Nsp (fst r) = Some (ID l0 d1 d2) -> False) ->
       length (nt_links (enc_net (encode_aux N ctxN kN lvlN))) + B <= f' ->
       decode_port_fuel f' Nsp (enc_out (encode_aux N ctxN kN lvlN)) (pref' ++ dctx0)
         = Some (lift_rec N 0 (length pref'))) ->
    length (nt_links (enc_net (encode_aux body ctx k lvl))) +
    length (nt_links (enc_net (encode_aux N ctxN kN lvlN))) + c + B <= f ->
    decode_port_fuel f Nsp (binder_rewire b arg_out (enc_out (encode_aux body ctx k lvl)))
      (pref ++ dctx0) = Some (subst_rec body N depth))
  (N : lambda) (ctx ctxN : list (list port_ref)) (k kN lvl lvlN depth : nat)
  (Nsp : Net idx_agent) (b ka : nat) (arg_out : port_ref)
  (pref dctx0 : list port_ref) (f c B : nat),
  well_formed idx_agent idx_arity Nsp ->
  idx_splice_extends Nsp (enc_net (encode_aux (Abs body) ctx k lvl)) b ka arg_out ->
  length pref = depth ->
  S (length (pref ++ dctx0)) = length ctx ->
  NoDup (pref ++ dctx0) ->
  (forall r, In r (pref ++ dctx0) -> fst r < k) ->
  b < k -> k <= ka -> k <= kN ->
  enc_k (encode_aux (Abs body) ctx k lvl) <= ka ->
  enc_k (encode_aux (Abs body) ctx k lvl) <= kN ->
  arg_out = enc_out (encode_aux N ctxN kN lvlN) ->
  (forall i p, In p (nth_entry ctx i) -> i < depth ->
     exists l, l <= c /\ dup_chain_len Nsp p (nth_port (pref ++ dctx0) i) l) ->
  (forall i p, In p (nth_entry ctx i) -> i = depth ->
     exists l, l <= c /\ (p = (b, 2) \/ dup_chain_len Nsp p arg_out l)) ->
  (forall i p, In p (nth_entry ctx i) -> depth < i ->
     exists l, l <= c /\ dup_chain_len Nsp p (nth_port (pref ++ dctx0) (pred i)) l) ->
  (forall i p, In p (nth_entry ctx i) -> i <> depth -> p <> (b, 2)) ->
  (forall r, In r (pref ++ dctx0) -> forall l0 d1 d2,
     agent_label idx_agent Nsp (fst r) = Some (ID l0 d1 d2) -> False) ->
  idx_ctx_fresh ctx k -> idx_ctx_nodup ctx ->
  ctx_adequate (Abs body) ctx -> idx_in_range (Abs body) (length ctx) ->
  (forall i p, In p (nth_entry ctxN i) ->
     exists l, l <= B /\ dup_chain_len Nsp p (nth_port dctx0 i) l) ->
  idx_ctx_fresh ctxN kN -> idx_ctx_nodup ctxN ->
  ctx_adequate N ctxN -> idx_in_range N (length ctxN) ->
  (forall (pref' : list port_ref) (f' : nat),
     NoDup (pref' ++ dctx0) ->
     (forall r, In r (pref' ++ dctx0) -> fst r < kN) ->
     (forall r, In r (pref' ++ dctx0) -> forall l0 d1 d2,
        agent_label idx_agent Nsp (fst r) = Some (ID l0 d1 d2) -> False) ->
     length (nt_links (enc_net (encode_aux N ctxN kN lvlN))) + B <= f' ->
     decode_port_fuel f' Nsp (enc_out (encode_aux N ctxN kN lvlN)) (pref' ++ dctx0)
       = Some (lift_rec N 0 (length pref'))) ->
  length (nt_links (enc_net (encode_aux (Abs body) ctx k lvl))) +
  length (nt_links (enc_net (encode_aux N ctxN kN lvlN))) + c + B <= f ->
  decode_port_fuel f Nsp (binder_rewire b arg_out (enc_out (encode_aux (Abs body) ctx k lvl)))
    (pref ++ dctx0) = Some (subst_rec (Abs body) N depth).
Proof.
  intros body IHbody N ctx ctxN k kN lvl lvlN depth Nsp b ka arg_out pref dctx0 f c B
    Hwf Hext Hlenpref Hlenctx Hnd Hfresh Hb_k Hk_ka Hk_kN Henc_ka Henc_kN
    Harg_out Hchain_lt Hchain_eq Hchain_gt Hnot_binder HnotID
    Hfreshctx Hndctx Hadequate Hrange HchainN HfreshN HndN HadequateN
    HrangeN Harg Hfuel.
  cbn [encode_aux] in Hext, Hfuel, Henc_ka, Henc_kN |- *.
  destruct (length (occ_levels body 0 lvl)) as [|[| m]] eqn:Hlen;
    simpl in Hext, Hfuel, Henc_ka, Henc_kN |- *.
  - destruct (encode_aux body (nil :: ctx) (S k) lvl) as
      [netb outb ctxb kb] eqn:Hb.
    simpl in Hext, Hfuel.
    pose proof (idx_splice_extends_add_link Nsp _ _ b ka arg_out Hext) as H1.
    pose proof (idx_splice_extends_add_link Nsp _ _ b ka arg_out H1) as H2.
    pose proof (idx_splice_extends_add_agent Nsp _ _ _ b ka arg_out H2) as H3.
    pose proof (idx_splice_extends_add_agent Nsp _ _ _ b ka arg_out H3) as Hextb.
    assert (Hfr : idx_ctx_fresh (nil :: ctx) (S k)).
    { intros pr Hin. apply (proj1 (in_flat_ctx_cons nil ctx pr)) in Hin.
      destruct Hin as [Hin | Hin]; [contradiction |].
      specialize (Hfreshctx pr Hin). lia. }
    assert (Hnd' : idx_ctx_nodup (nil :: ctx)).
    { unfold idx_ctx_nodup in *. change (flat_ctx (nil :: ctx)) with (flat_ctx ctx).
      exact Hndctx. }
    assert (Hadequate' : ctx_adequate body (nil :: ctx)).
    { apply (ctx_adequate_abs_push body ctx lvl nil).
      - simpl. symmetry. exact Hlen.
      - exact Hadequate. }
    assert (Hrange' : idx_in_range body (length (nil :: ctx))) by (simpl; exact Hrange).
    pose proof (idx_enc_k_ge body (nil :: ctx) (S k) lvl) as Hgk. rewrite Hb in Hgk.
    simpl in Hgk. simpl in Henc_ka, Henc_kN.
    assert (Hlab : agent_label idx_agent Nsp k = Some IA).
    { apply (proj1 Hext k IA); [simpl; left; reflexivity | lia | lia]. }
    assert (Hio : index_of (k, 0) (pref ++ dctx0) = None).
    { apply index_of_not_In. intro Hin. specialize (Hfresh _ Hin). simpl in Hfresh. lia. }
    assert (Hcl : classify Nsp (k, 0) (pref ++ dctx0) = Some (PC_Abs k))
      by (apply (classify_Abs_of Nsp (pref ++ dctx0) k Hio Hlab)).
    assert (Hlp : link_partner Nsp (k, 1) = Some (binder_rewire b arg_out outb)).
    assert (Hneq : (k, 1) <> outb).
    { assert (Houtb : outb = enc_out (encode_aux body (nil :: ctx) (S k) lvl))
        by (rewrite Hb; reflexivity).
      rewrite Houtb.
      apply (idx_abs_body_out_neq body ctx k lvl nil (S k));
        [lia | intros p Hin; contradiction | exact Hfreshctx | exact Hfr |
         exact Hnd' | exact Hadequate' | exact Hrange']. }
    { apply (idx_splice_extends_link_mk Nsp _ b ka arg_out (k, 1) outb Hext);
        [simpl; right; left; reflexivity | exact Hneq | simpl; lia | simpl; lia]. }
    rewrite (binder_rewire_neq b arg_out (k, 0)).
    { destruct f as [| f']; [lia |].
      rewrite (decode_port_fuel_compute (S f') Nsp (k, 0) (pref ++ dctx0)
                 (Some (PC_Abs k)) Hcl).
      rewrite Hlp.
      assert (Hbdec : decode_port_fuel f' Nsp
                 (binder_rewire b arg_out (enc_out (encode_aux body (nil :: ctx) (S k) lvl)))
                 ((k, 2) :: (pref ++ dctx0))
                 = Some (subst_rec body N (S depth))).
      { apply (IHbody N (nil :: ctx) ctxN (S k) kN lvl lvlN (S depth) Nsp b ka
               arg_out ((k, 2) :: pref) dctx0 f' c B).
        - exact Hwf.
        - rewrite Hb. exact Hextb.
        - simpl. lia.
        - simpl. lia.
        - change ((k, 2) :: pref ++ dctx0) with (((k, 2) :: pref) ++ dctx0).
          apply NoDup_cons.
          + intro Hin. specialize (Hfresh _ Hin). simpl in Hfresh. lia.
          + exact Hnd.
        - intros [a' p'] Hin. simpl in Hin. destruct Hin as [Heq | Hin].
          + injection Heq as Heq1 Heq2. subst a' p'. simpl. lia.
          + specialize (Hfresh _ Hin). lia.
        - lia.
        - lia.
        - lia.
        - rewrite Hb. simpl. lia.
        - rewrite Hb. simpl. lia.
        - exact Harg_out.
        - intros i p Hi Hi_lt. destruct i as [| i'].
          + simpl in Hi. contradiction.
          + change (nth_entry (nil :: ctx) (S i')) with (nth_entry ctx i') in Hi.
            change (nth_port (((k, 2) :: pref) ++ dctx0) (S i'))
              with (nth_port (pref ++ dctx0) i').
            exact (Hchain_lt i' p Hi ltac:(lia)).
        - intros i p Hi Hi_eq. destruct i as [| i'].
          + simpl in Hi. contradiction.
          + change (nth_entry (nil :: ctx) (S i')) with (nth_entry ctx i') in Hi.
            exact (Hchain_eq i' p Hi ltac:(lia)).
        - intros i p Hi Hi_gt. destruct i as [| i'].
          + simpl in Hi. contradiction.
          + change (nth_entry (nil :: ctx) (S i')) with (nth_entry ctx i') in Hi.
            destruct i' as [| i''].
            * lia.
            * change (nth_port (((k, 2) :: pref) ++ dctx0) (pred (S (S i''))))
                with (nth_port (pref ++ dctx0) (pred (S i''))).
              exact (Hchain_gt (S i'') p Hi ltac:(lia)).
        - intros i p Hi Hi_ne. destruct i as [| i'].
          + simpl in Hi. contradiction.
          + change (nth_entry (nil :: ctx) (S i')) with (nth_entry ctx i') in Hi.
            exact (Hnot_binder i' p Hi ltac:(lia)).
        - intros [a' p'] Hin l0 d1 d2 Hlabr. simpl in Hin.
          destruct Hin as [Heq | Hin].
          + injection Heq as Heq1 Heq2. subst a' p'.
            simpl in Hlabr. rewrite Hlab in Hlabr. discriminate.
          + exact (HnotID _ Hin l0 d1 d2 Hlabr).
        - exact Hfr.
        - exact Hnd'.
        - exact Hadequate'.
        - exact Hrange'.
        - exact HchainN.
        - exact HfreshN.
        - exact HndN.
        - exact HadequateN.
        - exact HrangeN.
        - exact Harg.
        - rewrite Hb. simpl. lia. }
      rewrite Hb in Hbdec. simpl in Hbdec.
      rewrite Hbdec. simpl. reflexivity. }
    { intro Heq. pose proof (f_equal fst Heq) as Heq1. simpl in Heq1. lia. }
  - destruct (encode_aux body (((k, 2) :: nil) :: ctx) (S k) lvl) as
      [netb outb ctxb kb] eqn:Hb.
    simpl in Hext, Hfuel.
    pose proof (idx_splice_extends_add_link Nsp _ _ b ka arg_out Hext) as H1.
    pose proof (idx_splice_extends_add_agent Nsp _ _ _ b ka arg_out H1) as Hextb.
    assert (Hfr : idx_ctx_fresh (((k, 2) :: nil) :: ctx) (S k)).
    { intros pr Hin. apply (proj1 (in_flat_ctx_cons ((k, 2) :: nil) ctx pr)) in Hin.
      destruct Hin as [Hin | Hin].
      - simpl in Hin. destruct Hin as [Heq | Hin]; [subst pr; simpl; lia | contradiction].
      - specialize (Hfreshctx pr Hin). lia. }
    assert (Hnd' : idx_ctx_nodup (((k, 2) :: nil) :: ctx)).
    { unfold idx_ctx_nodup in *. simpl. apply NoDup_cons.
      - intro Hin. specialize (Hfreshctx (k, 2) Hin). simpl in Hfreshctx. lia.
      - exact Hndctx. }
    assert (Hadequate' : ctx_adequate body (((k, 2) :: nil) :: ctx)).
    { apply (ctx_adequate_abs_push body ctx lvl ((k, 2) :: nil)).
      - simpl. lia.
      - exact Hadequate. }
    assert (Hrange' : idx_in_range body (length (((k, 2) :: nil) :: ctx)))
      by (simpl; exact Hrange).
    pose proof (idx_enc_k_ge body (((k, 2) :: nil) :: ctx) (S k) lvl) as Hgk.
    rewrite Hb in Hgk. simpl in Hgk. simpl in Henc_ka, Henc_kN.
    assert (Hlab : agent_label idx_agent Nsp k = Some IA).
    { apply (proj1 Hext k IA); [simpl; left; reflexivity | lia | lia]. }
    assert (Hio : index_of (k, 0) (pref ++ dctx0) = None).
    { apply index_of_not_In. intro Hin. specialize (Hfresh _ Hin). simpl in Hfresh. lia. }
    assert (Hcl : classify Nsp (k, 0) (pref ++ dctx0) = Some (PC_Abs k))
      by (apply (classify_Abs_of Nsp (pref ++ dctx0) k Hio Hlab)).
    assert (Hlp : link_partner Nsp (k, 1) = Some (binder_rewire b arg_out outb)).
    assert (Hneq : (k, 1) <> outb).
    { assert (Houtb : outb = enc_out (encode_aux body (((k, 2) :: nil) :: ctx) (S k) lvl))
        by (rewrite Hb; reflexivity).
      rewrite Houtb.
      apply (idx_abs_body_out_neq body ctx k lvl ((k, 2) :: nil) (S k));
        [lia | intros p Hin; simpl in Hin; destruct Hin as [Hin | Hin];
         [subst p; discriminate | contradiction] | exact Hfreshctx | exact Hfr |
         exact Hnd' | exact Hadequate' | exact Hrange']. }
    { apply (idx_splice_extends_link_mk Nsp _ b ka arg_out (k, 1) outb Hext);
        [simpl; left; reflexivity | exact Hneq | simpl; lia | simpl; lia]. }
    rewrite (binder_rewire_neq b arg_out (k, 0)).
    { destruct f as [| f']; [lia |].
      rewrite (decode_port_fuel_compute (S f') Nsp (k, 0) (pref ++ dctx0)
                 (Some (PC_Abs k)) Hcl).
      rewrite Hlp.
      assert (Hbdec : decode_port_fuel f' Nsp
                 (binder_rewire b arg_out (enc_out (encode_aux body (((k, 2) :: nil) :: ctx) (S k) lvl)))
                 ((k, 2) :: (pref ++ dctx0))
                 = Some (subst_rec body N (S depth))).
      { apply (IHbody N (((k, 2) :: nil) :: ctx) ctxN (S k) kN lvl lvlN (S depth) Nsp b ka
               arg_out ((k, 2) :: pref) dctx0 f' c B).
        - exact Hwf.
        - rewrite Hb. exact Hextb.
        - simpl. lia.
        - simpl. lia.
        - change ((k, 2) :: pref ++ dctx0) with (((k, 2) :: pref) ++ dctx0).
          apply NoDup_cons.
          + intro Hin. specialize (Hfresh _ Hin). simpl in Hfresh. lia.
          + exact Hnd.
        - intros [a' p'] Hin. simpl in Hin. destruct Hin as [Heq | Hin].
          + injection Heq as Heq1 Heq2. subst a' p'. simpl. lia.
          + specialize (Hfresh _ Hin). lia.
        - lia.
        - lia.
        - lia.
        - rewrite Hb. simpl. lia.
        - rewrite Hb. simpl. lia.
        - exact Harg_out.
        - intros i p Hi Hi_lt. destruct i as [| i'].
          + change (nth_entry (((k, 2) :: nil) :: ctx) 0) with ((k, 2) :: nil) in Hi.
            simpl in Hi. destruct Hi as [Heq | Hi]; [subst p | contradiction].
            change (nth_port (((k, 2) :: pref) ++ dctx0) 0) with (k, 2).
            exists 0. split; [lia | apply dcl_zero].
          + change (nth_entry (((k, 2) :: nil) :: ctx) (S i'))
              with (nth_entry ctx i') in Hi.
            change (nth_port (((k, 2) :: pref) ++ dctx0) (S i'))
              with (nth_port (pref ++ dctx0) i').
            exact (Hchain_lt i' p Hi ltac:(lia)).
        - intros i p Hi Hi_eq. destruct i as [| i'].
          + change (nth_entry (((k, 2) :: nil) :: ctx) 0) with ((k, 2) :: nil) in Hi.
            simpl in Hi. destruct Hi as [Heq | Hi]; [subst p | contradiction]. lia.
          + change (nth_entry (((k, 2) :: nil) :: ctx) (S i'))
              with (nth_entry ctx i') in Hi.
            exact (Hchain_eq i' p Hi ltac:(lia)).
        - intros i p Hi Hi_gt. destruct i as [| i'].
          + lia.
          + change (nth_entry (((k, 2) :: nil) :: ctx) (S i'))
              with (nth_entry ctx i') in Hi.
            destruct i' as [| i''].
            * lia.
            * change (nth_port (((k, 2) :: pref) ++ dctx0) (pred (S (S i''))))
                with (nth_port (pref ++ dctx0) (pred (S i''))).
              exact (Hchain_gt (S i'') p Hi ltac:(lia)).
        - intros i p Hi Hi_ne. destruct i as [| i'].
          + change (nth_entry (((k, 2) :: nil) :: ctx) 0) with ((k, 2) :: nil) in Hi.
            simpl in Hi. destruct Hi as [Heq | Hi]; [subst p | contradiction].
            intro Heq. pose proof (f_equal fst Heq) as Heq1. simpl in Heq1. lia.
          + change (nth_entry (((k, 2) :: nil) :: ctx) (S i'))
              with (nth_entry ctx i') in Hi.
            exact (Hnot_binder i' p Hi ltac:(lia)).
        - intros [a' p'] Hin l0 d1 d2 Hlabr. simpl in Hin.
          destruct Hin as [Heq | Hin].
          + injection Heq as Heq1 Heq2. subst a' p'.
            simpl in Hlabr. rewrite Hlab in Hlabr. discriminate.
          + exact (HnotID _ Hin l0 d1 d2 Hlabr).
        - exact Hfr.
        - exact Hnd'.
        - exact Hadequate'.
        - exact Hrange'.
        - exact HchainN.
        - exact HfreshN.
        - exact HndN.
        - exact HadequateN.
        - exact HrangeN.
        - exact Harg.
        - rewrite Hb. simpl. lia. }
      rewrite Hb in Hbdec. simpl in Hbdec.
      rewrite Hbdec. simpl. reflexivity. }
    { intro Heq. pose proof (f_equal fst Heq) as Heq1. simpl in Heq1. lia. }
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
      pose proof (idx_splice_extends_add_link Nsp _ _ b ka arg_out Hext) as H1.
      pose proof (idx_splice_extends_add_link Nsp _ _ b ka arg_out H1) as H2.
      pose proof (idx_splice_extends_add_agent Nsp _ _ _ b ka arg_out H2) as H3.
      pose proof (idx_splice_extends_join_right Nsp _ _ b ka arg_out H3) as Hextb.
      pose proof (idx_splice_extends_join_left Nsp _ _ b ka arg_out H3) as Hextt.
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
        - specialize (Hfreshctx pr Hin). lia. }
      assert (Hnd' : idx_ctx_nodup (tports :: ctx)).
      { unfold idx_ctx_nodup in *.
        change (flat_ctx (tports :: ctx)) with (tports ++ flat_ctx ctx).
        apply NoDup_app.
        - apply (build_tree_nodup_ports (occ_levels body 0 lvl) (S k) lvl
                    tnet troot tports tk); [lia | exact Htree].
        - exact Hndctx.
        - intros pr Hpr Hpr2. specialize (Hport_range _ Hpr).
          specialize (Hfreshctx pr Hpr2). lia. }
      assert (Hadequate' : ctx_adequate body (tports :: ctx)).
      { apply (ctx_adequate_abs_push body ctx lvl tports).
        - exact (build_tree_ports_length (occ_levels body 0 lvl) (S k) lvl
                   tnet troot tports tk ltac:(lia) Htree).
        - exact Hadequate. }
      assert (Hrange' : idx_in_range body (length (tports :: ctx)))
        by (simpl; exact Hrange).
      pose proof (idx_enc_k_ge body (tports :: ctx) tk lvl) as Hgk.
      rewrite Hb in Hgk. simpl in Hgk. simpl in Henc_ka, Henc_kN.
      assert (Hlab : agent_label idx_agent Nsp k = Some IA).
      { apply (proj1 Hext k IA); [simpl; left; reflexivity | lia | lia]. }
      assert (Hio : index_of (k, 0) (pref ++ dctx0) = None).
      { apply index_of_not_In. intro Hin. specialize (Hfresh _ Hin). simpl in Hfresh. lia. }
      assert (Hcl : classify Nsp (k, 0) (pref ++ dctx0) = Some (PC_Abs k))
        by (apply (classify_Abs_of Nsp (pref ++ dctx0) k Hio Hlab)).
      assert (Hlp : link_partner Nsp (k, 1) = Some (binder_rewire b arg_out outb)).
      assert (Hneq : (k, 1) <> outb).
      { assert (Houtb : outb = enc_out (encode_aux body (tports :: ctx) tk lvl))
          by (rewrite Hb; reflexivity).
        rewrite Houtb.
        apply (idx_abs_body_out_neq body ctx k lvl tports tk);
          [lia | intros p Hin; specialize (Hport_range p Hin);
           intro Hc; pose proof (f_equal fst Hc) as Hc1; simpl in Hc1; lia |
           exact Hfreshctx | exact Hfr | exact Hnd' | exact Hadequate' | exact Hrange']. }
      { apply (idx_splice_extends_link_mk Nsp _ b ka arg_out (k, 1) outb Hext);
          [simpl; right; left; reflexivity | exact Hneq | simpl; lia | simpl; lia]. }
      assert (Hextt' : idx_splice_extends Nsp
                 (tree_res_net (build_tree_aux (length (occ_levels body 0 lvl))
                                  (occ_levels body 0 lvl) (S k) lvl))
                 b ka arg_out).
      { rewrite Htree_aux. simpl. exact Hextt. }
      assert (Hag_ka : forall a lbl, In (a, lbl)
                 (nt_agents (tree_res_net (build_tree_aux
                   (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl)
                   (S k) lvl))) -> a < ka).
      { rewrite Htree_aux. simpl. intros a lbl Hin.
        assert (HinAbs : In (a, lbl) (nt_agents (enc_net (encode_aux (Abs body) ctx k lvl)))).
        { cbn [encode_aux]. rewrite Hlen. simpl. rewrite Htree. rewrite Hb.
          simpl. right. apply in_or_app. left. exact Hin. }
        pose proof (idx_encode_aux_agent_range (Abs body) ctx k lvl a lbl HinAbs)
          as [Hr1 Hr2]. cbn [encode_aux] in Hr2. rewrite Hlen in Hr2. simpl in Hr2.
        rewrite Htree, Hb in Hr2. simpl in Hr2. lia. }
      rewrite (binder_rewire_neq b arg_out (k, 0)).
      { destruct f as [| f']; [lia |].
        rewrite (decode_port_fuel_compute (S f') Nsp (k, 0) (pref ++ dctx0)
                   (Some (PC_Abs k)) Hcl).
        rewrite Hlp.
        assert (Hbdec : decode_port_fuel f' Nsp
                   (binder_rewire b arg_out (enc_out (encode_aux body (tports :: ctx) tk lvl)))
                   ((k, 2) :: (pref ++ dctx0))
                   = Some (subst_rec body N (S depth))).
        { apply (IHbody N (tports :: ctx) ctxN tk kN lvl lvlN (S depth) Nsp b ka
                 arg_out ((k, 2) :: pref) dctx0 f'
                 (c + length (nt_links tnet) + 1) B).
          - exact Hwf.
          - rewrite Hb. exact Hextb.
          - simpl. lia.
          - simpl. lia.
          - change ((k, 2) :: pref ++ dctx0) with (((k, 2) :: pref) ++ dctx0).
            apply NoDup_cons.
            + intro Hin. specialize (Hfresh _ Hin). simpl in Hfresh. lia.
            + exact Hnd.
          - intros [a' p'] Hin. simpl in Hin. destruct Hin as [Heq | Hin].
            + injection Heq as Heq1 Heq2. subst a' p'. simpl. lia.
            + specialize (Hfresh _ Hin). lia.
          - lia.
          - lia.
          - lia.
          - rewrite Hb. simpl. lia.
          - rewrite Hb. simpl. lia.
          - exact Harg_out.
          - intros i p Hi Hi_lt. destruct i as [| i'].
            + change (nth_entry (tports :: ctx) 0) with tports in Hi.
              change (nth_port (((k, 2) :: pref) ++ dctx0) 0) with (k, 2).
              pose proof (idx_tree_main_linked_splice (length (occ_levels body 0 lvl))
                            (occ_levels body 0 lvl) (S k) lvl Nsp b ka arg_out
                            ltac:(lia) Hextt' Hag_ka ltac:(lia) (Nat.le_refl _))
                as Hm.
              rewrite Htree_aux in Hm. simpl in Hm.
              destruct (Hm p Hi) as [l1 [Hl1 Hch]].
              assert (HlabID : exists l0 d1 d2,
                         agent_label idx_agent Nsp (S k) = Some (ID l0 d1 d2)).
              { pose proof Hag_ka as Hag_ka2. rewrite Htree_aux in Hag_ka2.
                simpl in Hag_ka2.
                pose proof (splice_tree_child_ID_of (length (occ_levels body 0 lvl))
                              (occ_levels body 0 lvl) (S k) lvl Nsp b ka arg_out
                              (NodeRes tnet troot tports tk) Htree_aux
                              ltac:(lia) Hextt Hag_ka2 ltac:(lia)
                              (Nat.le_refl _)) as Hlab0.
                simpl in Hlab0. exact Hlab0. }
              assert (Hroot : troot = (S k, 0)).
              { exact (build_tree_root (occ_levels body 0 lvl) (S k) lvl
                         tnet troot tports tk ltac:(lia) Htree). }
              assert (Hlp2 : link_partner Nsp (S k, 0) = Some (k, 2)).
              { rewrite <- (binder_rewire_neq_fst b arg_out (k, 2) ltac:(simpl; lia)).
                apply (proj2 Hext (S k, 0) (k, 2)); [| intro Hc; pose proof (f_equal fst Hc) as Hc1; simpl in Hc1; lia | simpl; lia | simpl; lia].
                exists (mk_link (k, 2) troot). split.
                - simpl. left. reflexivity.
                - split.
                  + rewrite <- Hroot. apply (proj2 (mk_link_ends (k, 2) troot)).
                  + unfold mk_link. destruct (PortRefOrder.leb (k, 2) troot);
                      simpl; [left | right]; reflexivity. }
              simpl in Hl1, Hch. destruct Hch as [Hch | Hch].
              * exists (S l1). split; [lia |].
                eapply (dup_chain_len_extend Nsp p _ l1 (S k) (k, 2) Hch);
                  [left; reflexivity | exact HlabID | exact Hlp2].
              * exists (S l1). split; [lia |].
                eapply (dup_chain_len_extend Nsp p _ l1 (S k) (k, 2) Hch);
                  [right; reflexivity | exact HlabID | exact Hlp2].
            + change (nth_entry (tports :: ctx) (S i'))
                with (nth_entry ctx i') in Hi.
              change (nth_port (((k, 2) :: pref) ++ dctx0) (S i'))
                with (nth_port (pref ++ dctx0) i').
              destruct (Hchain_lt i' p Hi ltac:(lia)) as [l [Hl Hch]].
              exists l. split; [lia | exact Hch].
          - intros i p Hi Hi_eq. destruct i as [| i'].
            + lia.
            + change (nth_entry (tports :: ctx) (S i'))
                with (nth_entry ctx i') in Hi.
              destruct (Hchain_eq i' p Hi ltac:(lia)) as [l [Hl Hch]].
              exists l. split; [lia | exact Hch].
          - intros i p Hi Hi_gt. destruct i as [| i'].
            + lia.
            + change (nth_entry (tports :: ctx) (S i'))
                with (nth_entry ctx i') in Hi.
              destruct i' as [| i''].
              * lia.
              * change (nth_port (((k, 2) :: pref) ++ dctx0) (pred (S (S i''))))
                  with (nth_port (pref ++ dctx0) (pred (S i''))).
                destruct (Hchain_gt (S i'') p Hi ltac:(lia)) as [l [Hl Hch]].
                exists l. split; [lia | exact Hch].
          - intros i p Hi Hi_ne. destruct i as [| i'].
            + change (nth_entry (tports :: ctx) 0) with tports in Hi.
              intro Heq. pose proof (f_equal fst Heq) as Heq1.
              specialize (Hport_range p Hi). simpl in Heq1. lia.
            + change (nth_entry (tports :: ctx) (S i'))
                with (nth_entry ctx i') in Hi.
              exact (Hnot_binder i' p Hi ltac:(lia)).
          - intros [a' p'] Hin l0 d1 d2 Hlabr. simpl in Hin.
            destruct Hin as [Heq | Hin].
            + injection Heq as Heq1 Heq2. subst a' p'.
              simpl in Hlabr. rewrite Hlab in Hlabr. discriminate.
            + exact (HnotID _ Hin l0 d1 d2 Hlabr).
          - exact Hfr.
          - exact Hnd'.
          - exact Hadequate'.
          - exact Hrange'.
          - exact HchainN.
          - exact HfreshN.
          - exact HndN.
          - exact HadequateN.
          - exact HrangeN.
          - exact Harg.
          - rewrite Hb. simpl. rewrite length_app in Hfuel. simpl in Hfuel. lia. }
        rewrite Hb in Hbdec. simpl in Hbdec.
        rewrite Hbdec. simpl. reflexivity. }
      { intro Heq. pose proof (f_equal fst Heq) as Heq1. simpl in Heq1. lia. }
Qed.

(** The [App] case of [idx_decode_subst]: the application agent
    survives the splice, its ports [0] and [2] hand off to the
    rewired sub-terms' outputs, and both sub-terms decode at the
    same [depth]. *)
Lemma idx_decode_subst_App : forall (f : lambda)
  (IHf : forall (N : lambda) (ctx ctxN : list (list port_ref))
    (k kN lvl lvlN depth : nat) (Nsp : Net idx_agent) (b ka : nat)
    (arg_out : port_ref) (pref dctx0 : list port_ref) (f' c B : nat),
    well_formed idx_agent idx_arity Nsp ->
    idx_splice_extends Nsp (enc_net (encode_aux f ctx k lvl)) b ka arg_out ->
    length pref = depth ->
    S (length (pref ++ dctx0)) = length ctx ->
    NoDup (pref ++ dctx0) ->
    (forall r, In r (pref ++ dctx0) -> fst r < k) ->
    b < k -> k <= ka -> k <= kN ->
    enc_k (encode_aux f ctx k lvl) <= ka ->
    enc_k (encode_aux f ctx k lvl) <= kN ->
    arg_out = enc_out (encode_aux N ctxN kN lvlN) ->
    (forall i p, In p (nth_entry ctx i) -> i < depth ->
       exists l, l <= c /\ dup_chain_len Nsp p (nth_port (pref ++ dctx0) i) l) ->
    (forall i p, In p (nth_entry ctx i) -> i = depth ->
       exists l, l <= c /\ (p = (b, 2) \/ dup_chain_len Nsp p arg_out l)) ->
    (forall i p, In p (nth_entry ctx i) -> depth < i ->
       exists l, l <= c /\ dup_chain_len Nsp p (nth_port (pref ++ dctx0) (pred i)) l) ->
    (forall i p, In p (nth_entry ctx i) -> i <> depth -> p <> (b, 2)) ->
    (forall r, In r (pref ++ dctx0) -> forall l0 d1 d2,
       agent_label idx_agent Nsp (fst r) = Some (ID l0 d1 d2) -> False) ->
    idx_ctx_fresh ctx k -> idx_ctx_nodup ctx ->
    ctx_adequate f ctx -> idx_in_range f (length ctx) ->
    (forall i p, In p (nth_entry ctxN i) ->
       exists l, l <= B /\ dup_chain_len Nsp p (nth_port dctx0 i) l) ->
    idx_ctx_fresh ctxN kN -> idx_ctx_nodup ctxN ->
    ctx_adequate N ctxN -> idx_in_range N (length ctxN) ->
    (forall (pref' : list port_ref) (f'' : nat),
       NoDup (pref' ++ dctx0) ->
       (forall r, In r (pref' ++ dctx0) -> fst r < kN) ->
       (forall r, In r (pref' ++ dctx0) -> forall l0 d1 d2,
          agent_label idx_agent Nsp (fst r) = Some (ID l0 d1 d2) -> False) ->
       length (nt_links (enc_net (encode_aux N ctxN kN lvlN))) + B <= f'' ->
       decode_port_fuel f'' Nsp (enc_out (encode_aux N ctxN kN lvlN)) (pref' ++ dctx0)
         = Some (lift_rec N 0 (length pref'))) ->
    length (nt_links (enc_net (encode_aux f ctx k lvl))) +
    length (nt_links (enc_net (encode_aux N ctxN kN lvlN))) + c + B <= f' ->
    decode_port_fuel f' Nsp (binder_rewire b arg_out (enc_out (encode_aux f ctx k lvl)))
      (pref ++ dctx0) = Some (subst_rec f N depth))
  (a : lambda)
  (IHa : forall (N : lambda) (ctx ctxN : list (list port_ref))
    (k kN lvl lvlN depth : nat) (Nsp : Net idx_agent) (b ka : nat)
    (arg_out : port_ref) (pref dctx0 : list port_ref) (f' c B : nat),
    well_formed idx_agent idx_arity Nsp ->
    idx_splice_extends Nsp (enc_net (encode_aux a ctx k lvl)) b ka arg_out ->
    length pref = depth ->
    S (length (pref ++ dctx0)) = length ctx ->
    NoDup (pref ++ dctx0) ->
    (forall r, In r (pref ++ dctx0) -> fst r < k) ->
    b < k -> k <= ka -> k <= kN ->
    enc_k (encode_aux a ctx k lvl) <= ka ->
    enc_k (encode_aux a ctx k lvl) <= kN ->
    arg_out = enc_out (encode_aux N ctxN kN lvlN) ->
    (forall i p, In p (nth_entry ctx i) -> i < depth ->
       exists l, l <= c /\ dup_chain_len Nsp p (nth_port (pref ++ dctx0) i) l) ->
    (forall i p, In p (nth_entry ctx i) -> i = depth ->
       exists l, l <= c /\ (p = (b, 2) \/ dup_chain_len Nsp p arg_out l)) ->
    (forall i p, In p (nth_entry ctx i) -> depth < i ->
       exists l, l <= c /\ dup_chain_len Nsp p (nth_port (pref ++ dctx0) (pred i)) l) ->
    (forall i p, In p (nth_entry ctx i) -> i <> depth -> p <> (b, 2)) ->
    (forall r, In r (pref ++ dctx0) -> forall l0 d1 d2,
       agent_label idx_agent Nsp (fst r) = Some (ID l0 d1 d2) -> False) ->
    idx_ctx_fresh ctx k -> idx_ctx_nodup ctx ->
    ctx_adequate a ctx -> idx_in_range a (length ctx) ->
    (forall i p, In p (nth_entry ctxN i) ->
       exists l, l <= B /\ dup_chain_len Nsp p (nth_port dctx0 i) l) ->
    idx_ctx_fresh ctxN kN -> idx_ctx_nodup ctxN ->
    ctx_adequate N ctxN -> idx_in_range N (length ctxN) ->
    (forall (pref' : list port_ref) (f'' : nat),
       NoDup (pref' ++ dctx0) ->
       (forall r, In r (pref' ++ dctx0) -> fst r < kN) ->
       (forall r, In r (pref' ++ dctx0) -> forall l0 d1 d2,
          agent_label idx_agent Nsp (fst r) = Some (ID l0 d1 d2) -> False) ->
       length (nt_links (enc_net (encode_aux N ctxN kN lvlN))) + B <= f'' ->
       decode_port_fuel f'' Nsp (enc_out (encode_aux N ctxN kN lvlN)) (pref' ++ dctx0)
         = Some (lift_rec N 0 (length pref'))) ->
    length (nt_links (enc_net (encode_aux a ctx k lvl))) +
    length (nt_links (enc_net (encode_aux N ctxN kN lvlN))) + c + B <= f' ->
    decode_port_fuel f' Nsp (binder_rewire b arg_out (enc_out (encode_aux a ctx k lvl)))
      (pref ++ dctx0) = Some (subst_rec a N depth))
  (N : lambda) (ctx ctxN : list (list port_ref)) (k kN lvl lvlN depth : nat)
  (Nsp : Net idx_agent) (b ka : nat) (arg_out : port_ref)
  (pref dctx0 : list port_ref) (ff c B : nat),
  well_formed idx_agent idx_arity Nsp ->
  idx_splice_extends Nsp (enc_net (encode_aux (App f a) ctx k lvl)) b ka arg_out ->
  length pref = depth ->
  S (length (pref ++ dctx0)) = length ctx ->
  NoDup (pref ++ dctx0) ->
  (forall r, In r (pref ++ dctx0) -> fst r < k) ->
  b < k -> k <= ka -> k <= kN ->
  enc_k (encode_aux (App f a) ctx k lvl) <= ka ->
  enc_k (encode_aux (App f a) ctx k lvl) <= kN ->
  arg_out = enc_out (encode_aux N ctxN kN lvlN) ->
  (forall i p, In p (nth_entry ctx i) -> i < depth ->
     exists l, l <= c /\ dup_chain_len Nsp p (nth_port (pref ++ dctx0) i) l) ->
  (forall i p, In p (nth_entry ctx i) -> i = depth ->
     exists l, l <= c /\ (p = (b, 2) \/ dup_chain_len Nsp p arg_out l)) ->
  (forall i p, In p (nth_entry ctx i) -> depth < i ->
     exists l, l <= c /\ dup_chain_len Nsp p (nth_port (pref ++ dctx0) (pred i)) l) ->
  (forall i p, In p (nth_entry ctx i) -> i <> depth -> p <> (b, 2)) ->
  (forall r, In r (pref ++ dctx0) -> forall l0 d1 d2,
     agent_label idx_agent Nsp (fst r) = Some (ID l0 d1 d2) -> False) ->
  idx_ctx_fresh ctx k -> idx_ctx_nodup ctx ->
  ctx_adequate (App f a) ctx -> idx_in_range (App f a) (length ctx) ->
  (forall i p, In p (nth_entry ctxN i) ->
     exists l, l <= B /\ dup_chain_len Nsp p (nth_port dctx0 i) l) ->
  idx_ctx_fresh ctxN kN -> idx_ctx_nodup ctxN ->
  ctx_adequate N ctxN -> idx_in_range N (length ctxN) ->
  (forall (pref' : list port_ref) (ff' : nat),
     NoDup (pref' ++ dctx0) ->
     (forall r, In r (pref' ++ dctx0) -> fst r < kN) ->
     (forall r, In r (pref' ++ dctx0) -> forall l0 d1 d2,
        agent_label idx_agent Nsp (fst r) = Some (ID l0 d1 d2) -> False) ->
     length (nt_links (enc_net (encode_aux N ctxN kN lvlN))) + B <= ff' ->
     decode_port_fuel ff' Nsp (enc_out (encode_aux N ctxN kN lvlN)) (pref' ++ dctx0)
       = Some (lift_rec N 0 (length pref'))) ->
  length (nt_links (enc_net (encode_aux (App f a) ctx k lvl))) +
  length (nt_links (enc_net (encode_aux N ctxN kN lvlN))) + c + B <= ff ->
  decode_port_fuel ff Nsp (binder_rewire b arg_out (enc_out (encode_aux (App f a) ctx k lvl)))
    (pref ++ dctx0) = Some (subst_rec (App f a) N depth).
Proof.
  intros f IHf a IHa N ctx ctxN k kN lvl lvlN depth Nsp b ka arg_out pref dctx0 ff c B
    Hwf Hext Hlenpref Hlenctx Hnd Hfresh Hb_k Hk_ka Hk_kN Henc_ka Henc_kN
    Harg_out Hchain_lt Hchain_eq Hchain_gt Hnot_binder HnotID
    Hfreshctx Hndctx Hadequate Hrange HchainN HfreshN HndN HadequateN
    HrangeN Harg Hfuel.
  cbn [encode_aux] in Hext, Hfuel, Henc_ka, Henc_kN |- *.
  destruct (encode_aux f ctx k lvl) as [netf outf ctxf kf] eqn:Hf.
  simpl in Hext, Hfuel.
  destruct (encode_aux a ctxf kf (S lvl)) as [neta outa ctxa kapp] eqn:Ha.
  simpl in Hext, Hfuel |- *.
  pose proof (idx_splice_extends_add_link Nsp _ _ b ka arg_out Hext) as H1.
  pose proof (idx_splice_extends_add_link Nsp _ _ b ka arg_out H1) as H2.
  pose proof (idx_splice_extends_add_agent Nsp _ _ _ b ka arg_out H2) as H3.
  pose proof (idx_splice_extends_join_left Nsp _ _ b ka arg_out H3) as Hextf.
  pose proof (idx_splice_extends_join_right Nsp _ _ b ka arg_out H3) as Hexta.
  pose proof (idx_enc_k_ge f ctx k lvl) as Hgkf. rewrite Hf in Hgkf. simpl in Hgkf.
  pose proof (idx_enc_k_ge a ctxf kf (S lvl)) as Hgka. rewrite Ha in Hgka. simpl in Hgka.
  assert (Hctxf_len : length ctxf = length ctx).
  { pose proof (idx_encode_aux_ctx_length f ctx k lvl) as Hl. rewrite Hf in Hl.
    simpl in Hl. exact Hl. }
  simpl in Henc_ka, Henc_kN. rewrite Ha in Henc_ka, Henc_kN. simpl in Henc_ka, Henc_kN.
  assert (Hlab : agent_label idx_agent Nsp kapp = Some IA).
  { apply (proj1 Hext kapp IA); [simpl; left; reflexivity | lia | lia]. }
  assert (Hio : index_of (kapp, 1) (pref ++ dctx0) = None).
  { apply index_of_not_In. intro Hin. specialize (Hfresh _ Hin). simpl in Hfresh. lia. }
  assert (Hcl : classify Nsp (kapp, 1) (pref ++ dctx0) = Some (PC_App kapp))
    by (apply (classify_App_of Nsp (pref ++ dctx0) kapp Hio Hlab)).
  assert (Hneq0 : (kapp, 0) <> outf).
  { intro Hc. pose proof (f_equal fst Hc) as Hc1. simpl in Hc1.
    pose proof (enc_out_fst_lt f ctx k lvl Hfreshctx Hndctx
                  (ctx_adequate_app_left f a ctx Hadequate) (proj1 Hrange)) as Hlt.
    rewrite Hf in Hlt. simpl in Hlt. lia. }
  assert (Hneq2 : (kapp, 2) <> outa).
  { intro Hc. pose proof (f_equal fst Hc) as Hc1. simpl in Hc1.
    pose proof (idx_ctx_fresh_enc f ctx k lvl Hfreshctx) as Hfr.
    rewrite Hf in Hfr. simpl in Hfr.
    pose proof (idx_ctx_nodup_enc f ctx k lvl Hfreshctx Hndctx) as Hnd'.
    rewrite Hf in Hnd'. simpl in Hnd'.
    pose proof (ctx_adequate_app_arg f a ctx k lvl Hadequate) as Had.
    rewrite Hf in Had. simpl in Had.
    assert (Hranga : idx_in_range a (length ctxf)) by (rewrite Hctxf_len; exact (proj2 Hrange)).
    pose proof (enc_out_fst_lt a ctxf kf (S lvl) Hfr Hnd' Had Hranga) as Hlt.
    rewrite Ha in Hlt. simpl in Hlt. lia. }
  assert (Hlp0 : link_partner Nsp (kapp, 0) = Some (binder_rewire b arg_out outf)).
  { apply (idx_splice_extends_link_mk Nsp _ b ka arg_out (kapp, 0) outf Hext);
      [simpl; right; left; reflexivity | exact Hneq0 | simpl; lia | simpl; lia]. }
  assert (Hlp2 : link_partner Nsp (kapp, 2) = Some (binder_rewire b arg_out outa)).
  { apply (idx_splice_extends_link_mk Nsp _ b ka arg_out (kapp, 2) outa Hext);
      [simpl; left; reflexivity | exact Hneq2 | simpl; lia | simpl; lia]. }
  rewrite Ha. simpl.
  rewrite (binder_rewire_neq b arg_out (kapp, 1)).
  { destruct ff as [| ff']; [lia |].
    rewrite (decode_port_fuel_compute (S ff') Nsp (kapp, 1) (pref ++ dctx0)
               (Some (PC_App kapp)) Hcl).
    rewrite Hlp0. rewrite Hlp2. simpl.
    assert (Hdecf : decode_port_fuel ff' Nsp
               (binder_rewire b arg_out (enc_out (encode_aux f ctx k lvl)))
               (pref ++ dctx0) = Some (subst_rec f N depth)).
    { apply (IHf N ctx ctxN k kN lvl lvlN depth Nsp b ka arg_out pref dctx0 ff' c B).
      - exact Hwf.
      - rewrite Hf. exact Hextf.
      - exact Hlenpref.
      - exact Hlenctx.
      - exact Hnd.
      - exact Hfresh.
      - exact Hb_k.
      - exact Hk_ka.
      - exact Hk_kN.
      - rewrite Hf. simpl. lia.
      - rewrite Hf. simpl. lia.
      - exact Harg_out.
      - exact Hchain_lt.
      - exact Hchain_eq.
      - exact Hchain_gt.
      - exact Hnot_binder.
      - exact HnotID.
      - exact Hfreshctx.
      - exact Hndctx.
      - exact (ctx_adequate_app_left f a ctx Hadequate).
      - exact (proj1 Hrange).
      - exact HchainN.
      - exact HfreshN.
      - exact HndN.
      - exact HadequateN.
      - exact HrangeN.
      - exact Harg.
      - rewrite Hf. simpl. rewrite length_app in Hfuel. lia. }
    rewrite Hf in Hdecf. simpl in Hdecf.
    assert (Hdeca : decode_port_fuel ff' Nsp
               (binder_rewire b arg_out (enc_out (encode_aux a ctxf kf (S lvl))))
               (pref ++ dctx0) = Some (subst_rec a N depth)).
    { apply (IHa N ctxf ctxN kf kN (S lvl) lvlN depth Nsp b ka arg_out pref dctx0 ff' c B).
      - exact Hwf.
      - rewrite Ha. exact Hexta.
      - exact Hlenpref.
      - rewrite Hctxf_len. exact Hlenctx.
      - exact Hnd.
      - intros r Hr. specialize (Hfresh r Hr). lia.
      - lia.
      - lia.
      - lia.
      - rewrite Ha. simpl. lia.
      - rewrite Ha. simpl. lia.
      - exact Harg_out.
      - intros i p Hi Hi_lt.
        assert (Hi2 : In p (nth_entry (enc_ctx (encode_aux f ctx k lvl)) i))
          by (rewrite Hf; simpl; exact Hi).
        exact (Hchain_lt i p (idx_enc_ctx_entry_subset f ctx k lvl i p Hi2) Hi_lt).
      - intros i p Hi Hi_eq.
        assert (Hi2 : In p (nth_entry (enc_ctx (encode_aux f ctx k lvl)) i))
          by (rewrite Hf; simpl; exact Hi).
        exact (Hchain_eq i p (idx_enc_ctx_entry_subset f ctx k lvl i p Hi2) Hi_eq).
      - intros i p Hi Hi_gt.
        assert (Hi2 : In p (nth_entry (enc_ctx (encode_aux f ctx k lvl)) i))
          by (rewrite Hf; simpl; exact Hi).
        exact (Hchain_gt i p (idx_enc_ctx_entry_subset f ctx k lvl i p Hi2) Hi_gt).
      - intros i p Hi Hi_ne.
        assert (Hi2 : In p (nth_entry (enc_ctx (encode_aux f ctx k lvl)) i))
          by (rewrite Hf; simpl; exact Hi).
        exact (Hnot_binder i p (idx_enc_ctx_entry_subset f ctx k lvl i p Hi2) Hi_ne).
      - exact HnotID.
      - pose proof (idx_ctx_fresh_enc f ctx k lvl Hfreshctx) as Hfr.
        rewrite Hf in Hfr. simpl in Hfr. exact Hfr.
      - pose proof (idx_ctx_nodup_enc f ctx k lvl Hfreshctx Hndctx) as Hnd'.
        rewrite Hf in Hnd'. simpl in Hnd'. exact Hnd'.
      - pose proof (ctx_adequate_app_arg f a ctx k lvl Hadequate) as Had.
        rewrite Hf in Had. simpl in Had. exact Had.
      - rewrite Hctxf_len. exact (proj2 Hrange).
      - exact HchainN.
      - exact HfreshN.
      - exact HndN.
      - exact HadequateN.
      - exact HrangeN.
      - exact Harg.
      - rewrite Ha. simpl. rewrite length_app in Hfuel. lia. }
    rewrite Ha in Hdeca. simpl in Hdeca.
    rewrite Hdecf. rewrite Hdeca. reflexivity. }
  { intro Heq. pose proof (f_equal fst Heq) as Heq1. simpl in Heq1. lia. }
Qed.

(** Core of the indexed beta simulation: in an ambient net [Nsp]
    extending the encoding of [M] except for the two redex agents
    [b] and [ka], decoding the rewired output of [M] against
    [pref ++ dctx0] yields [subst_rec M N depth].  The chain
    hypotheses describe, for each entry of [ctx], how its ports
    reach the decoder context (below [depth]), the rewired binder
    port (at [depth]), or the shifted decoder context (above
    [depth]); [Harg] decodes the argument [N] lifted by the length
    of any decoder prefix. *)
Lemma idx_decode_subst : forall (M N : lambda)
  (ctx ctxN : list (list port_ref)) (k kN lvl lvlN depth : nat)
  (Nsp : Net idx_agent) (b ka : nat) (arg_out : port_ref)
  (pref dctx0 : list port_ref) (f c B : nat),
  well_formed idx_agent idx_arity Nsp ->
  idx_splice_extends Nsp (enc_net (encode_aux M ctx k lvl)) b ka arg_out ->
  length pref = depth ->
  S (length (pref ++ dctx0)) = length ctx ->
  NoDup (pref ++ dctx0) ->
  (forall r, In r (pref ++ dctx0) -> fst r < k) ->
  b < k -> k <= ka -> k <= kN ->
  enc_k (encode_aux M ctx k lvl) <= ka ->
  enc_k (encode_aux M ctx k lvl) <= kN ->
  arg_out = enc_out (encode_aux N ctxN kN lvlN) ->
  (forall i p, In p (nth_entry ctx i) -> i < depth ->
     exists l, l <= c /\ dup_chain_len Nsp p (nth_port (pref ++ dctx0) i) l) ->
  (forall i p, In p (nth_entry ctx i) -> i = depth ->
     exists l, l <= c /\ (p = (b, 2) \/ dup_chain_len Nsp p arg_out l)) ->
  (forall i p, In p (nth_entry ctx i) -> depth < i ->
     exists l, l <= c /\ dup_chain_len Nsp p (nth_port (pref ++ dctx0) (pred i)) l) ->
  (forall i p, In p (nth_entry ctx i) -> i <> depth -> p <> (b, 2)) ->
  (forall r, In r (pref ++ dctx0) -> forall l0 d1 d2,
     agent_label idx_agent Nsp (fst r) = Some (ID l0 d1 d2) -> False) ->
  idx_ctx_fresh ctx k -> idx_ctx_nodup ctx ->
  ctx_adequate M ctx -> idx_in_range M (length ctx) ->
  (forall i p, In p (nth_entry ctxN i) ->
     exists l, l <= B /\ dup_chain_len Nsp p (nth_port dctx0 i) l) ->
  idx_ctx_fresh ctxN kN -> idx_ctx_nodup ctxN ->
  ctx_adequate N ctxN -> idx_in_range N (length ctxN) ->
  (forall (pref' : list port_ref) (f' : nat),
     NoDup (pref' ++ dctx0) ->
     (forall r, In r (pref' ++ dctx0) -> fst r < kN) ->
     (forall r, In r (pref' ++ dctx0) -> forall l0 d1 d2,
        agent_label idx_agent Nsp (fst r) = Some (ID l0 d1 d2) -> False) ->
     length (nt_links (enc_net (encode_aux N ctxN kN lvlN))) + B <= f' ->
     decode_port_fuel f' Nsp (enc_out (encode_aux N ctxN kN lvlN)) (pref' ++ dctx0)
       = Some (lift_rec N 0 (length pref'))) ->
  length (nt_links (enc_net (encode_aux M ctx k lvl))) +
  length (nt_links (enc_net (encode_aux N ctxN kN lvlN))) + c + B <= f ->
  decode_port_fuel f Nsp (binder_rewire b arg_out (enc_out (encode_aux M ctx k lvl)))
    (pref ++ dctx0) = Some (subst_rec M N depth).
Proof.
  intros M. induction M as [n | body IHbody | f IHf a IHa];
    intros N ctx ctxN k kN lvl lvlN depth Nsp b ka arg_out pref dctx0 ff c B
      Hwf Hext Hlenpref Hlenctx Hnd Hfresh Hb_k Hk_ka Hk_kN Henc_ka Henc_kN
      Harg_out Hchain_lt Hchain_eq Hchain_gt Hnot_binder HnotID
      Hfreshctx Hndctx Hadequate Hrange HchainN HfreshN HndN HadequateN
      HrangeN Harg Hfuel.
  - apply (idx_decode_subst_Ref n N ctx ctxN k kN lvl lvlN depth Nsp b ka
              arg_out pref dctx0 ff c B); assumption.
  - apply (idx_decode_subst_Abs body IHbody N ctx ctxN k kN lvl lvlN depth Nsp b ka
              arg_out pref dctx0 ff c B); assumption.
  - apply (idx_decode_subst_App f IHf a IHa N ctx ctxN k kN lvl lvlN depth Nsp b ka
              arg_out pref dctx0 ff c B); assumption.
Qed.

(**************************************************************************)
(** ** The beta splice at the empty context *)

(** The raw splice firing [IA |>< | IA] on the encoding of
    [App (Abs M) N] at its top application agent and the [Abs] agent.
    The first splice argument is the [Abs] agent [k], the second the
    application agent [enc_k] of the argument encoding. *)
Definition idx_beta_splice (M N : lambda) (ctx : list (list port_ref))
    (k lvl : nat) : Net idx_agent :=
  raw_splice idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) ctx k lvl))
    k (enc_k (encode_aux N (enc_ctx (encode_aux (Abs M) ctx k lvl))
               (enc_k (encode_aux (Abs M) ctx k lvl)) (S lvl))) rule_ia_ia.

(** The free port of the splice: for [M = Ref 0] the binder port is
    gone and the argument output is free; otherwise the body output
    is free. *)
Definition idx_splice_entry (M : lambda) (ctx : list (list port_ref))
    (k lvl : nat) (arg_out : port_ref) : port_ref :=
  match M with
  | Ref 0 => arg_out
  | _ => enc_out (encode_aux M ctx k lvl)
  end.

(** For [rule_ia_ia] every connection is a wire, so rewiring an
    endpoint is the identity. *)
Lemma rewire_endpoint_ia_ia : forall (W : Net idx_agent) (b ka : nat) (e : port_ref),
  rewire_endpoint idx_agent idx_arity W b ka rule_ia_ia e = e.
Proof.
  intros W b ka [x p]. unfold rewire_endpoint.
  destruct p as [|[|[|p']]]; simpl.
  - destruct (Nat.eqb x b); [reflexivity | destruct (Nat.eqb x ka); reflexivity].
  - destruct (Nat.eqb x b); [unfold rewire_at_bound; simpl; reflexivity
    | destruct (Nat.eqb x ka); [unfold rewire_at_bound; simpl; reflexivity
      | reflexivity]].
  - destruct (Nat.eqb x b); [unfold rewire_at_bound; simpl; reflexivity
    | destruct (Nat.eqb x ka); [unfold rewire_at_bound; simpl; reflexivity
      | reflexivity]].
  - destruct (Nat.eqb x b); [reflexivity | destruct (Nat.eqb x ka); reflexivity].
Qed.

(** A surviving link of [W] occurs in the splice, canonically oriented
    and unrewired. *)
Lemma splice_surviving_link : forall (W : Net idx_agent) (b ka : nat) (l : port_ref * port_ref),
  In l (nt_links W) ->
  is_main_main_link b ka l = false ->
  link_incident_wire_bound idx_agent idx_arity b ka rule_ia_ia l = false ->
  In (mk_link (fst l) (snd l)) (nt_links (raw_splice idx_agent idx_arity W b ka rule_ia_ia)).
Proof.
  intros W b ka l Hin Hmm Hwb. unfold raw_splice, splice_links.
  assert (Hrw : mk_link (fst (rewire_link idx_agent idx_arity W b ka rule_ia_ia l))
                  (snd (rewire_link idx_agent idx_arity W b ka rule_ia_ia l))
                = mk_link (fst l) (snd l)).
  { unfold rewire_link. rewrite (rewire_endpoint_ia_ia W b ka (fst l)).
    rewrite (rewire_endpoint_ia_ia W b ka (snd l)). reflexivity. }
  rewrite <- Hrw. apply in_or_app. left.
  refine (in_map (fun l0 => mk_link (fst (rewire_link idx_agent idx_arity W b ka rule_ia_ia l0))
                              (snd (rewire_link idx_agent idx_arity W b ka rule_ia_ia l0)))
                 (filter (fun l0 => (negb (is_main_main_link b ka l0) &&
                                      negb (link_incident_wire_bound idx_agent idx_arity b ka rule_ia_ia l0))%bool)
                         (nt_links W)) l _).
  apply filter_In. split.
  + exact Hin.
  + simpl. rewrite Hmm. rewrite Hwb. reflexivity.
Qed.

(** Surviving agents keep their labels in the splice (the RHS of
    [rule_ia_ia] is empty). *)
Lemma splice_agent_label : forall (W : Net idx_agent) (Hwf : well_formed idx_agent idx_arity W)
  (b ka a : nat) (la : idx_agent),
  In (a, la) (nt_agents W) -> a <> b -> a <> ka ->
  agent_label idx_agent (raw_splice idx_agent idx_arity W b ka rule_ia_ia) a = Some la.
Proof.
  intros W Hwf b ka a la Hin Hb Hka. unfold raw_splice, splice_agents.
  unfold agent_label.
  apply agent_label_lookup_In.
  - apply in_or_app. left. apply filter_In. split.
    + exact Hin.
    + simpl. rewrite (proj2 (Nat.eqb_neq a b) Hb). rewrite (proj2 (Nat.eqb_neq a ka) Hka).
      reflexivity.
  - intros l1 l2 H1 H2.
    assert (H1' : In (a, l1) (nt_agents W)).
    { apply in_app_or in H1. destruct H1 as [H1 | H1].
      - apply (proj1 (filter_In _ _ _)) in H1. exact (proj1 H1).
      - simpl in H1. destruct (nt_agents (ru_rhs rule_ia_ia)); simpl in H1; contradiction. }
    assert (H2' : In (a, l2) (nt_agents W)).
    { apply in_app_or in H2. destruct H2 as [H2 | H2].
      - apply (proj1 (filter_In _ _ _)) in H2. exact (proj1 H2).
      - simpl in H2. destruct (nt_agents (ru_rhs rule_ia_ia)); simpl in H2; contradiction. }
    exact (wf_ids_functional Hwf a l1 l2 H1' H2').
Qed.

(** The far endpoint of a port in a well-formed net, given an incident
    link. *)
Lemma far_endpoint_unique : forall (W : Net idx_agent) (Hwf : well_formed idx_agent idx_arity W)
  (l : port_ref * port_ref) (e f : port_ref),
  In l (nt_links W) -> link_end l e -> link_end l f -> e <> f ->
  far_endpoint idx_agent W e = Some f.
Proof.
  intros W Hwf l e f Hin He Hf Hef. unfold far_endpoint.
  destruct (far_endpoint_in idx_agent (nt_links W) e) as [g | ] eqn:Heq.
  - pose proof (far_endpoint_in_Some_distinct idx_agent (nt_links W) e g (wf_ends Hwf) Heq) as Hdistinct.
    apply far_endpoint_in_Some in Heq. destruct Heq as [l' [Hin' [Hend_e Hend_g]]].
    assert (Huniq : l' = l).
    { eapply (wf_ports_puamo W Hwf e l' l); assumption. }
    subst l'. destruct l as [f1 f2]. simpl in Hend_e, Hend_g, He, Hf.
    pose proof (wf_ends Hwf (f1, f2) Hin) as Hne. simpl in Hne.
    unfold link_end in Hend_e, Hend_g, He, Hf.
    destruct Hend_e as [He1 | He1]; destruct Hend_g as [Hg1 | Hg1];
      destruct He as [He2 | He2]; destruct Hf as [Hf2 | Hf2];
      simpl in He1, Hg1, He2, Hf2; congruence.
  - exfalso. eapply (far_endpoint_in_not_None idx_agent (nt_links W) l e Hin He).
    exact Heq.
Qed.

(** The wire-1 materialization joins the far endpoint of [(b, 2)] to
    the far endpoint of [(ka, 2)]. *)
Lemma splice_wire1_link : forall (W : Net idx_agent) (Hwf : well_formed idx_agent idx_arity W)
  (b ka : nat) (pr arg_out : port_ref),
  fst pr <> b -> fst pr <> ka -> fst arg_out <> b -> fst arg_out <> ka ->
  (exists l, In l (nt_links W) /\ link_end l (b, 2) /\ link_end l pr) ->
  (exists l, In l (nt_links W) /\ link_end l (ka, 2) /\ link_end l arg_out) ->
  In (mk_link pr arg_out) (nt_links (raw_splice idx_agent idx_arity W b ka rule_ia_ia)).
Proof.
  intros W Hwf b ka pr arg_out Hprb Hprk Hargb Hargk [l1 [Hin1 [He1 Hpr1]]] [l2 [Hin2 [He2 Harg2]]].
  assert (Hres1 : resolve_wire_endpoint_ho idx_agent idx_arity W b ka rule_ia_ia 4 (b, 2) = Some pr).
  { destruct pr as [a p].
    assert (Hfar : far_endpoint idx_agent W (b, 2) = Some (a, p)).
    { apply (far_endpoint_unique W Hwf l1 (b, 2) (a, p)); try assumption.
      intro Hc. injection Hc as Hc _. simpl in *. congruence. }
    assert (Hnb : bound_pos_of 2 2 b ka (a, p) = None).
    { unfold bound_pos_of.
      rewrite (proj2 (Nat.eqb_neq a b) Hprb).
      rewrite (proj2 (Nat.eqb_neq a ka) Hprk). reflexivity. }
    simpl. rewrite Hfar. unfold is_bound_port. rewrite Hnb. simpl. reflexivity. }
  assert (Hres2 : resolve_wire_endpoint_ho idx_agent idx_arity W b ka rule_ia_ia 4 (ka, 2) = Some arg_out).
  { destruct arg_out as [a p].
    assert (Hfar : far_endpoint idx_agent W (ka, 2) = Some (a, p)).
    { apply (far_endpoint_unique W Hwf l2 (ka, 2) (a, p)); try assumption.
      intro Hc. injection Hc as Hc _. simpl in *. congruence. }
    assert (Hnb : bound_pos_of 2 2 b ka (a, p) = None).
    { unfold bound_pos_of.
      rewrite (proj2 (Nat.eqb_neq a b) Hargb).
      rewrite (proj2 (Nat.eqb_neq a ka) Hargk). reflexivity. }
    simpl. rewrite Hfar. unfold is_bound_port. rewrite Hnb. simpl. reflexivity. }
  unfold raw_splice, splice_links.
  apply in_or_app. right. apply in_or_app. right.
  apply In_In_remove_dup_links.
  apply in_flat_map. exists (EpBound 1, EpBound 3). split.
  - simpl. right. left. reflexivity.
  - assert (Hwl : wire_link idx_agent idx_arity W b ka rule_ia_ia (EpBound 1, EpBound 3) =
      match resolve_wire_endpoint_ho idx_agent idx_arity W b ka rule_ia_ia 4 (b, 2),
            resolve_wire_endpoint_ho idx_agent idx_arity W b ka rule_ia_ia 4 (ka, 2)
      with | Some qi, Some qj => Some (mk_link qi qj) | _, _ => None end)
      by reflexivity.
    rewrite Hwl, Hres1, Hres2. left. reflexivity.
Qed.

(**************************************************************************)
(** ** Encoding structure at the top level *)

Lemma enc_out_Abs : forall (M : lambda) (ctx : list (list port_ref)) (k lvl : nat),
  enc_out (encode_aux (Abs M) ctx k lvl) = (k, 0).
Proof.
  intros M ctx k lvl. cbn [encode_aux].
  destruct (length (occ_levels M 0 lvl)) as [|[| m]]; simpl; try reflexivity.
  destruct (build_tree (occ_levels M 0 lvl) (S k) lvl); reflexivity.
Qed.

Lemma enc_out_App : forall (f a : lambda) (ctx : list (list port_ref)) (k lvl : nat),
  enc_out (encode_aux (App f a) ctx k lvl) =
  (enc_k (encode_aux a (enc_ctx (encode_aux f ctx k lvl))
              (enc_k (encode_aux f ctx k lvl)) (S lvl)), 1).
Proof.
  intros f a ctx k lvl. reflexivity.
Qed.

Lemma agents_subset_add_agent : forall (N : Net idx_agent) (a : nat) (lbl : idx_agent) (x : nat) (lx : idx_agent),
  In (x, lx) (nt_agents N) -> In (x, lx) (nt_agents (idx_add_agent N a lbl)).
Proof. intros N a lbl x lx Hin. simpl. right. exact Hin. Qed.

Lemma agents_subset_add_link : forall (N : Net idx_agent) (l : port_ref * port_ref) (x : nat) (lx : idx_agent),
  In (x, lx) (nt_agents N) -> In (x, lx) (nt_agents (idx_add_link N l)).
Proof. intros N l x lx Hin. simpl. exact Hin. Qed.

Lemma agents_subset_join_l : forall (N1 N2 : Net idx_agent) (x : nat) (lx : idx_agent),
  In (x, lx) (nt_agents N1) -> In (x, lx) (nt_agents (idx_join N1 N2)).
Proof. intros N1 N2 x lx Hin. simpl. apply in_or_app. left. exact Hin. Qed.

Lemma agents_subset_join_r : forall (N1 N2 : Net idx_agent) (x : nat) (lx : idx_agent),
  In (x, lx) (nt_agents N2) -> In (x, lx) (nt_agents (idx_join N1 N2)).
Proof. intros N1 N2 x lx Hin. simpl. apply in_or_app. right. exact Hin. Qed.

Lemma links_subset_add_agent : forall (N : Net idx_agent) (a : nat) (lbl : idx_agent) (l : port_ref * port_ref),
  In l (nt_links N) -> In l (nt_links (idx_add_agent N a lbl)).
Proof. intros N a lbl l Hin. simpl. exact Hin. Qed.

Lemma links_subset_add_link : forall (N : Net idx_agent) (l0 l : port_ref * port_ref),
  In l (nt_links N) -> In l (nt_links (idx_add_link N l0)).
Proof. intros N l0 l Hin. simpl. right. exact Hin. Qed.

Lemma links_subset_join_l : forall (N1 N2 : Net idx_agent) (l : port_ref * port_ref),
  In l (nt_links N1) -> In l (nt_links (idx_join N1 N2)).
Proof. intros N1 N2 l Hin. simpl. apply in_or_app. left. exact Hin. Qed.

Lemma links_subset_join_r : forall (N1 N2 : Net idx_agent) (l : port_ref * port_ref),
  In l (nt_links N2) -> In l (nt_links (idx_join N1 N2)).
Proof. intros N1 N2 l Hin. simpl. apply in_or_app. right. exact Hin. Qed.

(** The body net of an [Abs] encoding is a sub-net of the [Abs] net. *)
Lemma enc_agents_subset_Abs_body : forall (M : lambda) (ctx : list (list port_ref))
  (k lvl : nat) (ctxb : list (list port_ref)) (kb : nat),
  (length (occ_levels M 0 lvl) = 0 /\ ctxb = nil :: ctx /\ kb = S k) \/
  (length (occ_levels M 0 lvl) = 1 /\ ctxb = ((k, 2) :: nil) :: ctx /\ kb = S k) \/
  (length (occ_levels M 0 lvl) >= 2 /\ exists tnet troot tports tk,
     build_tree (occ_levels M 0 lvl) (S k) lvl = NodeRes tnet troot tports tk /\
     ctxb = tports :: ctx /\ kb = tk) ->
  forall (a : nat) (lbl : idx_agent),
  In (a, lbl) (nt_agents (enc_net (encode_aux M ctxb kb lvl))) ->
  In (a, lbl) (nt_agents (enc_net (encode_aux (Abs M) ctx k lvl))).
Proof.
  intros M ctx k lvl ctxb kb Hcase a lbl Hin.
  cbn [encode_aux].
  destruct (length (occ_levels M 0 lvl)) as [|[| m]] eqn:Hlen; simpl in *; try discriminate Hlen.
  - destruct Hcase as [[Hlen' [Hctx Hkb]] | [[Hlen' _] | [Hlen' _]]]; try discriminate Hlen'; try lia.
    subst ctxb kb. destruct (encode_aux M (nil :: ctx) (S k) lvl) as [netb outb ctxb' kb'] eqn:Hb.
    simpl in Hin. simpl. right. right. exact Hin.
  - destruct Hcase as [[Hlen' _] | [[Hlen' [Hctx Hkb]] | [Hlen' _]]]; try discriminate Hlen'; try lia.
    subst ctxb kb. destruct (encode_aux M (((k, 2) :: nil) :: ctx) (S k) lvl) as [netb outb ctxb' kb'] eqn:Hb.
    simpl in Hin. simpl. right. exact Hin.
  - destruct Hcase as [[Hlen' _] | [[Hlen' _] | [Hlen' [tnet [troot [tports [tk [Htree [Hctx Hkb]]]]]]]]]; try lia.
    subst ctxb kb. destruct (build_tree (occ_levels M 0 lvl) (S k) lvl) as
      [oo | tnet' troot' tports' tk'] eqn:Hbt; simpl in *; try discriminate Htree.
    injection Htree as Htk Htp Htr Htn. subst.
    destruct (encode_aux M (tports :: ctx) tk lvl) as [netb outb ctxb' kb'] eqn:Hb.
    simpl in Hin. simpl. right. apply in_or_app. right. exact Hin.
Qed.

Lemma enc_links_subset_Abs_body : forall (M : lambda) (ctx : list (list port_ref))
  (k lvl : nat) (ctxb : list (list port_ref)) (kb : nat),
  (length (occ_levels M 0 lvl) = 0 /\ ctxb = nil :: ctx /\ kb = S k) \/
  (length (occ_levels M 0 lvl) = 1 /\ ctxb = ((k, 2) :: nil) :: ctx /\ kb = S k) \/
  (length (occ_levels M 0 lvl) >= 2 /\ exists tnet troot tports tk,
     build_tree (occ_levels M 0 lvl) (S k) lvl = NodeRes tnet troot tports tk /\
     ctxb = tports :: ctx /\ kb = tk) ->
  forall l, In l (nt_links (enc_net (encode_aux M ctxb kb lvl))) ->
  In l (nt_links (enc_net (encode_aux (Abs M) ctx k lvl))).
Proof.
  intros M ctx k lvl ctxb kb Hcase l Hin.
  cbn [encode_aux].
  destruct (length (occ_levels M 0 lvl)) as [|[| m]] eqn:Hlen; simpl in *; try discriminate Hlen.
  - destruct Hcase as [[Hlen' [Hctx Hkb]] | [[Hlen' _] | [Hlen' _]]]; try discriminate Hlen'; try lia.
    subst ctxb kb. destruct (encode_aux M (nil :: ctx) (S k) lvl) as [netb outb ctxb' kb'] eqn:Hb.
    simpl in Hin. simpl. right. right. exact Hin.
  - destruct Hcase as [[Hlen' _] | [[Hlen' [Hctx Hkb]] | [Hlen' _]]]; try discriminate Hlen'; try lia.
    subst ctxb kb. destruct (encode_aux M (((k, 2) :: nil) :: ctx) (S k) lvl) as [netb outb ctxb' kb'] eqn:Hb.
    simpl in Hin. simpl. right. exact Hin.
  - destruct Hcase as [[Hlen' _] | [[Hlen' _] | [Hlen' [tnet [troot [tports [tk [Htree [Hctx Hkb]]]]]]]]]; try lia.
    subst ctxb kb. destruct (build_tree (occ_levels M 0 lvl) (S k) lvl) as
      [oo | tnet' troot' tports' tk'] eqn:Hbt; simpl in *; try discriminate Htree.
    injection Htree as Htk Htp Htr Htn. subst.
    destruct (encode_aux M (tports :: ctx) tk lvl) as [netb outb ctxb' kb'] eqn:Hb.
    simpl in Hin. simpl. right. right. apply in_or_app. right. exact Hin.
Qed.

(** The function and argument nets of an [App] encoding are sub-nets. *)
Lemma enc_agents_subset_App_l : forall (f a : lambda) (ctx : list (list port_ref)) (k lvl : nat)
  (x : nat) (lx : idx_agent),
  In (x, lx) (nt_agents (enc_net (encode_aux f ctx k lvl))) ->
  In (x, lx) (nt_agents (enc_net (encode_aux (App f a) ctx k lvl))).
Proof.
  intros f a ctx k lvl x lx Hin. cbn [encode_aux].
  destruct (encode_aux f ctx k lvl) as [netf outf ctxf kf] eqn:Hf.
  destruct (encode_aux a ctxf kf (S lvl)) as [neta outa ctxa ka] eqn:Ha.
  simpl in Hin. simpl. right. apply in_or_app. left. exact Hin.
Qed.

Lemma enc_agents_subset_App_r : forall (f a : lambda) (ctx : list (list port_ref)) (k lvl : nat)
  (x : nat) (lx : idx_agent),
  In (x, lx) (nt_agents (enc_net (encode_aux a (enc_ctx (encode_aux f ctx k lvl))
                (enc_k (encode_aux f ctx k lvl)) (S lvl)))) ->
  In (x, lx) (nt_agents (enc_net (encode_aux (App f a) ctx k lvl))).
Proof.
  intros f a ctx k lvl x lx Hin. cbn [encode_aux].
  destruct (encode_aux f ctx k lvl) as [netf outf ctxf kf] eqn:Hf.
  destruct (encode_aux a ctxf kf (S lvl)) as [neta outa ctxa ka] eqn:Ha.
  simpl in Hin. simpl. right. apply in_or_app. right. exact Hin.
Qed.

Lemma enc_links_subset_App_l : forall (f a : lambda) (ctx : list (list port_ref)) (k lvl : nat) (l : port_ref * port_ref),
  In l (nt_links (enc_net (encode_aux f ctx k lvl))) ->
  In l (nt_links (enc_net (encode_aux (App f a) ctx k lvl))).
Proof.
  intros f a ctx k lvl l Hin. cbn [encode_aux].
  destruct (encode_aux f ctx k lvl) as [netf outf ctxf kf] eqn:Hf.
  destruct (encode_aux a ctxf kf (S lvl)) as [neta outa ctxa ka] eqn:Ha.
  simpl in Hin. simpl. right. right. apply in_or_app. left. exact Hin.
Qed.

Lemma enc_links_subset_App_r : forall (f a : lambda) (ctx : list (list port_ref)) (k lvl : nat) (l : port_ref * port_ref),
  In l (nt_links (enc_net (encode_aux a (enc_ctx (encode_aux f ctx k lvl))
                (enc_k (encode_aux f ctx k lvl)) (S lvl)))) ->
  In l (nt_links (enc_net (encode_aux (App f a) ctx k lvl))).
Proof.
  intros f a ctx k lvl l Hin. cbn [encode_aux].
  destruct (encode_aux f ctx k lvl) as [netf outf ctxf kf] eqn:Hf.
  destruct (encode_aux a ctxf kf (S lvl)) as [neta outa ctxa ka] eqn:Ha.
  simpl in Hin. simpl. right. right. apply in_or_app. right. exact Hin.
Qed.

Lemma tree_next_spec : forall (fuel : nat) (occs : list nat) (start lvl : nat),
  start <= tree_res_next (build_tree_aux fuel occs start lvl) start /\
  match build_tree_aux fuel occs start lvl with
  | LeafRes _ => True
  | NodeRes _ _ _ k => start < k
  end.
Proof.
  induction fuel as [| fuel' IH]; intros occs start lvl; simpl.
  - split; [cbn [tree_res_next]; lia | exact I].
  - destruct occs as [| o [| o2 rest]].
    + split; [cbn [tree_res_next]; lia | exact I].
    + split; [cbn [tree_res_next]; lia | exact I].
    + set (n0 := fst (Nat.divmod (length (o :: o2 :: rest)) 1 0 1)).
      set (lo := firstn n0 (o :: o2 :: rest)).
      set (hi := skipn n0 (o :: o2 :: rest)).
      remember (build_tree_aux fuel' lo (S start) lvl) as left eqn:Hleft.
      remember (tree_res_next left (S start)) as rstart eqn:Hrstart.
      assert (Hrstart_ge : S start <= rstart).
      { pose proof (IH lo (S start) lvl) as [Hle _]. rewrite <- Hleft in Hle.
        rewrite <- Hrstart in Hle. exact Hle. }
      destruct left as [lo_o | netL rootL portsL kL];
        destruct (build_tree_aux fuel' hi rstart lvl) as [hi_o | netR rootR portsR kR] eqn:Hright.
      * split; [cbn [tree_res_next]; lia | cbn [tree_res_next]; lia].
      * assert (H := IH hi rstart lvl).
        rewrite Hright in H. destruct H as [_ Hlt].
        split; [cbn [tree_res_next]; lia | cbn [tree_res_next]; lia].
      * split; [cbn [tree_res_next]; lia | cbn [tree_res_next]; lia].
      * assert (H := IH hi rstart lvl).
        rewrite Hright in H. destruct H as [_ Hlt].
        split; [cbn [tree_res_next]; lia | cbn [tree_res_next]; lia].
Qed.

Lemma tree_root_fst : forall (fuel : nat) (occs : list nat) (start lvl : nat),
  match build_tree_aux fuel occs start lvl with
  | LeafRes _ => True
  | NodeRes _ root _ _ => fst root = start
  end.
Proof.
  induction fuel as [| fuel' IH]; intros occs start lvl; simpl.
  - exact I.
  - destruct occs as [| o [| o2 rest]]; try exact I.
    set (n0 := fst (Nat.divmod (length (o :: o2 :: rest)) 1 0 1)).
    set (lo := firstn n0 (o :: o2 :: rest)).
    set (hi := skipn n0 (o :: o2 :: rest)).
    remember (build_tree_aux fuel' lo (S start) lvl) as left eqn:Hleft.
    remember (tree_res_next left (S start)) as rstart eqn:Hrstart.
    destruct left as [lo_o | netL rootL portsL kL];
      destruct (build_tree_aux fuel' hi rstart lvl) as [hi_o | netR rootR portsR kR] eqn:Hright;
      reflexivity.
Qed.

Lemma tree_links_spec : forall (fuel : nat) (occs : list nat) (start lvl : nat),
  match build_tree_aux fuel occs start lvl with
  | LeafRes _ => True
  | NodeRes net _ _ k => forall l, In l (nt_links net) ->
      l = mk_link (fst l) (snd l) /\ start <= fst (fst l) < k /\ start <= fst (snd l) < k
  end.
Proof.
  induction fuel as [| fuel' IH]; intros occs start lvl; simpl.
  - exact I.
  - destruct occs as [| o [| o2 rest]]; try exact I.
    set (n0 := fst (Nat.divmod (length (o :: o2 :: rest)) 1 0 1)).
    set (lo := firstn n0 (o :: o2 :: rest)).
    set (hi := skipn n0 (o :: o2 :: rest)).
    remember (build_tree_aux fuel' lo (S start) lvl) as left eqn:Hleft.
    remember (tree_res_next left (S start)) as rstart eqn:Hrstart.
    assert (Hrstart_ge : S start <= rstart).
    { pose proof (tree_next_spec fuel' lo (S start) lvl) as [Hle _]. rewrite <- Hleft in Hle.
      rewrite <- Hrstart in Hle. exact Hle. }
    assert (Hnext := tree_next_spec fuel' hi rstart lvl).
    destruct left as [lo_o | netL rootL portsL kL];
      destruct (build_tree_aux fuel' hi rstart lvl) as [hi_o | netR rootR portsR kR] eqn:Hright;
      intros l Hin.
    + simpl in Hin. contradiction.
    + simpl in Hin. destruct Hin as [Hin | Hin].
      * subst l. simpl. cbn [tree_res_next].
        assert (Hroot : fst rootR = rstart).
        { pose proof (tree_root_fst fuel' hi rstart lvl) as Hrf. rewrite Hright in Hrf. exact Hrf. }
        destruct Hnext as [_ Hlt].
        split; [symmetry; apply (mk_link_idempotent (start, 2) rootR) |].
        destruct (mk_link (start, 2) rootR) as [e1 e2] eqn:Hmk; simpl.
        assert (He1 : e1 = (start, 2) \/ e1 = rootR). { apply (mk_link_end_cases (start, 2) rootR e1). rewrite Hmk. left. reflexivity. }
        assert (He2 : e2 = (start, 2) \/ e2 = rootR). { apply (mk_link_end_cases (start, 2) rootR e2). rewrite Hmk. right. reflexivity. }
        split; destruct He1 as [-> | ->]; destruct He2 as [-> | ->]; simpl; lia.
      * pose proof (IH hi rstart lvl) as Hlt. rewrite Hright in Hlt.
        specialize (Hlt l Hin). destruct Hlt as [Hcan [Hb1 Hb2]].
        destruct Hnext as [_ HltR]. cbn [tree_res_next].
        split; [exact Hcan | split; lia].
    + simpl in Hin. destruct Hin as [Hin | Hin].
      * subst l. simpl. cbn [tree_res_next].
        assert (Hroot : fst rootL = S start).
        { pose proof (tree_root_fst fuel' lo (S start) lvl) as Hrf. rewrite <- Hleft in Hrf. exact Hrf. }
        assert (HkL : S start < kL).
        { pose proof (tree_next_spec fuel' lo (S start) lvl) as [_ Hlt]. rewrite <- Hleft in Hlt. exact Hlt. }
        cbn [tree_res_next] in Hrstart.
        split; [symmetry; apply (mk_link_idempotent (start, 1) rootL) |].
        destruct (mk_link (start, 1) rootL) as [e1 e2] eqn:Hmk; simpl.
        assert (He1 : e1 = (start, 1) \/ e1 = rootL). { apply (mk_link_end_cases (start, 1) rootL e1). rewrite Hmk. left. reflexivity. }
        assert (He2 : e2 = (start, 1) \/ e2 = rootL). { apply (mk_link_end_cases (start, 1) rootL e2). rewrite Hmk. right. reflexivity. }
        split; destruct He1 as [-> | ->]; destruct He2 as [-> | ->]; simpl; lia.
      * pose proof (IH lo (S start) lvl) as Hlt. rewrite <- Hleft in Hlt.
        rewrite app_nil_r in Hin. specialize (Hlt l Hin). destruct Hlt as [Hcan [Hb1 Hb2]].
        cbn [tree_res_next] in Hrstart. cbn [tree_res_next].
        split; [exact Hcan | split; lia].
    + simpl in Hin. destruct Hin as [Hin | [Hin | Hin]].
      * subst l. simpl. cbn [tree_res_next].
        assert (HrootL : fst rootL = S start).
        { pose proof (tree_root_fst fuel' lo (S start) lvl) as Hrf. rewrite <- Hleft in Hrf. exact Hrf. }
        assert (HrootR : fst rootR = rstart).
        { pose proof (tree_root_fst fuel' hi rstart lvl) as Hrf. rewrite Hright in Hrf. exact Hrf. }
        assert (HkL : S start < kL).
        { pose proof (tree_next_spec fuel' lo (S start) lvl) as [_ Hlt]. rewrite <- Hleft in Hlt. exact Hlt. }
        destruct Hnext as [_ HltR].
        cbn [tree_res_next] in Hrstart.
        split; [symmetry; apply (mk_link_idempotent (start, 1) rootL) |].
        destruct (mk_link (start, 1) rootL) as [e1 e2] eqn:Hmk; simpl.
        assert (He1 : e1 = (start, 1) \/ e1 = rootL). { apply (mk_link_end_cases (start, 1) rootL e1). rewrite Hmk. left. reflexivity. }
        assert (He2 : e2 = (start, 1) \/ e2 = rootL). { apply (mk_link_end_cases (start, 1) rootL e2). rewrite Hmk. right. reflexivity. }
        split; destruct He1 as [-> | ->]; destruct He2 as [-> | ->]; simpl; lia.
      * subst l. simpl. cbn [tree_res_next].
        assert (HrootR : fst rootR = rstart).
        { pose proof (tree_root_fst fuel' hi rstart lvl) as Hrf. rewrite Hright in Hrf. exact Hrf. }
        destruct Hnext as [_ HltR].
        split; [symmetry; apply (mk_link_idempotent (start, 2) rootR) |].
        destruct (mk_link (start, 2) rootR) as [e1 e2] eqn:Hmk; simpl.
        assert (He1 : e1 = (start, 2) \/ e1 = rootR). { apply (mk_link_end_cases (start, 2) rootR e1). rewrite Hmk. left. reflexivity. }
        assert (He2 : e2 = (start, 2) \/ e2 = rootR). { apply (mk_link_end_cases (start, 2) rootR e2). rewrite Hmk. right. reflexivity. }
        split; destruct He1 as [-> | ->]; destruct He2 as [-> | ->]; simpl; lia.
      * apply in_app_or in Hin. destruct Hin as [Hin | Hin].
        -- pose proof (IH lo (S start) lvl) as Hlt. rewrite <- Hleft in Hlt.
           specialize (Hlt l Hin). destruct Hlt as [Hcan [Hb1 Hb2]].
           cbn [tree_res_next] in Hrstart. destruct Hnext as [_ HltR]. cbn [tree_res_next].
           split; [exact Hcan | split; lia].
        -- pose proof (IH hi rstart lvl) as Hlt. rewrite Hright in Hlt.
           specialize (Hlt l Hin). destruct Hlt as [Hcan [Hb1 Hb2]].
           destruct Hnext as [_ HltR]. cbn [tree_res_next].
           split; [exact Hcan | split; lia].
Qed.

Lemma enc_link_end_range : forall (t : lambda) (ctx : list (list port_ref)) (k lvl : nat),
  idx_ctx_fresh ctx k -> idx_ctx_nodup ctx -> ctx_adequate t ctx ->
  idx_in_range t (length ctx) ->
  forall (l : port_ref * port_ref) (e : port_ref),
  In l (nt_links (enc_net (encode_aux t ctx k lvl))) -> link_end l e ->
  fst e < enc_k (encode_aux t ctx k lvl).
Proof.
  intros t ctx k lvl Hfresh Hnd Hadequate Hrange l e Hin Hend.
  pose proof (idx_encode_aux_net_ok t ctx k lvl Hfresh Hnd Hadequate Hrange) as Hok.
  cbn zeta in Hok.
  destruct l as [[a p] [b q]]. simpl in Hend.
  destruct Hend as [Hend | Hend]; subst e.
  - destruct (agent_label idx_agent (enc_net (encode_aux t ctx k lvl)) a) as [la | ] eqn:Hla.
    + assert (Hha : has_agent idx_agent (enc_net (encode_aux t ctx k lvl)) a).
      { unfold has_agent. rewrite Hla. discriminate. }
      pose proof (nok_ids _ _ _ _ _ _ _ _ Hok a Hha) as [_ Hlt]. exact Hlt.
    + assert (Hnha : ~ has_agent idx_agent (enc_net (encode_aux t ctx k lvl)) a).
      { unfold has_agent. rewrite Hla. intros Hc. contradiction. }
      pose proof (nok_ctxport _ _ _ _ _ _ _ _ Hok a b p q Hin Hnha) as Hinctx.
      pose proof (Hfresh (a, p) Hinctx) as Hlt. simpl in Hlt.
      pose proof (idx_enc_k_ge t ctx k lvl) as Hge. simpl. lia.
  - destruct (agent_label idx_agent (enc_net (encode_aux t ctx k lvl)) b) as [la | ] eqn:Hla.
    + assert (Hha : has_agent idx_agent (enc_net (encode_aux t ctx k lvl)) b).
      { unfold has_agent. rewrite Hla. discriminate. }
      pose proof (nok_ids _ _ _ _ _ _ _ _ Hok b Hha) as [_ Hlt]. exact Hlt.
    + assert (Hnha : ~ has_agent idx_agent (enc_net (encode_aux t ctx k lvl)) b).
      { unfold has_agent. rewrite Hla. intros Hc. contradiction. }
      pose proof (nok_ctxport' _ _ _ _ _ _ _ _ Hok a b p q Hin Hnha) as Hinctx.
      pose proof (Hfresh (b, q) Hinctx) as Hlt. simpl in Hlt.
      pose proof (idx_enc_k_ge t ctx k lvl) as Hge. simpl. lia.
Qed.

Lemma enc_link_high_end : forall (t : lambda) (ctx : list (list port_ref)) (k lvl : nat)
  (l : port_ref * port_ref),
  In l (nt_links (enc_net (encode_aux t ctx k lvl))) ->
  exists e, link_end l e /\ k <= fst e.
Proof.
  induction t as [n | body IHbody | f IHf a IHa]; intros ctx k lvl l Hin.
  - simpl in Hin. contradiction.
  - cbn [encode_aux] in Hin.
    destruct (length (occ_levels body 0 lvl)) as [|[| m]] eqn:Hlen; simpl in Hin.
    + destruct (encode_aux body (nil :: ctx) (S k) lvl) as [netb outb ctxb' kb'] eqn:Hb.
      simpl in Hin. destruct Hin as [Hin | [Hin | Hin]].
      * subst l. destruct (mk_link_ends (k, 2) (kb', 0)) as [H1 _].
        exists (k, 2). split; [exact H1 | simpl; lia].
      * subst l. destruct (mk_link_ends (k, 1) outb) as [H1 _].
        exists (k, 1). split; [exact H1 | simpl; lia].
      * assert (Hin' : In l (nt_links (enc_net (encode_aux body (nil :: ctx) (S k) lvl)))) by (rewrite Hb; simpl; exact Hin).
        destruct (IHbody (nil :: ctx) (S k) lvl l Hin') as [e [He Hge]]. exists e. split; [exact He | lia].
    + destruct (encode_aux body (((k, 2) :: nil) :: ctx) (S k) lvl) as [netb outb ctxb' kb'] eqn:Hb.
      simpl in Hin. destruct Hin as [Hin | Hin].
      * subst l. destruct (mk_link_ends (k, 1) outb) as [H1 _].
        exists (k, 1). split; [exact H1 | simpl; lia].
      * assert (Hin' : In l (nt_links (enc_net (encode_aux body (((k, 2) :: nil) :: ctx) (S k) lvl)))) by (rewrite Hb; simpl; exact Hin).
        destruct (IHbody (((k, 2) :: nil) :: ctx) (S k) lvl l Hin') as [e [He Hge]]. exists e. split; [exact He | lia].
    + destruct (build_tree (occ_levels body 0 lvl) (S k) lvl) as
        [oo | tnet troot tports tk] eqn:Hbt; simpl in Hin.
      * destruct (encode_aux body (((k, 2) :: nil) :: ctx) (S k) lvl) as [netb outb ctxb' kb'] eqn:Hb.
        simpl in Hin. destruct Hin as [Hin | Hin].
        -- subst l. destruct (mk_link_ends (k, 1) outb) as [H1 _].
           exists (k, 1). split; [exact H1 | simpl; lia].
        -- assert (Hin' : In l (nt_links (enc_net (encode_aux body (((k, 2) :: nil) :: ctx) (S k) lvl)))) by (rewrite Hb; simpl; exact Hin).
           destruct (IHbody (((k, 2) :: nil) :: ctx) (S k) lvl l Hin') as [e [He Hge]]. exists e. split; [exact He | lia].
      * destruct (encode_aux body (tports :: ctx) tk lvl) as [netb outb ctxb' kb'] eqn:Hb.
        simpl in Hin. destruct Hin as [Hin | [Hin | Hin]].
        -- subst l. destruct (mk_link_ends (k, 2) troot) as [H1 _].
           exists (k, 2). split; [exact H1 | simpl; lia].
        -- subst l. destruct (mk_link_ends (k, 1) outb) as [H1 _].
           exists (k, 1). split; [exact H1 | simpl; lia].
        -- apply in_app_or in Hin. destruct Hin as [Hin | Hin].
           ++ pose proof (tree_links_spec (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl) as Hspec.
              unfold build_tree in Hbt. rewrite Hbt in Hspec.
              specialize (Hspec l Hin). destruct Hspec as [_ [Hb1 _]]. exists (fst l). split.
              ** left. reflexivity.
              ** lia.
           ++ assert (Hin' : In l (nt_links (enc_net (encode_aux body (tports :: ctx) tk lvl)))) by (rewrite Hb; simpl; exact Hin).
              destruct (IHbody (tports :: ctx) tk lvl l Hin') as [e [He Hge]]. exists e. split; [exact He |].
              pose proof (build_tree_node_spec (occ_levels body 0 lvl) (S k) lvl) as Hspec.
              assert (H2 : 2 <= length (occ_levels body 0 lvl)) by lia.
              specialize (Hspec H2). destruct Hspec as [net [root [ports [k0 [Heq [_ [_ [_ [Hk _]]]]]]]]].
              rewrite Hbt in Heq. injection Heq as _ _ _ Htk. lia.
  - cbn [encode_aux] in Hin.
    destruct (encode_aux f ctx k lvl) as [netf outf ctxf kf] eqn:Hf.
    destruct (encode_aux a ctxf kf (S lvl)) as [neta outa ctxa ka] eqn:Ha.
    simpl in Hin. destruct Hin as [Hin | [Hin | Hin]].
    + subst l. rewrite Ha. destruct (mk_link_ends (ka, 2) outa) as [H1 _].
      exists (ka, 2). split; [exact H1 | simpl].
      pose proof (idx_enc_k_ge a ctxf kf (S lvl)) as Hge1.
      pose proof (idx_enc_k_ge f ctx k lvl) as Hge2. rewrite Ha in Hge1. rewrite Hf in Hge2. simpl in Hge1, Hge2. lia.
    + subst l. rewrite Ha. destruct (mk_link_ends (ka, 0) outf) as [H1 _].
      exists (ka, 0). split; [exact H1 | simpl].
      pose proof (idx_enc_k_ge a ctxf kf (S lvl)) as Hge1.
      pose proof (idx_enc_k_ge f ctx k lvl) as Hge2. rewrite Ha in Hge1. rewrite Hf in Hge2. simpl in Hge1, Hge2. lia.
    + apply in_app_or in Hin. destruct Hin as [Hin | Hin].
      * assert (Hin' : In l (nt_links (enc_net (encode_aux f ctx k lvl)))) by (rewrite Hf; simpl; exact Hin).
        destruct (IHf ctx k lvl l Hin') as [e [He Hge]]. exists e. split; [exact He | exact Hge].
      * assert (Hin' : In l (nt_links (enc_net (encode_aux a ctxf kf (S lvl))))) by exact Hin.
        destruct (IHa ctxf kf (S lvl) l Hin') as [e [He Hge]]. exists e. split; [exact He |].
        pose proof (idx_enc_k_ge f ctx k lvl) as Hge2. rewrite Hf in Hge2. simpl in Hge2. lia.
Qed.

Lemma is_wire_bound_pos_neq : forall (b ka : nat) (e : port_ref),
  fst e <> b -> fst e <> ka ->
  is_wire_bound_pos idx_agent idx_arity b ka rule_ia_ia e = false.
Proof.
  intros b ka [x p] H1 H2. unfold is_wire_bound_pos. simpl.
  rewrite (proj2 (Nat.eqb_neq x b) H1).
  rewrite (proj2 (Nat.eqb_neq x ka) H2). reflexivity.
Qed.

Lemma is_main_main_link_neq : forall (b ka : nat) (p1 p2 : port_ref),
  fst p1 <> b -> fst p1 <> ka -> fst p2 <> b -> fst p2 <> ka ->
  is_main_main_link b ka (p1, p2) = false.
Proof.
  intros b ka [x u] [y v] H1 H2 H3 H4. unfold is_main_main_link. simpl.
  rewrite (proj2 (Nat.eqb_neq x b) H1).
  rewrite (proj2 (Nat.eqb_neq x ka) H2).
  rewrite (proj2 (Nat.eqb_neq y b) H3).
  rewrite (proj2 (Nat.eqb_neq y ka) H4). reflexivity.
Qed.

Lemma mk_link_partner_find : forall (N : Net idx_agent)
    (Hwf : well_formed idx_agent idx_arity N) (x y : port_ref),
  In (mk_link x y) (nt_links N) -> x <> y ->
  link_partner N x = Some y.
Proof.
  intros N Hwf x y Hin Hxy.
  apply (link_partner_find N x y).
  - intro Hc. apply Hxy. symmetry. exact Hc.
  - exists (mk_link x y). split; [exact Hin |].
    split.
    + exact (proj1 (mk_link_ends x y)).
    + exact (proj2 (mk_link_ends x y)).
  - apply (wf_ports_puamo N Hwf).
Qed.

Lemma splice_link_partner : forall (W : Net idx_agent)
    (Hwf : well_formed idx_agent idx_arity W)
    (b ka : nat)
    (Hwfsp : well_formed idx_agent idx_arity
               (raw_splice idx_agent idx_arity W b ka rule_ia_ia))
    (pr q arg_out : port_ref),
  fst pr <> b -> fst pr <> ka ->
  (exists l, In l (nt_links W) /\ link_end l pr /\ link_end l q) ->
  pr <> q ->
  (q = (b, 2) /\ fst arg_out <> b /\ fst arg_out <> ka /\ pr <> arg_out /\
   (exists l2, In l2 (nt_links W) /\ link_end l2 (ka, 2) /\ link_end l2 arg_out) \/
   fst q <> b /\ fst q <> ka) ->
  link_partner (raw_splice idx_agent idx_arity W b ka rule_ia_ia) pr =
  Some (binder_rewire b arg_out q).
Proof.
  intros W Hwf b ka Hwfsp pr q arg_out Hprb Hprk [l [Hin [Hepr Heq]]] Hprq Hcase.
  destruct Hcase as [[Hq [Hargb [Hargk [Hprarg Hlink2]]]] | [Hqb Hqk]].
  - subst q. rewrite (binder_rewire_self b arg_out).
    assert (Hwire : In (mk_link pr arg_out)
                     (nt_links (raw_splice idx_agent idx_arity W b ka rule_ia_ia))).
    { apply (splice_wire1_link W Hwf b ka pr arg_out Hprb Hprk Hargb Hargk).
      - exists l. split; [exact Hin |]. split; [exact Heq | exact Hepr].
      - exact Hlink2. }
    apply (mk_link_partner_find _ Hwfsp pr arg_out Hwire Hprarg).
  - destruct l as [p1 p2]. unfold link_end in Hepr, Heq. simpl in Hepr, Heq.
    assert (Hends : (p1 = pr /\ p2 = q) \/ (p1 = q /\ p2 = pr)).
    { destruct Hepr as [Hp | Hp]; destruct Heq as [Hq | Hq]; subst;
        try (left; split; congruence);
        try (right; split; congruence); congruence. }
    destruct Hends as [[Hp1 Hp2] | [Hp1 Hp2]]; subst p1; subst p2; simpl in *.
    + assert (Hmm : is_main_main_link b ka (pr, q) = false).
      { apply (is_main_main_link_neq b ka pr q Hprb Hprk Hqb Hqk). }
      assert (Hwb : link_incident_wire_bound idx_agent idx_arity b ka rule_ia_ia
                    (pr, q) = false).
      { unfold link_incident_wire_bound. simpl.
        rewrite (is_wire_bound_pos_neq b ka pr Hprb Hprk).
        rewrite (is_wire_bound_pos_neq b ka q Hqb Hqk). reflexivity. }
      assert (Hsurv : In (mk_link (fst (pr, q)) (snd (pr, q)))
                        (nt_links (raw_splice idx_agent idx_arity W b ka rule_ia_ia))).
      { apply (splice_surviving_link W b ka (pr, q)); simpl; assumption. }
      simpl in Hsurv.
      rewrite (binder_rewire_neq b arg_out q).
      2: { intro Hc. subst q. simpl in Hqb. exact (Hqb eq_refl). }
      apply (mk_link_partner_find _ Hwfsp pr q Hsurv Hprq).
    + assert (Hmm : is_main_main_link b ka (q, pr) = false).
      { apply (is_main_main_link_neq b ka q pr Hqb Hqk Hprb Hprk). }
      assert (Hwb : link_incident_wire_bound idx_agent idx_arity b ka rule_ia_ia
                    (q, pr) = false).
      { unfold link_incident_wire_bound. simpl.
        rewrite (is_wire_bound_pos_neq b ka q Hqb Hqk).
        rewrite (is_wire_bound_pos_neq b ka pr Hprb Hprk). reflexivity. }
      assert (Hsurv : In (mk_link (fst (q, pr)) (snd (q, pr)))
                        (nt_links (raw_splice idx_agent idx_arity W b ka rule_ia_ia))).
      { apply (splice_surviving_link W b ka (q, pr)); simpl; assumption. }
      simpl in Hsurv. rewrite (mk_link_comm q pr) in Hsurv.
      rewrite (binder_rewire_neq b arg_out q).
      2: { intro Hc. subst q. simpl in Hqb. exact (Hqb eq_refl). }
      apply (mk_link_partner_find _ Hwfsp pr q Hsurv Hprq).
Qed.

Lemma enc_link_end_ge_or_ctx : forall (t : lambda) (ctx : list (list port_ref)) (k lvl : nat),
  idx_ctx_fresh ctx k -> idx_ctx_nodup ctx -> ctx_adequate t ctx ->
  idx_in_range t (length ctx) ->
  forall (l : port_ref * port_ref) (e : port_ref),
  In l (nt_links (enc_net (encode_aux t ctx k lvl))) -> link_end l e ->
  k <= fst e \/ In e (flat_ctx ctx).
Proof.
  intros t ctx k lvl Hfresh Hnd Hadequate Hrange l e Hin Hend.
  pose proof (idx_encode_aux_net_ok t ctx k lvl Hfresh Hnd Hadequate Hrange) as Hok.
  cbn zeta in Hok.
  destruct l as [[a p] [b q]]. simpl in Hend.
  destruct Hend as [Hend | Hend]; subst e.
  - destruct (agent_label idx_agent (enc_net (encode_aux t ctx k lvl)) a) as [la | ] eqn:Hla.
    + assert (Hha : has_agent idx_agent (enc_net (encode_aux t ctx k lvl)) a).
      { unfold has_agent. rewrite Hla. discriminate. }
      pose proof (nok_ids _ _ _ _ _ _ _ _ Hok a Hha) as [Hge _]. left. exact Hge.
    + assert (Hnha : ~ has_agent idx_agent (enc_net (encode_aux t ctx k lvl)) a).
      { unfold has_agent. rewrite Hla. intros Hc. contradiction. }
      pose proof (nok_ctxport _ _ _ _ _ _ _ _ Hok a b p q Hin Hnha) as Hinctx.
      right. exact Hinctx.
  - destruct (agent_label idx_agent (enc_net (encode_aux t ctx k lvl)) b) as [la | ] eqn:Hla.
    + assert (Hha : has_agent idx_agent (enc_net (encode_aux t ctx k lvl)) b).
      { unfold has_agent. rewrite Hla. discriminate. }
      pose proof (nok_ids _ _ _ _ _ _ _ _ Hok b Hha) as [Hge _]. left. exact Hge.
    + assert (Hnha : ~ has_agent idx_agent (enc_net (encode_aux t ctx k lvl)) b).
      { unfold has_agent. rewrite Hla. intros Hc. contradiction. }
      pose proof (nok_ctxport' _ _ _ _ _ _ _ _ Hok a b p q Hin Hnha) as Hinctx.
      right. exact Hinctx.
Qed.

Lemma idx_extends_splice : forall (W : Net idx_agent)
    (Hwf : well_formed idx_agent idx_arity W) (b ka : nat) (M : Net idx_agent),
  (forall a lbl, In (a, lbl) (nt_agents M) ->
     In (a, lbl) (nt_agents W) /\ a <> b /\ a <> ka) ->
  (forall l, In l (nt_links M) -> In l (nt_links W) /\
              (forall e, link_end l e -> fst e <> b /\ fst e <> ka)) ->
  idx_extends (raw_splice idx_agent idx_arity W b ka rule_ia_ia) M.
Proof.
  intros W Hwf b ka M Hag Hlink. split.
  - intros a lbl Hin. destruct (Hag a lbl Hin) as [HinW [Hb Hka]].
    apply (agent_label_Some_In idx_agent _ a lbl).
    apply (splice_agent_label W Hwf b ka a lbl HinW Hb Hka).
  - intros l Hin. destruct (Hlink l Hin) as [HinW Hend].
    destruct l as [p1 p2].
    assert (H1 := Hend p1 (or_introl eq_refl)).
    assert (H2 := Hend p2 (or_intror eq_refl)).
    assert (Hmm : is_main_main_link b ka (p1, p2) = false).
    { apply (is_main_main_link_neq b ka p1 p2 (proj1 H1) (proj2 H1) (proj1 H2) (proj2 H2)). }
    assert (Hwb : link_incident_wire_bound idx_agent idx_arity b ka rule_ia_ia
                  (p1, p2) = false).
    { unfold link_incident_wire_bound. simpl.
      rewrite (is_wire_bound_pos_neq b ka p1 (proj1 H1) (proj2 H1)).
      rewrite (is_wire_bound_pos_neq b ka p2 (proj1 H2) (proj2 H2)). reflexivity. }
    pose proof (splice_surviving_link W b ka (p1, p2) HinW Hmm Hwb) as Hsurv.
    simpl in Hsurv.
    rewrite (wf_canonical Hwf (p1, p2) HinW). exact Hsurv.
Qed.

Lemma idx_splice_extends_of : forall (W : Net idx_agent)
    (Hwf : well_formed idx_agent idx_arity W) (b ka : nat)
    (Hwfsp : well_formed idx_agent idx_arity
               (raw_splice idx_agent idx_arity W b ka rule_ia_ia))
    (M : Net idx_agent) (arg_out : port_ref),
  (forall a lbl, In (a, lbl) (nt_agents M) ->
     In (a, lbl) (nt_agents W) /\ a <> b /\ a <> ka) ->
  (forall l, In l (nt_links M) -> In l (nt_links W)) ->
  (forall (l : port_ref * port_ref) (pr q : port_ref),
     In l (nt_links M) -> link_end l pr -> link_end l q -> pr <> q ->
     fst pr <> b -> fst pr <> ka ->
     q = (b, 2) /\ fst arg_out <> b /\ fst arg_out <> ka /\ pr <> arg_out /\
     (exists l2, In l2 (nt_links W) /\ link_end l2 (ka, 2) /\ link_end l2 arg_out) \/
     fst q <> b /\ fst q <> ka) ->
  idx_splice_extends (raw_splice idx_agent idx_arity W b ka rule_ia_ia) M b ka arg_out.
Proof.
  intros W Hwf b ka Hwfsp M arg_out Hag Hlink Hend. split.
  - intros a lbl Hin Hb Hka. destruct (Hag a lbl Hin) as [HinW _].
    apply (splice_agent_label W Hwf b ka a lbl HinW Hb Hka).
  - intros pr q [l [HinM [Hepr Heq]]] Hprq Hprb Hprk.
    apply (splice_link_partner W Hwf b ka Hwfsp pr q arg_out Hprb Hprk).
    + exists l. split; [apply (Hlink l HinM) | split; assumption].
    + exact Hprq.
    + assert (Heq' : link_end l q) by exact Heq.
      apply (Hend l pr q HinM Hepr Heq' Hprq Hprb Hprk).
Qed.

Lemma abs_agent_0_in : forall (M : lambda),
  In (0, IA) (nt_agents (enc_net (encode_aux (Abs M) nil 0 0))).
Proof.
  intro M. cbn [encode_aux].
  destruct (length (occ_levels M 0 0)) as [|[| m]]; simpl.
  - destruct (encode_aux M (nil :: nil) 1 0); simpl. left. reflexivity.
  - destruct (encode_aux M (((0, 2) :: nil) :: nil) 1 0); simpl. left. reflexivity.
  - destruct (build_tree (occ_levels M 0 0) 1 0) as [oo | tnet troot tports tk]; simpl.
    + destruct (encode_aux M (((0, 2) :: nil) :: nil) 1 0); simpl. left. reflexivity.
    + destruct (encode_aux M (tports :: nil) tk 0); simpl. left. reflexivity.
Qed.

Lemma idx_splice_wf_beta : forall (M N : lambda),
  idx_in_range M 1 -> idx_in_range N 0 ->
  well_formed idx_agent idx_arity
    (raw_splice idx_agent idx_arity
       (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0
       (enc_k (encode_aux N (enc_ctx (encode_aux (Abs M) nil 0 0))
                 (enc_k (encode_aux (Abs M) nil 0 0)) 1))
       rule_ia_ia).
Proof.
  intros M N HM HN.
  destruct (encode_aux (Abs M) nil 0 0) as [netf outf ctxf kf] eqn:Hf.
  destruct (encode_aux N ctxf kf 1) as [neta outa ctxa ka] eqn:Ha.
  assert (HwfW : well_formed idx_agent idx_arity
                   (enc_net (encode_aux (App (Abs M) N) nil 0 0))).
  { change (well_formed idx_agent idx_arity (encode (App (Abs M) N))).
    apply idx_encode_wf_closed. split; [exact HM | exact HN]. }
  assert (Houtf : outf = (0, 0)).
  { pose proof (enc_out_Abs M nil 0 0) as H. rewrite Hf in H. simpl in H. exact H. }
  assert (HApp : encode_aux (App (Abs M) N) nil 0 0 =
    mkEncResult
      (idx_add_link (idx_add_link (idx_add_agent (idx_join
          (enc_net (encode_aux (Abs M) nil 0 0))
          (enc_net (encode_aux N (enc_ctx (encode_aux (Abs M) nil 0 0))
                        (enc_k (encode_aux (Abs M) nil 0 0)) 1)))
          (enc_k (encode_aux N (enc_ctx (encode_aux (Abs M) nil 0 0))
                      (enc_k (encode_aux (Abs M) nil 0 0)) 1)) IA)
         (mk_link (enc_k (encode_aux N (enc_ctx (encode_aux (Abs M) nil 0 0))
                      (enc_k (encode_aux (Abs M) nil 0 0)) 1), 0)
                  (enc_out (encode_aux (Abs M) nil 0 0))))
      (mk_link (enc_k (encode_aux N (enc_ctx (encode_aux (Abs M) nil 0 0))
                      (enc_k (encode_aux (Abs M) nil 0 0)) 1), 2)
               (enc_out (encode_aux N (enc_ctx (encode_aux (Abs M) nil 0 0))
                        (enc_k (encode_aux (Abs M) nil 0 0)) 1))))
      (enc_k (encode_aux N (enc_ctx (encode_aux (Abs M) nil 0 0))
              (enc_k (encode_aux (Abs M) nil 0 0)) 1), 1)
      (enc_ctx (encode_aux N (enc_ctx (encode_aux (Abs M) nil 0 0))
                  (enc_k (encode_aux (Abs M) nil 0 0)) 1))
      (S (enc_k (encode_aux N (enc_ctx (encode_aux (Abs M) nil 0 0))
              (enc_k (encode_aux (Abs M) nil 0 0)) 1)))) by reflexivity.
  rewrite Hf in HApp. cbn [enc_net enc_out enc_ctx enc_k] in HApp.
  rewrite Ha in HApp. cbn [enc_net enc_out enc_ctx enc_k] in HApp.
  pose proof (f_equal enc_net HApp) as HW. cbv beta iota in HW.
  assert (Hlab0 : agent_label idx_agent
                    (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 = Some IA).
  { apply (agent_label_In _ _ _ HwfW). rewrite HW. simpl.
    right. apply in_or_app. left. simpl.
    pose proof (abs_agent_0_in M) as Habs. rewrite Hf in Habs. simpl in Habs.
    exact Habs. }
  assert (Hlabka : agent_label idx_agent
                     (enc_net (encode_aux (App (Abs M) N) nil 0 0)) ka = Some IA).
  { apply (agent_label_In _ _ _ HwfW). rewrite HW. simpl. left. reflexivity. }
  assert (Hsys : sys_rules idx_system IA IA = Some rule_ia_ia) by reflexivity.
  assert (Hka1 : 1 <= ka).
  { pose proof (idx_enc_k_ge N ctxf kf 1) as Hg. rewrite Ha in Hg. simpl in Hg.
    pose proof (idx_encode_aux_agent_range (Abs M) nil 0 0 0 IA (abs_agent_0_in M)) as Hr.
    rewrite Hf in Hr. simpl in Hr. lia. }
  assert (Hactive : is_active_pair idx_agent idx_arity
                      (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka).
  { unfold is_active_pair. split; [lia | split; [| split]].
    - unfold has_agent. rewrite Hlab0. discriminate.
    - unfold has_agent. rewrite Hlabka. discriminate.
    - unfold has_link. rewrite HW, Houtf. simpl.
      assert (Hmk : mk_link (ka, 0) (0, 0) = ((ka, 0), (0, 0)) \/
                    mk_link (ka, 0) (0, 0) = ((0, 0), (ka, 0))).
      { unfold mk_link. destruct (PortRefOrder.leb (ka, 0) (0, 0)); simpl; auto. }
      destruct Hmk as [Hmk | Hmk].
      + right. right. left. exact Hmk.
      + left. right. left. exact Hmk. }
  rewrite HW in HwfW, Hlab0, Hlabka, Hactive |- *.
  cbn [enc_net enc_out enc_ctx enc_k] in |- *.
  rewrite Ha in |- *. cbn [enc_net enc_out enc_ctx enc_k] in |- *.
  apply (raw_splice_wf idx_agent idx_arity _ _ _ _ IA IA).
  - exact Hlab0.
  - exact Hlabka.
  - reflexivity.
  - exact HwfW.
  - exact Hactive.
  - apply (sys_valid_wf idx_agent idx_system IA IA rule_ia_ia Hsys).
  - apply (sys_valid_conn idx_agent idx_system IA IA rule_ia_ia Hsys).
Qed.

Lemma body_out_neq_02 : forall (M : lambda) (ctxb : list (list port_ref)) (kb : nat),
  length ctxb = 1 -> 1 <= kb -> M <> Ref 0 ->
  enc_out (encode_aux M ctxb kb 0) <> (0, 2).
Proof.
  intros M ctxb kb Hlen Hkb HM Heq.
  destruct M as [n | body | f a].
  - destruct n as [| n'].
    + congruence.
    + assert (Hnth : nth_entry ctxb (S n') = nil).
      { unfold nth_entry. apply nth_overflow. simpl. lia. }
      simpl in Heq. rewrite Hnth in Heq. simpl in Heq.
      pose proof (f_equal fst Heq) as Heq1. simpl in Heq1. lia.
  - rewrite (enc_out_Abs body ctxb kb 0) in Heq.
    pose proof (f_equal fst Heq) as Heq1. simpl in Heq1. lia.
  - rewrite (enc_out_App f a ctxb kb 0) in Heq.
    pose proof (f_equal fst Heq) as Heq1. simpl in Heq1.
    pose proof (idx_enc_k_ge a (enc_ctx (encode_aux f ctxb kb 0))
                   (enc_k (encode_aux f ctxb kb 0)) 1) as Hg.
    pose proof (idx_enc_k_ge f ctxb kb 0) as Hg2. lia.
Qed.

Lemma splice_survives_link : forall (W : Net idx_agent)
    (Hwf : well_formed idx_agent idx_arity W) (b ka : nat)
    (l : port_ref * port_ref),
  In l (nt_links W) ->
  (forall e : port_ref, link_end l e -> fst e <> b /\ fst e <> ka) ->
  In l (nt_links (raw_splice idx_agent idx_arity W b ka rule_ia_ia)).
Proof.
  intros W Hwf b ka [p1 p2] Hin Hend.
  assert (H1 : fst p1 <> b /\ fst p1 <> ka)
    by (apply Hend; unfold link_end; left; reflexivity).
  assert (H2 : fst p2 <> b /\ fst p2 <> ka)
    by (apply Hend; unfold link_end; right; reflexivity).
  pose proof (splice_surviving_link W b ka (p1, p2) Hin) as Hsurv.
  assert (Hmm : is_main_main_link b ka (p1, p2) = false)
    by (apply (is_main_main_link_neq b ka p1 p2); tauto).
  assert (Hiw : link_incident_wire_bound idx_agent idx_arity b ka rule_ia_ia
                (p1, p2) = false).
  { unfold link_incident_wire_bound. simpl.
    rewrite (is_wire_bound_pos_neq b ka p1 (proj1 H1) (proj2 H1)),
            (is_wire_bound_pos_neq b ka p2 (proj1 H2) (proj2 H2)).
    reflexivity. }
  specialize (Hsurv Hmm Hiw). simpl in Hsurv.
  pose proof (wf_canonical Hwf (p1, p2) Hin) as Hcan. simpl in Hcan.
  rewrite <- Hcan in Hsurv. exact Hsurv.
Qed.

Lemma filter_incident_le1 : forall (W : Net idx_agent)
    (Hwf : well_formed idx_agent idx_arity W) (pr : port_ref)
    (ls : list (port_ref * port_ref)),
  incl ls (nt_links W) -> NoDup ls ->
  length (filter (fun l => (Net.port_ref_eqb (fst l) pr ||
                             Net.port_ref_eqb (snd l) pr)%bool) ls) <= 1.
Proof.
  intros W Hwf pr ls Hinc Hnd.
  destruct (filter (fun l => (Net.port_ref_eqb (fst l) pr ||
                             Net.port_ref_eqb (snd l) pr)%bool) ls)
    as [| l1 rest] eqn:Hf; [simpl; lia|].
  destruct rest as [| l2 rest2]; [simpl; lia|].
  exfalso.
  assert (HinF1 : In l1 (filter (fun l => (Net.port_ref_eqb (fst l) pr ||
                             Net.port_ref_eqb (snd l) pr)%bool) ls))
    by (rewrite Hf; left; reflexivity).
  assert (HinF2 : In l2 (filter (fun l => (Net.port_ref_eqb (fst l) pr ||
                             Net.port_ref_eqb (snd l) pr)%bool) ls))
    by (rewrite Hf; right; left; reflexivity).
  pose proof (proj1 (filter_In _ _ _) HinF1) as [Hin1 _].
  pose proof (proj1 (filter_In _ _ _) HinF2) as [Hin2 _].
  apply Hinc in Hin1. apply Hinc in Hin2.
  assert (Hne : l1 <> l2).
  { assert (Hndf : NoDup (l1 :: l2 :: rest2)).
    { rewrite <- Hf. apply NoDup_filter. exact Hnd. }
    inversion Hndf; subst. intro Heq. apply H1. left. symmetry. exact Heq. }
  assert (He1 : link_end l1 pr).
  { pose proof (proj1 (filter_In _ _ _) HinF1) as [_ Hb].
    destruct (Net.port_ref_eqb (fst l1) pr) eqn:E1;
    destruct (Net.port_ref_eqb (snd l1) pr) eqn:E2; simpl in Hb; try discriminate;
      apply port_ref_eqb_true in E1 || apply port_ref_eqb_true in E2;
      unfold link_end; auto. }
  assert (He2 : link_end l2 pr).
  { pose proof (proj1 (filter_In _ _ _) HinF2) as [_ Hb].
    destruct (Net.port_ref_eqb (fst l2) pr) eqn:E1;
    destruct (Net.port_ref_eqb (snd l2) pr) eqn:E2; simpl in Hb; try discriminate;
      apply port_ref_eqb_true in E1 || apply port_ref_eqb_true in E2;
      unfold link_end; auto. }
  pose proof (wf_ports_puamo W Hwf pr l1 l2 Hin1 Hin2 He1 He2) as Heq12.
  congruence.
Qed.

Lemma raw_splice_agent_label_None : forall (W : Net idx_agent) (b ka a : nat),
  (a = b \/ a = ka) ->
  agent_label idx_agent (raw_splice idx_agent idx_arity W b ka rule_ia_ia) a = None.
Proof.
  intros W b ka a [-> | ->].
  - assert (Haux : forall l : list (nat * idx_agent),
      agent_label_lookup idx_agent b
        (filter (fun p : nat * idx_agent =>
                   (negb (fst p =? b) && negb (fst p =? ka))%bool) l) = None).
    { induction l as [| [id lbl] rest IH]; [reflexivity|]. simpl.
      destruct (Nat.eqb id b) eqn:Eb; destruct (Nat.eqb id ka) eqn:Ek;
        simpl; rewrite ?Eb, ?Ek; simpl; exact IH. }
    unfold agent_label. cbv delta [raw_splice splice_agents rule_ia_ia] beta iota.
    rewrite app_nil_r. apply Haux.
  - assert (Haux : forall l : list (nat * idx_agent),
      agent_label_lookup idx_agent ka
        (filter (fun p : nat * idx_agent =>
                   (negb (fst p =? b) && negb (fst p =? ka))%bool) l) = None).
    { induction l as [| [id lbl] rest IH]; [reflexivity|]. simpl.
      destruct (Nat.eqb id b) eqn:Eb; destruct (Nat.eqb id ka) eqn:Ek;
        simpl; rewrite ?Eb, ?Ek; simpl; exact IH. }
    unfold agent_label. cbv delta [raw_splice splice_agents rule_ia_ia] beta iota.
    rewrite app_nil_r. apply Haux.
Qed.

Lemma raw_splice_agent_label_Some : forall (W : Net idx_agent) (b ka a : nat)
    (la : idx_agent),
  agent_label idx_agent (raw_splice idx_agent idx_arity W b ka rule_ia_ia) a = Some la ->
  a <> b -> a <> ka -> In (a, la) (nt_agents W).
Proof.
  intros W b ka a la H H1 H2.
  assert (Haux : forall l : list (nat * idx_agent),
    agent_label_lookup idx_agent a l = Some la -> In (a, la) l).
  { induction l as [| [id lbl] rest IH]; intros Hl; simpl in Hl; [discriminate|].
    destruct (Nat.eqb id a) eqn:E.
    - apply Nat.eqb_eq in E. subst id. injection Hl as Hl. subst lbl.
      left. reflexivity.
    - right. apply (IH Hl). }
  unfold agent_label in H. cbv delta [raw_splice splice_agents rule_ia_ia] beta iota in H.
  rewrite app_nil_r in H.
  apply Haux in H. apply (proj1 (filter_In _ _ _)) in H. destruct H as [Hin _]. exact Hin.
Qed.

Lemma far_endpoint_None_of_not_used : forall (W : Net idx_agent) (e : port_ref),
  ~ port_used idx_agent W e -> far_endpoint idx_agent W e = None.
Proof.
  intros W e H. destruct (far_endpoint idx_agent W e) as [f|] eqn:Hfe; [|reflexivity].
  exfalso. apply H. unfold far_endpoint in Hfe.
  pose proof (far_endpoint_in_Some _ _ _ _ Hfe) as [l [Hin [He Hf]]].
  exists l. auto.
Qed.

Lemma far_endpoint_unique_link : forall (W : Net idx_agent)
    (Hwf : well_formed idx_agent idx_arity W) (pr q : port_ref),
  In (mk_link pr q) (nt_links W) ->
  far_endpoint idx_agent W pr = Some q.
Proof.
  intros W Hwf pr q Hin.
  destruct (far_endpoint idx_agent W pr) as [f|] eqn:Hfe.
  - unfold far_endpoint in Hfe.
    pose proof (far_endpoint_in_Some _ _ _ _ Hfe) as [l [Hinl [He Hf]]].
    pose proof (wf_ports_puamo W Hwf pr l (mk_link pr q) Hinl Hin
                  He (proj1 (mk_link_ends pr q))) as Heq. subst l.
    destruct (mk_link_end_cases pr q f Hf) as [-> | Heq2].
    + exfalso.
      pose proof (far_endpoint_in_Some_distinct _ _ pr pr
                    ltac:(intros l0 Hin0; apply (wf_ends Hwf l0 Hin0)) Hfe) as Hd.
      congruence.
    + rewrite Heq2. reflexivity.
  - exfalso.
    pose proof (far_endpoint_in_not_None idx_agent (nt_links W) (mk_link pr q) pr Hin
                  (proj1 (mk_link_ends pr q))) as Hne.
    unfold far_endpoint in Hfe. congruence.
Qed.

Lemma is_bound_port_of_4 : forall (b ka : nat) (e : port_ref),
  is_bound_port 2 2 b ka e = true ->
  e = (b, 1) \/ e = (b, 2) \/ e = (ka, 1) \/ e = (ka, 2).
Proof.
  intros b ka [x p] H. unfold is_bound_port, bound_pos_of in H.
  destruct (Nat.eqb x b) eqn:Ex.
  - apply Nat.eqb_eq in Ex. subst x.
    destruct p as [|[|[|p']]]; simpl in H; try discriminate.
    + apply or_introl. reflexivity.
    + apply or_intror. apply or_introl. reflexivity.
  - destruct (Nat.eqb x ka) eqn:Ek; [|discriminate].
    apply Nat.eqb_eq in Ek. subst x.
    destruct p as [|[|[|p']]]; simpl in H; try discriminate.
    + apply or_intror. apply or_intror. apply or_introl. reflexivity.
    + apply or_intror. apply or_intror. apply or_intror. reflexivity.
Qed.

Lemma is_bound_port_4 : forall (b ka : nat),
  is_bound_port 2 2 b ka (b, 1) = true /\
  is_bound_port 2 2 b ka (b, 2) = true /\
  is_bound_port 2 2 b ka (ka, 1) = true /\
  is_bound_port 2 2 b ka (ka, 2) = true.
Proof.
  intros b ka. unfold is_bound_port, bound_pos_of. simpl.
  repeat split; rewrite ?Nat.eqb_refl; simpl; try reflexivity.
  all: destruct (Nat.eqb ka b); reflexivity.
Qed.

Lemma wire_partner_of_ia_ia : forall (b ka : nat),
  wire_partner_of idx_agent idx_arity b ka rule_ia_ia (b, 1) = Some (ka, 1) /\
  wire_partner_of idx_agent idx_arity b ka rule_ia_ia (ka, 1) = Some (b, 1) /\
  wire_partner_of idx_agent idx_arity b ka rule_ia_ia (b, 2) = Some (ka, 2) /\
  wire_partner_of idx_agent idx_arity b ka rule_ia_ia (ka, 2) = Some (b, 2).
Proof.
  intros b ka. unfold wire_partner_of. simpl. repeat split.
  all: destruct (Nat.eqb b b) eqn:Eb; destruct (Nat.eqb ka ka) eqn:Eka;
       destruct (Nat.eqb b ka) eqn:Ebka; destruct (Nat.eqb ka b) eqn:Ekb;
       rewrite ?Eb, ?Eka, ?Ebka, ?Ekb; simpl; try reflexivity.
  all: rewrite ?Eb, ?Eka, ?Ebka, ?Ekb; simpl; try reflexivity.
  all: unfold bound_port_of_pos.
  all: rewrite ?Eb, ?Eka, ?Ebka, ?Ekb.
  all: simpl. all: try reflexivity.
  all: try (pose proof (Nat.eqb_refl b); congruence).
  all: try (pose proof (Nat.eqb_refl ka); congruence).
  all: try (apply Nat.eqb_eq in Ebka; apply Nat.eqb_neq in Ekb; congruence).
  all: try (apply Nat.eqb_neq in Ebka; apply Nat.eqb_eq in Ekb; congruence).
  all: apply Nat.eqb_eq in Ebka. all: subst ka. all: reflexivity.
Qed.

(** The body encoding survives the splice in the [idx_splice_extends]
    sense.  The only context port that may be incident to a body link
    with [fst = b] is the binder port [(b, 2)] itself; every other
    context port has [fst >= kb]. *)
Lemma body_splice_extends : forall (W : Net idx_agent)
    (Hwf : well_formed idx_agent idx_arity W) (b ka : nat)
    (Hwfsp : well_formed idx_agent idx_arity
               (raw_splice idx_agent idx_arity W b ka rule_ia_ia))
    (M : lambda) (ctxb : list (list port_ref)) (kb lvlb : nat)
    (outa : port_ref),
  b < kb ->
  (forall a lbl, In (a, lbl) (nt_agents (enc_net (encode_aux M ctxb kb lvlb))) ->
     In (a, lbl) (nt_agents W)) ->
  (forall l, In l (nt_links (enc_net (encode_aux M ctxb kb lvlb))) -> In l (nt_links W)) ->
  idx_ctx_fresh ctxb kb ->
  idx_ctx_nodup ctxb ->
  ctx_adequate M ctxb ->
  idx_in_range M (length ctxb) ->
  enc_k (encode_aux M ctxb kb lvlb) <= ka ->
  enc_k (encode_aux M ctxb kb lvlb) <= fst outa ->
  fst outa <> b ->
  fst outa <> ka ->
  (forall q, In q (flat_ctx ctxb) -> q = (b, 2) \/ b < fst q) ->
  (exists l2, In l2 (nt_links W) /\ link_end l2 (ka, 2) /\ link_end l2 outa) ->
  idx_splice_extends (raw_splice idx_agent idx_arity W b ka rule_ia_ia)
    (enc_net (encode_aux M ctxb kb lvlb)) b ka outa.
Proof.
  intros W Hwf b ka Hwfsp M ctxb kb lvlb outa Hbkb Hag Hlink
    Hfresh Hnd Hadequate Hrange Hk_ka Hk_outa Houta_b Houta_ka Hctx Htop.
  apply (idx_splice_extends_of W Hwf b ka Hwfsp
           (enc_net (encode_aux M ctxb kb lvlb)) outa).
  - intros a lbl Hin.
    destruct (idx_encode_aux_agent_range M ctxb kb lvlb a lbl Hin) as [H1 H2].
    split; [apply Hag; exact Hin | split; lia].
  - intros l Hin. apply Hlink. exact Hin.
  - intros l pr q Hin Hend_pr Hend_q Hprq Hprb Hprk.
    destruct (enc_link_end_ge_or_ctx M ctxb kb lvlb Hfresh Hnd Hadequate Hrange
              l q Hin Hend_q) as [Hq | Hq].
    + right.
      pose proof (enc_link_end_range M ctxb kb lvlb Hfresh Hnd Hadequate Hrange
                    l q Hin Hend_q) as Hr.
      split; lia.
    + destruct (Hctx q Hq) as [Hqe | Hqge].
      * left. split; [exact Hqe | split; [exact Houta_b | split; [exact Houta_ka |]]].
        split.
        -- intro Heq. subst pr.
           pose proof (enc_link_end_range M ctxb kb lvlb Hfresh Hnd Hadequate Hrange
                         l outa Hin Hend_pr) as Hr.
           lia.
        -- exact Htop.
      * right.
        pose proof (enc_link_end_range M ctxb kb lvlb Hfresh Hnd Hadequate Hrange
                      l q Hin Hend_q) as Hr.
        split; lia.
Qed.

(** The argument encoding at the empty context survives the splice in
    the [idx_extends] sense: every link end has [fst >= kN], so no link
    is incident to a wire-bound port. *)
Lemma arg_extends_splice_nil : forall (W : Net idx_agent)
    (Hwf : well_formed idx_agent idx_arity W) (b ka : nat)
    (N : lambda) (kN lvlN : nat),
  b < kN ->
  (forall a lbl, In (a, lbl) (nt_agents (enc_net (encode_aux N nil kN lvlN))) ->
     In (a, lbl) (nt_agents W)) ->
  (forall l, In l (nt_links (enc_net (encode_aux N nil kN lvlN))) -> In l (nt_links W)) ->
  idx_in_range N 0 ->
  enc_k (encode_aux N nil kN lvlN) <= ka ->
  idx_extends (raw_splice idx_agent idx_arity W b ka rule_ia_ia)
    (enc_net (encode_aux N nil kN lvlN)).
Proof.
  intros W Hwf b ka N kN lvlN Hb_kN Hag Hlink Hrange Hk_ka.
  apply (idx_extends_splice W Hwf b ka (enc_net (encode_aux N nil kN lvlN))).
  - intros a lbl Hin.
    destruct (idx_encode_aux_agent_range N nil kN lvlN a lbl Hin) as [H1 H2].
    split; [apply Hag; exact Hin | split; lia].
  - intros l Hin. split; [apply Hlink; exact Hin |].
    intros e Hend.
    destruct (enc_link_end_ge_or_ctx N nil kN lvlN
                (fun pr Hin => match Hin with end)
                (NoDup_nil _) (fun i Hi => match Hi with end)
                Hrange l e Hin Hend) as [He | He].
    + pose proof (enc_link_end_range N nil kN lvlN
                    (fun pr Hin => match Hin with end)
                    (NoDup_nil _) (fun i Hi => match Hi with end)
                    Hrange l e Hin Hend) as Hr.
      split; lia.
    + simpl in He. contradiction.
Qed.

(** Every port produced by a tree is a child port [(x, 1)] or [(x, 2)]. *)
Lemma tree_ports_snd : forall (fuel : nat) (occs : list nat) (start lvl : nat)
  (fb : list port_ref) (p : port_ref),
  (forall q, In q fb -> snd q = 1 \/ snd q = 2) ->
  In p (tree_res_ports (build_tree_aux fuel occs start lvl) fb) ->
  snd p = 1 \/ snd p = 2.
Proof.
  induction fuel as [| fuel' IH]; intros occs start lvl fb p Hfb Hin; simpl in Hin.
  - exact (Hfb p Hin).
  - destruct occs as [| o [| o2 rest]]; simpl in Hin.
    + exact (Hfb p Hin).
    + exact (Hfb p Hin).
    + simpl in Hin.
      remember (firstn (fst (Nat.divmod (length rest) 1 1 1)) (o :: o2 :: rest))
        as lo eqn:Hlo.
      remember (skipn (fst (Nat.divmod (length rest) 1 1 1)) (o :: o2 :: rest))
        as hi eqn:Hhi.
      apply in_app_or in Hin. destruct Hin as [Hin | Hin].
      * destruct (build_tree_aux fuel' lo (S start) lvl) as
          [lo_occ | netL rootL portsL kL] eqn:Eleft; simpl in Hin.
        -- destruct Hin as [Heq | []]; subst p; simpl; left; reflexivity.
        -- assert (Hin' : In p (tree_res_ports
                       (build_tree_aux fuel' lo (S start) lvl)
                       ((start, 1) :: nil))) by (rewrite Eleft; exact Hin).
           apply (IH lo (S start) lvl ((start, 1) :: nil) p).
           ++ intros q [Heq | []]; subst q; simpl; left; reflexivity.
           ++ exact Hin'.
      * destruct (build_tree_aux fuel' hi
                    (tree_res_next (build_tree_aux fuel' lo (S start) lvl)
                       (S start)) lvl) as
          [hi_occ | netR rootR portsR kR] eqn:Eright; simpl in Hin.
        -- destruct Hin as [Heq | []]; subst p; simpl; right; reflexivity.
        -- assert (Hin' : In p (tree_res_ports
                       (build_tree_aux fuel' hi
                          (tree_res_next (build_tree_aux fuel' lo (S start) lvl)
                             (S start)) lvl)
                       ((start, 2) :: nil))) by (rewrite Eright; exact Hin).
           apply (IH hi (tree_res_next (build_tree_aux fuel' lo (S start) lvl)
                       (S start)) lvl ((start, 2) :: nil) p).
           ++ intros q [Heq | []]; subst q; simpl; right; reflexivity.
           ++ exact Hin'.
Qed.

(** Every tree link joins a child port [(a, 1)] or [(a, 2)] to a root
    port [(b, 0)], with both endpoints inside the tree's id range. *)
Lemma tree_link_form : forall (fuel : nat) (occs : list nat) (start lvl : nat)
  (l : port_ref * port_ref),
  length occs <= fuel ->
  In l (nt_links (tree_res_net (build_tree_aux fuel occs start lvl))) ->
  exists a b p, (p = 1 \/ p = 2) /\
    (link_end l (a, p) /\ link_end l (b, 0)) /\
    start <= a /\ a < tree_res_next (build_tree_aux fuel occs start lvl) start /\
    start <= b /\ b < tree_res_next (build_tree_aux fuel occs start lvl) start.
Proof.
  induction fuel as [| fuel' IH]; intros occs start lvl l Hfuel Hin.
  - simpl in Hin. contradiction.
  - destruct occs as [| o [| o2 rest]].
    + simpl in Hin. contradiction.
    + simpl in Hin. contradiction.
    + assert (Hlen2 : 2 <= length (o :: o2 :: rest)) by (simpl; lia).
      destruct (split_half nat (o :: o2 :: rest)) as [lo hi] eqn:Hsplit.
      cbn [build_tree_aux] in Hin. rewrite Hsplit in Hin. cbn in Hin.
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
                      ltac:(discriminate)) as Hb2. lia. }
      assert (Hlo_fuel : length lo <= fuel').
      { pose proof (split_half_lt nat (o :: o2 :: rest) Hlen2) as Hlt.
        rewrite Hsplit in Hlt. simpl in Hlt. simpl in Hfuel. lia. }
      assert (Hhi_fuel : length hi <= fuel').
      { pose proof (split_half_lt nat (o :: o2 :: rest) Hlen2) as Hlt.
        rewrite Hsplit in Hlt. simpl in Hlt. simpl in Hfuel. lia. }
      assert (Hnext : S start <=
                tree_res_next (build_tree_aux fuel' lo (S start) lvl) (S start)).
      { destruct (build_tree_aux fuel' lo (S start) lvl) as [o0 | net0 root0 ports0 k0]
          eqn:E0; simpl; [lia|].
        pose proof (build_tree_aux_spec fuel' lo (S start) lvl Hlo1 Hlo_fuel) as Hspec.
        rewrite E0 in Hspec. destruct Hspec as [_ [_ [_ [Hk _]]]]. simpl. lia. }
      assert (HnextR : tree_res_next (build_tree_aux fuel' lo (S start) lvl) (S start) <=
                tree_res_next (build_tree_aux fuel' hi
                  (tree_res_next (build_tree_aux fuel' lo (S start) lvl) (S start)) lvl)
                  (tree_res_next (build_tree_aux fuel' lo (S start) lvl) (S start))).
      { destruct (build_tree_aux fuel' hi
                    (tree_res_next (build_tree_aux fuel' lo (S start) lvl) (S start)) lvl)
          as [o0 | net0 root0 ports0 k0] eqn:E0; simpl; [lia|].
        pose proof (build_tree_aux_spec fuel' hi
                      (tree_res_next (build_tree_aux fuel' lo (S start) lvl) (S start))
                      lvl Hhi1 Hhi_fuel) as Hspec.
        rewrite E0 in Hspec. destruct Hspec as [_ [_ [_ [Hk _]]]]. simpl. lia. }
      apply in_app_or in Hin. destruct Hin as [Hin | Hin].
      * destruct (build_tree_aux fuel' lo (S start) lvl) as
          [lo_occ | netL rootL portsL kL] eqn:Eleft; simpl in Hin.
        -- contradiction.
        -- destruct Hin as [Heq | []]; subst l.
           assert (Hroot : rootL = (S start, 0)).
           { exact (tree_root_of fuel' lo (S start) lvl
                      (NodeRes netL rootL portsL kL) Eleft Hlo1 Hlo_fuel). }
           assert (HkL : kL = S start + length lo - 1).
           { pose proof (build_tree_aux_spec fuel' lo (S start) lvl Hlo1 Hlo_fuel)
               as Hspec. rewrite Eleft in Hspec.
             destruct Hspec as [_ [_ [_ [Hk _]]]]. exact Hk. }
           assert (Hlo2 : 2 <= length lo).
           { destruct (Nat.eq_dec (length lo) 1) as [H1 | H1]; [|lia].
             destruct lo as [| x xs]; simpl in H1; [discriminate|].
             destruct xs as [| y ys]; simpl in H1; [|discriminate].
             destruct fuel' as [| fuel'']; simpl in Eleft; discriminate. }
           simpl in Hnext, HnextR. simpl.
           exists start, (S start), 1.
           split; [left; reflexivity | split].
           ++ split.
              ** apply (proj1 (mk_link_ends (start, 1) rootL)).
              ** rewrite Hroot. apply (proj2 (mk_link_ends (start, 1) (S start, 0))).
           ++ repeat split; lia.
      * apply in_app_or in Hin. destruct Hin as [Hin | Hin].
        -- destruct (build_tree_aux fuel' hi
                       (tree_res_next (build_tree_aux fuel' lo (S start) lvl)
                          (S start)) lvl) as
             [hi_occ | netR rootR portsR kR] eqn:Eright; simpl in Hin.
           ++ contradiction.
           ++ destruct Hin as [Heq | []]; subst l.
              assert (Hroot : rootR =
                        (tree_res_next (build_tree_aux fuel' lo (S start) lvl)
                           (S start), 0)).
              { exact (tree_root_of fuel' hi
                         (tree_res_next (build_tree_aux fuel' lo (S start) lvl)
                            (S start)) lvl
                         (NodeRes netR rootR portsR kR) Eright Hhi1 Hhi_fuel). }
              assert (HkR : kR =
                        tree_res_next (build_tree_aux fuel' lo (S start) lvl)
                          (S start) + length hi - 1).
              { pose proof (build_tree_aux_spec fuel' hi
                            (tree_res_next (build_tree_aux fuel' lo (S start) lvl)
                               (S start)) lvl Hhi1 Hhi_fuel) as Hspec.
                rewrite Eright in Hspec.
                destruct Hspec as [_ [_ [_ [Hk _]]]]. exact Hk. }
              assert (Hhi2 : 2 <= length hi).
              { destruct (Nat.eq_dec (length hi) 1) as [H1 | H1]; [|lia].
                destruct hi as [| x xs]; simpl in H1; [discriminate|].
                destruct xs as [| y ys]; simpl in H1; [|discriminate].
                destruct fuel' as [| fuel'']; simpl in Eright; discriminate. }
              simpl.
              exists start,
                (tree_res_next (build_tree_aux fuel' lo (S start) lvl) (S start)), 2.
              split; [right; reflexivity | split].
              ** split.
                 --- apply (proj1 (mk_link_ends (start, 2) rootR)).
                 --- rewrite Hroot.
                     apply (proj2 (mk_link_ends (start, 2)
                       (tree_res_next (build_tree_aux fuel' lo (S start) lvl)
                          (S start), 0))).
              ** repeat split; lia.
        -- apply in_app_or in Hin. destruct Hin as [Hin | Hin].
           ++ destruct (build_tree_aux fuel' lo (S start) lvl) as
                [lo_occ | netL rootL portsL kL] eqn:Eleft; simpl in Hin.
              ** contradiction.
              ** assert (Hin' : In l (nt_links (tree_res_net
                              (build_tree_aux fuel' lo (S start) lvl))))
                   by (rewrite Eleft; exact Hin).
                 destruct (IH lo (S start) lvl l Hlo_fuel Hin')
                   as [a [b [p [Hp [Hform Hbnd]]]]].
                 rewrite Eleft in Hbnd. simpl in Hbnd.
                 exists a, b, p. split; [exact Hp | split; [exact Hform |]].
                 destruct Hbnd as [Ha1 [Ha2 [Hb1 Hb2]]].
                 simpl in HnextR. simpl. repeat split; lia.
           ++ destruct (build_tree_aux fuel' hi
                          (tree_res_next (build_tree_aux fuel' lo (S start) lvl)
                             (S start)) lvl) as
                [hi_occ | netR rootR portsR kR] eqn:Eright; simpl in Hin.
              ** contradiction.
              ** assert (Hin' : In l (nt_links (tree_res_net
                              (build_tree_aux fuel' hi
                                 (tree_res_next (build_tree_aux fuel' lo (S start) lvl)
                                    (S start)) lvl))))
                   by (rewrite Eright; exact Hin).
                 destruct (IH hi (tree_res_next (build_tree_aux fuel' lo (S start) lvl)
                              (S start)) lvl l Hhi_fuel Hin')
                   as [a [b [p [Hp [Hform Hbnd]]]]].
                 rewrite Eright in Hbnd. simpl in Hbnd.
                 exists a, b, p. split; [exact Hp | split; [exact Hform |]].
                 destruct Hbnd as [Ha1 [Ha2 [Hb1 Hb2]]].
                 simpl in HnextR. simpl. repeat split; lia.
Qed.

(** Both ends of a tree link lie in the tree's id range. *)
Lemma tree_link_end_range : forall (fuel : nat) (occs : list nat) (start lvl : nat)
  (l : port_ref * port_ref),
  length occs <= fuel ->
  In l (nt_links (tree_res_net (build_tree_aux fuel occs start lvl))) ->
  forall e : port_ref, link_end l e ->
  start <= fst e /\ fst e < tree_res_next (build_tree_aux fuel occs start lvl) start.
Proof.
  intros fuel occs start lvl [e1 e2] Hfuel Hin e Hend. simpl in Hend.
  destruct (tree_link_form fuel occs start lvl (e1, e2) Hfuel Hin)
    as [a [b [p [Hp [Hform Hbnd]]]]].
  destruct Hbnd as [Ha1 [Ha2 [Hb1 Hb2]]].
  destruct Hform as [H1 H2].
  unfold link_end in H1, H2, Hend. simpl in H1, H2, Hend.
  destruct Hend as [Hend | Hend]; destruct H1 as [H1 | H1];
    destruct H2 as [H2 | H2]; subst; simpl in *; destruct Hp; subst p;
    simpl in *; try lia; exfalso; congruence.
Qed.

Lemma tree_links_nodup : forall (fuel : nat) (occs : list nat) (start lvl : nat),
  length occs <= fuel ->
  NoDup (nt_links (tree_res_net (build_tree_aux fuel occs start lvl))).
Proof.
  induction fuel as [| fuel' IH]; intros occs start lvl Hfuel.
  - simpl. constructor.
  - destruct occs as [| o [| o2 rest]].
    + simpl. constructor.
    + simpl. constructor.
    + assert (Hlen2 : 2 <= length (o :: o2 :: rest)) by (simpl; lia).
      destruct (split_half nat (o :: o2 :: rest)) as [lo hi] eqn:Hsplit.
      cbn [build_tree_aux]. rewrite Hsplit. cbn.
      assert (Hlo_fuel : length lo <= fuel').
      { pose proof (split_half_lt nat (o :: o2 :: rest) Hlen2) as Hlt.
        rewrite Hsplit in Hlt. simpl in Hlt. simpl in Hfuel. lia. }
      assert (Hhi_fuel : length hi <= fuel').
      { pose proof (split_half_lt nat (o :: o2 :: rest) Hlen2) as Hlt.
        rewrite Hsplit in Hlt. simpl in Hlt. simpl in Hfuel. lia. }
      assert (HndL : NoDup (nt_links (tree_res_net
                       (build_tree_aux fuel' lo (S start) lvl))))
        by (apply (IH lo (S start) lvl Hlo_fuel)).
      assert (HndR : NoDup (nt_links (tree_res_net
                       (build_tree_aux fuel' hi
                          (tree_res_next (build_tree_aux fuel' lo (S start) lvl)
                             (S start)) lvl))))
        by (apply (IH hi (tree_res_next (build_tree_aux fuel' lo (S start) lvl)
                    (S start)) lvl Hhi_fuel)).
      assert (HnextL : S start <=
                tree_res_next (build_tree_aux fuel' lo (S start) lvl) (S start)).
      { destruct (build_tree_aux fuel' lo (S start) lvl) as [o0 | net0 root0 ports0 k0]
          eqn:E0; simpl; [lia|].
        assert (Hlo_len : length lo = length (o :: o2 :: rest) / 2).
        { pose proof (split_half_fst_length nat (o :: o2 :: rest)) as H.
          rewrite Hsplit in H. simpl in H. exact H. }
        assert (Hlo1 : 1 <= length lo).
        { rewrite Hlo_len. apply div2_ge_1. exact Hlen2. }
        pose proof (build_tree_aux_spec fuel' lo (S start) lvl Hlo1 Hlo_fuel) as Hspec.
        rewrite E0 in Hspec. destruct Hspec as [_ [_ [_ [Hk _]]]]. simpl. lia. }
      assert (HndCL : NoDup (tree_res_link (build_tree_aux fuel' lo (S start) lvl)
                              (start, 1))).
      { destruct (build_tree_aux fuel' lo (S start) lvl) as
          [lo_occ | netL rootL portsL kL] eqn:Eleft; simpl.
        - constructor.
        - constructor; [simpl; tauto | constructor]. }
      assert (HndCR : NoDup (tree_res_link
                       (build_tree_aux fuel' hi
                          (tree_res_next (build_tree_aux fuel' lo (S start) lvl)
                             (S start)) lvl) (start, 2))).
      { destruct (build_tree_aux fuel' hi
                    (tree_res_next (build_tree_aux fuel' lo (S start) lvl)
                       (S start)) lvl) as
          [hi_occ | netR rootR portsR kR] eqn:Eright; simpl.
        - constructor.
        - constructor; [simpl; tauto | constructor]. }
      apply NoDup_app.
      * exact HndCL.
      * apply NoDup_app.
        -- exact HndCR.
        -- apply NoDup_app.
           ++ exact HndL.
           ++ exact HndR.
           ++ intros [e1 e2] HinL HinR.
              assert (H1 := proj2 (tree_link_end_range fuel' lo (S start) lvl
                        (e1, e2) Hlo_fuel HinL e1 (or_introl eq_refl))).
              assert (H2 := proj1 (tree_link_end_range fuel' hi
                        (tree_res_next (build_tree_aux fuel' lo (S start) lvl)
                           (S start)) lvl (e1, e2) Hhi_fuel HinR e1
                        (or_introl eq_refl))).
              simpl in H1, H2. lia.
        -- intros x HinCR HinLR. apply in_app_or in HinLR.
           destruct HinLR as [HinLR | HinLR].
           ++ destruct (build_tree_aux fuel' hi
                          (tree_res_next (build_tree_aux fuel' lo (S start) lvl)
                             (S start)) lvl) as
                  [hi_occ | netR rootR portsR kR] eqn:Eright; simpl in HinCR; [contradiction|].
              destruct HinCR as [Heq | []]; subst x.
              assert (H1 := proj1 (tree_link_end_range fuel' lo (S start) lvl
                        (mk_link (start, 2) rootR) Hlo_fuel HinLR (start, 2)
                        (proj1 (mk_link_ends (start, 2) rootR)))).
              simpl in H1. lia.
           ++ destruct (build_tree_aux fuel' hi
                          (tree_res_next (build_tree_aux fuel' lo (S start) lvl)
                             (S start)) lvl) as
                  [hi_occ | netR rootR portsR kR] eqn:Eright; simpl in HinCR; [contradiction|].
              destruct HinCR as [Heq | []]; subst x.
              rewrite <- Eright in HinLR.
              assert (H1 := proj1 (tree_link_end_range fuel' hi
                        (tree_res_next (build_tree_aux fuel' lo (S start) lvl)
                           (S start)) lvl (mk_link (start, 2) rootR) Hhi_fuel HinLR
                        (start, 2) (proj1 (mk_link_ends (start, 2) rootR)))).
              simpl in H1. lia.
      * intros x HinCL HinRest. apply in_app_or in HinRest.
        destruct HinRest as [HinRest | HinRest].
        -- destruct (build_tree_aux fuel' lo (S start) lvl) as
             [lo_occ | netL rootL portsL kL] eqn:Eleft; simpl in HinCL; [contradiction|].
           destruct (build_tree_aux fuel' hi
                       (tree_res_next (NodeRes netL rootL portsL kL) (S start)) lvl) as
             [hi_occ | netR rootR portsR kR] eqn:Eright; simpl in HinRest; [contradiction|].
           destruct HinCL as [Heq1 | []]; destruct HinRest as [Heq2 | []]; subst x.
           assert (Hend : link_end (mk_link (start, 1) rootL) (start, 2)).
           { rewrite <- Heq2. apply (proj1 (mk_link_ends (start, 2) rootR)). }
           assert (HrootL : rootL = (S start, 0)).
           { apply (tree_root_of fuel' lo (S start) lvl
                       (NodeRes netL rootL portsL kL) Eleft); [|lia].
             pose proof (split_half_fst_length nat (o :: o2 :: rest)) as H.
             rewrite Hsplit in H. simpl in H.
             assert (Hlo_len : length lo = length (o :: o2 :: rest) / 2) by exact H.
             rewrite Hlo_len. apply div2_ge_1. exact Hlen2. }
           rewrite HrootL in Hend.
           destruct (mk_link_end_cases (start, 1) (S start, 0) (start, 2) Hend)
             as [Hc | Hc]; discriminate.
        -- apply in_app_or in HinRest. destruct HinRest as [HinRest | HinRest].
           ++ destruct (build_tree_aux fuel' lo (S start) lvl) as
                [lo_occ | netL rootL portsL kL] eqn:Eleft; simpl in HinCL; [contradiction|].
              destruct HinCL as [Heq | []]; subst x.
              rewrite <- Eleft in HinRest.
              assert (H1 := proj1 (tree_link_end_range fuel' lo (S start) lvl
                        (mk_link (start, 1) rootL) Hlo_fuel HinRest (start, 1)
                        (proj1 (mk_link_ends (start, 1) rootL)))).
              simpl in H1. lia.
           ++ destruct (build_tree_aux fuel' lo (S start) lvl) as
                [lo_occ | netL rootL portsL kL] eqn:Eleft; simpl in HinCL; [contradiction|].
              destruct HinCL as [Heq | []]; subst x.
              rewrite <- Eleft in HinRest.
              assert (H1 := proj1 (tree_link_end_range fuel' hi
                        (tree_res_next (build_tree_aux fuel' lo (S start) lvl)
                           (S start)) lvl (mk_link (start, 1) rootL) Hhi_fuel HinRest
                        (start, 1) (proj1 (mk_link_ends (start, 1) rootL)))).
              rewrite <- Eleft in HnextL. simpl in H1. lia.
Qed.

(** Link lists of encodings are duplicate-free. *)
Lemma enc_links_nodup : forall (t : lambda) (ctx : list (list port_ref)) (k lvl : nat),
  idx_ctx_fresh ctx k -> idx_ctx_nodup ctx -> ctx_adequate t ctx ->
  idx_in_range t (length ctx) ->
  NoDup (nt_links (enc_net (encode_aux t ctx k lvl))).
Proof.
  induction t as [n | body IH | f IHf a IHa]; intros ctx k lvl Hfresh Hnodup Had Hrange.
  - simpl. constructor.
  - simpl. destruct (length (occ_levels body 0 lvl)) as [| [| m]] eqn:Hlen.
    + assert (Hfreshb : idx_ctx_fresh (nil :: ctx) (S k)).
      { intros pr Hin. change (flat_ctx (nil :: ctx)) with (flat_ctx ctx) in Hin.
        apply Hfresh in Hin. lia. }
      assert (Hnodupb : idx_ctx_nodup (nil :: ctx)).
      { change (flat_ctx (nil :: ctx)) with (flat_ctx ctx). exact Hnodup. }
      assert (Haddb : ctx_adequate body (nil :: ctx)).
      { apply (ctx_adequate_abs_push body ctx lvl nil);
          [simpl; symmetry; exact Hlen | exact Had]. }
      assert (Hrangeb : idx_in_range body (length (nil :: ctx))) by exact Hrange.
      pose proof (IH (nil :: ctx) (S k) lvl Hfreshb Hnodupb Haddb Hrangeb) as Hndb.
      pose proof (enc_link_end_ge_or_ctx body (nil :: ctx) (S k) lvl
                    Hfreshb Hnodupb Haddb Hrangeb) as Hge.
      pose proof (idx_encode_aux_net_ok body (nil :: ctx) (S k) lvl
                    Hfreshb Hnodupb Haddb Hrangeb) as Hokb.
      pose proof (idx_enc_k_ge body (nil :: ctx) (S k) lvl) as Hkb.
      destruct (encode_aux body (nil :: ctx) (S k) lvl) as [netb outb ctxb kb] eqn:Hb.
      cbn [enc_net idx_add_link idx_add_agent] in Hndb, Hge, Hokb, Hkb |- *.
      simpl in Hokb, Hkb |- *.
      cbn [idx_add_link idx_add_agent] in |- *.
      assert (Hge' : forall (l : port_ref * port_ref) (e : port_ref),
        In l (nt_links netb) -> link_end l e -> S k <= fst e \/ In e (flat_ctx ctx)).
      { intros l e Hin Hend. destruct (Hge l e Hin Hend) as [H1 | H1]; [left; exact H1 | right].
        change (flat_ctx (nil :: ctx)) with (flat_ctx ctx) in H1. exact H1. }
      constructor.
      * intro Hin. destruct Hin as [Heq | Hin].
        -- exfalso.
           assert (Hend : link_end (mk_link (k, 1) outb) (k, 2)).
           { rewrite Heq. apply (proj1 (mk_link_ends (k, 2) (kb, 0))). }
           destruct (mk_link_end_cases (k, 1) outb (k, 2) Hend) as [Hc | Hc].
           ++ discriminate.
           ++ pose proof (nok_out_valid idx_agent idx_arity netb (flat_ctx ctx) (flat_ctx ctxb) outb (S k) kb Hokb) as Hout.
              destruct (proj1 Hout) as [Hhas | Hin2].
              ** pose proof (nok_ids idx_agent idx_arity netb (flat_ctx ctx) (flat_ctx ctxb) outb (S k) kb Hokb (fst outb) Hhas) as [H1 _].
                 rewrite <- Hc in H1. simpl in H1. lia.
              ** pose proof (Hfresh outb Hin2) as Hf1. rewrite <- Hc in Hf1. simpl in Hf1. lia.
        -- destruct (Hge' _ (k, 2) Hin (proj1 (mk_link_ends (k, 2) (kb, 0)))) as [H1 | H1].
           ++ simpl in H1. lia.
           ++ pose proof (Hfresh (k, 2) H1) as Hf1. simpl in Hf1. lia.
      * constructor.
        -- intro Hin. destruct (Hge' _ (k, 1) Hin (proj1 (mk_link_ends (k, 1) outb))) as [H1 | H1].
           ++ simpl in H1. lia.
           ++ pose proof (Hfresh (k, 1) H1) as Hf1. simpl in Hf1. lia.
        -- exact Hndb.
    + assert (Hfreshb : idx_ctx_fresh (((k, 2) :: nil) :: ctx) (S k)).
      { intros pr Hin. simpl in Hin. destruct Hin as [Heq | Hin].
        - subst pr. simpl. lia.
        - apply Hfresh in Hin. lia. }
      assert (Hnodupb : idx_ctx_nodup (((k, 2) :: nil) :: ctx)).
      { simpl. constructor.
        - intro Hin. pose proof (Hfresh (k, 2) Hin) as Hf1. simpl in Hf1. lia.
        - exact Hnodup. }
      assert (Haddb : ctx_adequate body (((k, 2) :: nil) :: ctx)).
      { apply (ctx_adequate_abs_push body ctx lvl ((k, 2) :: nil));
          [simpl; symmetry; exact Hlen | exact Had]. }
      assert (Hrangeb : idx_in_range body (length (((k, 2) :: nil) :: ctx))) by exact Hrange.
      pose proof (IH (((k, 2) :: nil) :: ctx) (S k) lvl Hfreshb Hnodupb Haddb Hrangeb) as Hndb.
      pose proof (enc_link_end_ge_or_ctx body (((k, 2) :: nil) :: ctx) (S k) lvl
                    Hfreshb Hnodupb Haddb Hrangeb) as Hge.
      destruct (encode_aux body (((k, 2) :: nil) :: ctx) (S k) lvl) as [netb outb ctxb kb] eqn:Hb.
      cbn [enc_net idx_add_link idx_add_agent] in Hndb, Hge |- *.
      simpl in Hndb, Hge |- *.
      assert (Hge' : forall (l : port_ref * port_ref) (e : port_ref),
        In l (nt_links netb) -> link_end l e -> S k <= fst e \/ e = (k, 2) \/ In e (flat_ctx ctx)).
      { intros l e Hin Hend. destruct (Hge l e Hin Hend) as [H1 | H1]; [left; exact H1 | right].
        simpl in H1. destruct H1 as [Heq | H1]; [left; symmetry; exact Heq | right; exact H1]. }
      constructor.
      * intro Hin. destruct (Hge' _ (k, 1) Hin (proj1 (mk_link_ends (k, 1) outb))) as [H1 | [H1 | H1]].
        -- simpl in H1. lia.
        -- discriminate.
        -- pose proof (Hfresh (k, 1) H1) as Hf1. simpl in Hf1. lia.
      * exact Hndb.
    + destruct (build_tree (occ_levels body 0 lvl) (S k) lvl) as
        [o | tnet troot tports tk] eqn:Htree.
      * assert (Hfreshb : idx_ctx_fresh (((k, 2) :: nil) :: ctx) (S k)).
        { intros pr Hin. simpl in Hin. destruct Hin as [Heq | Hin].
          - subst pr. simpl. lia.
          - apply Hfresh in Hin. lia. }
        assert (Hnodupb : idx_ctx_nodup (((k, 2) :: nil) :: ctx)).
        { simpl. constructor.
          - intro Hin. pose proof (Hfresh (k, 2) Hin) as Hf1. simpl in Hf1. lia.
          - exact Hnodup. }
        assert (Haddb : ctx_adequate body (((k, 2) :: nil) :: ctx)).
        { assert (Hlen1 : length (occ_levels body 0 lvl) = 1).
          { pose proof (build_tree_aux_spec (length (occ_levels body 0 lvl))
                        (occ_levels body 0 lvl) (S k) lvl ltac:(lia) (le_n _)) as Hspec.
            change (build_tree_aux (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl)
              with (build_tree (occ_levels body 0 lvl) (S k) lvl) in Hspec.
            rewrite Htree in Hspec. exact (proj1 Hspec). }
          apply (ctx_adequate_abs_push body ctx lvl ((k, 2) :: nil));
            [simpl; symmetry; exact Hlen1 | exact Had]. }
        assert (Hrangeb : idx_in_range body (length (((k, 2) :: nil) :: ctx))) by exact Hrange.
        pose proof (IH (((k, 2) :: nil) :: ctx) (S k) lvl Hfreshb Hnodupb Haddb Hrangeb) as Hndb.
        pose proof (enc_link_end_ge_or_ctx body (((k, 2) :: nil) :: ctx) (S k) lvl
                      Hfreshb Hnodupb Haddb Hrangeb) as Hge.
        destruct (encode_aux body (((k, 2) :: nil) :: ctx) (S k) lvl) as [netb outb ctxb kb] eqn:Hb.
        cbn [enc_net idx_add_link idx_add_agent] in Hndb, Hge |- *.
        simpl in Hndb, Hge |- *.
        assert (Hge' : forall (l : port_ref * port_ref) (e : port_ref),
          In l (nt_links netb) -> link_end l e -> S k <= fst e \/ e = (k, 2) \/ In e (flat_ctx ctx)).
        { intros l e Hin Hend. destruct (Hge l e Hin Hend) as [H1 | H1]; [left; exact H1 | right].
          simpl in H1. destruct H1 as [Heq | H1]; [left; symmetry; exact Heq | right; exact H1]. }
        constructor.
        -- intro Hin. destruct (Hge' _ (k, 1) Hin (proj1 (mk_link_ends (k, 1) outb))) as [H1 | [H1 | H1]].
           ++ simpl in H1. lia.
           ++ discriminate.
           ++ pose proof (Hfresh (k, 1) H1) as Hf1. simpl in Hf1. lia.
        -- exact Hndb.
      * destruct (build_tree_node_spec (occ_levels body 0 lvl) (S k) lvl ltac:(lia))
          as [net0 [root0 [ports0 [k0 [Heq0 [Hlenp [Hndp [Hroot0 [Hk0 [Hagb Hpb]]]]]]]]]].
        rewrite Htree in Heq0. injection Heq0 as Hk0' Hp0 Hr0 Ht0. subst net0 root0 ports0 k0.
        assert (Htk : S k <= tk) by lia.
        assert (Hfreshb : idx_ctx_fresh (tports :: ctx) tk).
        { intros pr Hin. simpl in Hin. apply in_app_or in Hin.
          destruct Hin as [Hin | Hin].
          - pose proof (Hpb pr Hin) as [_ H2]. exact H2.
          - apply Hfresh in Hin. lia. }
        assert (Hnodupb : idx_ctx_nodup (tports :: ctx)).
        { simpl. apply NoDup_app; [exact Hndp | exact Hnodup |].
          intros p Hp1 Hp2. pose proof (Hpb p Hp1) as [H1 _].
          pose proof (Hfresh p Hp2) as Hf1. lia. }
        assert (Haddb : ctx_adequate body (tports :: ctx)).
        { apply (ctx_adequate_abs_push body ctx lvl tports);
            [exact Hlenp | exact Had]. }
        assert (Hrangeb : idx_in_range body (length (tports :: ctx))) by exact Hrange.
        pose proof (IH (tports :: ctx) tk lvl Hfreshb Hnodupb Haddb Hrangeb) as Hndb.
        pose proof (enc_link_end_ge_or_ctx body (tports :: ctx) tk lvl
                      Hfreshb Hnodupb Haddb Hrangeb) as Hge.
        pose proof (idx_encode_aux_net_ok body (tports :: ctx) tk lvl
                      Hfreshb Hnodupb Haddb Hrangeb) as Hokb.
        pose proof (tree_links_nodup (length (occ_levels body 0 lvl))
                      (occ_levels body 0 lvl) (S k) lvl (le_n _)) as Hndtree.
        change (build_tree_aux (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl)
          with (build_tree (occ_levels body 0 lvl) (S k) lvl) in Hndtree.
        rewrite Htree in Hndtree. simpl in Hndtree.
        destruct (encode_aux body (tports :: ctx) tk lvl) as [netb outb ctxb kb] eqn:Hb.
        cbn [enc_net idx_add_link idx_add_agent idx_join] in Hndb, Hge, Hokb |- *.
        simpl in Hndb, Hge, Hokb |- *.
        change (id tports) with tports in Hge.
        assert (Hge' : forall (l : port_ref * port_ref) (e : port_ref),
          In l (nt_links netb) -> link_end l e -> tk <= fst e \/ In e tports \/ In e (flat_ctx ctx)).
        { intros l e Hin Hend. destruct (Hge l e Hin Hend) as [H1 | H1]; [left; exact H1 | right].
          apply in_app_or in H1. destruct H1 as [H1 | H1]; [left; exact H1 | right; exact H1]. }
        assert (HendT : forall (x : port_ref * port_ref) (e : port_ref),
          In x (nt_links tnet) -> link_end x e -> S k <= fst e).
        { intros x e Hin Hend.
          assert (Hin' : In x (nt_links (tree_res_net
                     (build_tree_aux (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl)))).
          { change (build_tree_aux (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl)
              with (build_tree (occ_levels body 0 lvl) (S k) lvl).
            rewrite Htree. simpl. exact Hin. }
          exact (proj1 (tree_link_end_range _ _ _ _ _ (le_n _) Hin' e Hend)). }
        assert (Hform : forall (x : port_ref * port_ref),
          In x (nt_links tnet) ->
          exists a b p, (p = 1 \/ p = 2) /\
            (link_end x (a, p) /\ link_end x (b, 0)) /\
            S k <= a /\ a < tk /\ S k <= b /\ b < tk).
        { intros x Hin.
          assert (Hin' : In x (nt_links (tree_res_net
                     (build_tree_aux (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl)))).
          { change (build_tree_aux (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl)
              with (build_tree (occ_levels body 0 lvl) (S k) lvl).
            rewrite Htree. simpl. exact Hin. }
          destruct (tree_link_form _ _ _ _ _ (le_n _) Hin') as [a [b [p [Hp [Hform Hbnd]]]]].
          exists a, b, p. split; [exact Hp | split; [exact Hform |]].
          change (build_tree_aux (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl)
            with (build_tree (occ_levels body 0 lvl) (S k) lvl) in Hbnd.
          rewrite Htree in Hbnd. simpl in Hbnd.
          destruct Hbnd as [Ha1 [Ha2 [Hb1 Hb2]]]. repeat split; assumption. }
        assert (Hdisj : forall x, In x (nt_links tnet) -> In x (nt_links netb) -> False).
        { intros x Hx1 Hx2.
          destruct (Hform x Hx1) as [a [b [p [Hp [Hends Hbnd]]]]].
          destruct (Hge' x (b, 0) Hx2 (proj2 Hends)) as [H1 | [H1 | H1]].
          - simpl in H1. lia.
          - assert (HinT : In (b, 0) (tree_res_ports
              (build_tree_aux (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl) nil)).
            { change (build_tree_aux (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl)
                with (build_tree (occ_levels body 0 lvl) (S k) lvl).
              rewrite Htree. simpl. exact H1. }
            pose proof (tree_ports_snd (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl)
                      (S k) lvl nil (b, 0) (fun q Hq => match Hq with end) HinT) as Hsnd.
            destruct Hsnd; simpl in *; discriminate.
          - pose proof (Hfresh (b, 0) H1) as Hf1. simpl in Hf1. lia. }
        assert (Houtne : fst outb <> k).
        { pose proof (nok_out_valid idx_agent idx_arity netb (id tports ++ flat_ctx ctx) (flat_ctx ctxb) outb tk kb Hokb) as Hout.
          destruct (proj1 Hout) as [Hhas | Hin].
          - pose proof (nok_ids idx_agent idx_arity netb (id tports ++ flat_ctx ctx) (flat_ctx ctxb) outb tk kb Hokb (fst outb) Hhas) as [H1 _].
            lia.
          - apply in_app_or in Hin. destruct Hin as [Hin | Hin].
            + pose proof (Hpb outb Hin) as [H1 _]. lia.
            + pose proof (Hfresh outb Hin) as Hf1. lia. }
        constructor.
        -- intro Hin. destruct Hin as [Heq | Hin].
           ++ exfalso.
              assert (Hend : link_end (mk_link (k, 1) outb) (k, 2)).
              { rewrite Heq. apply (proj1 (mk_link_ends (k, 2) troot)). }
              destruct (mk_link_end_cases (k, 1) outb (k, 2) Hend) as [Hc | Hc].
              ** discriminate.
              ** rewrite <- Hc in Houtne. simpl in Houtne. lia.
           ++ apply in_app_or in Hin. destruct Hin as [Hin | Hin].
              ** pose proof (HendT _ (k, 2) Hin (proj1 (mk_link_ends (k, 2) troot))) as H1.
                 simpl in H1. lia.
              ** destruct (Hge' _ (k, 2) Hin (proj1 (mk_link_ends (k, 2) troot))) as [H1 | [H1 | H1]].
                 --- simpl in H1. lia.
                 --- pose proof (Hpb (k, 2) H1) as [H2 _]. simpl in H2. lia.
                 --- pose proof (Hfresh (k, 2) H1) as Hf1. simpl in Hf1. lia.
        -- constructor.
           ++ intro Hin. apply in_app_or in Hin. destruct Hin as [Hin | Hin].
              ** pose proof (HendT _ (k, 1) Hin (proj1 (mk_link_ends (k, 1) outb))) as H1.
                 simpl in H1. lia.
              ** destruct (Hge' _ (k, 1) Hin (proj1 (mk_link_ends (k, 1) outb))) as [H1 | [H1 | H1]].
                 --- simpl in H1. lia.
                 --- pose proof (Hpb (k, 1) H1) as [H2 _]. simpl in H2. lia.
                 --- pose proof (Hfresh (k, 1) H1) as Hf1. simpl in Hf1. lia.
           ++ apply NoDup_app; [exact Hndtree | exact Hndb |
                intros x Hx1 Hx2; exact (Hdisj x Hx1 Hx2)].
  - simpl in Hrange. destruct Hrange as [Hrf Hra].
    pose proof (IHf ctx k lvl Hfresh Hnodup (ctx_adequate_app_left f a ctx Had) Hrf) as Hndf.
    pose proof (idx_encode_aux_net_ok f ctx k lvl Hfresh Hnodup
                  (ctx_adequate_app_left f a ctx Had) Hrf) as Hokf.
    pose proof (enc_link_end_range f ctx k lvl Hfresh Hnodup
                  (ctx_adequate_app_left f a ctx Had) Hrf) as Hgef.
    pose proof (idx_encode_aux_ctx_length f ctx k lvl) as Hlenf.
    assert (Hfresha : idx_ctx_fresh (enc_ctx (encode_aux f ctx k lvl)) (enc_k (encode_aux f ctx k lvl))).
    { intros pr Hin. exact (nok_rem_fresh idx_agent idx_arity (enc_net (encode_aux f ctx k lvl))
        (flat_ctx ctx) (flat_ctx (enc_ctx (encode_aux f ctx k lvl)))
        (enc_out (encode_aux f ctx k lvl)) k (enc_k (encode_aux f ctx k lvl)) Hokf pr Hin). }
    assert (Hnodupa : idx_ctx_nodup (enc_ctx (encode_aux f ctx k lvl))).
    { exact (nok_rem_nodup idx_agent idx_arity (enc_net (encode_aux f ctx k lvl))
        (flat_ctx ctx) (flat_ctx (enc_ctx (encode_aux f ctx k lvl)))
        (enc_out (encode_aux f ctx k lvl)) k (enc_k (encode_aux f ctx k lvl)) Hokf). }
    assert (Hadda : ctx_adequate a (enc_ctx (encode_aux f ctx k lvl))).
    { apply (ctx_adequate_app_arg f a ctx k lvl Had). }
    assert (Hrangea : idx_in_range a (length (enc_ctx (encode_aux f ctx k lvl)))).
    { rewrite Hlenf. exact Hra. }
    pose proof (IHa (enc_ctx (encode_aux f ctx k lvl)) (enc_k (encode_aux f ctx k lvl)) (S lvl)
                  Hfresha Hnodupa Hadda Hrangea) as Hnda.
    pose proof (enc_link_end_range a (enc_ctx (encode_aux f ctx k lvl))
                  (enc_k (encode_aux f ctx k lvl)) (S lvl) Hfresha Hnodupa Hadda Hrangea) as Hgea.
    pose proof (idx_encode_aux_net_ok a (enc_ctx (encode_aux f ctx k lvl))
                  (enc_k (encode_aux f ctx k lvl)) (S lvl) Hfresha Hnodupa Hadda Hrangea) as Hoka.
    destruct (encode_aux f ctx k lvl) as [netf outf ctxf kf] eqn:Hf.
    destruct (encode_aux a ctxf kf (S lvl)) as [neta outa ctxa ka] eqn:Ha.
    cbn [enc_net idx_add_link idx_add_agent idx_join] in Hndf, Hnda, Hgef, Hgea, Hokf, Hoka |- *.
    simpl in Hndf, Hnda, Hgef, Hgea, Hokf, Hoka |- *.
    rewrite Hf in |- *.
    rewrite Ha in Hnda, Hgea, Hoka.
    cbn [enc_ctx enc_k enc_net enc_out] in |- *.
    rewrite Ha in |- *.
    simpl in Hnda, Hgea, Hoka |- *.
    pose proof (idx_enc_k_ge a ctxf kf (S lvl)) as Hkfa. rewrite Ha in Hkfa.
    simpl in Hfresha, Hnodupa, Hadda, Hrangea.
    pose proof (enc_link_end_ge_or_ctx a ctxf kf (S lvl) Hfresha Hnodupa Hadda Hrangea) as Hge2.
    constructor.
    * intro Hin. destruct Hin as [Heq | Hin].
      -- exfalso.
         assert (Hend : link_end (mk_link (ka, 0) outf) (ka, 2)).
         { rewrite Heq. apply (proj1 (mk_link_ends (ka, 2) outa)). }
         destruct (mk_link_end_cases (ka, 0) outf (ka, 2) Hend) as [Hc | Hc].
         ++ discriminate.
         ++ pose proof (nok_out_valid idx_agent idx_arity netf (flat_ctx ctx) (flat_ctx ctxf) outf k kf Hokf) as Hout.
            destruct (proj1 Hout) as [Hhas | Hin2].
            ** pose proof (nok_ids idx_agent idx_arity netf (flat_ctx ctx) (flat_ctx ctxf) outf k kf Hokf (fst outf) Hhas) as [_ H2].
               rewrite <- Hc in H2. simpl in H2. cbn [enc_k] in Hkfa. lia.
            ** pose proof (Hfresh outf Hin2) as Hf1. rewrite <- Hc in Hf1. simpl in Hf1.
               cbn [enc_k] in Hkfa.
               pose proof (idx_enc_k_ge f ctx k lvl) as Hkf. rewrite Hf in Hkf. simpl in Hkf. lia.
      -- apply in_app_or in Hin. destruct Hin as [Hin | Hin].
         ++ pose proof (Hgef _ (ka, 2) Hin (proj1 (mk_link_ends (ka, 2) outa))) as H1.
            simpl in H1. cbn [enc_k] in Hkfa. lia.
         ++ pose proof (Hgea _ (ka, 2) Hin (proj1 (mk_link_ends (ka, 2) outa))) as H1.
            simpl in H1. lia.
    * constructor.
      -- intro Hin. apply in_app_or in Hin. destruct Hin as [Hin | Hin].
         ++ pose proof (Hgef _ (ka, 0) Hin (proj1 (mk_link_ends (ka, 0) outf))) as H1.
            simpl in H1. cbn [enc_k] in Hkfa. lia.
         ++ pose proof (Hgea _ (ka, 0) Hin (proj1 (mk_link_ends (ka, 0) outf))) as H1.
            simpl in H1. lia.
      -- apply NoDup_app; [exact Hndf | exact Hnda |].
         intros x Hx1 Hx2.
         rewrite Ha in Hge2. simpl in Hge2.
         destruct (Hge2 x (fst x) Hx2 (or_introl eq_refl)) as [H1 | H1].
         ++ pose proof (Hgef x (fst x) Hx1 (or_introl eq_refl)) as H2. lia.
         ++ pose proof (nok_rem_free idx_agent idx_arity netf (flat_ctx ctx) (flat_ctx ctxf) outf k kf Hokf (fst x) H1) as Hfree.
            apply Hfree. exists x. split; [exact Hx1 | left; reflexivity].
Qed.

(** The top link of an [App] encoding joins [(enc_k ra, 2)] to [enc_out ra]. *)
Lemma app_top_link : forall (f a : lambda) (ctx : list (list port_ref)) (k lvl : nat),
  In (mk_link (enc_k (encode_aux a (enc_ctx (encode_aux f ctx k lvl))
                (enc_k (encode_aux f ctx k lvl)) (S lvl)), 2)
          (enc_out (encode_aux a (enc_ctx (encode_aux f ctx k lvl))
                (enc_k (encode_aux f ctx k lvl)) (S lvl))))
    (nt_links (enc_net (encode_aux (App f a) ctx k lvl))).
Proof.
  intros f a ctx k lvl. cbn [encode_aux enc_net idx_add_link]. left. reflexivity.
Qed.

(** An output of a closed encoding starts at or above the base id. *)
Lemma enc_out_fst_ge_nil : forall (t : lambda) (k lvl : nat),
  idx_ctx_fresh nil k -> idx_ctx_nodup nil -> ctx_adequate t nil ->
  idx_in_range t 0 -> k <= fst (enc_out (encode_aux t nil k lvl)).
Proof.
  intros t k lvl Hfresh Hnodup Had Hrange.
  pose proof (idx_encode_aux_net_ok t nil k lvl Hfresh Hnodup Had Hrange) as Hok.
  destruct (proj1 (nok_out_valid idx_agent idx_arity (enc_net (encode_aux t nil k lvl))
              (flat_ctx nil) (flat_ctx (enc_ctx (encode_aux t nil k lvl)))
              (enc_out (encode_aux t nil k lvl)) k (enc_k (encode_aux t nil k lvl)) Hok))
    as [Hhas | Hin].
  - exact (proj1 (nok_ids idx_agent idx_arity (enc_net (encode_aux t nil k lvl))
              (flat_ctx nil) (flat_ctx (enc_ctx (encode_aux t nil k lvl)))
              (enc_out (encode_aux t nil k lvl)) k (enc_k (encode_aux t nil k lvl)) Hok
              (fst (enc_out (encode_aux t nil k lvl))) Hhas)).
  - simpl in Hin. contradiction.
Qed.

(** Filtering by [f] and by [negb (f)] partitions the list. *)
Lemma filter_partition_length : forall (A : Type) (f : A -> bool) (l : list A),
  length (filter f l) + length (filter (fun x => negb (f x)) l) = length l.
Proof.
  intros A f l. induction l as [| x xs IH]; simpl.
  - reflexivity.
  - destruct (f x); simpl; lia.
Qed.

(** A port with no incident link resolves to [None] at any fuel. *)
Lemma resolve_None_of_far_None : forall (A : Type) (Ar : A -> nat)
  (N : Net A) (a1 a2 : nat) (r : Rule A) (n : nat) (b : port_ref),
  far_endpoint A N b = None -> resolve_wire_endpoint_ho A Ar N a1 a2 r n b = None.
Proof.
  intros A Ar N a1 a2 r n. induction n as [| n IH]; intros b Hfar; simpl.
  - reflexivity.
  - rewrite Hfar. reflexivity.
Qed.

(** Deduplication does not create new links. *)
Lemma In_remove_dup_links : forall (x : port_ref * port_ref) (ls : list (port_ref * port_ref)),
  In x (remove_dup_links ls) -> In x ls.
Proof.
  intros x ls. induction ls as [| y ys IH]; intros Hin; simpl in Hin.
  - contradiction.
  - destruct (existsb (fun z => link_eqb y z) (remove_dup_links ys)) eqn:E.
    + apply IH in Hin. right. exact Hin.
    + destruct Hin as [Heq | Hin].
      * left. exact Heq.
      * right. apply IH in Hin. exact Hin.
Qed.

(** For [rule_ia_ia] only the second connection can produce a wire link,
    when both endpoints resolve. *)
Lemma wire_links_mem_ia_ia : forall (W : Net idx_agent) (b ka : nat),
  far_endpoint idx_agent W (ka, 1) = None ->
  forall l, In l (wire_links idx_agent idx_arity W b ka rule_ia_ia) ->
  exists r1 r2, l = mk_link r1 r2 /\
    resolve_wire_endpoint_ho idx_agent idx_arity W b ka rule_ia_ia 4 (b, 2) = Some r1 /\
    resolve_wire_endpoint_ho idx_agent idx_arity W b ka rule_ia_ia 4 (ka, 2) = Some r2.
Proof.
  intros W b ka Hfar1 l Hin.
  unfold wire_links in Hin.
  apply In_remove_dup_links in Hin.
  apply in_flat_map in Hin. destruct Hin as [c [Hc Hw]].
  simpl in Hc. destruct Hc as [Hc | [Hc | Hc]]; [| | contradiction].
  - subst c.
    destruct (wire_link idx_agent idx_arity W b ka rule_ia_ia (EpBound 0, EpBound 2)) as [wl | ] eqn:Ew; simpl in Hw; [| contradiction].
    assert (Hwl : wire_link idx_agent idx_arity W b ka rule_ia_ia (EpBound 0, EpBound 2) =
        match resolve_wire_endpoint_ho idx_agent idx_arity W b ka rule_ia_ia 4 (b, 1)
        with | Some qi => match resolve_wire_endpoint_ho idx_agent idx_arity W b ka rule_ia_ia 4 (ka, 1)
                          with | Some qj => Some (mk_link qi qj) | None => None end
              | None => None end) by reflexivity.
    rewrite Hwl in Ew.
    rewrite (resolve_None_of_far_None idx_agent idx_arity W b ka rule_ia_ia 4 (ka, 1) Hfar1) in Ew.
    destruct (resolve_wire_endpoint_ho idx_agent idx_arity W b ka rule_ia_ia 4 (b, 1)); discriminate Ew.
  - subst c.
    destruct (wire_link idx_agent idx_arity W b ka rule_ia_ia (EpBound 1, EpBound 3)) as [wl | ] eqn:Ew; simpl in Hw; [| contradiction].
    assert (Hwl : wire_link idx_agent idx_arity W b ka rule_ia_ia (EpBound 1, EpBound 3) =
        match resolve_wire_endpoint_ho idx_agent idx_arity W b ka rule_ia_ia 4 (b, 2)
        with | Some qi => match resolve_wire_endpoint_ho idx_agent idx_arity W b ka rule_ia_ia 4 (ka, 2)
                          with | Some qj => Some (mk_link qi qj) | None => None end
              | None => None end) by reflexivity.
    rewrite Hwl in Ew.
    destruct (resolve_wire_endpoint_ho idx_agent idx_arity W b ka rule_ia_ia 4 (b, 2)) as [r1 | ] eqn:E1;
      destruct (resolve_wire_endpoint_ho idx_agent idx_arity W b ka rule_ia_ia 4 (ka, 2)) as [r2 | ] eqn:E2; try discriminate Ew.
    injection Ew as Ew. subst wl. destruct Hw as [Hw | Hw]; [| contradiction].
    subst l. exists r1, r2. repeat split; assumption.
Qed.

(** The head port of a context entry that is used by a term is either
    incident to a link of the encoding or is the encoding output. *)
Lemma enc_head_incident : forall (t : lambda) (ctx : list (list port_ref))
  (k lvl : nat) (i : nat) (p : port_ref) (rest : list port_ref),
  nth_entry ctx i = p :: rest ->
  idx_use_count t i > 0 ->
  (exists l, In l (nt_links (enc_net (encode_aux t ctx k lvl))) /\ link_end l p)
  \/ p = enc_out (encode_aux t ctx k lvl).
Proof.
  induction t as [n | body IH | f IHf a IHa]; intros ctx k lvl i p rest Hnth Hcount.
  - simpl in Hcount. destruct (n =? i) eqn:E; [| lia].
    apply Nat.eqb_eq in E. subst n. right. simpl. rewrite Hnth. reflexivity.
  - simpl in Hcount. cbn [encode_aux].
    destruct (length (occ_levels body 0 lvl)) as [| [| m]] eqn:Hlen.
    + destruct (encode_aux body (nil :: ctx) (S k) lvl) as [netb outb ctxb kb] eqn:Hb.
      cbn [enc_net idx_add_link idx_add_agent].
      destruct i as [| i'].
      * assert (Hnth1 : nth_entry (nil :: ctx) 1 = p :: rest) by (simpl; exact Hnth).
        destruct (IH (nil :: ctx) (S k) lvl 1 p rest Hnth1 Hcount) as [[l [Hin Hend]] | Hout].
        -- left. exists l. rewrite Hb in Hin. cbn [enc_net] in Hin. simpl.
           split; [right; right; exact Hin | exact Hend].
        -- left. exists (mk_link (k, 1) outb). simpl.
           rewrite Hb in Hout. cbn [enc_out] in Hout.
           split; [right; left; reflexivity |].
           rewrite <- Hout. apply (proj2 (mk_link_ends (k, 1) p)).
      * assert (HnthS : nth_entry (nil :: ctx) (S (S i')) = p :: rest) by (simpl; exact Hnth).
        destruct (IH (nil :: ctx) (S k) lvl (S (S i')) p rest HnthS Hcount) as [[l [Hin Hend]] | Hout].
        -- rewrite Hb in Hin. cbn [enc_net] in Hin. simpl.
           left. exists l. split; [right; right; exact Hin | exact Hend].
        -- left. exists (mk_link (k, 1) outb). simpl.
           rewrite Hb in Hout. cbn [enc_out] in Hout.
           split; [right; left; reflexivity |].
           rewrite <- Hout. apply (proj2 (mk_link_ends (k, 1) p)).
    + destruct (encode_aux body (((k, 2) :: nil) :: ctx) (S k) lvl) as [netb outb ctxb kb] eqn:Hb.
      cbn [enc_net idx_add_link idx_add_agent].
      destruct i as [| i'].
      * assert (Hnth1 : nth_entry (((k, 2) :: nil) :: ctx) 1 = p :: rest) by (simpl; exact Hnth).
        destruct (IH (((k, 2) :: nil) :: ctx) (S k) lvl 1 p rest Hnth1 Hcount) as [[l [Hin Hend]] | Hout].
        -- rewrite Hb in Hin. cbn [enc_net] in Hin. simpl.
           left. exists l. split; [right; exact Hin | exact Hend].
        -- left. exists (mk_link (k, 1) outb). simpl.
           rewrite Hb in Hout. cbn [enc_out] in Hout.
           split; [left; reflexivity |].
           rewrite <- Hout. apply (proj2 (mk_link_ends (k, 1) p)).
      * assert (HnthS : nth_entry (((k, 2) :: nil) :: ctx) (S (S i')) = p :: rest) by (simpl; exact Hnth).
        destruct (IH (((k, 2) :: nil) :: ctx) (S k) lvl (S (S i')) p rest HnthS Hcount) as [[l [Hin Hend]] | Hout].
        -- rewrite Hb in Hin. cbn [enc_net] in Hin. simpl.
           left. exists l. split; [right; exact Hin | exact Hend].
        -- left. exists (mk_link (k, 1) outb). simpl.
           rewrite Hb in Hout. cbn [enc_out] in Hout.
           split; [left; reflexivity |].
           rewrite <- Hout. apply (proj2 (mk_link_ends (k, 1) p)).
    + destruct (build_tree (occ_levels body 0 lvl) (S k) lvl) as
        [o | tnet troot tports tk] eqn:Htree.
      * assert (Hlen1 : length (occ_levels body 0 lvl) = 1).
        { pose proof (build_tree_aux_spec (length (occ_levels body 0 lvl))
                      (occ_levels body 0 lvl) (S k) lvl ltac:(lia) (le_n _)) as Hspec.
          change (build_tree_aux (length (occ_levels body 0 lvl)) (occ_levels body 0 lvl) (S k) lvl)
            with (build_tree (occ_levels body 0 lvl) (S k) lvl) in Hspec.
          rewrite Htree in Hspec. exact (proj1 Hspec). }
        lia.
      * destruct (encode_aux body (tports :: ctx) tk lvl) as [netb outb ctxb kb] eqn:Hb.
        cbn [enc_net idx_add_link idx_add_agent idx_join].
        destruct i as [| i'].
        -- assert (Hnth1 : nth_entry (tports :: ctx) 1 = p :: rest) by (simpl; exact Hnth).
           destruct (IH (tports :: ctx) tk lvl 1 p rest Hnth1 Hcount) as [[l [Hin Hend]] | Hout].
           ++ rewrite Hb in Hin. cbn [enc_net] in Hin. simpl.
              left. exists l. split; [right; right; apply in_or_app; right; exact Hin | exact Hend].
           ++ left. exists (mk_link (k, 1) outb). simpl.
              rewrite Hb in Hout. cbn [enc_out] in Hout.
              split; [right; left; reflexivity |].
              rewrite <- Hout. apply (proj2 (mk_link_ends (k, 1) p)).
        -- assert (HnthS : nth_entry (tports :: ctx) (S (S i')) = p :: rest) by (simpl; exact Hnth).
           destruct (IH (tports :: ctx) tk lvl (S (S i')) p rest HnthS Hcount) as [[l [Hin Hend]] | Hout].
           ++ rewrite Hb in Hin. cbn [enc_net] in Hin. simpl.
              left. exists l. split; [right; right; apply in_or_app; right; exact Hin | exact Hend].
           ++ left. exists (mk_link (k, 1) outb). simpl.
              rewrite Hb in Hout. cbn [enc_out] in Hout.
              split; [right; left; reflexivity |].
              rewrite <- Hout. apply (proj2 (mk_link_ends (k, 1) p)).
  - simpl in Hcount. cbn [encode_aux].
    destruct (encode_aux f ctx k lvl) as [netf outf ctxf kf] eqn:Hf.
    destruct (encode_aux a ctxf kf (S lvl)) as [neta outa ctxa ka] eqn:Ha.
    cbn [enc_net idx_add_link idx_add_agent idx_join].
    destruct (Nat.eq_dec (idx_use_count f i) 0) as [Hcf | Hcf].
    + assert (Hca : 0 < idx_use_count a i) by lia.
      assert (Hnth' : nth_entry ctxf i = p :: rest).
      { pose proof (idx_encode_aux_consume f ctx k lvl i) as Hcons.
        rewrite Hcf in Hcons. simpl in Hcons. rewrite Hf in Hcons.
        cbn [enc_ctx] in Hcons. rewrite Hcons. exact Hnth. }
      cbn [enc_ctx enc_k] in |- *. rewrite Ha in |- *. cbn [enc_net enc_out] in |- *. simpl in |- *.
      destruct (IHa ctxf kf (S lvl) i p rest Hnth' Hca) as [[l [Hin Hend]] | Hout].
      * rewrite Ha in Hin. cbn [enc_net] in Hin.
        left. exists l. split; [right; right; apply in_or_app; right; exact Hin | exact Hend].
      * left. exists (mk_link (ka, 2) outa).
        rewrite Ha in Hout. cbn [enc_out] in Hout.
        split; [left; reflexivity |].
        rewrite <- Hout. apply (proj2 (mk_link_ends (ka, 2) p)).
    + assert (Hcf' : 0 < idx_use_count f i) by lia.
      destruct (IHf ctx k lvl i p rest Hnth Hcf') as [[l [Hin Hend]] | Hout].
      * rewrite Hf in Hin. cbn [enc_net] in Hin.
        left. exists l. split; [right; right; apply in_or_app; left; exact Hin | exact Hend].
      * left. exists (mk_link (ka, 0) outf).
        rewrite Hf in Hout. cbn [enc_out] in Hout.
        cbn [enc_ctx enc_k] in |- *. rewrite Ha in |- *. cbn [enc_net enc_out] in |- *. simpl in |- *.
        split; [right; left; reflexivity |].
        rewrite <- Hout. apply (proj2 (mk_link_ends (ka, 0) p)).
Qed.

(** Some link of an [Abs] encoding is incident to the binder port [(k, 2)]. *)
Lemma abs_binder2_incident : forall (M : lambda) (ctx : list (list port_ref)) (k lvl : nat),
  exists l, In l (nt_links (enc_net (encode_aux (Abs M) ctx k lvl))) /\ link_end l (k, 2).
Proof.
  intros M ctx k lvl.
  cbn [encode_aux].
  destruct (length (occ_levels M 0 lvl)) as [| [| m]] eqn:Hlen.
  - destruct (encode_aux M (nil :: ctx) (S k) lvl) as [netb outb ctxb kb] eqn:Hb.
    cbn [enc_net idx_add_link idx_add_agent]. simpl.
    exists (mk_link (k, 2) (kb, 0)). split; [left; reflexivity |].
    apply (proj1 (mk_link_ends (k, 2) (kb, 0))).
  - assert (Hcount : 0 < idx_use_count M 0).
    { pose proof (occ_levels_length M 0 lvl) as Hocc. rewrite Hlen in Hocc. lia. }
    assert (Hnth : nth_entry (((k, 2) :: nil) :: ctx) 0 = (k, 2) :: nil) by reflexivity.
    destruct (enc_head_incident M (((k, 2) :: nil) :: ctx) (S k) lvl 0 (k, 2) nil Hnth Hcount)
      as [[l [Hin Hend]] | Hout].
    + exists l. split; [| exact Hend].
      assert (Hshape : length (occ_levels M 0 lvl) = 0 /\
          (((k, 2) :: nil) :: ctx) = nil :: ctx /\ S k = S k \/
          length (occ_levels M 0 lvl) = 1 /\
          (((k, 2) :: nil) :: ctx) = ((k, 2) :: nil) :: ctx /\ S k = S k \/
          length (occ_levels M 0 lvl) >= 2 /\
          (exists (tnet : Net idx_agent) (troot : port_ref) (tports : list port_ref) (tk : nat),
            build_tree (occ_levels M 0 lvl) (S k) lvl = NodeRes tnet troot tports tk /\
            (((k, 2) :: nil) :: ctx) = tports :: ctx /\ S k = tk)).
      { right. left. repeat split; assumption. }
      pose proof (enc_links_subset_Abs_body M ctx k lvl (((k, 2) :: nil) :: ctx) (S k) Hshape l Hin) as Hsub.
      cbn [encode_aux] in Hsub. rewrite Hlen in Hsub.
      cbn [enc_net idx_add_link idx_add_agent] in Hsub. simpl in Hsub. exact Hsub.
    + exists (mk_link (k, 1) (enc_out (encode_aux M (((k, 2) :: nil) :: ctx) (S k) lvl))).
      split; [left; reflexivity |].
      rewrite <- Hout. apply (proj2 (mk_link_ends (k, 1) (k, 2))).
  - destruct (build_tree (occ_levels M 0 lvl) (S k) lvl) as
      [o | tnet troot tports tk] eqn:Htree.
    + assert (Hlen1 : length (occ_levels M 0 lvl) = 1).
      { pose proof (build_tree_aux_spec (length (occ_levels M 0 lvl))
                    (occ_levels M 0 lvl) (S k) lvl ltac:(lia) (le_n _)) as Hspec.
        change (build_tree_aux (length (occ_levels M 0 lvl)) (occ_levels M 0 lvl) (S k) lvl)
          with (build_tree (occ_levels M 0 lvl) (S k) lvl) in Hspec.
        rewrite Htree in Hspec. exact (proj1 Hspec). }
      lia.
    + destruct (encode_aux M (tports :: ctx) tk lvl) as [netb outb ctxb kb] eqn:Hb.
      cbn [enc_net idx_add_link idx_add_agent idx_join]. simpl.
      exists (mk_link (k, 2) troot). split; [left; reflexivity |].
      apply (proj1 (mk_link_ends (k, 2) troot)).
Qed.

(** Surviving links plus extra splice links bound the splice link count:
    duplicate-free link lists of [W] avoiding the wire-bound ports survive
    the splice, so their lengths add up below the splice link count. *)
Lemma splice_links_length_le : forall (W : Net idx_agent)
  (Hwf : well_formed idx_agent idx_arity W) (b ka : nat)
  (L extra : list (port_ref * port_ref)),
  NoDup L -> NoDup extra ->
  (forall l, In l L -> In l (nt_links W) /\
     (forall e, link_end l e -> fst e <> b /\ fst e <> ka)) ->
  (forall l, In l extra -> In l (nt_links (raw_splice idx_agent idx_arity W b ka rule_ia_ia))) ->
  (forall l1, In l1 L -> forall l2, In l2 extra -> l1 <> l2) ->
  length L + length extra <= length (nt_links (raw_splice idx_agent idx_arity W b ka rule_ia_ia)).
Proof.
  intros W Hwf b ka L extra HndL HndE Hsurv Hextra Hdisj.
  assert (Hnd : NoDup (L ++ extra)).
  { apply NoDup_app; [exact HndL | exact HndE |].
    intros x Hx1 Hx2. exact (Hdisj x Hx1 x Hx2 eq_refl). }
  assert (Hincl : incl (L ++ extra) (nt_links (raw_splice idx_agent idx_arity W b ka rule_ia_ia))).
  { intros l Hl. apply in_app_or in Hl. destruct Hl as [Hl | Hl].
    - destruct (Hsurv l Hl) as [HinW Hend].
      destruct l as [[p1 q1] [p2 q2]].
      assert (H1 := Hend (p1, q1) (or_introl eq_refl)).
      assert (H2 := Hend (p2, q2) (or_intror eq_refl)).
      assert (Hmm : is_main_main_link b ka ((p1, q1), (p2, q2)) = false).
      { apply (is_main_main_link_neq b ka (p1, q1) (p2, q2) (proj1 H1) (proj2 H1) (proj1 H2) (proj2 H2)). }
      assert (Hwb : link_incident_wire_bound idx_agent idx_arity b ka rule_ia_ia
                    ((p1, q1), (p2, q2)) = false).
      { unfold link_incident_wire_bound. simpl.
        rewrite (is_wire_bound_pos_neq b ka (p1, q1) (proj1 H1) (proj2 H1)).
        rewrite (is_wire_bound_pos_neq b ka (p2, q2) (proj1 H2) (proj2 H2)). reflexivity. }
      pose proof (splice_surviving_link W b ka ((p1, q1), (p2, q2)) HinW Hmm Hwb) as Hsurv'.
      simpl in Hsurv'.
      change (nt_links (raw_splice idx_agent idx_arity W b ka rule_ia_ia)) with (splice_links idx_agent idx_arity W b ka rule_ia_ia).
      pose proof (wf_canonical Hwf _ HinW) as Hcan. simpl in Hcan.
      rewrite <- Hcan in Hsurv'. exact Hsurv'.
    - apply Hextra. exact Hl. }
  pose proof (NoDup_incl_length Hnd Hincl) as Hle.
  rewrite length_app in Hle. exact Hle.
Qed.

(** A non-bound far endpoint is the resolve result at any positive fuel. *)
Lemma resolve_far_not_bound : forall (W : Net idx_agent) (b ka : nat) (n : nat) (e g : port_ref),
  far_endpoint idx_agent W e = Some g ->
  fst g <> b -> fst g <> ka ->
  resolve_wire_endpoint_ho idx_agent idx_arity W b ka rule_ia_ia (S n) e = Some g.
Proof.
  intros W b ka n e g Hfar Hg1 Hg2.
  assert (Hnb : bound_pos_of 2 2 b ka g = None).
  { destruct g as [a p]. unfold bound_pos_of.
    rewrite (proj2 (Nat.eqb_neq a b) Hg1).
    rewrite (proj2 (Nat.eqb_neq a ka) Hg2). reflexivity. }
  simpl. rewrite Hfar. unfold is_bound_port. rewrite Hnb. reflexivity.
Qed.

(** The other end of a link incident to [p] is unique in a well-formed net. *)
Lemma far_endpoint_other : forall (W : Net idx_agent)
  (Hwf : well_formed idx_agent idx_arity W)
  (l l0 : port_ref * port_ref) (p q q0 : port_ref),
  In l (nt_links W) -> In l0 (nt_links W) ->
  link_end l p -> link_end l q -> link_end l0 p -> link_end l0 q0 ->
  q <> p -> q0 <> p -> q = q0.
Proof.
  intros W Hwf l l0 p q q0 Hin Hin0 Hp Hq Hp0 Hq0 Hqp Hq0p.
  pose proof (far_endpoint_unique W Hwf l p q Hin Hp Hq (fun Hc => Hqp (eq_sym Hc))) as E1.
  pose proof (far_endpoint_unique W Hwf l0 p q0 Hin0 Hp0 Hq0 (fun Hc => Hq0p (eq_sym Hc))) as E2.
  congruence.
Qed.

(** A far endpoint with no bound position resolves to itself. *)
Lemma resolve_far_boundpos_None : forall (W : Net idx_agent) (b ka : nat) (n : nat) (e g : port_ref),
  far_endpoint idx_agent W e = Some g ->
  bound_pos_of 2 2 b ka g = None ->
  resolve_wire_endpoint_ho idx_agent idx_arity W b ka rule_ia_ia (S n) e = Some g.
Proof.
  intros W b ka n e g Hfar Hnb. simpl. rewrite Hfar.
  unfold is_bound_port. rewrite Hnb. reflexivity.
Qed.

(** One resolve step follows the wire partner of a bound far endpoint. *)
Lemma resolve_step_partner : forall (W : Net idx_agent) (b ka : nat) (n : nat) (e g g' : port_ref) (i : nat),
  far_endpoint idx_agent W e = Some g ->
  bound_pos_of 2 2 b ka g = Some i ->
  wire_partner_of idx_agent idx_arity b ka rule_ia_ia g = Some g' ->
  resolve_wire_endpoint_ho idx_agent idx_arity W b ka rule_ia_ia (S n) e =
  resolve_wire_endpoint_ho idx_agent idx_arity W b ka rule_ia_ia n g'.
Proof.
  intros W b ka n e g g' i Hfar Hb Hwp. simpl. rewrite Hfar.
  unfold is_bound_port. rewrite Hb. simpl. rewrite Hwp. reflexivity.
Qed.

(** When the binder port [(0, 2)] is linked to [(0, 1)] (the [Ref 0]
    body), resolving from [(0, 2)] walks into the free [(ka, 1)]. *)
Lemma resolve_b2_None_of_outb : forall (W : Net idx_agent)
  (Hwf : well_formed idx_agent idx_arity W) (ka : nat),
  (exists l, In l (nt_links W) /\ link_end l (0, 1) /\ link_end l (0, 2)) ->
  ~ port_used idx_agent W (ka, 1) ->
  resolve_wire_endpoint_ho idx_agent idx_arity W 0 ka rule_ia_ia 4 (0, 2) = None.
Proof.
  intros W Hwf ka [l [Hin [H1 H2]]] Hnotused.
  assert (Hfar : far_endpoint idx_agent W (0, 2) = Some (0, 1)).
  { apply (far_endpoint_unique W Hwf l (0, 2) (0, 1) Hin H2 H1).
    discriminate. }
  assert (Hfar1 : far_endpoint idx_agent W (ka, 1) = None).
  { apply far_endpoint_None_of_not_used. exact Hnotused. }
  rewrite (resolve_step_partner W 0 ka 3 (0, 2) (0, 1) (ka, 1) 0 Hfar eq_refl
             (proj1 (wire_partner_of_ia_ia 0 ka))).
  apply resolve_None_of_far_None. exact Hfar1.
Qed.

(** A resolved endpoint is the far endpoint of some incident link, unless
    the walk goes through a bound port; the bound-port walks are excluded
    by the incident-link structure of the beta net. *)
Lemma resolve_char : forall (W : Net idx_agent)
  (Hwf : well_formed idx_agent idx_arity W) (ka : nat) (outb outa : port_ref)
  (bp : port_ref) (x : port_ref),
  1 <= ka ->
  (bp = (0, 2) \/ bp = (ka, 2)) ->
  fst outb <> 0 -> fst outb <> ka -> fst outa <> 0 -> fst outa <> ka ->
  (exists l, In l (nt_links W) /\ link_end l (0, 1) /\ link_end l outb) ->
  (exists l, In l (nt_links W) /\ link_end l (0, 2)) ->
  (exists l, In l (nt_links W) /\ link_end l (ka, 2) /\ link_end l outa) ->
  (exists l, In l (nt_links W) /\ link_end l (0, 0) /\ link_end l (ka, 0)) ->
  ~ port_used idx_agent W (ka, 1) ->
  agent_label idx_agent W 0 = Some IA ->
  agent_label idx_agent W ka = Some IA ->
  resolve_wire_endpoint_ho idx_agent idx_arity W 0 ka rule_ia_ia 4 bp = Some x ->
  exists l, In l (nt_links W) /\ link_end l bp /\ link_end l x.
Proof.
  intros W Hwf ka outb outa bp x Hka Hbp Houtb0 Houtbka Houta0 HoutaKa
    [l1 [Hin1 [Hl1 Houtb1]]] [l2 [Hin2 H2]] [l3 [Hin3 [Hl3 Houta3]]] [l4 [Hin4 [Hl4 Hka4]]]
    Hnotused Hlab0 Hlabka Hres.
  destruct (far_endpoint idx_agent W bp) as [g | ] eqn:Hfar.
  - destruct g as [a p].
    assert (Hl : exists l, In l (nt_links W) /\ link_end l bp /\ link_end l (a, p)).
    { apply far_endpoint_in_Some in Hfar. destruct Hfar as [l [Hin [He Hf]]].
      exists l. auto. }
    destruct (Nat.eq_dec a 0) as [-> | Ha0].
    + destruct p as [| [| [| p']]].
      * rewrite (resolve_far_boundpos_None W 0 ka 3 bp (0, 0) ltac:(assumption) eq_refl) in Hres.
        injection Hres as Hres. subst x. exact Hl.
      * assert (Hfar1 : far_endpoint idx_agent W (ka, 1) = None).
        { apply far_endpoint_None_of_not_used. exact Hnotused. }
        rewrite (resolve_step_partner W 0 ka 3 bp (0, 1) (ka, 1) 0 ltac:(assumption) eq_refl
                   (proj1 (wire_partner_of_ia_ia 0 ka))) in Hres.
        rewrite (resolve_None_of_far_None idx_agent idx_arity W 0 ka rule_ia_ia 3 (ka, 1) Hfar1) in Hres.
        discriminate Hres.
      * destruct Hbp as [Hbp | Hbp]; subst bp.
        -- unfold far_endpoint in Hfar.
           pose proof (far_endpoint_in_Some_distinct idx_agent (nt_links W) (0, 2) (0, 2)
                         (wf_ends Hwf) Hfar) as Hd. congruence.
        -- destruct Hl as [l [Hin [He Hf]]].
           assert (Heq : (0, 2) = outa).
           { apply (far_endpoint_other W Hwf l l3 (ka, 2) (0, 2) outa Hin Hin3 He Hf Hl3 Houta3).
             - intro Hc. injection Hc as Hc. lia.
             - intro Hc. apply HoutaKa. rewrite Hc. reflexivity. }
           exfalso. apply Houta0. rewrite <- Heq. reflexivity.
      * unfold far_endpoint in Hfar.
        destruct Hl as [l [Hin [He Hf]]]. destruct l as [[a1 p1] [a2 p2]].
        destruct (wf_links Hwf a1 a2 p1 p2 Hin) as [_ [_ Hle]].
        simpl in Hf. destruct Hf as [Hf | Hf]; injection Hf as Ha Hp; subst a1 p1 || subst a2 p2.
        -- pose proof (wf_links Hwf 0 a2 (S (S (S p'))) p2 Hin) as [Hha1 [Hha2 Hle']].
           unfold has_agent in Hha2.
           destruct (agent_label idx_agent W a2) as [lb | ] eqn:Eb.
           ++ pose proof (Hle IA lb Hlab0 eq_refl) as [H1 _]. simpl in H1. lia.
           ++ exfalso. apply Hha2. reflexivity.
        -- pose proof (wf_links Hwf a1 0 p1 (S (S (S p'))) Hin) as [Hha1 [Hha2 Hle']].
           destruct (agent_label idx_agent W a1) as [la | ] eqn:Ea.
           ++ pose proof (Hle la IA eq_refl Hlab0) as [_ H2b]. simpl in H2b. lia.
           ++ exfalso. apply Hha1. exact Ea.
    + destruct (Nat.eq_dec a ka) as [-> | Haka].
      * destruct p as [| [| [| p']]].
        -- rewrite (resolve_far_boundpos_None W 0 ka 3 bp (ka, 0) ltac:(assumption)
                 ltac:(unfold bound_pos_of; rewrite (proj2 (Nat.eqb_neq ka 0) Ha0);
                      rewrite (Nat.eqb_refl ka); reflexivity)) in Hres.
           injection Hres as Hres. subst x. exact Hl.
        -- destruct Hl as [l [Hin [He Hf]]]. exfalso. apply Hnotused.
           exists l. auto.
        -- destruct Hbp as [Hbp | Hbp]; subst bp.
           ++ destruct Hl as [l [Hin [He Hf]]].
              assert (Heq : (0, 2) = outa).
              { apply (far_endpoint_other W Hwf l l3 (ka, 2) (0, 2) outa Hin Hin3 Hf He Hl3 Houta3).
                - intro Hc. injection Hc as Hc. lia.
                - intro Hc. apply HoutaKa. rewrite Hc. reflexivity. }
              exfalso. apply Houta0. rewrite <- Heq. reflexivity.
           ++ unfold far_endpoint in Hfar.
              pose proof (far_endpoint_in_Some_distinct idx_agent (nt_links W) (ka, 2) (ka, 2)
                            (wf_ends Hwf) Hfar) as Hd. congruence.
        -- destruct Hl as [l [Hin [He Hf]]]. destruct l as [[a1 p1] [a2 p2]].
           destruct (wf_links Hwf a1 a2 p1 p2 Hin) as [Hha1 [Hha2 Hle]].
           simpl in Hf. destruct Hf as [Hf | Hf]; injection Hf as Ha Hp; subst a1 p1 || subst a2 p2.
           ++ destruct (agent_label idx_agent W a2) as [lb | ] eqn:Eb.
              ** pose proof (Hle IA lb Hlabka eq_refl) as [H1 _]. simpl in H1. lia.
              ** exfalso. unfold has_agent in Hha2. exact (Hha2 Eb).
           ++ destruct (agent_label idx_agent W a1) as [la | ] eqn:Ea.
              ** pose proof (Hle la IA eq_refl Hlabka) as [_ H2b]. simpl in H2b. lia.
              ** exfalso. unfold has_agent in Hha1. exact (Hha1 Ea).
      * rewrite (resolve_far_boundpos_None W 0 ka 3 bp (a, p) ltac:(assumption)
                 ltac:(unfold bound_pos_of; rewrite (proj2 (Nat.eqb_neq a 0) Ha0);
                      rewrite (proj2 (Nat.eqb_neq a ka) Haka); reflexivity)) in Hres.
        injection Hres as Hres. subst x. exact Hl.
  - rewrite (resolve_None_of_far_None idx_agent idx_arity W 0 ka rule_ia_ia 4 bp Hfar) in Hres.
    discriminate Hres.
Qed.

(** Every link in a well-formed net has a second end, distinct from
    the first. *)
Lemma link_other_end : forall (W : Net idx_agent) (l : port_ref * port_ref) (p : port_ref),
  well_formed idx_agent idx_arity W -> In l (nt_links W) -> link_end l p ->
  exists q, link_end l q /\ q <> p.
Proof.
  intros W [p1 p2] p Hwf Hin Hend.
  pose proof (wf_ends Hwf (p1, p2) Hin) as Hne. simpl in Hne.
  unfold link_end in Hend. simpl in Hend.
  destruct Hend as [Hend | Hend]; subst p.
  - exists p2. split; [right; reflexivity | intro Hc; apply Hne; symmetry; exact Hc].
  - exists p1. split; [left; reflexivity | intro Hc; apply Hne; exact Hc].
Qed.

(** A port incident to a link of a well-formed net has a label and
    respects its arity. *)
Lemma link_port_label_bound : forall (W : Net idx_agent)
  (Hwf : well_formed idx_agent idx_arity W) (l : port_ref * port_ref) (q : port_ref),
  In l (nt_links W) -> link_end l q ->
  exists la, agent_label idx_agent W (fst q) = Some la /\ snd q <= idx_arity la.
Proof.
  intros W Hwf [[a1 p1] [a2 p2]] q Hin Hend.
  destruct (wf_links Hwf a1 a2 p1 p2 Hin) as [Hha1 [Hha2 Hle]].
  unfold link_end in Hend. simpl in Hend.
  destruct Hend as [Hend | Hend]; subst q; simpl.
  - destruct (agent_label idx_agent W a1) as [la | ] eqn:Ea.
    + exists la. split; [reflexivity |].
      destruct (agent_label idx_agent W a2) as [lb | ] eqn:Eb.
      * pose proof (Hle la lb eq_refl eq_refl) as [Ha _]. exact Ha.
      * exfalso. unfold has_agent in Hha2. apply Hha2. exact Eb.
    + exfalso. unfold has_agent in Hha1. apply Hha1. exact Ea.
  - destruct (agent_label idx_agent W a2) as [la | ] eqn:Ea.
    + exists la. split; [reflexivity |].
      destruct (agent_label idx_agent W a1) as [lb | ] eqn:Eb.
      * pose proof (Hle lb la eq_refl eq_refl) as [_ Ha]. exact Ha.
      * exfalso. unfold has_agent in Hha1. apply Hha1. exact Eb.
    + exfalso. unfold has_agent in Hha2. apply Hha2. exact Ea.
Qed.

(** Ports of an [IA] agent are at most 2. *)
Lemma link_port_le2 : forall (W : Net idx_agent)
  (Hwf : well_formed idx_agent idx_arity W) (l : port_ref * port_ref) (q : port_ref),
  In l (nt_links W) -> link_end l q -> agent_label idx_agent W (fst q) = Some IA ->
  snd q <= 2.
Proof.
  intros W Hwf l q Hin Hend Hlab.
  destruct (link_port_label_bound W Hwf l q Hin Hend) as [la [Ela Hb]].
  rewrite Hlab in Ela. injection Ela as Ela. subst la. simpl in Hb. exact Hb.
Qed.

(** A link to a non-bound port resolves to that port. *)
Lemma resolve_eq_of_link : forall (W : Net idx_agent)
  (Hwf : well_formed idx_agent idx_arity W) (b ka : nat) (l : port_ref * port_ref)
  (e q : port_ref),
  In l (nt_links W) -> link_end l e -> link_end l q -> e <> q ->
  fst q <> b -> fst q <> ka ->
  resolve_wire_endpoint_ho idx_agent idx_arity W b ka rule_ia_ia 4 e = Some q.
Proof.
  intros W Hwf b ka l e q Hin He Hq Heq Hqb Hqk.
  assert (Hfar : far_endpoint idx_agent W e = Some q).
  { apply (far_endpoint_unique W Hwf l e q Hin He Hq Heq). }
  assert (Hnb : bound_pos_of 2 2 b ka q = None).
  { destruct q as [a p]. unfold bound_pos_of.
    rewrite (proj2 (Nat.eqb_neq a b) Hqb).
    rewrite (proj2 (Nat.eqb_neq a ka) Hqk). reflexivity. }
  simpl. rewrite Hfar. unfold is_bound_port. rewrite Hnb. simpl. reflexivity.
Qed.

(** A link to a main port [(a, 0)] resolves to that port. *)
Lemma resolve_eq_of_link_port0 : forall (W : Net idx_agent)
  (Hwf : well_formed idx_agent idx_arity W) (b ka : nat) (l : port_ref * port_ref)
  (e : port_ref) (a : nat),
  In l (nt_links W) -> link_end l e -> link_end l (a, 0) -> e <> (a, 0) ->
  resolve_wire_endpoint_ho idx_agent idx_arity W b ka rule_ia_ia 4 e = Some (a, 0).
Proof.
  intros W Hwf b ka l e a Hin He Hq Heq.
  assert (Hfar : far_endpoint idx_agent W e = Some (a, 0)).
  { apply (far_endpoint_unique W Hwf l e (a, 0) Hin He Hq Heq). }
  assert (Hnb : bound_pos_of 2 2 b ka (a, 0) = None).
  { unfold bound_pos_of. destruct (Nat.eqb a b); destruct (Nat.eqb a ka); reflexivity. }
  simpl. rewrite Hfar. unfold is_bound_port. rewrite Hnb. simpl. reflexivity.
Qed.

(** The wire-1 link materializes whenever both resolves succeed. *)
Lemma splice_wire_link_gen : forall (W : Net idx_agent) (b ka : nat) (r1 r2 : port_ref),
  resolve_wire_endpoint_ho idx_agent idx_arity W b ka rule_ia_ia 4 (b, 2) = Some r1 ->
  resolve_wire_endpoint_ho idx_agent idx_arity W b ka rule_ia_ia 4 (ka, 2) = Some r2 ->
  In (mk_link r1 r2) (nt_links (raw_splice idx_agent idx_arity W b ka rule_ia_ia)).
Proof.
  intros W b ka r1 r2 Hres1 Hres2.
  unfold raw_splice, splice_links.
  apply in_or_app. right. apply in_or_app. right.
  apply In_In_remove_dup_links.
  apply in_flat_map. exists (EpBound 1, EpBound 3). split.
  - simpl. right. left. reflexivity.
  - assert (Hwl : wire_link idx_agent idx_arity W b ka rule_ia_ia (EpBound 1, EpBound 3) =
      match resolve_wire_endpoint_ho idx_agent idx_arity W b ka rule_ia_ia 4 (b, 2),
            resolve_wire_endpoint_ho idx_agent idx_arity W b ka rule_ia_ia 4 (ka, 2)
      with | Some qi, Some qj => Some (mk_link qi qj) | _, _ => None end)
      by reflexivity.
    rewrite Hwl, Hres1, Hres2. left. reflexivity.
Qed.

(** Every link of the splice is either a surviving link of [W] or a
    wire link. *)
Lemma splice_link_cases : forall (W : Net idx_agent) (b ka : nat) (m : port_ref * port_ref),
  In m (nt_links (raw_splice idx_agent idx_arity W b ka rule_ia_ia)) ->
  (exists l0, In l0 (nt_links W) /\ m = mk_link (fst l0) (snd l0) /\
    is_main_main_link b ka l0 = false /\
    link_incident_wire_bound idx_agent idx_arity b ka rule_ia_ia l0 = false) \/
  In m (wire_links idx_agent idx_arity W b ka rule_ia_ia).
Proof.
  intros W b ka m Hin.
  change (nt_links (raw_splice idx_agent idx_arity W b ka rule_ia_ia))
    with (splice_links idx_agent idx_arity W b ka rule_ia_ia).
  apply in_app_or in Hin. destruct Hin as [Hin | Hin].
  - apply in_map_iff in Hin. destruct Hin as [l0 [Hm Hfilt]].
    apply filter_In in Hfilt. destruct Hfilt as [HinW Hpred].
    unfold rewire_link in Hm.
    rewrite (rewire_endpoint_ia_ia W b ka (fst l0)) in Hm.
    rewrite (rewire_endpoint_ia_ia W b ka (snd l0)) in Hm.
    symmetry in Hm. simpl in Hm.
    left. exists l0. split; [exact HinW | split; [exact Hm |]].
    apply Bool.andb_true_iff in Hpred. destruct Hpred as [H1 H2].
    apply Bool.negb_true_iff in H1. apply Bool.negb_true_iff in H2.
    split; assumption.
  - apply in_app_or in Hin. destruct Hin as [Hin | Hin].
    + cbn [nt_links ru_rhs rule_ia_ia] in Hin. simpl in Hin. contradiction.
    + right. exact Hin.
Qed.

Lemma wire_bound_pos_01 : forall ka : nat, 1 <= ka ->
  is_wire_bound_pos idx_agent idx_arity 0 ka rule_ia_ia (0, 1) = true.
Proof. intros ka Hka. unfold is_wire_bound_pos, bound_pos_of.
  rewrite (Nat.eqb_refl 0). reflexivity. Qed.

Lemma wire_bound_pos_02 : forall ka : nat, 1 <= ka ->
  is_wire_bound_pos idx_agent idx_arity 0 ka rule_ia_ia (0, 2) = true.
Proof. intros ka Hka. unfold is_wire_bound_pos, bound_pos_of.
  rewrite (Nat.eqb_refl 0). reflexivity. Qed.

Lemma wire_bound_pos_ka1 : forall ka : nat, 1 <= ka ->
  is_wire_bound_pos idx_agent idx_arity 0 ka rule_ia_ia (ka, 1) = true.
Proof. intros ka Hka. unfold is_wire_bound_pos, bound_pos_of.
  rewrite (proj2 (Nat.eqb_neq ka 0) ltac:(lia)). rewrite (Nat.eqb_refl ka). reflexivity. Qed.

Lemma wire_bound_pos_ka2 : forall ka : nat, 1 <= ka ->
  is_wire_bound_pos idx_agent idx_arity 0 ka rule_ia_ia (ka, 2) = true.
Proof. intros ka Hka. unfold is_wire_bound_pos, bound_pos_of.
  rewrite (proj2 (Nat.eqb_neq ka 0) ltac:(lia)). rewrite (Nat.eqb_refl ka). reflexivity. Qed.

Lemma port_used_of_existsb : forall (W : Net idx_agent) (pr : port_ref),
  existsb (fun l => (Net.port_ref_eqb (fst l) pr || Net.port_ref_eqb (snd l) pr)%bool) (nt_links W) = true ->
  port_used idx_agent W pr.
Proof.
  intros W pr E. apply existsb_exists in E. destruct E as [l [Hin Hb]].
  apply Bool.orb_true_iff in Hb. destruct Hb as [Hb | Hb].
  - apply Net.port_ref_eqb_spec in Hb. exists l. split; [exact Hin | left; exact Hb].
  - apply Net.port_ref_eqb_spec in Hb. exists l. split; [exact Hin | right; exact Hb].
Qed.

Lemma not_port_used_of_existsb_false : forall (W : Net idx_agent) (pr : port_ref),
  existsb (fun l => (Net.port_ref_eqb (fst l) pr || Net.port_ref_eqb (snd l) pr)%bool) (nt_links W) = false ->
  ~ port_used idx_agent W pr.
Proof.
  intros W pr E [l [Hin Hend]].
  assert (Htrue : existsb (fun l => (Net.port_ref_eqb (fst l) pr || Net.port_ref_eqb (snd l) pr)%bool) (nt_links W) = true).
  { apply existsb_exists. exists l. split; [exact Hin |].
    unfold link_end in Hend. simpl in Hend.
    destruct Hend as [Hend | Hend]; subst pr; simpl.
    - apply Bool.orb_true_iff. left. apply (proj2 (Net.port_ref_eqb_spec _ _)). reflexivity.
    - apply Bool.orb_true_iff. right. apply (proj2 (Net.port_ref_eqb_spec _ _)). reflexivity. }
  rewrite E in Htrue. discriminate Htrue.
Qed.

(** A port whose only [W]-link partner is a bound port cannot be
    reached by a surviving splice link. *)
Lemma splice_link_not_surviving_of_bound_other : forall (W : Net idx_agent)
  (Hwf : well_formed idx_agent idx_arity W) (ka : nat) (q : port_ref)
  (lref : port_ref * port_ref) (other : port_ref),
  1 <= ka -> fst q <> 0 -> fst q <> ka ->
  In lref (nt_links W) -> link_end lref q -> link_end lref other ->
  other = (0, 1) \/ other = (ka, 2) ->
  forall m, In m (nt_links (raw_splice idx_agent idx_arity W 0 ka rule_ia_ia)) ->
  link_end m q -> In m (wire_links idx_agent idx_arity W 0 ka rule_ia_ia).
Proof.
  intros W Hwf ka q lref other Hka Hq0 Hqka Hinref Hq Hother Hother_eq m Hm Hend.
  destruct (splice_link_cases W 0 ka m Hm) as [[l0 [Hin0 [Hm0 [Hmm0 Hwb0]]]] | Hwire].
  - destruct l0 as [[a1 p1] [a2 p2]]. simpl in Hm0. subst m.
    destruct (mk_link_end_cases (a1, p1) (a2, p2) q Hend) as [Hend' | Hend']; subst q; simpl in Hq0, Hqka.
    + assert (Heq : (a2, p2) = other).
      { apply (far_endpoint_other W Hwf ((a1, p1), (a2, p2)) lref (a1, p1) (a2, p2) other
          Hin0 Hinref).
        - left. reflexivity.
        - right. reflexivity.
        - exact Hq.
        - exact Hother.
        - intro Hc. pose proof (wf_ends Hwf ((a1, p1), (a2, p2)) Hin0) as Hne. simpl in Hne. apply Hne. symmetry. exact Hc.
        - intro Hc. destruct Hother_eq as [-> | ->]; simpl in Hc; injection Hc as Hc1 _; lia. }
      unfold link_incident_wire_bound in Hwb0.
      destruct Hother_eq as [Hoth | Hoth]; rewrite Heq in Hwb0; rewrite Hoth in Hwb0; simpl in Hwb0.
      * rewrite (wire_bound_pos_01 ka Hka) in Hwb0.
        simpl in Hwb0. destruct (is_wire_bound_pos idx_agent idx_arity 0 ka rule_ia_ia (a1, p1)); discriminate Hwb0.
      * rewrite (wire_bound_pos_ka2 ka Hka) in Hwb0.
        simpl in Hwb0. destruct (is_wire_bound_pos idx_agent idx_arity 0 ka rule_ia_ia (a1, p1)); discriminate Hwb0.
    + assert (Heq : (a1, p1) = other).
      { apply (far_endpoint_other W Hwf ((a1, p1), (a2, p2)) lref (a2, p2) (a1, p1) other
          Hin0 Hinref).
        - right. reflexivity.
        - left. reflexivity.
        - exact Hq.
        - exact Hother.
        - intro Hc. pose proof (wf_ends Hwf ((a1, p1), (a2, p2)) Hin0) as Hne. simpl in Hne. apply Hne. exact Hc.
        - intro Hc. destruct Hother_eq as [-> | ->]; simpl in Hc; injection Hc as Hc1 _; lia. }
      unfold link_incident_wire_bound in Hwb0.
      destruct Hother_eq as [Hoth | Hoth]; rewrite Heq in Hwb0; rewrite Hoth in Hwb0; simpl in Hwb0.
      * discriminate Hwb0.
      * rewrite (wire_bound_pos_ka2 ka Hka) in Hwb0.
        destruct (is_wire_bound_pos idx_agent idx_arity 0 ka rule_ia_ia (a2, p2)); discriminate Hwb0.
  - exact Hwire.
Qed.

(* The splice of a beta redex (binder 0 against the application agent [ka])
   has exactly one free port: the body output rewired through the binder,
   i.e. [arg_out] when the body output was [(0, 2)], and [outb] otherwise.
   The hypotheses are the four links of the un-spliced net that touch the
   two reacting agents and the uniqueness of the free port [(ka, 1)] of the
   original net; the well-formedness of the splice is assumed (it follows
   from [raw_splice_wf] at the call site). *)
Lemma splice_interface_entry :
  forall (W : Net idx_agent) (Hwf : well_formed idx_agent idx_arity W)
         (ka : nat) (outb outa : port_ref),
    1 <= ka ->
    (fst outb <> 0 \/ outb = (0, 2)) -> fst outb <> ka -> fst outa <> 0 -> fst outa <> ka ->
    (exists l, In l (nt_links W) /\ link_end l (0, 1) /\ link_end l outb) ->
    (exists l, In l (nt_links W) /\ link_end l (0, 2)) ->
    (exists l, In l (nt_links W) /\ link_end l (ka, 2) /\ link_end l outa) ->
    (exists l, In l (nt_links W) /\ link_end l (0, 0) /\ link_end l (ka, 0)) ->
    ~ port_used idx_agent W (ka, 1) ->
    agent_label idx_agent W 0 = Some IA ->
    agent_label idx_agent W ka = Some IA ->
    (forall q, is_free idx_agent idx_arity W q -> q = (ka, 1)) ->
    well_formed idx_agent idx_arity (raw_splice idx_agent idx_arity W 0 ka rule_ia_ia) ->
    interface idx_agent idx_arity (raw_splice idx_agent idx_arity W 0 ka rule_ia_ia) =
    binder_rewire 0 outa outb :: nil.
Proof.
  intros W Hwf ka outb outa Hka Houtb0 Houtbka Houta0 HoutaKa
    [l1 [Hin1 [Hl1 Houtb1]]] [l2 [Hin2 H2]] [l3 [Hin3 [Hl3 Houta3]]] [l4 [Hin4 [Hl4 Hka4]]]
    Hnotused Hlab0 Hlabka HfreeW Hwfsp.
  assert (Hfar1 : far_endpoint idx_agent W (ka, 1) = None).
  { apply far_endpoint_None_of_not_used.
    exact Hnotused. }
  assert (Hentry_free : is_free idx_agent idx_arity
              (raw_splice idx_agent idx_arity W 0 ka rule_ia_ia)
              (binder_rewire 0 outa outb)).
  { destruct (Net.port_ref_eqb outb (0, 2)) as [Eeq | Eeq] eqn:Eeqd.
    - apply (proj1 (Net.port_ref_eqb_spec outb (0, 2))) in Eeqd.
      subst outb.
      unfold binder_rewire.
      rewrite (proj2 (Net.port_ref_eqb_spec (0, 2) (0, 2)) eq_refl).
      destruct (link_port_label_bound W Hwf l3 outa Hin3 Houta3) as [la [Ela Hb]].
      exists la.
      split; [| split].
      + apply (splice_agent_label W Hwf 0 ka (fst outa) la).
        * apply (agent_label_Some_In idx_agent W (fst outa) la Ela).
        * exact Houta0.
        * exact HoutaKa.
      + exact Hb.
      + unfold port_used.
        intros [m [Hm Hend]].
        assert (Hwire : In m (wire_links idx_agent idx_arity W 0 ka rule_ia_ia)).
        { apply (splice_link_not_surviving_of_bound_other W Hwf ka outa l3 (ka, 2)
              Hka Houta0 HoutaKa Hin3 Houta3 Hl3 (or_intror eq_refl) m Hm Hend). }
        destruct (wire_links_mem_ia_ia W 0 ka Hfar1 m Hwire) as [r1 [r2 [Hm' [Hr1 Hr2]]]].
        subst m.
        pose proof (resolve_b2_None_of_outb W Hwf ka ltac:(exists l1; split; [exact Hin1 | split; [exact Hl1 | exact Houtb1]]) Hnotused) as Hnone.
        rewrite Hnone in Hr1.
        discriminate Hr1.
    - assert (Houtb0' : fst outb <> 0).
      { destruct Houtb0 as [Hne | Heq].
        - exact Hne.
        - rewrite Heq in Eeqd. discriminate Eeqd. }
      clear Houtb0. rename Houtb0' into Houtb0.
      unfold binder_rewire.
      rewrite Eeqd.
      destruct (link_port_label_bound W Hwf l1 outb Hin1 Houtb1) as [la [Ela Hb]].
      exists la.
      split; [| split].
      + apply (splice_agent_label W Hwf 0 ka (fst outb) la).
        * apply (agent_label_Some_In idx_agent W (fst outb) la Ela).
        * exact Houtb0.
        * exact Houtbka.
      + exact Hb.
      + unfold port_used.
        intros [m [Hm Hend]].
        assert (Hwire : In m (wire_links idx_agent idx_arity W 0 ka rule_ia_ia)).
        { apply (splice_link_not_surviving_of_bound_other W Hwf ka outb l1 (0, 1)
              Hka Houtb0 Houtbka Hin1 Houtb1 Hl1 (or_introl eq_refl) m Hm Hend). }
        destruct (wire_links_mem_ia_ia W 0 ka Hfar1 m Hwire) as [r1 [r2 [Hm' [Hr1 Hr2]]]].
        subst m.
        destruct (mk_link_end_cases r1 r2 outb Hend) as [Hend' | Hend']; subst outb.
        * destruct (resolve_char W Hwf ka r1 outa (0, 2) r1 Hka (or_introl eq_refl)
              Houtb0 Houtbka Houta0 HoutaKa
              ltac:(exists l1; split; [exact Hin1 | split; [exact Hl1 | exact Houtb1]])
              ltac:(exists l2; split; [exact Hin2 | exact H2])
              ltac:(exists l3; split; [exact Hin3 | split; [exact Hl3 | exact Houta3]])
              ltac:(exists l4; split; [exact Hin4 | split; [exact Hl4 | exact Hka4]])
              Hnotused Hlab0 Hlabka Hr1) as [ls [Hins [Hls Hlsr]]].
          assert (Heq : (0, 2) = (0, 1)).
          { { apply (far_endpoint_other W Hwf ls l1 r1 (0, 2) (0, 1) Hins Hin1 Hlsr Hls Houtb1 Hl1).
              - intro Hc.
                simpl in Hc.
                destruct r1 as [a p].
                injection Hc as Hc1 _.
                simpl in Houtb0.
                lia.
              - intro Hc.
                destruct r1 as [a p].
                injection Hc as Hc1 _.
                simpl in Houtb0.
                lia. } }
          discriminate Heq.
        * destruct (resolve_char W Hwf ka r2 outa (ka, 2) r2 Hka (or_intror eq_refl)
              Houtb0 Houtbka Houta0 HoutaKa
              ltac:(exists l1; split; [exact Hin1 | split; [exact Hl1 | exact Houtb1]])
              ltac:(exists l2; split; [exact Hin2 | exact H2])
              ltac:(exists l3; split; [exact Hin3 | split; [exact Hl3 | exact Houta3]])
              ltac:(exists l4; split; [exact Hin4 | split; [exact Hl4 | exact Hka4]])
              Hnotused Hlab0 Hlabka Hr2) as [ls [Hins [Hls Hlsr]]].
          assert (Heq : (ka, 2) = (0, 1)).
          { apply (far_endpoint_other W Hwf ls l1 r2 (ka, 2) (0, 1) Hins Hin1 Hlsr Hls Houtb1 Hl1).
            - intro Hc.
              destruct r2 as [a p].
              injection Hc as Hc1 _.
              simpl in Houtb0.
              simpl in Houtbka.
              lia.
            - intro Hc.
              destruct r2 as [a p].
              injection Hc as Hc1 _.
              simpl in Houtb0.
              lia. }
          injection Heq as Heq1 _.
          lia. }
  assert (Honly : forall pr, is_free idx_agent idx_arity
              (raw_splice idx_agent idx_arity W 0 ka rule_ia_ia) pr ->
              pr = binder_rewire 0 outa outb).
  { intros [a p] [la [Hlab [Hport HnotNsp]]].
    simpl in Hlab, Hport.
    destruct (Nat.eq_dec a 0) as [-> | Ha0].
    - rewrite (raw_splice_agent_label_None W 0 ka 0 (or_introl eq_refl)) in Hlab.
      discriminate Hlab.
    - destruct (Nat.eq_dec a ka) as [-> | Haka].
      + rewrite (raw_splice_agent_label_None W 0 ka ka (or_intror eq_refl)) in Hlab.
        discriminate Hlab.
      + assert (HInW : In (a, la) (nt_agents W)).
        { apply (raw_splice_agent_label_Some W 0 ka a la Hlab Ha0 Haka). }
        destruct (existsb (fun l => (Net.port_ref_eqb (fst l) (a, p) || Net.port_ref_eqb (snd l) (a, p))%bool)
                   (nt_links W)) as [Eb | Eb] eqn:Eb.
        * destruct (port_used_of_existsb W (a, p) Eb) as [l [Hin Hend]].
          destruct (link_other_end W l (a, p) Hwf Hin Hend) as [q [Hq Hqne]].
          destruct q as [qa qp].
          -- destruct (Nat.eq_dec qa 0) as [-> | Hqa0].
             ++ destruct qp as [| [| [| qp']]].
                ** assert (Heq : (a, p) = (ka, 0)).
                   { apply (far_endpoint_other W Hwf l l4 (0, 0) (a, p) (ka, 0) Hin Hin4 Hq Hend Hl4 Hka4).
                     - intro Hc. injection Hc as Hc1 _. lia.
                     - intro Hc. injection Hc as Hc1. lia. }
                   injection Heq as Heq1 _. lia.
                ** assert (Heq : (a, p) = outb).
                   { apply (far_endpoint_other W Hwf l l1 (0, 1) (a, p) outb Hin Hin1 Hq Hend Hl1 Houtb1).
                     - intro Hc. injection Hc as Hc1 _. lia.
                     - intro Hc. destruct Houtb0 as [Hne | Heq2].
                       + rewrite Hc in Hne. simpl in Hne. exact (Hne eq_refl).
                       + rewrite Hc in Heq2. discriminate Heq2. }
                   destruct (Net.port_ref_eqb outb (0, 2)) eqn:Eeqd.
                   { apply (proj1 (Net.port_ref_eqb_spec outb (0, 2))) in Eeqd.
                     destruct Houtb0 as [Hne | _].
                     - exfalso. rewrite Eeqd in Hne. simpl in Hne. exact (Hne eq_refl).
                     - subst outb. injection Eeqd as Heq1 _. lia. }
                   { unfold binder_rewire. rewrite Eeqd. exact Heq. }
                ** assert (Hwire : In (mk_link (a, p) outa)
                              (nt_links (raw_splice idx_agent idx_arity W 0 ka rule_ia_ia))).
                   { apply (splice_wire1_link W Hwf 0 ka (a, p) outa Ha0 Haka Houta0 HoutaKa).
                     - exists l. split; [exact Hin | split; [exact Hq | exact Hend]].
                     - exists l3. split; [exact Hin3 | split; [exact Hl3 | exact Houta3]]. }
                   exfalso. apply HnotNsp. exists (mk_link (a, p) outa).
                   split; [exact Hwire | exact (proj1 (mk_link_ends (a, p) outa))].
                ** exfalso. pose proof (link_port_le2 W Hwf l (0, S (S (S qp'))) Hin Hq Hlab0) as Hle. simpl in Hle. lia.
             ++ destruct (Nat.eq_dec qa ka) as [-> | Hqaka].
                ** destruct qp as [| [| [| qp']]].
                   --- assert (Heq : (a, p) = (0, 0)).
                       { apply (far_endpoint_other W Hwf l l4 (ka, 0) (a, p) (0, 0) Hin Hin4 Hq Hend Hka4 Hl4).
                         - intro Hc. injection Hc as Hc1 _. lia.
                         - intro Hc. injection Hc as Hc1. lia. }
                       injection Heq as Heq1 _. lia.
                   --- exfalso. apply Hnotused. exists l. split; [exact Hin | exact Hq].
                   --- destruct (link_other_end W l2 (0, 2) Hwf Hin2 H2) as [x0 [Hx0 Hx0ne]].
                       destruct x0 as [xa xp].
                       ++++ destruct (Nat.eq_dec xa 0) as [-> | Hxa0].
                            ***** destruct xp as [| [| [| xp']]].
                                   { exfalso.
                                     assert (Hres1 : resolve_wire_endpoint_ho idx_agent idx_arity W 0 ka rule_ia_ia 4 (0, 2) = Some (0, 0)).
                                     { apply (resolve_eq_of_link_port0 W Hwf 0 ka l2 (0, 2) 0 Hin2 H2 Hx0). discriminate. }
                                     assert (Hres2 : resolve_wire_endpoint_ho idx_agent idx_arity W 0 ka rule_ia_ia 4 (ka, 2) = Some (a, p)).
                                     { apply (resolve_eq_of_link W Hwf 0 ka l (ka, 2) (a, p) Hin Hq Hend).
                                       - intro Hc. injection Hc as Hc1 _. lia.
                                       - exact Ha0.
                                       - exact Haka. }
                                     pose proof (splice_wire_link_gen W 0 ka (0, 0) (a, p) Hres1 Hres2) as Hwire.
                                     apply HnotNsp. exists (mk_link (0, 0) (a, p)).
                                     split; [exact Hwire | exact (proj2 (mk_link_ends (0, 0) (a, p)))]. }
                                   { assert (Heq1 : (a, p) = outa).
                                     { apply (far_endpoint_other W Hwf l l3 (ka, 2) (a, p) outa Hin Hin3 Hq Hend Hl3 Houta3).
                                       - intro Hc. injection Hc as Hc1 _. lia.
                                       - intro Hc. rewrite Hc in HoutaKa. simpl in HoutaKa. lia. }
                                     assert (Heq2 : (0, 2) = outb).
                                     { apply (far_endpoint_other W Hwf l2 l1 (0, 1) (0, 2) outb Hin2 Hin1 Hx0 H2 Hl1 Houtb1).
                                       - discriminate.
                                       - intro Hc. destruct Houtb0 as [Hne | Heq2].
                        + rewrite Hc in Hne. simpl in Hne. exact (Hne eq_refl).
                        + rewrite Hc in Heq2. discriminate Heq2. }
                                     rewrite <- Heq2. unfold binder_rewire.
                                     rewrite (proj2 (Net.port_ref_eqb_spec (0, 2) (0, 2)) eq_refl). exact Heq1. }
                                   { exfalso. apply Hx0ne. reflexivity. }
                                   { exfalso. pose proof (link_port_le2 W Hwf l2 (0, S (S (S xp'))) Hin2 Hx0 Hlab0) as Hle. simpl in Hle. lia. }
                            ***** destruct (Nat.eq_dec xa ka) as [-> | Hxaka].
                                   { destruct xp as [| [| [| xp']]].
                                     { exfalso.
                                       assert (Hres1 : resolve_wire_endpoint_ho idx_agent idx_arity W 0 ka rule_ia_ia 4 (0, 2) = Some (ka, 0)).
                                       { apply (resolve_eq_of_link_port0 W Hwf 0 ka l2 (0, 2) ka Hin2 H2 Hx0). discriminate. }
                                       assert (Hres2 : resolve_wire_endpoint_ho idx_agent idx_arity W 0 ka rule_ia_ia 4 (ka, 2) = Some (a, p)).
                                       { apply (resolve_eq_of_link W Hwf 0 ka l (ka, 2) (a, p) Hin Hq Hend).
                                         - intro Hc. injection Hc as Hc1 _. lia.
                                         - exact Ha0.
                                         - exact Haka. }
                                       pose proof (splice_wire_link_gen W 0 ka (ka, 0) (a, p) Hres1 Hres2) as Hwire.
                                       apply HnotNsp. exists (mk_link (ka, 0) (a, p)).
                                       split; [exact Hwire | exact (proj2 (mk_link_ends (ka, 0) (a, p)))]. }
                                     { exfalso. apply Hnotused. exists l2. split; [exact Hin2 | exact Hx0]. }
                                     { assert (Heq : (a, p) = (0, 2)).
                                       { { apply (far_endpoint_other W Hwf l l2 (ka, 2) (a, p) (0, 2) Hin Hin2 Hq Hend Hx0 H2).
                                           - intro Hc. injection Hc as Hc1 _. lia.
                                           - intro Hc. injection Hc as Hc1. lia. } }
                                       injection Heq as Heq1 _. lia. }
                                     exfalso. pose proof (link_port_le2 W Hwf l2 (ka, S (S (S xp'))) Hin2 Hx0 Hlabka) as Hle. simpl in Hle. lia. }
                                   exfalso.
                                   assert (Hwire : In (mk_link (xa, xp) (a, p))
                                        (nt_links (raw_splice idx_agent idx_arity W 0 ka rule_ia_ia))).
                                   { apply (splice_wire1_link W Hwf 0 ka (xa, xp) (a, p) Hxa0 Hxaka Ha0 Haka).
                                     - exists l2. split; [exact Hin2 | split; [exact H2 | exact Hx0]].
                                     - exists l. split; [exact Hin | split; [exact Hq | exact Hend]]. }
                                   apply HnotNsp. exists (mk_link (xa, xp) (a, p)).
                                   split; [exact Hwire | exact (proj2 (mk_link_ends (xa, xp) (a, p)))].
                   --- exfalso. pose proof (link_port_le2 W Hwf l (ka, S (S (S qp'))) Hin Hq Hlabka) as Hle. simpl in Hle. lia.
                ** exfalso.
                   assert (Hmm : is_main_main_link 0 ka l = false).
                   { destruct l as [[a1 p1] [a2 p2]].
                     assert (He1 : (a1, p1) = (a, p) \/ (a1, p1) = (qa, qp)).
                     { destruct Hend as [Hend | Hend]; simpl in Hend.
                       - left. exact Hend.
                       - right. destruct Hq as [Hq | Hq]; simpl in Hq.
                         { exact Hq. }
                         { exfalso. apply Hqne. rewrite <- Hq. exact Hend. } }
                     assert (He2 : (a2, p2) = (a, p) \/ (a2, p2) = (qa, qp)).
                     { destruct Hend as [Hend | Hend]; simpl in Hend.
                       - right. destruct Hq as [Hq | Hq]; simpl in Hq.
                         + exfalso. apply Hqne. rewrite <- Hq. exact Hend.
                         + exact Hq.
                       - left. exact Hend. }
                     destruct He1 as [He1 | He1]; destruct He2 as [He2 | He2]; subst.
                     - rewrite He1, He2. apply (is_main_main_link_neq 0 ka (a, p) (a, p) Ha0 Haka Ha0 Haka).
                     - rewrite He1, He2. apply (is_main_main_link_neq 0 ka (a, p) (qa, qp) Ha0 Haka Hqa0 Hqaka).
                     - rewrite He1, He2. apply (is_main_main_link_neq 0 ka (qa, qp) (a, p) Hqa0 Hqaka Ha0 Haka).
                     - rewrite He1, He2. apply (is_main_main_link_neq 0 ka (qa, qp) (qa, qp) Hqa0 Hqaka Hqa0 Hqaka). }
                   assert (Hwb : link_incident_wire_bound idx_agent idx_arity 0 ka rule_ia_ia l = false).
                   { destruct l as [[a1 p1] [a2 p2]]. unfold link_incident_wire_bound. simpl.
                     assert (He1 : (a1, p1) = (a, p) \/ (a1, p1) = (qa, qp)).
                     { destruct Hend as [Hend | Hend]; simpl in Hend.
                       - left. exact Hend.
                       - right. destruct Hq as [Hq | Hq]; simpl in Hq.
                         + exact Hq.
                         + exfalso. apply Hqne. rewrite <- Hq. exact Hend. }
                     assert (He2 : (a2, p2) = (a, p) \/ (a2, p2) = (qa, qp)).
                     { destruct Hend as [Hend | Hend]; simpl in Hend.
                       - right. destruct Hq as [Hq | Hq]; simpl in Hq.
                         + exfalso. apply Hqne. rewrite <- Hq. exact Hend.
                         + exact Hq.
                       - left. exact Hend. }
                     destruct He1 as [He1 | He1]; destruct He2 as [He2 | He2]; rewrite He1, He2.
                     - rewrite (is_wire_bound_pos_neq 0 ka (a, p) Ha0 Haka). reflexivity.
                     - rewrite (is_wire_bound_pos_neq 0 ka (a, p) Ha0 Haka). rewrite (is_wire_bound_pos_neq 0 ka (qa, qp) Hqa0 Hqaka). reflexivity.
                     - rewrite (is_wire_bound_pos_neq 0 ka (qa, qp) Hqa0 Hqaka). rewrite (is_wire_bound_pos_neq 0 ka (a, p) Ha0 Haka). reflexivity.
                     - rewrite (is_wire_bound_pos_neq 0 ka (qa, qp) Hqa0 Hqaka). reflexivity. }
                   pose proof (splice_surviving_link W 0 ka l Hin Hmm Hwb) as Hsurv.
                   apply HnotNsp. exists (mk_link (fst l) (snd l)).
                   split; [exact Hsurv |].
                   destruct Hend as [Hend | Hend]; simpl in Hend; subst.
                   { left. rewrite <- Hend.
                     assert (Hcan : mk_link (fst l) (snd l) = l).
                     { symmetry. apply (wf_canonical Hwf l Hin). }
                     rewrite Hcan. reflexivity. }
                   { assert (Hcan : mk_link (fst l) (snd l) = l).
                     { symmetry. apply (wf_canonical Hwf l Hin). }
                     rewrite Hcan. right. exact Hend. }
        * exfalso.
          assert (HfreeW' : is_free idx_agent idx_arity W (a, p)).
          { unfold is_free.
            exists la. split; [| split].
            - apply (agent_label_In idx_agent idx_arity W Hwf a la HInW).
            - exact Hport.
            - intro Hused. destruct Hused as [m [Hm Hend]].
              apply (not_port_used_of_existsb_false W (a, p) Eb).
              exists m. split; [exact Hm | exact Hend]. }
          pose proof (HfreeW (a, p) HfreeW') as Heq.
          injection Heq as Heq1 _. lia. }
  set (Nsp := raw_splice idx_agent idx_arity W 0 ka rule_ia_ia).
  assert (Hin_entry : In (binder_rewire 0 outa outb) (interface idx_agent idx_arity Nsp)).
  { apply (free_in_interface idx_agent idx_arity Nsp Hwfsp). exact Hentry_free. }
  assert (Hnd : NoDup (interface idx_agent idx_arity Nsp)).
  { apply (interface_nodup idx_agent idx_arity Nsp Hwfsp). }
  destruct (interface idx_agent idx_arity Nsp) as [| x xs] eqn:Hif.
  - simpl in Hin_entry. destruct Hin_entry.
  - assert (Hx : x = binder_rewire 0 outa outb).
    { apply Honly. apply (interface_free idx_agent idx_arity Nsp Hwfsp x).
      rewrite Hif. left. reflexivity. }
    rewrite Hx.
    destruct xs as [| y ys].
    + reflexivity.
    + exfalso.
      assert (Hy : y = binder_rewire 0 outa outb).
      { apply Honly. apply (interface_free idx_agent idx_arity Nsp Hwfsp y).
        rewrite Hif. right. left. reflexivity. }
      inversion Hnd as [| ? ? Hnotin Hnd']; subst.
      apply Hnotin. left. reflexivity.
Qed.

Lemma idx_splice_subst_decode_aux (M N : lambda) (HM : idx_in_range M 1) (HN : idx_in_range N 0) :
  decode (raw_splice idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0
            (enc_k (encode_aux N (enc_ctx (encode_aux (Abs M) nil 0 0))
                      (enc_k (encode_aux (Abs M) nil 0 0)) 1)) rule_ia_ia) = subst N M.
Proof.
destruct (encode_aux (Abs M) nil 0 0) as [netf outf ctxf kf] eqn:Hf.
destruct (encode_aux N ctxf kf 1) as [neta outa ctxa ka] eqn:Ha.
assert (Hctxf_len : length ctxf = 0).
{ pose proof (idx_encode_aux_ctx_length (Abs M) nil 0 0) as Hlc. rewrite Hf in Hlc. exact Hlc. }
destruct ctxf as [|e ctxf']; [| simpl in Hctxf_len; discriminate Hctxf_len].
assert (HrangeApp : idx_in_range (App (Abs M) N) 0) by (simpl; split; [exact HM | exact HN]).
assert (Hwf : well_formed idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0))).
{ apply idx_encode_wf_closed. exact HrangeApp. }
assert (Hwfsp : well_formed idx_agent idx_arity
            (raw_splice idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka rule_ia_ia)).
{ assert (Hsp : well_formed idx_agent idx_arity
          (raw_splice idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0
             (enc_k (encode_aux N (enc_ctx (encode_aux (Abs M) nil 0 0))
                       (enc_k (encode_aux (Abs M) nil 0 0)) 1)) rule_ia_ia))
    by (apply idx_splice_wf_beta; assumption).
  rewrite Hf in Hsp. cbn [enc_ctx enc_k] in Hsp. rewrite Ha in Hsp. cbn [enc_k] in Hsp. exact Hsp. }
assert (Hkf1 : 1 <= kf).
{ pose proof (idx_encode_aux_agent_range (Abs M) nil 0 0 0 IA (abs_agent_0_in M)) as [_ H1].
  rewrite Hf in H1. cbn [enc_k] in H1. lia. }
assert (Hka_ge : kf <= ka).
{ pose proof (idx_enc_k_ge N nil kf 1) as Hge. rewrite Ha in Hge. cbn [enc_k] in Hge. exact Hge. }
assert (Hfreshf : idx_ctx_fresh nil kf).
{ intros pr Hin. simpl in Hin. destruct Hin. }
assert (Hnodupf : idx_ctx_nodup nil).
{ simpl. apply NoDup_nil. }
assert (HadN : ctx_adequate N nil).
{ intros i Hi. simpl in Hi. lia. }
assert (HokN : idx_net_ok idx_agent idx_arity neta nil (flat_ctx ctxa) outa kf ka).
{ pose proof (idx_encode_aux_net_ok N nil kf 1 Hfreshf Hnodupf HadN HN) as Hok.
  cbv zeta in Hok. cbn [enc_net enc_out enc_ctx enc_k] in Hok. rewrite Ha in Hok. cbn [enc_net enc_out enc_ctx enc_k] in Hok. exact Hok. }
assert (Houta_ge : kf <= fst outa).
{ pose proof (enc_out_fst_ge_nil N kf 1 Hfreshf Hnodupf HadN HN) as Hge. rewrite Ha in Hge. exact Hge. }
assert (Houta_lt : fst outa < ka).
{ pose proof (enc_out_fst_lt N nil kf 1 Hfreshf Hnodupf HadN HN) as Hlt. rewrite Ha in Hlt. cbn [enc_k] in Hlt. exact Hlt. }
assert (Houta0 : fst outa <> 0) by lia.
assert (HoutaKa : fst outa <> ka) by lia.
assert (Htop_link : exists l2, In l2 (nt_links (enc_net (encode_aux (App (Abs M) N) nil 0 0))) /\ link_end l2 (ka, 2) /\ link_end l2 outa).
{ pose proof (app_top_link (Abs M) N nil 0 0) as Htl0. rewrite Hf in Htl0. cbn [enc_ctx enc_k enc_out] in Htl0. rewrite Ha in Htl0. cbn [enc_k enc_out] in Htl0.
  exists (mk_link (ka, 2) outa). split; [exact Htl0 | split].
  - apply (proj1 (mk_link_ends (ka, 2) outa)).
  - apply (proj2 (mk_link_ends (ka, 2) outa)). }
destruct Htop_link as [ltop [Hltop [Hltop1 Hltop2]]].
assert (Hneta : neta = enc_net (encode_aux N nil kf 1)) by (rewrite Ha; reflexivity).
assert (Hext_a : idx_extends
             (raw_splice idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka rule_ia_ia)
             (enc_net (encode_aux N nil kf 1))).
{ apply (arg_extends_splice_nil (enc_net (encode_aux (App (Abs M) N) nil 0 0)) Hwf 0 ka N kf 1).
  - lia.
  - intros a lbl Hin. apply (enc_agents_subset_App_r (Abs M) N nil 0 0). rewrite Hf. cbn [enc_ctx enc_k]. exact Hin.
  - intros l Hin. apply (enc_links_subset_App_r (Abs M) N nil 0 0). rewrite Hf. cbn [enc_ctx enc_k]. exact Hin.
  - exact HN.
  - rewrite Ha. simpl. lia. }
assert (Harg : forall (pref' : list port_ref) (f' : nat),
           NoDup (pref' ++ nil) ->
           (forall r : port_ref, In r (pref' ++ nil) -> fst r < kf) ->
           (forall r : port_ref, In r (pref' ++ nil) ->
            forall l0 d1 d2 : Z,
            agent_label idx_agent
              (raw_splice idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka rule_ia_ia)
              (fst r) = Some (ID l0 d1 d2) -> False) ->
           length (nt_links (enc_net (encode_aux N nil kf 1))) + 0 <= f' ->
           decode_port_fuel f'
             (raw_splice idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka rule_ia_ia)
             outa (pref' ++ nil) = Some (lift_rec N 0 (length pref'))).
{ intros pref' f' Hnd Hfr Hnid Hf'.
  pose proof (idx_decode_lift N nil kf 1
                (raw_splice idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka rule_ia_ia)
                pref' nil 0 f' 0) as Hdec.
  rewrite Ha in Hdec. cbn [enc_out] in Hdec.
  replace (length pref' - 0) with (length pref') in Hdec by lia.
  apply Hdec.
  - exact Hwfsp.
  - rewrite <- Ha. exact Hext_a.
  - reflexivity.
  - lia.
  - exact Hnd.
  - exact Hfr.
  - exact Hnid.
  - intros i p Hin Hi. exfalso. lia.
  - intros i p Hin Hi. destruct i; simpl in Hin; destruct Hin.
  - exact Hfreshf.
  - exact Hnodupf.
  - exact HadN.
  - exact HN.
  - rewrite <- Ha. exact Hf'. }
destruct (length (occ_levels M 0 0)) as [|[|n]] eqn:Hlen.
- destruct (encode_aux M (nil :: nil) 1 0) as [netb outb ctxb kb] eqn:Hb.
  assert (Hfreshb : idx_ctx_fresh (nil :: nil) 1).
  { intros pr Hin. simpl in Hin. destruct Hin. }
  assert (Hnodupb : idx_ctx_nodup (nil :: nil)).
  { simpl. apply NoDup_nil. }
  assert (Hadb : ctx_adequate M (nil :: nil)).
  { intros i Hi. simpl in Hi. destruct i as [|i']; [|lia]. simpl. rewrite <- (occ_levels_length M 0 0). rewrite Hlen. simpl. lia. }
  assert (Hrangeb : idx_in_range M 1) by exact HM.
  assert (Hkf_eq : kf = S kb).
  { assert (Hk : enc_k (encode_aux (Abs M) nil 0 0) = S kb).
    { simpl (encode_aux (Abs M) nil 0 0). rewrite Hlen. cbv iota. rewrite Hb. reflexivity. }
    rewrite Hf in Hk. cbn [enc_k] in Hk. exact Hk. }
  assert (Houtb_ge : 1 <= fst outb).
  { pose proof (idx_encode_aux_net_ok M (nil :: nil) 1 0 Hfreshb Hnodupb Hadb Hrangeb) as Hokb.
    cbv zeta in Hokb. cbn [enc_net enc_out enc_ctx enc_k] in Hokb. rewrite Hb in Hokb. cbn [enc_net enc_out enc_ctx enc_k] in Hokb.
    destruct (proj1 (nok_out_valid idx_agent idx_arity netb (flat_ctx (nil :: nil)) (flat_ctx ctxb) outb 1 kb Hokb)) as [Hhas | Hin].
    - pose proof (nok_ids idx_agent idx_arity netb (flat_ctx (nil :: nil)) (flat_ctx ctxb) outb 1 kb Hokb (fst outb) Hhas) as [H1 _]. exact H1.
    - simpl in Hin. destruct Hin. }
  assert (Houtb_lt : fst outb < kb).
  { pose proof (enc_out_fst_lt M (nil :: nil) 1 0 Hfreshb Hnodupb Hadb Hrangeb) as Hlt. rewrite Hb in Hlt. exact Hlt. }
  assert (Hext_b : idx_splice_extends
               (raw_splice idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka rule_ia_ia)
               (enc_net (encode_aux M (nil :: nil) 1 0)) 0 ka outa).
  { apply (body_splice_extends (enc_net (encode_aux (App (Abs M) N) nil 0 0)) Hwf 0 ka Hwfsp
         M (nil :: nil) 1 0 outa).
    - lia.
    - intros a lbl Hin.
      apply (enc_agents_subset_App_l (Abs M) N nil 0 0 a lbl).
      apply (enc_agents_subset_Abs_body M nil 0 0 (nil :: nil) 1 (or_introl (conj Hlen (conj eq_refl eq_refl))) a lbl). exact Hin.
    - intros l Hin.
      apply (enc_links_subset_App_l (Abs M) N nil 0 0 l).
      apply (enc_links_subset_Abs_body M nil 0 0 (nil :: nil) 1 (or_introl (conj Hlen (conj eq_refl eq_refl))) l). exact Hin.
    - exact Hfreshb.
    - exact Hnodupb.
    - exact Hadb.
    - exact Hrangeb.
    - rewrite Hb. simpl. lia.
    - rewrite Hb. simpl. lia.
    - exact Houta0.
    - exact HoutaKa.
    - intros q Hq. simpl in Hq. destruct Hq.
    - exists ltop. split; [exact Hltop | split; [exact Hltop1 | exact Hltop2]]. }
  assert (HndL : NoDup (nt_links (enc_net (encode_aux M (nil :: nil) 1 0)) ++ nt_links (enc_net (encode_aux N nil kf 1)))).
  { apply NoDup_app.
    - apply (enc_links_nodup M (nil :: nil) 1 0 Hfreshb Hnodupb Hadb Hrangeb).
    - apply (enc_links_nodup N nil kf 1 Hfreshf Hnodupf HadN HN).
    - intros l Hl1 Hl2. destruct l as [[a1 p1] [a2 p2]].
      pose proof (enc_link_end_range M (nil :: nil) 1 0 Hfreshb Hnodupb Hadb Hrangeb ((a1, p1), (a2, p2)) (a1, p1) Hl1 (or_introl eq_refl)) as Hr1.
      rewrite Hb in Hr1. simpl in Hr1.
      pose proof (enc_link_end_ge_or_ctx N nil kf 1 Hfreshf Hnodupf HadN HN ((a1, p1), (a2, p2)) (a1, p1) Hl2 (or_introl eq_refl)) as Hg2.
      simpl in Hg2. destruct Hg2 as [Hg2 | Hg2]; [lia | simpl in Hg2; destruct Hg2]. }
  assert (Hsurv : forall l, In l (nt_links (enc_net (encode_aux M (nil :: nil) 1 0)) ++ nt_links (enc_net (encode_aux N nil kf 1))) ->
               In l (nt_links (enc_net (encode_aux (App (Abs M) N) nil 0 0)))
               /\ (forall e, link_end l e -> fst e <> 0 /\ fst e <> ka)).
  { intros l Hin. apply in_app_or in Hin. destruct Hin as [Hin | Hin].
    - split.
      + apply (enc_links_subset_App_l (Abs M) N nil 0 0). apply (enc_links_subset_Abs_body M nil 0 0 (nil :: nil) 1 (or_introl (conj Hlen (conj eq_refl eq_refl)))). exact Hin.
      + intros e Hend. split.
        * pose proof (enc_link_end_ge_or_ctx M (nil :: nil) 1 0 Hfreshb Hnodupb Hadb Hrangeb l e Hin Hend) as Hg. destruct Hg as [Hg | Hg]; [lia | simpl in Hg; destruct Hg].
        * pose proof (enc_link_end_range M (nil :: nil) 1 0 Hfreshb Hnodupb Hadb Hrangeb l e Hin Hend) as Hr. rewrite Hb in Hr. simpl in Hr. lia.
    - split.
      + apply (enc_links_subset_App_r (Abs M) N nil 0 0). rewrite Hf. cbn [enc_ctx enc_k]. exact Hin.
      + intros e Hend. split.
        * pose proof (enc_link_end_ge_or_ctx N nil kf 1 Hfreshf Hnodupf HadN HN l e Hin Hend) as Hg. destruct Hg as [Hg | Hg]; [lia | simpl in Hg; destruct Hg].
        * pose proof (enc_link_end_range N nil kf 1 Hfreshf Hnodupf HadN HN l e Hin Hend) as Hr. rewrite Ha in Hr. cbn [enc_k] in Hr. lia. }
  assert (Hfuel : length (nt_links (enc_net (encode_aux M (nil :: nil) 1 0)))
               + length (nt_links (enc_net (encode_aux N nil kf 1))) + 0 + 0 <=
               length (nt_links (raw_splice idx_agent idx_arity
                 (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka rule_ia_ia))).
  { pose proof (splice_links_length_le
           (enc_net (encode_aux (App (Abs M) N) nil 0 0)) Hwf 0 ka
           (nt_links (enc_net (encode_aux M (nil :: nil) 1 0)) ++ nt_links (enc_net (encode_aux N nil kf 1))) nil) as Hle.
    specialize (Hle HndL (NoDup_nil _) Hsurv (fun l Hl => match Hl with end) (fun l1 _ l2 Hl => match Hl with end)).
    rewrite length_app in Hle. replace (length (@nil (port_ref * port_ref))) with 0 in Hle by reflexivity. lia. }
  assert (Hdec2 : decode_port_fuel (length (nt_links (raw_splice idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka rule_ia_ia)))
            (raw_splice idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka rule_ia_ia)
            (binder_rewire 0 outa (enc_out (encode_aux M (nil :: nil) 1 0))) (nil ++ nil)
            = Some (subst_rec M N 0)).
  { apply (idx_decode_subst M N (nil :: nil) nil 1 kf 0 1 0
            (raw_splice idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka rule_ia_ia)
            0 ka outa nil nil
            (length (nt_links (raw_splice idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka rule_ia_ia))) 0 0).
    - exact Hwfsp.
    - exact Hext_b.
    - reflexivity.
    - simpl. reflexivity.
    - simpl. apply NoDup_nil.
    - intros r Hin. simpl in Hin. destruct Hin.
    - lia.
    - lia.
    - lia.
    - rewrite Hb. simpl. lia.
    - rewrite Hb. simpl. lia.
    - rewrite Ha. reflexivity.
    - intros i p Hin Hi. exfalso. lia.
    - intros i p Hin Heqi. destruct i as [|i']; [| discriminate Heqi].
      simpl in Hin. destruct Hin.
    - intros i p Hin Hi. destruct i as [|[|i']].
      + lia.
      + simpl in Hin. destruct Hin.
      + cbv [nth] in Hin. destruct Hin.
    - intros i p Hin Hne. destruct i as [|[|i']].
      + exfalso. apply Hne. reflexivity.
      + simpl in Hin. destruct Hin.
      + cbv [nth] in Hin. destruct Hin.
    - intros r Hin. simpl in Hin. destruct Hin.
    - exact Hfreshb.
    - exact Hnodupb.
    - exact Hadb.
    - exact Hrangeb.
    - intros i p Hin. destruct i; simpl in Hin; destruct Hin.
    - intros pr Hin. simpl in Hin. destruct Hin.
    - simpl. apply NoDup_nil.
    - exact HadN.
    - exact HN.
    - intros pref' f' Hnd Hfr Hnid Hf'. rewrite Ha. simpl. exact (Harg pref' f' Hnd Hfr Hnid Hf').
    - exact Hfuel. }
  rewrite Hb in Hdec2. cbn [enc_out] in Hdec2. change (nil ++ nil) with (@nil port_ref) in Hdec2.
  assert (Htmp : enc_net (encode_aux (Abs M) nil 0 0) = idx_add_link (idx_add_link (idx_add_agent (idx_add_agent netb kb IE) 0 IA) (mk_link (0, 1) outb)) (mk_link (0, 2) (kb, 0))).
  { simpl (encode_aux (Abs M) nil 0 0). rewrite Hlen. cbv iota. cbn [enc_net]. repeat f_equal; try (exact (f_equal enc_net Hb)); try (exact (f_equal enc_k Hb)); try (exact (f_equal enc_out Hb)). }
  rewrite Hf in Htmp. simpl in Htmp.
  assert (Habs_net : netf = idx_add_link (idx_add_link (idx_add_agent (idx_add_agent netb kb IE) 0 IA) (mk_link (0, 1) outb)) (mk_link (0, 2) (kb, 0))) by exact Htmp.
  assert (H01 : exists l, In l (nt_links (enc_net (encode_aux (App (Abs M) N) nil 0 0))) /\ link_end l (0, 1) /\ link_end l outb).
  { exists (mk_link (0, 1) outb). split; [| split].
    + apply (enc_links_subset_App_l (Abs M) N nil 0 0). rewrite Hf. simpl. rewrite Habs_net. simpl. right. left. reflexivity.
    + apply (proj1 (mk_link_ends (0, 1) outb)).
    + apply (proj2 (mk_link_ends (0, 1) outb)). }
  assert (H02 : exists l, In l (nt_links (enc_net (encode_aux (App (Abs M) N) nil 0 0))) /\ link_end l (0, 2)).
  { exists (mk_link (0, 2) (kb, 0)). split; [| apply (proj1 (mk_link_ends (0, 2) (kb, 0)))].
    apply (enc_links_subset_App_l (Abs M) N nil 0 0). rewrite Hf. simpl. rewrite Habs_net. simpl. left. reflexivity. }
  assert (Hka2 : exists l, In l (nt_links (enc_net (encode_aux (App (Abs M) N) nil 0 0))) /\ link_end l (ka, 2) /\ link_end l outa).
  { exists ltop. split; [exact Hltop | split; [exact Hltop1 | exact Hltop2]]. }
  assert (Htl : tl ctxb = nil).
  { pose proof (idx_encode_aux_ctx_length M (nil :: nil) 1 0) as Hlc. rewrite Hb in Hlc. simpl in Hlc.
    destruct ctxb as [|e ctxb']; [simpl in Hlc; discriminate Hlc | simpl].
    destruct ctxb' as [|e' ctxb'']; [reflexivity | simpl in Hlc; discriminate Hlc]. }
  assert (Hlab0 : agent_label idx_agent (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 = Some IA).
  { apply (agent_label_In idx_agent idx_arity _ Hwf 0 IA).
    apply (enc_agents_subset_App_l (Abs M) N nil 0 0). rewrite Hf. simpl. rewrite Habs_net. simpl. left. reflexivity. }
  assert (Htop_agent : forall (f a : lambda) (ctx : list (list port_ref)) (k lvl : nat),
    In (enc_k (encode_aux a (enc_ctx (encode_aux f ctx k lvl)) (enc_k (encode_aux f ctx k lvl)) (S lvl)), IA)
    (nt_agents (enc_net (encode_aux (App f a) ctx k lvl)))).
  { intros f a ctx k lvl. cbn [enc_net encode_aux]. simpl. left. reflexivity. }
  assert (Hagka : In (ka, IA) (nt_agents (enc_net (encode_aux (App (Abs M) N) nil 0 0)))).
  { pose proof (Htop_agent (Abs M) N nil 0 0) as Ht. rewrite Hf in Ht. cbn [enc_ctx enc_k] in Ht. rewrite Ha in Ht. cbn [enc_k] in Ht. exact Ht. }
  assert (Hlabka : agent_label idx_agent (enc_net (encode_aux (App (Abs M) N) nil 0 0)) ka = Some IA).
  { apply (agent_label_In idx_agent idx_arity _ Hwf ka IA). exact Hagka. }
  assert (Houtf : outf = (0, 0)).
  { pose proof (enc_out_Abs M nil 0 0) as Ho. rewrite Hf in Ho. exact Ho. }
  assert (Htop_link0 : forall (f a : lambda) (ctx : list (list port_ref)) (k lvl : nat),
    In (mk_link (enc_k (encode_aux a (enc_ctx (encode_aux f ctx k lvl)) (enc_k (encode_aux f ctx k lvl)) (S lvl)), 0)
             (enc_out (encode_aux f ctx k lvl)))
    (nt_links (enc_net (encode_aux (App f a) ctx k lvl)))).
  { intros f a ctx k lvl. cbn [enc_net encode_aux]. simpl. right. left. reflexivity. }
  assert (H00 : exists l, In l (nt_links (enc_net (encode_aux (App (Abs M) N) nil 0 0))) /\ link_end l (0, 0) /\ link_end l (ka, 0)).
  { pose proof (Htop_link0 (Abs M) N nil 0 0) as Ht. rewrite Hf in Ht. cbn [enc_ctx enc_k enc_out] in Ht. rewrite Ha in Ht. cbn [enc_k enc_out] in Ht.
    exists (mk_link (ka, 0) outf). split; [exact Ht | split].
    - rewrite Houtf. apply (proj2 (mk_link_ends (ka, 0) (0, 0))).
    - apply (proj1 (mk_link_ends (ka, 0) outf)). }
  assert (HoutApp : enc_out (encode_aux (App (Abs M) N) nil 0 0) = (ka, 1)).
  { rewrite enc_out_App. rewrite Hf. cbn [enc_ctx enc_k]. rewrite Ha. reflexivity. }
  assert (Hif : interface idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) = (ka, 1) :: nil).
  { pose proof (idx_encode_interface_singleton (App (Abs M) N) (conj HM HN)) as Hsi.
    unfold encode in Hsi. rewrite HoutApp in Hsi. exact Hsi. }
  assert (Hnotused : ~ port_used idx_agent (enc_net (encode_aux (App (Abs M) N) nil 0 0)) (ka, 1)).
  { assert (Hin : In (ka, 1) (interface idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)))) by (rewrite Hif; left; reflexivity).
    destruct (interface_free idx_agent idx_arity _ Hwf (ka, 1) Hin) as [la [_ [_ Hnu]]]. exact Hnu. }
  assert (Honly : forall q, is_free idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) q -> q = (ka, 1)).
  { intros q Hfree. pose proof (free_in_interface idx_agent idx_arity _ Hwf q Hfree) as Hin.
    rewrite Hif in Hin. destruct Hin as [Heq | Hin]; [symmetry; exact Heq | destruct Hin]. }
  assert (Hiface : interface idx_agent idx_arity (raw_splice idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka rule_ia_ia) = binder_rewire 0 outa outb :: nil).
  { apply (splice_interface_entry (enc_net (encode_aux (App (Abs M) N) nil 0 0)) Hwf ka outb outa).
    - lia.
    - left. lia.
    - lia.
    - exact Houta0.
    - exact HoutaKa.
    - exact H01.
    - exact H02.
    - exact Hka2.
    - exact H00.
    - exact Hnotused.
    - exact Hlab0.
    - exact Hlabka.
    - exact Honly.
    - exact Hwfsp. }
  unfold decode. cbn [enc_ctx enc_k] in |- *. rewrite Ha in |- *. cbn [enc_k] in |- *. rewrite Hiface. unfold decode_port. rewrite Hdec2. reflexivity.
- destruct (encode_aux M (((0, 2) :: nil) :: nil) 1 0) as [netb outb ctxb kb] eqn:Hb.
  assert (Hfreshb : idx_ctx_fresh (((0, 2) :: nil) :: nil) 1).
  { intros pr Hin. simpl in Hin. destruct Hin as [Heq | Hin]; [rewrite <- Heq; simpl; lia | destruct Hin]. }
  assert (Hnodupb : idx_ctx_nodup (((0, 2) :: nil) :: nil)).
  { simpl. apply NoDup_cons; [intros Hin; destruct Hin | apply NoDup_nil]. }
  assert (Hadb : ctx_adequate M (((0, 2) :: nil) :: nil)).
  { intros i Hi. simpl in Hi. destruct i as [|i']; [|lia].
    simpl. rewrite <- (occ_levels_length M 0 0). rewrite Hlen. simpl. lia. }
  assert (Hrangeb : idx_in_range M 1) by exact HM.
  assert (Hkf_eq : kf = kb).
  { assert (Hk : enc_k (encode_aux (Abs M) nil 0 0) = kb).
    { simpl (encode_aux (Abs M) nil 0 0). rewrite Hlen. cbv iota. cbn [enc_k]. exact (f_equal enc_k Hb). }
    rewrite Hf in Hk. cbn [enc_k] in Hk. exact Hk. }
  assert (Houtb_or : 1 <= fst outb \/ outb = (0, 2)).
  { pose proof (idx_encode_aux_net_ok M (((0, 2) :: nil) :: nil) 1 0 Hfreshb Hnodupb Hadb Hrangeb) as Hokb.
    cbv zeta in Hokb. cbn [enc_net enc_out enc_ctx enc_k] in Hokb. rewrite Hb in Hokb. cbn [enc_net enc_out enc_ctx enc_k] in Hokb.
    destruct (proj1 (nok_out_valid idx_agent idx_arity netb (flat_ctx (((0, 2) :: nil) :: nil)) (flat_ctx ctxb) outb 1 kb Hokb)) as [Hhas | Hin].
    - pose proof (nok_ids idx_agent idx_arity netb (flat_ctx (((0, 2) :: nil) :: nil)) (flat_ctx ctxb) outb 1 kb Hokb (fst outb) Hhas) as [H1 _]. left. exact H1.
    - right. simpl in Hin. destruct Hin as [Heq | Hin]; [symmetry; exact Heq | destruct Hin]. }
  assert (Houtb_lt : fst outb < kb).
  { pose proof (enc_out_fst_lt M (((0, 2) :: nil) :: nil) 1 0 Hfreshb Hnodupb Hadb Hrangeb) as Hlt. rewrite Hb in Hlt. exact Hlt. }
  assert (Hext_b : idx_splice_extends
               (raw_splice idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka rule_ia_ia)
               (enc_net (encode_aux M (((0, 2) :: nil) :: nil) 1 0)) 0 ka outa).
  { apply (body_splice_extends (enc_net (encode_aux (App (Abs M) N) nil 0 0)) Hwf 0 ka Hwfsp
         M (((0, 2) :: nil) :: nil) 1 0 outa).
    - lia.
    - intros a lbl Hin.
      apply (enc_agents_subset_App_l (Abs M) N nil 0 0 a lbl).
      apply (enc_agents_subset_Abs_body M nil 0 0 (((0, 2) :: nil) :: nil) 1 (or_intror (or_introl (conj Hlen (conj eq_refl eq_refl)))) a lbl). exact Hin.
    - intros l Hin.
      apply (enc_links_subset_App_l (Abs M) N nil 0 0 l).
      apply (enc_links_subset_Abs_body M nil 0 0 (((0, 2) :: nil) :: nil) 1 (or_intror (or_introl (conj Hlen (conj eq_refl eq_refl)))) l). exact Hin.
    - exact Hfreshb.
    - exact Hnodupb.
    - exact Hadb.
    - exact Hrangeb.
    - rewrite Hb. simpl. lia.
    - rewrite Hb. simpl. lia.
    - exact Houta0.
    - exact HoutaKa.
    - intros q Hq. simpl in Hq. destruct Hq as [Heq | Hq]; [left; symmetry; exact Heq | destruct Hq].
    - exists ltop. split; [exact Hltop | split; [exact Hltop1 | exact Hltop2]]. }
  set (incf := fun l : port_ref * port_ref => (Net.port_ref_eqb (fst l) (0, 2) || Net.port_ref_eqb (snd l) (0, 2))%bool).
  assert (Hrb_nd : NoDup (nt_links (enc_net (encode_aux M (((0, 2) :: nil) :: nil) 1 0)))).
  { apply (enc_links_nodup M (((0, 2) :: nil) :: nil) 1 0 Hfreshb Hnodupb Hadb Hrangeb). }
  assert (Hrb_incl : incl (nt_links (enc_net (encode_aux M (((0, 2) :: nil) :: nil) 1 0)))
               (nt_links (enc_net (encode_aux (App (Abs M) N) nil 0 0)))).
  { intros l Hin. apply (enc_links_subset_App_l (Abs M) N nil 0 0 l).
    apply (enc_links_subset_Abs_body M nil 0 0 (((0, 2) :: nil) :: nil) 1 (or_intror (or_introl (conj Hlen (conj eq_refl eq_refl)))) l). exact Hin. }
  destruct (filter incf (nt_links (enc_net (encode_aux M (((0, 2) :: nil) :: nil) 1 0)))) as [|x xs] eqn:Efilter.
  + assert (Hsurv_len : length (filter (fun l => negb (incf l)) (nt_links (enc_net (encode_aux M (((0, 2) :: nil) :: nil) 1 0)))) = length (nt_links (enc_net (encode_aux M (((0, 2) :: nil) :: nil) 1 0)))).
    { pose proof (filter_partition_length _ incf (nt_links (enc_net (encode_aux M (((0, 2) :: nil) :: nil) 1 0)))) as Hp. rewrite Efilter in Hp. simpl in Hp. lia. }
    assert (Hfuel : length (nt_links (enc_net (encode_aux M (((0, 2) :: nil) :: nil) 1 0)))
                 + length (nt_links (enc_net (encode_aux N nil kf 1))) + 0 + 0 <=
                 length (nt_links (raw_splice idx_agent idx_arity
                   (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka rule_ia_ia))).
    { pose proof (splice_links_length_le
             (enc_net (encode_aux (App (Abs M) N) nil 0 0)) Hwf 0 ka
             (filter (fun l => negb (incf l)) (nt_links (enc_net (encode_aux M (((0, 2) :: nil) :: nil) 1 0)))
              ++ nt_links (enc_net (encode_aux N nil kf 1))) nil) as Hle.
      assert (HndL : NoDup ((filter (fun l => negb (incf l)) (nt_links (enc_net (encode_aux M (((0, 2) :: nil) :: nil) 1 0)))) ++ nt_links (enc_net (encode_aux N nil kf 1)))).
      { apply NoDup_app.
        - apply NoDup_filter. exact Hrb_nd.
        - apply (enc_links_nodup N nil kf 1 Hfreshf Hnodupf HadN HN).
        - intros l Hl1 Hl2. destruct l as [[a1 p1] [a2 p2]].
          assert (Hinb : In ((a1, p1), (a2, p2)) (nt_links (enc_net (encode_aux M (((0, 2) :: nil) :: nil) 1 0)))).
          { destruct (proj1 (filter_In (fun l => negb (incf l)) ((a1, p1), (a2, p2)) (nt_links (enc_net (encode_aux M (((0, 2) :: nil) :: nil) 1 0)))) Hl1) as [H _]. exact H. }
          pose proof (enc_link_end_range M (((0, 2) :: nil) :: nil) 1 0 Hfreshb Hnodupb Hadb Hrangeb ((a1, p1), (a2, p2)) (a1, p1) Hinb (or_introl eq_refl)) as Hr1.
          rewrite Hb in Hr1. simpl in Hr1.
          pose proof (enc_link_end_ge_or_ctx N nil kf 1 Hfreshf Hnodupf HadN HN ((a1, p1), (a2, p2)) (a1, p1) Hl2 (or_introl eq_refl)) as Hg2.
          simpl in Hg2. destruct Hg2 as [Hg2 | Hg2]; [lia | simpl in Hg2; destruct Hg2]. }
      assert (Hsurv : forall l, In l (filter (fun l => negb (incf l)) (nt_links (enc_net (encode_aux M (((0, 2) :: nil) :: nil) 1 0)))
                          ++ nt_links (enc_net (encode_aux N nil kf 1))) ->
                 In l (nt_links (enc_net (encode_aux (App (Abs M) N) nil 0 0)))
                 /\ (forall e, link_end l e -> fst e <> 0 /\ fst e <> ka)).
      { intros l Hin. apply in_app_or in Hin. destruct Hin as [Hin | Hin].
        - destruct (proj1 (filter_In (fun l => negb (incf l)) l (nt_links (enc_net (encode_aux M (((0, 2) :: nil) :: nil) 1 0)))) Hin) as [Hinb Hnotinc].
          split; [exact (Hrb_incl l Hinb) |].
          intros e Hend. split.
          * pose proof (enc_link_end_ge_or_ctx M (((0, 2) :: nil) :: nil) 1 0 Hfreshb Hnodupb Hadb Hrangeb l e Hinb Hend) as Hg. destruct Hg as [Hg | Hg]; [lia |].
            simpl in Hg. destruct Hg as [Heq | Hg]; [| destruct Hg].
            exfalso. unfold incf in Hnotinc. destruct Hend as [Hend | Hend]; rewrite Hend in Hnotinc; rewrite <- Heq in Hnotinc.
            -- rewrite (proj2 (Net.port_ref_eqb_spec (0, 2) (0, 2)) eq_refl) in Hnotinc. destruct (Net.port_ref_eqb (fst l) (0, 2)); simpl in Hnotinc; discriminate Hnotinc.
            -- rewrite (proj2 (Net.port_ref_eqb_spec (0, 2) (0, 2)) eq_refl) in Hnotinc. destruct (Net.port_ref_eqb (fst l) (0, 2)); simpl in Hnotinc; discriminate Hnotinc.
          * pose proof (enc_link_end_range M (((0, 2) :: nil) :: nil) 1 0 Hfreshb Hnodupb Hadb Hrangeb l e Hinb Hend) as Hr. rewrite Hb in Hr. simpl in Hr. lia.
        - split.
          * apply (enc_links_subset_App_r (Abs M) N nil 0 0). rewrite Hf. cbn [enc_ctx enc_k]. exact Hin.
          * intros e Hend. split.
            -- pose proof (enc_link_end_ge_or_ctx N nil kf 1 Hfreshf Hnodupf HadN HN l e Hin Hend) as Hg. destruct Hg as [Hg | Hg]; [lia | simpl in Hg; destruct Hg].
            -- pose proof (enc_link_end_range N nil kf 1 Hfreshf Hnodupf HadN HN l e Hin Hend) as Hr. rewrite Ha in Hr. cbn [enc_k] in Hr. lia. }
      specialize (Hle HndL (NoDup_nil _) Hsurv (fun l Hl => match Hl with end) (fun l1 _ l2 Hl => match Hl with end)).
      change (length (@nil (port_ref * port_ref))) with 0 in Hle. rewrite length_app in Hle. rewrite Hsurv_len in Hle. lia. }
    assert (Hdec2 : decode_port_fuel (length (nt_links (raw_splice idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka rule_ia_ia)))
              (raw_splice idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka rule_ia_ia)
              (binder_rewire 0 outa (enc_out (encode_aux M (((0, 2) :: nil) :: nil) 1 0))) (nil ++ nil)
              = Some (subst_rec M N 0)).
    { apply (idx_decode_subst M N (((0, 2) :: nil) :: nil) nil 1 kf 0 1 0
              (raw_splice idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka rule_ia_ia)
              0 ka outa nil nil
              (length (nt_links (raw_splice idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka rule_ia_ia))) 0 0).
      - exact Hwfsp.
      - exact Hext_b.
      - reflexivity.
      - simpl. reflexivity.
      - simpl. apply NoDup_nil.
      - intros r Hin. simpl in Hin. destruct Hin.
      - lia.
      - lia.
      - lia.
      - rewrite Hb. simpl. lia.
      - rewrite Hb. simpl. lia.
      - rewrite Ha. reflexivity.
      - intros i p Hin Hi. exfalso. lia.
      - intros i p Hin Heqi. destruct i as [|i']; [| discriminate Heqi].
        simpl in Hin. destruct Hin as [Heq2 | Hin]; [| destruct Hin].
        exists 0. split; [lia | left; symmetry; exact Heq2].
      - intros i p Hin Hi. destruct i as [|[|i']].
        + lia.
        + simpl in Hin. destruct Hin.
        + cbv [nth] in Hin. destruct Hin.
      - intros i p Hin Hne. destruct i as [|[|i']].
        + exfalso. apply Hne. reflexivity.
        + simpl in Hin. destruct Hin.
        + cbv [nth] in Hin. destruct Hin.
      - intros r Hin. simpl in Hin. destruct Hin.
      - exact Hfreshb.
      - exact Hnodupb.
      - exact Hadb.
      - exact Hrangeb.
      - intros i p Hin. destruct i; simpl in Hin; destruct Hin.
      - intros pr Hin. simpl in Hin. destruct Hin.
      - simpl. apply NoDup_nil.
      - exact HadN.
      - exact HN.
      - intros pref' f' Hnd Hfr Hnid Hf'. rewrite Ha. simpl. exact (Harg pref' f' Hnd Hfr Hnid Hf').
      - exact Hfuel. }
    rewrite Hb in Hdec2. cbn [enc_out] in Hdec2. change (nil ++ nil) with (@nil port_ref) in Hdec2.
    assert (Habs_net : netf = idx_add_link (idx_add_agent netb 0 IA) (mk_link (0, 1) outb)).
    { assert (Htmp : enc_net (encode_aux (Abs M) nil 0 0) = idx_add_link (idx_add_agent netb 0 IA) (mk_link (0, 1) outb)).
      { simpl (encode_aux (Abs M) nil 0 0). rewrite Hlen. cbv iota. cbn [enc_net]. repeat f_equal; try (exact (f_equal enc_net Hb)); try (exact (f_equal enc_out Hb)). }
      rewrite Hf in Htmp. simpl in Htmp. exact Htmp. }
    assert (H01 : exists l, In l (nt_links (enc_net (encode_aux (App (Abs M) N) nil 0 0))) /\ link_end l (0, 1) /\ link_end l outb).
    { exists (mk_link (0, 1) outb). split; [| split].
      + apply (enc_links_subset_App_l (Abs M) N nil 0 0). rewrite Hf. simpl. rewrite Habs_net. simpl. left. reflexivity.
      + apply (proj1 (mk_link_ends (0, 1) outb)).
      + apply (proj2 (mk_link_ends (0, 1) outb)). }
    assert (H02 : exists l, In l (nt_links (enc_net (encode_aux (App (Abs M) N) nil 0 0))) /\ link_end l (0, 2)).
    { destruct (abs_binder2_incident M nil 0 0) as [l [Hin Hend]].
      exists l. split; [| exact Hend].
      apply (enc_links_subset_App_l (Abs M) N nil 0 0). exact Hin. }
    assert (Hka2 : exists l, In l (nt_links (enc_net (encode_aux (App (Abs M) N) nil 0 0))) /\ link_end l (ka, 2) /\ link_end l outa).
    { exists ltop. split; [exact Hltop | split; [exact Hltop1 | exact Hltop2]]. }
    assert (Htl : tl ctxb = nil).
    { pose proof (idx_encode_aux_ctx_length M (((0, 2) :: nil) :: nil) 1 0) as Hlc. rewrite Hb in Hlc. simpl in Hlc.
      destruct ctxb as [|e ctxb']; [simpl in Hlc; discriminate Hlc | simpl].
      destruct ctxb' as [|e' ctxb'']; [reflexivity | simpl in Hlc; discriminate Hlc]. }
    assert (Hlab0 : agent_label idx_agent (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 = Some IA).
    { apply (agent_label_In idx_agent idx_arity _ Hwf 0 IA).
      apply (enc_agents_subset_App_l (Abs M) N nil 0 0). rewrite Hf. simpl. rewrite Habs_net. simpl. left. reflexivity. }
    assert (Htop_agent : forall (f a : lambda) (ctx : list (list port_ref)) (k lvl : nat),
      In (enc_k (encode_aux a (enc_ctx (encode_aux f ctx k lvl)) (enc_k (encode_aux f ctx k lvl)) (S lvl)), IA)
      (nt_agents (enc_net (encode_aux (App f a) ctx k lvl)))).
    { intros f a ctx k lvl. cbn [enc_net encode_aux]. simpl. left. reflexivity. }
    assert (Hagka : In (ka, IA) (nt_agents (enc_net (encode_aux (App (Abs M) N) nil 0 0)))).
    { pose proof (Htop_agent (Abs M) N nil 0 0) as Ht. rewrite Hf in Ht. cbn [enc_ctx enc_k] in Ht. rewrite Ha in Ht. cbn [enc_k] in Ht. exact Ht. }
    assert (Hlabka : agent_label idx_agent (enc_net (encode_aux (App (Abs M) N) nil 0 0)) ka = Some IA).
    { apply (agent_label_In idx_agent idx_arity _ Hwf ka IA). exact Hagka. }
    assert (Houtf : outf = (0, 0)).
    { pose proof (enc_out_Abs M nil 0 0) as Ho. rewrite Hf in Ho. exact Ho. }
    assert (Htop_link0 : forall (f a : lambda) (ctx : list (list port_ref)) (k lvl : nat),
      In (mk_link (enc_k (encode_aux a (enc_ctx (encode_aux f ctx k lvl)) (enc_k (encode_aux f ctx k lvl)) (S lvl)), 0)
               (enc_out (encode_aux f ctx k lvl)))
      (nt_links (enc_net (encode_aux (App f a) ctx k lvl)))).
    { intros f a ctx k lvl. cbn [enc_net encode_aux]. simpl. right. left. reflexivity. }
    assert (H00 : exists l, In l (nt_links (enc_net (encode_aux (App (Abs M) N) nil 0 0))) /\ link_end l (0, 0) /\ link_end l (ka, 0)).
    { pose proof (Htop_link0 (Abs M) N nil 0 0) as Ht. rewrite Hf in Ht. cbn [enc_ctx enc_k enc_out] in Ht. rewrite Ha in Ht. cbn [enc_k enc_out] in Ht.
      exists (mk_link (ka, 0) outf). split; [exact Ht | split].
      - rewrite Houtf. apply (proj2 (mk_link_ends (ka, 0) (0, 0))).
      - apply (proj1 (mk_link_ends (ka, 0) outf)). }
    assert (HoutApp : enc_out (encode_aux (App (Abs M) N) nil 0 0) = (ka, 1)).
    { rewrite enc_out_App. rewrite Hf. cbn [enc_ctx enc_k]. rewrite Ha. reflexivity. }
    assert (Hif : interface idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) = (ka, 1) :: nil).
    { pose proof (idx_encode_interface_singleton (App (Abs M) N) (conj HM HN)) as Hsi.
      unfold encode in Hsi. rewrite HoutApp in Hsi. exact Hsi. }
    assert (Hnotused : ~ port_used idx_agent (enc_net (encode_aux (App (Abs M) N) nil 0 0)) (ka, 1)).
    { assert (Hin : In (ka, 1) (interface idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)))) by (rewrite Hif; left; reflexivity).
      destruct (interface_free idx_agent idx_arity _ Hwf (ka, 1) Hin) as [la [_ [_ Hnu]]]. exact Hnu. }
    assert (Honly : forall q, is_free idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) q -> q = (ka, 1)).
    { intros q Hfree. pose proof (free_in_interface idx_agent idx_arity _ Hwf q Hfree) as Hin.
      rewrite Hif in Hin. destruct Hin as [Heq | Hin]; [symmetry; exact Heq | destruct Hin]. }
    assert (Hiface : interface idx_agent idx_arity (raw_splice idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka rule_ia_ia) = binder_rewire 0 outa outb :: nil).
    { apply (splice_interface_entry (enc_net (encode_aux (App (Abs M) N) nil 0 0)) Hwf ka outb outa).
      - lia.
      - destruct Houtb_or as [Hge | Heq]; [left; lia | right; exact Heq].
      - lia.
      - exact Houta0.
      - exact HoutaKa.
      - exact H01.
      - exact H02.
      - exact Hka2.
      - exact H00.
      - exact Hnotused.
      - exact Hlab0.
      - exact Hlabka.
      - exact Honly.
      - exact Hwfsp. }
    unfold decode. cbn [enc_ctx enc_k] in |- *. rewrite Ha in |- *. cbn [enc_k] in |- *. rewrite Hiface. unfold decode_port. rewrite Hdec2. reflexivity.
  + assert (Hfi : In x (nt_links (enc_net (encode_aux M (((0, 2) :: nil) :: nil) 1 0))) /\ incf x = true).
    { apply (proj1 (filter_In incf x _)). rewrite Efilter. left. reflexivity. }
    destruct Hfi as [Hxin Hincx].
    assert (HxW : In x (nt_links (enc_net (encode_aux (App (Abs M) N) nil 0 0)))) by (apply Hrb_incl; exact Hxin).
    assert (Hends : fst x <> snd x) by (apply (wf_ends Hwf); exact HxW).
    destruct (Net.port_ref_eqb (fst x) (0, 2)) eqn:Ef.
    * apply (proj1 (Net.port_ref_eqb_spec (fst x) (0, 2))) in Ef.
      assert (Hpr : snd x <> (0, 2)).
      { intro Heq. apply Hends. rewrite Heq. exact Ef. }
      assert (Hpr_ge : 1 <= fst (snd x)).
      { pose proof (enc_link_end_ge_or_ctx M (((0, 2) :: nil) :: nil) 1 0 Hfreshb Hnodupb Hadb Hrangeb x (snd x) Hxin (or_intror eq_refl)) as Hg.
        destruct Hg as [Hg | Hg]; [exact Hg | simpl in Hg; destruct Hg as [Heq | Hg]; [exfalso; apply Hpr; symmetry; exact Heq | destruct Hg]]. }
      assert (Hpr_lt : fst (snd x) < kb).
      { pose proof (enc_link_end_range M (((0, 2) :: nil) :: nil) 1 0 Hfreshb Hnodupb Hadb Hrangeb x (snd x) Hxin (or_intror eq_refl)) as Hr.
        rewrite Hb in Hr. simpl in Hr. exact Hr. }
      assert (Hwire : In (mk_link (snd x) outa) (nt_links (raw_splice idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka rule_ia_ia))).
      { apply (splice_wire1_link (enc_net (encode_aux (App (Abs M) N) nil 0 0)) Hwf 0 ka (snd x) outa).
        - lia.
        - lia.
        - exact Houta0.
        - exact HoutaKa.
        - exists x. split; [exact HxW | split; [exact (or_introl Ef) | exact (or_intror eq_refl)]].
        - exists ltop. split; [exact Hltop | split; [exact Hltop1 | exact Hltop2]]. }
      assert (Hfuel : length (nt_links (enc_net (encode_aux M (((0, 2) :: nil) :: nil) 1 0))) + length (nt_links (enc_net (encode_aux N nil kf 1))) + 0 + 0 <= length (nt_links (raw_splice idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka rule_ia_ia))).
      { pose proof (splice_links_length_le
               (enc_net (encode_aux (App (Abs M) N) nil 0 0)) Hwf 0 ka
               ((filter (fun l => negb (incf l)) (nt_links (enc_net (encode_aux M (((0, 2) :: nil) :: nil) 1 0))))
                ++ nt_links (enc_net (encode_aux N nil kf 1))) (mk_link (snd x) outa :: nil)) as Hle.
        assert (HndL : NoDup ((filter (fun l => negb (incf l)) (nt_links (enc_net (encode_aux M (((0, 2) :: nil) :: nil) 1 0)))) ++ nt_links (enc_net (encode_aux N nil kf 1)))).
        { apply NoDup_app.
          - apply NoDup_filter. exact Hrb_nd.
          - apply (enc_links_nodup N nil kf 1 Hfreshf Hnodupf HadN HN).
          - intros l Hl1 Hl2. destruct l as [[a1 p1] [a2 p2]].
            assert (Hinb : In ((a1, p1), (a2, p2)) (nt_links (enc_net (encode_aux M (((0, 2) :: nil) :: nil) 1 0)))).
            { destruct (proj1 (filter_In (fun l => negb (incf l)) ((a1, p1), (a2, p2)) (nt_links (enc_net (encode_aux M (((0, 2) :: nil) :: nil) 1 0)))) Hl1) as [H _]. exact H. }
            pose proof (enc_link_end_range M (((0, 2) :: nil) :: nil) 1 0 Hfreshb Hnodupb Hadb Hrangeb ((a1, p1), (a2, p2)) (a1, p1) Hinb (or_introl eq_refl)) as Hr1.
            rewrite Hb in Hr1. simpl in Hr1.
            pose proof (enc_link_end_ge_or_ctx N nil kf 1 Hfreshf Hnodupf HadN HN ((a1, p1), (a2, p2)) (a1, p1) Hl2 (or_introl eq_refl)) as Hg2.
            simpl in Hg2. destruct Hg2 as [Hg2 | Hg2]; [lia | simpl in Hg2; destruct Hg2]. }
        assert (HndE : NoDup (mk_link (snd x) outa :: nil)).
        { apply NoDup_cons; [intros Hin; destruct Hin | apply NoDup_nil]. }
        assert (Hsurv : forall l, In l ((filter (fun l => negb (incf l)) (nt_links (enc_net (encode_aux M (((0, 2) :: nil) :: nil) 1 0)))) ++ nt_links (enc_net (encode_aux N nil kf 1))) ->
                   In l (nt_links (enc_net (encode_aux (App (Abs M) N) nil 0 0)))
                   /\ (forall e, link_end l e -> fst e <> 0 /\ fst e <> ka)).
        { intros l Hin. apply in_app_or in Hin. destruct Hin as [Hin | Hin].
          - destruct (proj1 (filter_In (fun l => negb (incf l)) l (nt_links (enc_net (encode_aux M (((0, 2) :: nil) :: nil) 1 0)))) Hin) as [Hinb Hnotinc].
            split; [exact (Hrb_incl l Hinb) |].
            intros e Hend. split.
            * pose proof (enc_link_end_ge_or_ctx M (((0, 2) :: nil) :: nil) 1 0 Hfreshb Hnodupb Hadb Hrangeb l e Hinb Hend) as Hg. destruct Hg as [Hg | Hg]; [lia |].
              simpl in Hg. destruct Hg as [Heq | Hg]; [| destruct Hg].
              exfalso. unfold incf in Hnotinc. destruct Hend as [Hend | Hend]; rewrite Hend in Hnotinc; rewrite <- Heq in Hnotinc.
              -- rewrite (proj2 (Net.port_ref_eqb_spec (0, 2) (0, 2)) eq_refl) in Hnotinc. destruct (Net.port_ref_eqb (fst l) (0, 2)); simpl in Hnotinc; discriminate Hnotinc.
              -- rewrite (proj2 (Net.port_ref_eqb_spec (0, 2) (0, 2)) eq_refl) in Hnotinc. destruct (Net.port_ref_eqb (fst l) (0, 2)); simpl in Hnotinc; discriminate Hnotinc.
            * pose proof (enc_link_end_range M (((0, 2) :: nil) :: nil) 1 0 Hfreshb Hnodupb Hadb Hrangeb l e Hinb Hend) as Hr. rewrite Hb in Hr. simpl in Hr. lia.
          - split.
            * apply (enc_links_subset_App_r (Abs M) N nil 0 0 l). rewrite Hf. cbn [enc_ctx enc_k]. exact Hin.
            * intros e Hend. split.
              -- pose proof (enc_link_end_ge_or_ctx N nil kf 1 Hfreshf Hnodupf HadN HN l e Hin Hend) as Hg. destruct Hg as [Hg | Hg]; [lia | simpl in Hg; destruct Hg].
              -- pose proof (enc_link_end_range N nil kf 1 Hfreshf Hnodupf HadN HN l e Hin Hend) as Hr. rewrite Ha in Hr. cbn [enc_k] in Hr. lia. }
        assert (Hextra : forall l, In l (mk_link (snd x) outa :: nil) ->
                            In l (nt_links (raw_splice idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka rule_ia_ia))).
        { intros l Hl. destruct Hl as [Heq | Hl]; [subst l; exact Hwire | destruct Hl]. }
        assert (Hdisj : forall l1, In l1 ((filter (fun l => negb (incf l)) (nt_links (enc_net (encode_aux M (((0, 2) :: nil) :: nil) 1 0)))) ++ nt_links (enc_net (encode_aux N nil kf 1))) ->
                            forall l2, In l2 (mk_link (snd x) outa :: nil) -> l1 <> l2).
        { intros l1 HinL l2 HinE. destruct HinE as [Heq2 | HinE]; [| destruct HinE]. subst l2.
          intro Heq. assert (Hl1W : In l1 (nt_links (enc_net (encode_aux (App (Abs M) N) nil 0 0)))).
          { destruct (Hsurv l1 HinL) as [Hw _]. exact Hw. }
          assert (Hend_pr : link_end l1 (snd x)).
          { rewrite Heq. apply (proj1 (mk_link_ends (snd x) outa)). }
          assert (Hlx : l1 = x).
          { pose proof (wf_ports_puamo (enc_net (encode_aux (App (Abs M) N) nil 0 0)) Hwf (snd x) x l1 HxW Hl1W (or_intror eq_refl) Hend_pr) as Hpu. symmetry. exact Hpu. }
          apply in_app_or in HinL. destruct HinL as [HinL | HinL].
          - destruct (proj1 (filter_In (fun l => negb (incf l)) l1 (nt_links (enc_net (encode_aux M (((0, 2) :: nil) :: nil) 1 0)))) HinL) as [_ Hnotinc].
            rewrite Hlx in Hnotinc. rewrite Hincx in Hnotinc. discriminate Hnotinc.
          - rewrite Hlx in HinL.
            pose proof (enc_link_end_ge_or_ctx N nil kf 1 Hfreshf Hnodupf HadN HN x (0, 2) HinL (or_introl Ef)) as Hg.
            destruct Hg as [Hg | Hg]; [simpl in Hg; lia | simpl in Hg; destruct Hg]. }
        specialize (Hle HndL HndE Hsurv Hextra Hdisj).
        rewrite length_app in Hle. simpl (length (mk_link (snd x) outa :: nil)) in Hle.
        pose proof (filter_partition_length _ incf (nt_links (enc_net (encode_aux M (((0, 2) :: nil) :: nil) 1 0)))) as Hp.
        assert (Hinc_len : length (filter (fun l : port_ref * port_ref => (Net.port_ref_eqb (fst l) (0, 2) || Net.port_ref_eqb (snd l) (0, 2))%bool) (nt_links (enc_net (encode_aux M (((0, 2) :: nil) :: nil) 1 0)))) <= 1).
        { apply (filter_incident_le1 _ Hwf (0, 2) _ Hrb_incl Hrb_nd). }
        unfold incf in Hle, Hp. lia. }
      assert (Hdec2 : decode_port_fuel (length (nt_links (raw_splice idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka rule_ia_ia)))
              (raw_splice idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka rule_ia_ia)
              (binder_rewire 0 outa (enc_out (encode_aux M (((0, 2) :: nil) :: nil) 1 0))) (nil ++ nil)
              = Some (subst_rec M N 0)).
      { apply (idx_decode_subst M N (((0, 2) :: nil) :: nil) nil 1 kf 0 1 0
              (raw_splice idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka rule_ia_ia)
              0 ka outa nil nil
              (length (nt_links (raw_splice idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka rule_ia_ia))) 0 0).
        - exact Hwfsp.
        - exact Hext_b.
        - reflexivity.
        - simpl. reflexivity.
        - simpl. apply NoDup_nil.
        - intros r Hin. simpl in Hin. destruct Hin.
        - lia.
        - lia.
        - lia.
        - rewrite Hb. simpl. lia.
        - rewrite Hb. simpl. lia.
        - rewrite Ha. reflexivity.
        - intros i p Hin Hi. exfalso. lia.
        - intros i p Hin Heqi. destruct i as [|i']; [| discriminate Heqi].
          simpl in Hin. destruct Hin as [Heq2 | Hin]; [| destruct Hin].
          exists 0. split; [lia | left; symmetry; exact Heq2].
        - intros i p Hin Hi. destruct i as [|[|i']].
          + lia.
          + simpl in Hin. destruct Hin.
          + cbv [nth] in Hin. destruct Hin.
        - intros i p Hin Hne. destruct i as [|[|i']].
          + exfalso. apply Hne. reflexivity.
          + simpl in Hin. destruct Hin.
          + cbv [nth] in Hin. destruct Hin.
        - intros r Hin. simpl in Hin. destruct Hin.
        - exact Hfreshb.
        - exact Hnodupb.
        - exact Hadb.
        - exact Hrangeb.
        - intros i p Hin. destruct i; simpl in Hin; destruct Hin.
        - intros pr Hin. simpl in Hin. destruct Hin.
        - simpl. apply NoDup_nil.
        - exact HadN.
        - exact HN.
        - intros pref' f' Hnd Hfr Hnid Hf'. rewrite Ha. simpl. exact (Harg pref' f' Hnd Hfr Hnid Hf').
        - exact Hfuel. }
      rewrite Hb in Hdec2. cbn [enc_out] in Hdec2. change (nil ++ nil) with (@nil port_ref) in Hdec2.
      assert (Habs_net : netf = idx_add_link (idx_add_agent netb 0 IA) (mk_link (0, 1) outb)).
      { assert (Htmp : enc_net (encode_aux (Abs M) nil 0 0) = idx_add_link (idx_add_agent netb 0 IA) (mk_link (0, 1) outb)).
        { simpl (encode_aux (Abs M) nil 0 0). rewrite Hlen. cbv iota. cbn [enc_net]. repeat f_equal; try (exact (f_equal enc_net Hb)); try (exact (f_equal enc_out Hb)). }
        rewrite Hf in Htmp. simpl in Htmp. exact Htmp. }
      assert (H01 : exists l, In l (nt_links (enc_net (encode_aux (App (Abs M) N) nil 0 0))) /\ link_end l (0, 1) /\ link_end l outb).
      { exists (mk_link (0, 1) outb). split; [| split].
        + apply (enc_links_subset_App_l (Abs M) N nil 0 0). rewrite Hf. simpl. rewrite Habs_net. simpl. left. reflexivity.
        + apply (proj1 (mk_link_ends (0, 1) outb)).
        + apply (proj2 (mk_link_ends (0, 1) outb)). }
      assert (H02 : exists l, In l (nt_links (enc_net (encode_aux (App (Abs M) N) nil 0 0))) /\ link_end l (0, 2)).
      { destruct (abs_binder2_incident M nil 0 0) as [l [Hin Hend]].
        exists l. split; [| exact Hend].
        apply (enc_links_subset_App_l (Abs M) N nil 0 0). exact Hin. }
      assert (Hka2 : exists l, In l (nt_links (enc_net (encode_aux (App (Abs M) N) nil 0 0))) /\ link_end l (ka, 2) /\ link_end l outa).
      { exists ltop. split; [exact Hltop | split; [exact Hltop1 | exact Hltop2]]. }
      assert (Htl : tl ctxb = nil).
      { pose proof (idx_encode_aux_ctx_length M (((0, 2) :: nil) :: nil) 1 0) as Hlc. rewrite Hb in Hlc. simpl in Hlc.
        destruct ctxb as [|e ctxb']; [simpl in Hlc; discriminate Hlc | simpl].
        destruct ctxb' as [|e' ctxb'']; [reflexivity | simpl in Hlc; discriminate Hlc]. }
      assert (Hlab0 : agent_label idx_agent (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 = Some IA).
      { apply (agent_label_In idx_agent idx_arity _ Hwf 0 IA).
        apply (enc_agents_subset_App_l (Abs M) N nil 0 0). rewrite Hf. simpl. rewrite Habs_net. simpl. left. reflexivity. }
      assert (Htop_agent : forall (f a : lambda) (ctx : list (list port_ref)) (k lvl : nat),
        In (enc_k (encode_aux a (enc_ctx (encode_aux f ctx k lvl)) (enc_k (encode_aux f ctx k lvl)) (S lvl)), IA)
        (nt_agents (enc_net (encode_aux (App f a) ctx k lvl)))).
      { intros f a ctx k lvl. cbn [enc_net encode_aux]. simpl. left. reflexivity. }
      assert (Hagka : In (ka, IA) (nt_agents (enc_net (encode_aux (App (Abs M) N) nil 0 0)))).
      { pose proof (Htop_agent (Abs M) N nil 0 0) as Ht. rewrite Hf in Ht. cbn [enc_ctx enc_k] in Ht. rewrite Ha in Ht. cbn [enc_k] in Ht. exact Ht. }
      assert (Hlabka : agent_label idx_agent (enc_net (encode_aux (App (Abs M) N) nil 0 0)) ka = Some IA).
      { apply (agent_label_In idx_agent idx_arity _ Hwf ka IA). exact Hagka. }
      assert (Houtf : outf = (0, 0)).
      { pose proof (enc_out_Abs M nil 0 0) as Ho. rewrite Hf in Ho. exact Ho. }
      assert (Htop_link0 : forall (f a : lambda) (ctx : list (list port_ref)) (k lvl : nat),
        In (mk_link (enc_k (encode_aux a (enc_ctx (encode_aux f ctx k lvl)) (enc_k (encode_aux f ctx k lvl)) (S lvl)), 0)
             (enc_out (encode_aux f ctx k lvl)))
        (nt_links (enc_net (encode_aux (App f a) ctx k lvl)))).
      { intros f a ctx k lvl. cbn [enc_net encode_aux]. simpl. right. left. reflexivity. }
      assert (H00 : exists l, In l (nt_links (enc_net (encode_aux (App (Abs M) N) nil 0 0))) /\ link_end l (0, 0) /\ link_end l (ka, 0)).
      { pose proof (Htop_link0 (Abs M) N nil 0 0) as Ht. rewrite Hf in Ht. cbn [enc_ctx enc_k enc_out] in Ht. rewrite Ha in Ht. cbn [enc_k enc_out] in Ht.
        exists (mk_link (ka, 0) outf). split; [exact Ht | split].
        - rewrite Houtf. apply (proj2 (mk_link_ends (ka, 0) (0, 0))).
        - apply (proj1 (mk_link_ends (ka, 0) outf)). }
      assert (HoutApp : enc_out (encode_aux (App (Abs M) N) nil 0 0) = (ka, 1)).
      { rewrite enc_out_App. rewrite Hf. cbn [enc_ctx enc_k]. rewrite Ha. reflexivity. }
      assert (Hif : interface idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) = (ka, 1) :: nil).
      { pose proof (idx_encode_interface_singleton (App (Abs M) N) (conj HM HN)) as Hsi.
        unfold encode in Hsi. rewrite HoutApp in Hsi. exact Hsi. }
      assert (Hnotused : ~ port_used idx_agent (enc_net (encode_aux (App (Abs M) N) nil 0 0)) (ka, 1)).
      { assert (Hin : In (ka, 1) (interface idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)))) by (rewrite Hif; left; reflexivity).
        destruct (interface_free idx_agent idx_arity _ Hwf (ka, 1) Hin) as [la [_ [_ Hnu]]]. exact Hnu. }
      assert (Honly : forall q, is_free idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) q -> q = (ka, 1)).
      { intros q Hfree. pose proof (free_in_interface idx_agent idx_arity _ Hwf q Hfree) as Hin.
        rewrite Hif in Hin. destruct Hin as [Heq | Hin]; [symmetry; exact Heq | destruct Hin]. }
      assert (Hiface : interface idx_agent idx_arity (raw_splice idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka rule_ia_ia) = binder_rewire 0 outa outb :: nil).
      { apply (splice_interface_entry (enc_net (encode_aux (App (Abs M) N) nil 0 0)) Hwf ka outb outa).
        - lia.
        - destruct Houtb_or as [Hge | Heq]; [left; lia | right; exact Heq].
        - lia.
        - exact Houta0.
        - exact HoutaKa.
        - exact H01.
        - exact H02.
        - exact Hka2.
        - exact H00.
        - exact Hnotused.
        - exact Hlab0.
        - exact Hlabka.
        - exact Honly.
        - exact Hwfsp. }
      unfold decode. cbn [enc_ctx enc_k] in |- *. rewrite Ha in |- *. cbn [enc_k] in |- *. rewrite Hiface. unfold decode_port. rewrite Hdec2. reflexivity.
    * assert (Es : snd x = (0, 2)).
      { unfold incf in Hincx. destruct (Net.port_ref_eqb (fst x) (0, 2)) eqn:E1; [discriminate Ef |].
        destruct (Net.port_ref_eqb (snd x) (0, 2)) eqn:E2; [apply (proj1 (Net.port_ref_eqb_spec (snd x) (0, 2))); exact E2 | discriminate Hincx]. }
      assert (Hpr : fst x <> (0, 2)).
      { intro Heq. pose proof (proj2 (Net.port_ref_eqb_spec (fst x) (0, 2)) Heq) as Et. congruence. }
      assert (Hpr_ge : 1 <= fst (fst x)).
      { pose proof (enc_link_end_ge_or_ctx M (((0, 2) :: nil) :: nil) 1 0 Hfreshb Hnodupb Hadb Hrangeb x (fst x) Hxin (or_introl eq_refl)) as Hg.
        destruct Hg as [Hg | Hg]; [exact Hg | simpl in Hg; destruct Hg as [Heq | Hg]; [exfalso; apply Hpr; symmetry; exact Heq | destruct Hg]]. }
      assert (Hpr_lt : fst (fst x) < kb).
      { pose proof (enc_link_end_range M (((0, 2) :: nil) :: nil) 1 0 Hfreshb Hnodupb Hadb Hrangeb x (fst x) Hxin (or_introl eq_refl)) as Hr.
        rewrite Hb in Hr. simpl in Hr. exact Hr. }
      assert (Hwire : In (mk_link (fst x) outa) (nt_links (raw_splice idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka rule_ia_ia))).
      { apply (splice_wire1_link (enc_net (encode_aux (App (Abs M) N) nil 0 0)) Hwf 0 ka (fst x) outa).
        - lia.
        - lia.
        - exact Houta0.
        - exact HoutaKa.
        - exists x. split; [exact HxW | split; [exact (or_intror Es) | exact (or_introl eq_refl)]].
        - exists ltop. split; [exact Hltop | split; [exact Hltop1 | exact Hltop2]]. }
      assert (Hfuel : length (nt_links (enc_net (encode_aux M (((0, 2) :: nil) :: nil) 1 0))) + length (nt_links (enc_net (encode_aux N nil kf 1))) + 0 + 0 <= length (nt_links (raw_splice idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka rule_ia_ia))).
      { pose proof (splice_links_length_le
               (enc_net (encode_aux (App (Abs M) N) nil 0 0)) Hwf 0 ka
               ((filter (fun l => negb (incf l)) (nt_links (enc_net (encode_aux M (((0, 2) :: nil) :: nil) 1 0))))
                ++ nt_links (enc_net (encode_aux N nil kf 1))) (mk_link (fst x) outa :: nil)) as Hle.
        assert (HndL : NoDup ((filter (fun l => negb (incf l)) (nt_links (enc_net (encode_aux M (((0, 2) :: nil) :: nil) 1 0)))) ++ nt_links (enc_net (encode_aux N nil kf 1)))).
        { apply NoDup_app.
          - apply NoDup_filter. exact Hrb_nd.
          - apply (enc_links_nodup N nil kf 1 Hfreshf Hnodupf HadN HN).
          - intros l Hl1 Hl2. destruct l as [[a1 p1] [a2 p2]].
            assert (Hinb : In ((a1, p1), (a2, p2)) (nt_links (enc_net (encode_aux M (((0, 2) :: nil) :: nil) 1 0)))).
            { destruct (proj1 (filter_In (fun l => negb (incf l)) ((a1, p1), (a2, p2)) (nt_links (enc_net (encode_aux M (((0, 2) :: nil) :: nil) 1 0)))) Hl1) as [H _]. exact H. }
            pose proof (enc_link_end_range M (((0, 2) :: nil) :: nil) 1 0 Hfreshb Hnodupb Hadb Hrangeb ((a1, p1), (a2, p2)) (a1, p1) Hinb (or_introl eq_refl)) as Hr1.
            rewrite Hb in Hr1. simpl in Hr1.
            pose proof (enc_link_end_ge_or_ctx N nil kf 1 Hfreshf Hnodupf HadN HN ((a1, p1), (a2, p2)) (a1, p1) Hl2 (or_introl eq_refl)) as Hg2.
            simpl in Hg2. destruct Hg2 as [Hg2 | Hg2]; [lia | simpl in Hg2; destruct Hg2]. }
        assert (HndE : NoDup (mk_link (fst x) outa :: nil)).
        { apply NoDup_cons; [intros Hin; destruct Hin | apply NoDup_nil]. }
        assert (Hsurv : forall l, In l ((filter (fun l => negb (incf l)) (nt_links (enc_net (encode_aux M (((0, 2) :: nil) :: nil) 1 0)))) ++ nt_links (enc_net (encode_aux N nil kf 1))) ->
                   In l (nt_links (enc_net (encode_aux (App (Abs M) N) nil 0 0)))
                   /\ (forall e, link_end l e -> fst e <> 0 /\ fst e <> ka)).
        { intros l Hin. apply in_app_or in Hin. destruct Hin as [Hin | Hin].
          - destruct (proj1 (filter_In (fun l => negb (incf l)) l (nt_links (enc_net (encode_aux M (((0, 2) :: nil) :: nil) 1 0)))) Hin) as [Hinb Hnotinc].
            split; [exact (Hrb_incl l Hinb) |].
            intros e Hend. split.
            * pose proof (enc_link_end_ge_or_ctx M (((0, 2) :: nil) :: nil) 1 0 Hfreshb Hnodupb Hadb Hrangeb l e Hinb Hend) as Hg. destruct Hg as [Hg | Hg]; [lia |].
              simpl in Hg. destruct Hg as [Heq | Hg]; [| destruct Hg].
              exfalso. unfold incf in Hnotinc. destruct Hend as [Hend | Hend]; rewrite Hend in Hnotinc; rewrite <- Heq in Hnotinc.
              -- rewrite (proj2 (Net.port_ref_eqb_spec (0, 2) (0, 2)) eq_refl) in Hnotinc. destruct (Net.port_ref_eqb (fst l) (0, 2)); simpl in Hnotinc; discriminate Hnotinc.
              -- rewrite (proj2 (Net.port_ref_eqb_spec (0, 2) (0, 2)) eq_refl) in Hnotinc. destruct (Net.port_ref_eqb (fst l) (0, 2)); simpl in Hnotinc; discriminate Hnotinc.
            * pose proof (enc_link_end_range M (((0, 2) :: nil) :: nil) 1 0 Hfreshb Hnodupb Hadb Hrangeb l e Hinb Hend) as Hr. rewrite Hb in Hr. simpl in Hr. lia.
          - split.
            * apply (enc_links_subset_App_r (Abs M) N nil 0 0 l). rewrite Hf. cbn [enc_ctx enc_k]. exact Hin.
            * intros e Hend. split.
              -- pose proof (enc_link_end_ge_or_ctx N nil kf 1 Hfreshf Hnodupf HadN HN l e Hin Hend) as Hg. destruct Hg as [Hg | Hg]; [lia | simpl in Hg; destruct Hg].
              -- pose proof (enc_link_end_range N nil kf 1 Hfreshf Hnodupf HadN HN l e Hin Hend) as Hr. rewrite Ha in Hr. cbn [enc_k] in Hr. lia. }
        assert (Hextra : forall l, In l (mk_link (fst x) outa :: nil) ->
                            In l (nt_links (raw_splice idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka rule_ia_ia))).
        { intros l Hl. destruct Hl as [Heq | Hl]; [subst l; exact Hwire | destruct Hl]. }
        assert (Hdisj : forall l1, In l1 ((filter (fun l => negb (incf l)) (nt_links (enc_net (encode_aux M (((0, 2) :: nil) :: nil) 1 0)))) ++ nt_links (enc_net (encode_aux N nil kf 1))) ->
                            forall l2, In l2 (mk_link (fst x) outa :: nil) -> l1 <> l2).
        { intros l1 HinL l2 HinE. destruct HinE as [Heq2 | HinE]; [| destruct HinE]. subst l2.
          intro Heq. assert (Hl1W : In l1 (nt_links (enc_net (encode_aux (App (Abs M) N) nil 0 0)))).
          { destruct (Hsurv l1 HinL) as [Hw _]. exact Hw. }
          assert (Hend_pr : link_end l1 (fst x)).
          { rewrite Heq. apply (proj1 (mk_link_ends (fst x) outa)). }
          assert (Hlx : l1 = x).
          { pose proof (wf_ports_puamo (enc_net (encode_aux (App (Abs M) N) nil 0 0)) Hwf (fst x) x l1 HxW Hl1W (or_introl eq_refl) Hend_pr) as Hpu. symmetry. exact Hpu. }
          apply in_app_or in HinL. destruct HinL as [HinL | HinL].
          - destruct (proj1 (filter_In (fun l => negb (incf l)) l1 (nt_links (enc_net (encode_aux M (((0, 2) :: nil) :: nil) 1 0)))) HinL) as [_ Hnotinc].
            rewrite Hlx in Hnotinc. rewrite Hincx in Hnotinc. discriminate Hnotinc.
          - rewrite Hlx in HinL.
            pose proof (enc_link_end_ge_or_ctx N nil kf 1 Hfreshf Hnodupf HadN HN x (0, 2) HinL (or_intror Es)) as Hg.
            destruct Hg as [Hg | Hg]; [simpl in Hg; lia | simpl in Hg; destruct Hg]. }
        specialize (Hle HndL HndE Hsurv Hextra Hdisj).
        rewrite length_app in Hle. simpl (length (mk_link (fst x) outa :: nil)) in Hle.
        pose proof (filter_partition_length _ incf (nt_links (enc_net (encode_aux M (((0, 2) :: nil) :: nil) 1 0)))) as Hp.
        assert (Hinc_len : length (filter (fun l : port_ref * port_ref => (Net.port_ref_eqb (fst l) (0, 2) || Net.port_ref_eqb (snd l) (0, 2))%bool) (nt_links (enc_net (encode_aux M (((0, 2) :: nil) :: nil) 1 0)))) <= 1).
        { apply (filter_incident_le1 _ Hwf (0, 2) _ Hrb_incl Hrb_nd). }
        unfold incf in Hle, Hp. lia. }
      assert (Hdec2 : decode_port_fuel (length (nt_links (raw_splice idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka rule_ia_ia)))
              (raw_splice idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka rule_ia_ia)
              (binder_rewire 0 outa (enc_out (encode_aux M (((0, 2) :: nil) :: nil) 1 0))) (nil ++ nil)
              = Some (subst_rec M N 0)).
      { apply (idx_decode_subst M N (((0, 2) :: nil) :: nil) nil 1 kf 0 1 0
              (raw_splice idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka rule_ia_ia)
              0 ka outa nil nil
              (length (nt_links (raw_splice idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka rule_ia_ia))) 0 0).
        - exact Hwfsp.
        - exact Hext_b.
        - reflexivity.
        - simpl. reflexivity.
        - simpl. apply NoDup_nil.
        - intros r Hin. simpl in Hin. destruct Hin.
        - lia.
        - lia.
        - lia.
        - rewrite Hb. simpl. lia.
        - rewrite Hb. simpl. lia.
        - rewrite Ha. reflexivity.
        - intros i p Hin Hi. exfalso. lia.
        - intros i p Hin Heqi. destruct i as [|i']; [| discriminate Heqi].
          simpl in Hin. destruct Hin as [Heq2 | Hin]; [| destruct Hin].
          exists 0. split; [lia | left; symmetry; exact Heq2].
        - intros i p Hin Hi. destruct i as [|[|i']].
          + lia.
          + simpl in Hin. destruct Hin.
          + cbv [nth] in Hin. destruct Hin.
        - intros i p Hin Hne. destruct i as [|[|i']].
          + exfalso. apply Hne. reflexivity.
          + simpl in Hin. destruct Hin.
          + cbv [nth] in Hin. destruct Hin.
        - intros r Hin. simpl in Hin. destruct Hin.
        - exact Hfreshb.
        - exact Hnodupb.
        - exact Hadb.
        - exact Hrangeb.
        - intros i p Hin. destruct i; simpl in Hin; destruct Hin.
        - intros pr Hin. simpl in Hin. destruct Hin.
        - simpl. apply NoDup_nil.
        - exact HadN.
        - exact HN.
        - intros pref' f' Hnd Hfr Hnid Hf'. rewrite Ha. simpl. exact (Harg pref' f' Hnd Hfr Hnid Hf').
        - exact Hfuel. }
      rewrite Hb in Hdec2. cbn [enc_out] in Hdec2. change (nil ++ nil) with (@nil port_ref) in Hdec2.
      assert (Habs_net : netf = idx_add_link (idx_add_agent netb 0 IA) (mk_link (0, 1) outb)).
      { assert (Htmp : enc_net (encode_aux (Abs M) nil 0 0) = idx_add_link (idx_add_agent netb 0 IA) (mk_link (0, 1) outb)).
        { simpl (encode_aux (Abs M) nil 0 0). rewrite Hlen. cbv iota. cbn [enc_net]. repeat f_equal; try (exact (f_equal enc_net Hb)); try (exact (f_equal enc_out Hb)). }
        rewrite Hf in Htmp. simpl in Htmp. exact Htmp. }
      assert (H01 : exists l, In l (nt_links (enc_net (encode_aux (App (Abs M) N) nil 0 0))) /\ link_end l (0, 1) /\ link_end l outb).
      { exists (mk_link (0, 1) outb). split; [| split].
        + apply (enc_links_subset_App_l (Abs M) N nil 0 0). rewrite Hf. simpl. rewrite Habs_net. simpl. left. reflexivity.
        + apply (proj1 (mk_link_ends (0, 1) outb)).
        + apply (proj2 (mk_link_ends (0, 1) outb)). }
      assert (H02 : exists l, In l (nt_links (enc_net (encode_aux (App (Abs M) N) nil 0 0))) /\ link_end l (0, 2)).
      { destruct (abs_binder2_incident M nil 0 0) as [l [Hin Hend]].
        exists l. split; [| exact Hend].
        apply (enc_links_subset_App_l (Abs M) N nil 0 0). exact Hin. }
      assert (Hka2 : exists l, In l (nt_links (enc_net (encode_aux (App (Abs M) N) nil 0 0))) /\ link_end l (ka, 2) /\ link_end l outa).
      { exists ltop. split; [exact Hltop | split; [exact Hltop1 | exact Hltop2]]. }
      assert (Htl : tl ctxb = nil).
      { pose proof (idx_encode_aux_ctx_length M (((0, 2) :: nil) :: nil) 1 0) as Hlc. rewrite Hb in Hlc. simpl in Hlc.
        destruct ctxb as [|e ctxb']; [simpl in Hlc; discriminate Hlc | simpl].
        destruct ctxb' as [|e' ctxb'']; [reflexivity | simpl in Hlc; discriminate Hlc]. }
      assert (Hlab0 : agent_label idx_agent (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 = Some IA).
      { apply (agent_label_In idx_agent idx_arity _ Hwf 0 IA).
        apply (enc_agents_subset_App_l (Abs M) N nil 0 0). rewrite Hf. simpl. rewrite Habs_net. simpl. left. reflexivity. }
      assert (Htop_agent : forall (f a : lambda) (ctx : list (list port_ref)) (k lvl : nat),
        In (enc_k (encode_aux a (enc_ctx (encode_aux f ctx k lvl)) (enc_k (encode_aux f ctx k lvl)) (S lvl)), IA)
        (nt_agents (enc_net (encode_aux (App f a) ctx k lvl)))).
      { intros f a ctx k lvl. cbn [enc_net encode_aux]. simpl. left. reflexivity. }
      assert (Hagka : In (ka, IA) (nt_agents (enc_net (encode_aux (App (Abs M) N) nil 0 0)))).
      { pose proof (Htop_agent (Abs M) N nil 0 0) as Ht. rewrite Hf in Ht. cbn [enc_ctx enc_k] in Ht. rewrite Ha in Ht. cbn [enc_k] in Ht. exact Ht. }
      assert (Hlabka : agent_label idx_agent (enc_net (encode_aux (App (Abs M) N) nil 0 0)) ka = Some IA).
      { apply (agent_label_In idx_agent idx_arity _ Hwf ka IA). exact Hagka. }
      assert (Houtf : outf = (0, 0)).
      { pose proof (enc_out_Abs M nil 0 0) as Ho. rewrite Hf in Ho. exact Ho. }
      assert (Htop_link0 : forall (f a : lambda) (ctx : list (list port_ref)) (k lvl : nat),
        In (mk_link (enc_k (encode_aux a (enc_ctx (encode_aux f ctx k lvl)) (enc_k (encode_aux f ctx k lvl)) (S lvl)), 0)
             (enc_out (encode_aux f ctx k lvl)))
        (nt_links (enc_net (encode_aux (App f a) ctx k lvl)))).
      { intros f a ctx k lvl. cbn [enc_net encode_aux]. simpl. right. left. reflexivity. }
      assert (H00 : exists l, In l (nt_links (enc_net (encode_aux (App (Abs M) N) nil 0 0))) /\ link_end l (0, 0) /\ link_end l (ka, 0)).
      { pose proof (Htop_link0 (Abs M) N nil 0 0) as Ht. rewrite Hf in Ht. cbn [enc_ctx enc_k enc_out] in Ht. rewrite Ha in Ht. cbn [enc_k enc_out] in Ht.
        exists (mk_link (ka, 0) outf). split; [exact Ht | split].
        - rewrite Houtf. apply (proj2 (mk_link_ends (ka, 0) (0, 0))).
        - apply (proj1 (mk_link_ends (ka, 0) outf)). }
      assert (HoutApp : enc_out (encode_aux (App (Abs M) N) nil 0 0) = (ka, 1)).
      { rewrite enc_out_App. rewrite Hf. cbn [enc_ctx enc_k]. rewrite Ha. reflexivity. }
      assert (Hif : interface idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) = (ka, 1) :: nil).
      { pose proof (idx_encode_interface_singleton (App (Abs M) N) (conj HM HN)) as Hsi.
        unfold encode in Hsi. rewrite HoutApp in Hsi. exact Hsi. }
      assert (Hnotused : ~ port_used idx_agent (enc_net (encode_aux (App (Abs M) N) nil 0 0)) (ka, 1)).
      { assert (Hin : In (ka, 1) (interface idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)))) by (rewrite Hif; left; reflexivity).
        destruct (interface_free idx_agent idx_arity _ Hwf (ka, 1) Hin) as [la [_ [_ Hnu]]]. exact Hnu. }
      assert (Honly : forall q, is_free idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) q -> q = (ka, 1)).
      { intros q Hfree. pose proof (free_in_interface idx_agent idx_arity _ Hwf q Hfree) as Hin.
        rewrite Hif in Hin. destruct Hin as [Heq | Hin]; [symmetry; exact Heq | destruct Hin]. }
      assert (Hiface : interface idx_agent idx_arity (raw_splice idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka rule_ia_ia) = binder_rewire 0 outa outb :: nil).
      { apply (splice_interface_entry (enc_net (encode_aux (App (Abs M) N) nil 0 0)) Hwf ka outb outa).
        - lia.
        - destruct Houtb_or as [Hge | Heq]; [left; lia | right; exact Heq].
        - lia.
        - exact Houta0.
        - exact HoutaKa.
        - exact H01.
        - exact H02.
        - exact Hka2.
        - exact H00.
        - exact Hnotused.
        - exact Hlab0.
        - exact Hlabka.
        - exact Honly.
        - exact Hwfsp. }
      unfold decode. cbn [enc_ctx enc_k] in |- *. rewrite Ha in |- *. cbn [enc_k] in |- *. rewrite Hiface. unfold decode_port. rewrite Hdec2. reflexivity.
- destruct (build_tree (occ_levels M 0 0) 1 0) as [o | tnet troot tports tk] eqn:Htree.
  + exfalso.
    pose proof (build_tree_aux_spec (length (occ_levels M 0 0)) (occ_levels M 0 0) 1 0 ltac:(lia) ltac:(lia)) as Hspec.
    change (build_tree_aux (length (occ_levels M 0 0)) (occ_levels M 0 0) 1 0) with (build_tree (occ_levels M 0 0) 1 0) in Hspec.
    rewrite Htree in Hspec. destruct Hspec as [Hl _]. simpl in Hlen. lia.
  + destruct (encode_aux M (tports :: nil) tk 0) as [netb outb ctxb kb] eqn:Hb.
    pose proof (build_tree_node_spec (occ_levels M 0 0) 1 0 ltac:(lia)) as Hspec.
    destruct Hspec as [tnet0 [troot0 [tports0 [tk0 [Heq [Hpl [Hndp [Hroot0 [Hk [Hagb Hpb]]]]]]]]]].
    rewrite Htree in Heq. injection Heq as Htk Htp Htr Htn. subst tnet0 troot0 tports0 tk0.
    assert (Hfreshb : idx_ctx_fresh (tports :: nil) tk).
    { intros pr Hin. unfold flat_ctx in Hin. simpl in Hin. rewrite app_nil_r in Hin.
      pose proof (Hpb pr Hin) as [_ Hlt]. exact Hlt. }
    assert (Hnodupb : idx_ctx_nodup (tports :: nil)).
    { unfold idx_ctx_nodup, flat_ctx. simpl. rewrite app_nil_r. exact Hndp. }
    assert (Hadb : ctx_adequate M (tports :: nil)).
    { intros i Hi. simpl in Hi. destruct i as [|i']; [|lia].
      change (nth_entry (tports :: nil) 0) with tports.
      rewrite <- (occ_levels_length M 0 0). rewrite Hpl. lia. }
    assert (Hrangeb : idx_in_range M 1) by exact HM.
    assert (Hkb : enc_k (encode_aux (Abs M) nil 0 0) = kb).
    { simpl (encode_aux (Abs M) nil 0 0). rewrite Hlen. cbv iota. cbn [enc_k].
      change (build_tree_aux (length (occ_levels M 0 0)) (occ_levels M 0 0) 1 0) with (build_tree (occ_levels M 0 0) 1 0).
      rewrite Htree. cbn [tree_res_ports]. exact (f_equal enc_k Hb). }
    assert (Hkf_eq : kf = kb).
    { rewrite Hf in Hkb. cbn [enc_k] in Hkb. exact Hkb. }
    assert (Houtb_ge : 1 <= fst outb).
    { pose proof (idx_encode_aux_net_ok M (tports :: nil) tk 0 Hfreshb Hnodupb Hadb Hrangeb) as Hokb.
      cbv zeta in Hokb. cbn [enc_net enc_out enc_ctx enc_k] in Hokb. rewrite Hb in Hokb. cbn [enc_net enc_out enc_ctx enc_k] in Hokb.
      destruct (proj1 (nok_out_valid idx_agent idx_arity netb (flat_ctx (tports :: nil)) (flat_ctx ctxb) outb tk kb Hokb)) as [Hhas | Hin].
      - pose proof (nok_ids idx_agent idx_arity netb (flat_ctx (tports :: nil)) (flat_ctx ctxb) outb tk kb Hokb (fst outb) Hhas) as [H1 _]. lia.
      - unfold flat_ctx in Hin. simpl in Hin. rewrite app_nil_r in Hin. pose proof (Hpb outb Hin) as [Hge _]. exact Hge. }
    assert (Houtb_lt : fst outb < kb).
    { pose proof (enc_out_fst_lt M (tports :: nil) tk 0 Hfreshb Hnodupb Hadb Hrangeb) as Hlt. rewrite Hb in Hlt. exact Hlt. }
    assert (Htk_le_kb : tk <= kb).
    { pose proof (idx_enc_k_ge M (tports :: nil) tk 0) as Hge. rewrite Hb in Hge. cbn [enc_k] in Hge. exact Hge. }
    assert (Htree3 : length (occ_levels M 0 0) >= 2 /\
                   exists (tnet : Net idx_agent) (troot : port_ref) (tports0 : list port_ref) (tk0 : nat),
                     build_tree (occ_levels M 0 0) 1 0 = NodeRes tnet troot tports0 tk0 /\
                     tports :: nil = tports0 :: nil /\ tk = tk0).
    { split.
      - lia.
      - exists tnet. exists troot. exists tports. exists tk.
        split; [exact Htree | split; [reflexivity | reflexivity]]. }
    assert (Hext_b : idx_splice_extends
                 (raw_splice idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka rule_ia_ia)
                 (enc_net (encode_aux M (tports :: nil) tk 0)) 0 ka outa).
    { apply (body_splice_extends (enc_net (encode_aux (App (Abs M) N) nil 0 0)) Hwf 0 ka Hwfsp
           M (tports :: nil) tk 0 outa).
      - lia.
      - intros a lbl Hin.
        apply (enc_agents_subset_App_l (Abs M) N nil 0 0 a lbl).
        apply (enc_agents_subset_Abs_body M nil 0 0 (tports :: nil) tk (or_intror (or_intror Htree3)) a lbl). exact Hin.
      - intros l Hin.
        apply (enc_links_subset_App_l (Abs M) N nil 0 0 l).
        apply (enc_links_subset_Abs_body M nil 0 0 (tports :: nil) tk (or_intror (or_intror Htree3)) l). exact Hin.
      - exact Hfreshb.
      - exact Hnodupb.
      - exact Hadb.
      - exact Hrangeb.
      - rewrite Hb. simpl. lia.
      - rewrite Hb. simpl. lia.
      - exact Houta0.
      - exact HoutaKa.
      - intros q Hq. unfold flat_ctx in Hq. simpl in Hq. rewrite app_nil_r in Hq.
        right. pose proof (Hpb q Hq) as [Hge _]. lia.
      - exists ltop. split; [exact Hltop | split; [exact Hltop1 | exact Hltop2]]. }
    assert (Habs_net : netf = idx_add_link (idx_add_link (idx_add_agent (idx_join tnet netb) 0 IA) (mk_link (0, 1) outb)) (mk_link (0, 2) troot)).
    { assert (Htmp : enc_net (encode_aux (Abs M) nil 0 0) = idx_add_link (idx_add_link (idx_add_agent (idx_join tnet netb) 0 IA) (mk_link (0, 1) outb)) (mk_link (0, 2) troot)).
      { simpl (encode_aux (Abs M) nil 0 0). rewrite Hlen. cbv iota. rewrite Htree. cbn [enc_net]. rewrite Hb. cbn [enc_net enc_out enc_k]. reflexivity. }
      rewrite Hf in Htmp. simpl in Htmp. exact Htmp. }
    assert (H01 : exists l, In l (nt_links (enc_net (encode_aux (App (Abs M) N) nil 0 0))) /\ link_end l (0, 1) /\ link_end l outb).
    { exists (mk_link (0, 1) outb). split; [| split].
      + apply (enc_links_subset_App_l (Abs M) N nil 0 0). rewrite Hf. simpl. rewrite Habs_net. simpl. right. left. reflexivity.
      + apply (proj1 (mk_link_ends (0, 1) outb)).
      + apply (proj2 (mk_link_ends (0, 1) outb)). }
    assert (H02 : exists l, In l (nt_links (enc_net (encode_aux (App (Abs M) N) nil 0 0))) /\ link_end l (0, 2)).
    { exists (mk_link (0, 2) troot). split; [| apply (proj1 (mk_link_ends (0, 2) troot))].
      apply (enc_links_subset_App_l (Abs M) N nil 0 0). rewrite Hf. simpl. rewrite Habs_net. simpl. left. reflexivity. }
    assert (Ht_net : tnet = tree_res_net (build_tree_aux (length (occ_levels M 0 0)) (occ_levels M 0 0) 1 0)).
    { change (build_tree_aux (length (occ_levels M 0 0)) (occ_levels M 0 0) 1 0) with (build_tree (occ_levels M 0 0) 1 0). rewrite Htree. reflexivity. }
    assert (Hnext : tree_res_next (build_tree_aux (length (occ_levels M 0 0)) (occ_levels M 0 0) 1 0) 1 = tk).
    { change (build_tree_aux (length (occ_levels M 0 0)) (occ_levels M 0 0) 1 0) with (build_tree (occ_levels M 0 0) 1 0). rewrite Htree. reflexivity. }
    assert (Ht_ext : idx_splice_extends
                 (raw_splice idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka rule_ia_ia)
                 (tree_res_net (build_tree_aux (length (occ_levels M 0 0)) (occ_levels M 0 0) 1 0)) 0 ka outa).
    { apply (idx_splice_extends_of (enc_net (encode_aux (App (Abs M) N) nil 0 0)) Hwf 0 ka Hwfsp
           (tree_res_net (build_tree_aux (length (occ_levels M 0 0)) (occ_levels M 0 0) 1 0)) outa).
      - intros a lbl Hin. rewrite <- Ht_net in Hin.
        split; [| split].
        + apply (enc_agents_subset_App_l (Abs M) N nil 0 0). rewrite Hf. simpl. rewrite Habs_net. simpl. right. apply in_or_app. left. exact Hin.
        + pose proof (Hagb a lbl Hin) as [Hge _]. lia.
        + pose proof (Hagb a lbl Hin) as [_ Hlt]. lia.
      - intros l Hin. rewrite <- Ht_net in Hin.
        apply (enc_links_subset_App_l (Abs M) N nil 0 0). rewrite Hf. simpl. rewrite Habs_net. simpl. right. right. apply in_or_app. left. exact Hin.
      - intros l pr q Hlin Hend_pr Hend_q _ _ _.
        right. split.
        + pose proof (tree_link_end_range (length (occ_levels M 0 0)) (occ_levels M 0 0) 1 0 l ltac:(lia) Hlin q Hend_q) as [Hge _]. lia.
        + pose proof (tree_link_end_range (length (occ_levels M 0 0)) (occ_levels M 0 0) 1 0 l ltac:(lia) Hlin q Hend_q) as [_ Hlt]. rewrite Hnext in Hlt. lia. }
    assert (Hl02 : In (mk_link (0, 2) troot) (nt_links (enc_net (encode_aux (App (Abs M) N) nil 0 0)))).
    { apply (enc_links_subset_App_l (Abs M) N nil 0 0). rewrite Hf. simpl. rewrite Habs_net. simpl. left. reflexivity. }
    assert (Hres02 : resolve_wire_endpoint_ho idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka rule_ia_ia 4 (0, 2) = Some (1, 0)).
    { apply (resolve_eq_of_link_port0 (enc_net (encode_aux (App (Abs M) N) nil 0 0)) Hwf 0 ka (mk_link (0, 2) troot) (0, 2) 1).
      - exact Hl02.
      - apply (proj1 (mk_link_ends (0, 2) troot)).
      - rewrite Hroot0. apply (proj2 (mk_link_ends (0, 2) (1, 0))).
      - discriminate. }
    assert (Hreska2 : resolve_wire_endpoint_ho idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka rule_ia_ia 4 (ka, 2) = Some outa).
    { apply (resolve_eq_of_link (enc_net (encode_aux (App (Abs M) N) nil 0 0)) Hwf 0 ka ltop (ka, 2) outa).
      - exact Hltop.
      - exact Hltop1.
      - exact Hltop2.
      - intro Heq. pose proof (f_equal fst Heq) as Hfst. simpl in Hfst. lia.
      - exact Houta0.
      - exact HoutaKa. }
    assert (Hwire10 : In (mk_link (1, 0) outa) (nt_links (raw_splice idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka rule_ia_ia))).
    { apply (splice_wire_link_gen _ 0 ka (1, 0) outa Hres02 Hreska2). }
    assert (Hlp10 : link_partner (raw_splice idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka rule_ia_ia) (1, 0) = Some outa).
    { apply (mk_link_partner_find _ Hwfsp (1, 0) outa Hwire10). intro Heq. pose proof (f_equal fst Heq) as Hfst. simpl in Hfst. lia. }
    assert (HndT : NoDup (nt_links tnet)).
    { rewrite Ht_net. apply (tree_links_nodup (length (occ_levels M 0 0)) (occ_levels M 0 0) 1 0 ltac:(lia)). }
    assert (HndL : NoDup (nt_links tnet ++ nt_links (enc_net (encode_aux M (tports :: nil) tk 0)) ++ nt_links (enc_net (encode_aux N nil kf 1)))).
    { apply NoDup_app.
      - exact HndT.
      - apply NoDup_app.
        + apply (enc_links_nodup M (tports :: nil) tk 0 Hfreshb Hnodupb Hadb Hrangeb).
        + apply (enc_links_nodup N nil kf 1 Hfreshf Hnodupf HadN HN).
        + intros l Hlb Hl2. destruct l as [[a1 p1] [a2 p2]].
          pose proof (enc_link_end_range M (tports :: nil) tk 0 Hfreshb Hnodupb Hadb Hrangeb ((a1, p1), (a2, p2)) (a1, p1) Hlb (or_introl eq_refl)) as Hr1.
          rewrite Hb in Hr1. simpl in Hr1.
          pose proof (enc_link_end_ge_or_ctx N nil kf 1 Hfreshf Hnodupf HadN HN ((a1, p1), (a2, p2)) (a1, p1) Hl2 (or_introl eq_refl)) as Hg.
          simpl in Hg. destruct Hg as [Hg | Hg]; [lia | destruct Hg].
      - intros l Hlt Hl2. apply in_app_or in Hl2. destruct Hl2 as [Hlb | Hla].
        + destruct l as [[a1 p1] [a2 p2]]. rewrite Ht_net in Hlt.
          destruct (tree_link_form (length (occ_levels M 0 0)) (occ_levels M 0 0) 1 0 ((a1, p1), (a2, p2)) ltac:(lia) Hlt) as [a [b [p [Hp [[Hend1 Hend2] [Ha1 [Ha2 [Hb1 Hb2]]]]]]]].
          rewrite Hnext in Ha2, Hb2.
          assert (Hctx2 : In (b, 0) (flat_ctx (tports :: nil))).
          { pose proof (enc_link_end_ge_or_ctx M (tports :: nil) tk 0 Hfreshb Hnodupb Hadb Hrangeb ((a1, p1), (a2, p2)) (b, 0) Hlb Hend2) as Hg.
            destruct Hg as [Hg | Hg]; [simpl in Hg; lia | exact Hg]. }
          unfold flat_ctx in Hctx2. simpl in Hctx2. rewrite app_nil_r in Hctx2.
          assert (Hpsnd : snd (b, 0) = 1 \/ snd (b, 0) = 2).
          { apply (tree_ports_snd (length (occ_levels M 0 0)) (occ_levels M 0 0) 1 0 nil (b, 0) (fun q Hq => match Hq with end)).
            change (tree_res_ports (build_tree_aux (length (occ_levels M 0 0)) (occ_levels M 0 0) 1 0) nil) with (tree_res_ports (build_tree (occ_levels M 0 0) 1 0) nil).
            rewrite Htree. exact Hctx2. }
          simpl in Hpsnd. destruct Hpsnd; discriminate.
        + destruct l as [[a1 p1] [a2 p2]]. rewrite Ht_net in Hlt.
          pose proof (tree_link_end_range (length (occ_levels M 0 0)) (occ_levels M 0 0) 1 0 ((a1, p1), (a2, p2)) ltac:(lia) Hlt (a1, p1) (or_introl eq_refl)) as [_ Hlt1].
          rewrite Hnext in Hlt1. simpl in Hlt1.
          pose proof (enc_link_end_ge_or_ctx N nil kf 1 Hfreshf Hnodupf HadN HN ((a1, p1), (a2, p2)) (a1, p1) Hla (or_introl eq_refl)) as Hg.
          destruct Hg as [Hg | Hg]; [simpl in Hg; lia | simpl in Hg; destruct Hg]. }
    assert (Hfuel : length (nt_links (enc_net (encode_aux M (tports :: nil) tk 0))) + length (nt_links (enc_net (encode_aux N nil kf 1))) + (length (nt_links tnet) + 1) + 0 <= length (nt_links (raw_splice idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka rule_ia_ia))).
    { pose proof (splice_links_length_le
               (enc_net (encode_aux (App (Abs M) N) nil 0 0)) Hwf 0 ka
               (nt_links tnet ++ nt_links (enc_net (encode_aux M (tports :: nil) tk 0)) ++ nt_links (enc_net (encode_aux N nil kf 1))) (mk_link (1, 0) outa :: nil)) as Hle.
      assert (HndE : NoDup (mk_link (1, 0) outa :: nil)).
      { apply NoDup_cons; [intros Hin; destruct Hin | apply NoDup_nil]. }
      assert (Hsurv : forall l, In l (nt_links tnet ++ nt_links (enc_net (encode_aux M (tports :: nil) tk 0)) ++ nt_links (enc_net (encode_aux N nil kf 1))) ->
                 In l (nt_links (enc_net (encode_aux (App (Abs M) N) nil 0 0)))
                 /\ (forall e, link_end l e -> fst e <> 0 /\ fst e <> ka)).
      { intros l Hin. apply in_app_or in Hin. destruct Hin as [Hlt | Hin].
        - split.
          + apply (enc_links_subset_App_l (Abs M) N nil 0 0). rewrite Hf. simpl. rewrite Habs_net. simpl. right. right. apply in_or_app. left. exact Hlt.
          + intros e Hend. split.
            * assert (HltT : In l (nt_links (tree_res_net (build_tree_aux (length (occ_levels M 0 0)) (occ_levels M 0 0) 1 0)))) by (rewrite <- Ht_net; exact Hlt).
              pose proof (tree_link_end_range (length (occ_levels M 0 0)) (occ_levels M 0 0) 1 0 l ltac:(lia) HltT e Hend) as [Hge _]. lia.
            * assert (HltT : In l (nt_links (tree_res_net (build_tree_aux (length (occ_levels M 0 0)) (occ_levels M 0 0) 1 0)))) by (rewrite <- Ht_net; exact Hlt).
              pose proof (tree_link_end_range (length (occ_levels M 0 0)) (occ_levels M 0 0) 1 0 l ltac:(lia) HltT e Hend) as [_ Hlt2]. rewrite Hnext in Hlt2. lia.
        - apply in_app_or in Hin. destruct Hin as [Hlb | Hla].
          + split.
            * rewrite Hb in Hlb. apply (enc_links_subset_App_l (Abs M) N nil 0 0). rewrite Hf. simpl. rewrite Habs_net. simpl. right. right. apply in_or_app. right. exact Hlb.
            * intros e Hend. split.
              -- pose proof (enc_link_end_ge_or_ctx M (tports :: nil) tk 0 Hfreshb Hnodupb Hadb Hrangeb l e Hlb Hend) as Hg.
                 destruct Hg as [Hg | Hg]; [lia |]. simpl in Hg. rewrite app_nil_r in Hg. pose proof (Hpb e Hg) as [Hge _]. lia.
              -- pose proof (enc_link_end_range M (tports :: nil) tk 0 Hfreshb Hnodupb Hadb Hrangeb l e Hlb Hend) as Hr. rewrite Hb in Hr. simpl in Hr. lia.
          + split.
            * apply (enc_links_subset_App_r (Abs M) N nil 0 0). rewrite Hf. cbn [enc_ctx enc_k]. exact Hla.
            * intros e Hend. split.
              -- pose proof (enc_link_end_ge_or_ctx N nil kf 1 Hfreshf Hnodupf HadN HN l e Hla Hend) as Hg. destruct Hg as [Hg | Hg]; [lia | simpl in Hg; destruct Hg].
              -- pose proof (enc_link_end_range N nil kf 1 Hfreshf Hnodupf HadN HN l e Hla Hend) as Hr. rewrite Ha in Hr. cbn [enc_k] in Hr. lia. }
      assert (Hextra : forall l, In l (mk_link (1, 0) outa :: nil) ->
                          In l (nt_links (raw_splice idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka rule_ia_ia))).
      { intros l Hl. destruct Hl as [Heq | Hl]; [subst l; exact Hwire10 | destruct Hl]. }
      assert (Hdisj : forall l1, In l1 (nt_links tnet ++ nt_links (enc_net (encode_aux M (tports :: nil) tk 0)) ++ nt_links (enc_net (encode_aux N nil kf 1))) ->
                          forall l2, In l2 (mk_link (1, 0) outa :: nil) -> l1 <> l2).
      { intros l1 HinL l2 HinE. destruct HinE as [Heq2 | HinE]; [| destruct HinE]. subst l2.
        intro Heq. assert (Hl1W : In l1 (nt_links (enc_net (encode_aux (App (Abs M) N) nil 0 0)))).
        { destruct (Hsurv l1 HinL) as [Hw _]. exact Hw. }
        assert (Hend10 : link_end l1 (1, 0)).
        { rewrite Heq. apply (proj1 (mk_link_ends (1, 0) outa)). }
        assert (Hlw : In (mk_link (0, 2) troot) (nt_links (enc_net (encode_aux (App (Abs M) N) nil 0 0)))).
        { apply (enc_links_subset_App_l (Abs M) N nil 0 0). rewrite Hf. simpl. rewrite Habs_net. simpl. left. reflexivity. }
        assert (Hwirel : link_end (mk_link (0, 2) troot) (1, 0)).
        { rewrite Hroot0. apply (proj2 (mk_link_ends (0, 2) (1, 0))). }
        assert (Hlx : l1 = mk_link (0, 2) troot).
        { pose proof (wf_ports_puamo (enc_net (encode_aux (App (Abs M) N) nil 0 0)) Hwf (1, 0) (mk_link (0, 2) troot) l1 Hlw Hl1W Hwirel Hend10) as Hpu. symmetry. exact Hpu. }
        assert (Hend02 : link_end l1 (0, 2)).
        { rewrite Hlx. apply (proj1 (mk_link_ends (0, 2) troot)). }
        apply in_app_or in HinL. destruct HinL as [Hlt | HinL].
        - assert (HltT : In l1 (nt_links (tree_res_net (build_tree_aux (length (occ_levels M 0 0)) (occ_levels M 0 0) 1 0)))) by (rewrite <- Ht_net; exact Hlt).
          pose proof (tree_link_end_range (length (occ_levels M 0 0)) (occ_levels M 0 0) 1 0 l1 ltac:(lia) HltT (0, 2) Hend02) as [Hge _]. simpl in Hge. lia.
        - apply in_app_or in HinL. destruct HinL as [Hlb | Hla].
          + pose proof (enc_link_end_ge_or_ctx M (tports :: nil) tk 0 Hfreshb Hnodupb Hadb Hrangeb l1 (0, 2) Hlb Hend02) as Hg.
            destruct Hg as [Hg | Hg]; [simpl in Hg; lia |]. simpl in Hg. rewrite app_nil_r in Hg. pose proof (Hpb (0, 2) Hg) as [Hge _]. simpl in Hge. lia.
          + pose proof (enc_link_end_ge_or_ctx N nil kf 1 Hfreshf Hnodupf HadN HN l1 (0, 2) Hla Hend02) as Hg.
            destruct Hg as [Hg | Hg]; [simpl in Hg; lia | simpl in Hg; destruct Hg]. }
      specialize (Hle HndL HndE Hsurv Hextra Hdisj).
      rewrite length_app in Hle. rewrite length_app in Hle. simpl (length (mk_link (1, 0) outa :: nil)) in Hle. lia. }
    assert (Ht_extends : idx_extends
                 (raw_splice idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka rule_ia_ia)
                 (tree_res_net (build_tree_aux (length (occ_levels M 0 0)) (occ_levels M 0 0) 1 0))).
    { split.
      - intros a lbl Hin.
        assert (Hin0 : In (a, lbl) (nt_agents tnet)) by (rewrite Ht_net; exact Hin).
        pose proof (Hagb a lbl Hin0) as [H1 H2].
        apply agent_label_Some_In. apply (proj1 Ht_ext a lbl Hin); lia.
      - intros l Hin.
        assert (Hin0 : In l (nt_links tnet)) by (rewrite Ht_net; exact Hin).
        apply (splice_survives_link (enc_net (encode_aux (App (Abs M) N) nil 0 0)) Hwf 0 ka l).
        + apply (enc_links_subset_App_l (Abs M) N nil 0 0). rewrite Hf. simpl. rewrite Habs_net. simpl. right. right. apply in_or_app. left. exact Hin0.
        + intros e Hend. split.
          * pose proof (tree_link_end_range (length (occ_levels M 0 0)) (occ_levels M 0 0) 1 0 l ltac:(lia) Hin e Hend) as [Hge _]. lia.
          * pose proof (tree_link_end_range (length (occ_levels M 0 0)) (occ_levels M 0 0) 1 0 l ltac:(lia) Hin e Hend) as [_ Hlt2]. rewrite Hnext in Hlt2. lia. }
    assert (HID : exists l0 d1 d2 : Z, agent_label idx_agent (raw_splice idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka rule_ia_ia) 1 = Some (ID l0 d1 d2)).
    { pose proof (idx_tree_child_ID_label (length (occ_levels M 0 0)) (occ_levels M 0 0) 1 0
                  (raw_splice idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka rule_ia_ia) Hwfsp Ht_extends ltac:(lia) ltac:(lia)) as Hcid.
      change (build_tree_aux (length (occ_levels M 0 0)) (occ_levels M 0 0) 1 0) with (build_tree (occ_levels M 0 0) 1 0) in Hcid.
      rewrite Htree in Hcid. exact Hcid. }
    assert (Hdec2 : decode_port_fuel (length (nt_links (raw_splice idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka rule_ia_ia)))
              (raw_splice idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka rule_ia_ia)
              (binder_rewire 0 outa (enc_out (encode_aux M (tports :: nil) tk 0))) (nil ++ nil)
              = Some (subst_rec M N 0)).
    { apply (idx_decode_subst M N (tports :: nil) nil tk kf 0 1 0
              (raw_splice idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka rule_ia_ia)
              0 ka outa nil nil
              (length (nt_links (raw_splice idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka rule_ia_ia))) (length (nt_links tnet) + 1) 0).
      - exact Hwfsp.
      - exact Hext_b.
      - reflexivity.
      - simpl. reflexivity.
      - simpl. apply NoDup_nil.
      - intros r Hin. simpl in Hin. destruct Hin.
      - lia.
      - lia.
      - lia.
      - rewrite Hb. simpl. lia.
      - rewrite Hb. simpl. lia.
      - rewrite Ha. reflexivity.
      - intros i p Hin Hi. exfalso. lia.
      - intros i p Hin Heqi. destruct i as [|i']; [| discriminate Heqi].
        simpl in Hin.
        pose proof (idx_tree_main_linked_splice (length (occ_levels M 0 0)) (occ_levels M 0 0) 1 0
                    (raw_splice idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka rule_ia_ia) 0 ka outa
                    ltac:(lia) Ht_ext
                    (fun a lbl Hag => ltac:(rewrite <- Ht_net in Hag; pose proof (Hagb a lbl Hag) as [_ H2]; lia))
                    ltac:(lia) ltac:(lia)) as Hmain.
        change (build_tree_aux (length (occ_levels M 0 0)) (occ_levels M 0 0) 1 0) with (build_tree (occ_levels M 0 0) 1 0) in Hmain.
        rewrite Htree in Hmain. cbn [tree_res_net] in Hmain.
        destruct (Hmain p Hin) as [l [Hlb Hch]]. exists (S l). split; [lia | right].
        destruct Hch as [Hch | Hch].
        + apply (dup_chain_len_extend _ _ _ l 1 outa Hch (or_introl eq_refl) HID Hlp10).
        + apply (dup_chain_len_extend _ _ _ l 1 outa Hch (or_intror eq_refl) HID Hlp10).
      - intros i p Hin Hi. destruct i as [|[|i']].
        + lia.
        + simpl in Hin. destruct Hin.
        + cbv [nth] in Hin. destruct Hin.
      - intros i p Hin Hne. destruct i as [|[|i']].
        + exfalso. apply Hne. reflexivity.
        + simpl in Hin. destruct Hin.
        + cbv [nth] in Hin. destruct Hin.
      - intros r Hin. simpl in Hin. destruct Hin.
      - exact Hfreshb.
      - exact Hnodupb.
      - exact Hadb.
      - exact Hrangeb.
      - intros i p Hin. destruct i; simpl in Hin; destruct Hin.
      - intros pr Hin. simpl in Hin. destruct Hin.
      - simpl. apply NoDup_nil.
      - exact HadN.
      - exact HN.
      - intros pref' f' Hnd Hfr Hnid Hf'. rewrite Ha. simpl. exact (Harg pref' f' Hnd Hfr Hnid Hf').
      - exact Hfuel. }
    rewrite Hb in Hdec2. cbn [enc_out] in Hdec2. change (nil ++ nil) with (@nil port_ref) in Hdec2.
    assert (Hka2 : exists l, In l (nt_links (enc_net (encode_aux (App (Abs M) N) nil 0 0))) /\ link_end l (ka, 2) /\ link_end l outa).
    { exists ltop. split; [exact Hltop | split; [exact Hltop1 | exact Hltop2]]. }
    assert (Htl : tl ctxb = nil).
    { pose proof (idx_encode_aux_ctx_length M (tports :: nil) tk 0) as Hlc. rewrite Hb in Hlc. simpl in Hlc.
      destruct ctxb as [|e ctxb']; [simpl in Hlc; discriminate Hlc | simpl].
      destruct ctxb' as [|e' ctxb'']; [reflexivity | simpl in Hlc; discriminate Hlc]. }
    assert (Hlab0 : agent_label idx_agent (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 = Some IA).
    { apply (agent_label_In idx_agent idx_arity _ Hwf 0 IA).
      apply (enc_agents_subset_App_l (Abs M) N nil 0 0). rewrite Hf. simpl. rewrite Habs_net. simpl. left. reflexivity. }
    assert (Htop_agent : forall (f a : lambda) (ctx : list (list port_ref)) (k lvl : nat),
      In (enc_k (encode_aux a (enc_ctx (encode_aux f ctx k lvl)) (enc_k (encode_aux f ctx k lvl)) (S lvl)), IA)
      (nt_agents (enc_net (encode_aux (App f a) ctx k lvl)))).
    { intros f a ctx k lvl. cbn [enc_net encode_aux]. simpl. left. reflexivity. }
    assert (Hagka : In (ka, IA) (nt_agents (enc_net (encode_aux (App (Abs M) N) nil 0 0)))).
    { pose proof (Htop_agent (Abs M) N nil 0 0) as Ht. rewrite Hf in Ht. cbn [enc_ctx enc_k] in Ht. rewrite Ha in Ht. cbn [enc_k] in Ht. exact Ht. }
    assert (Hlabka : agent_label idx_agent (enc_net (encode_aux (App (Abs M) N) nil 0 0)) ka = Some IA).
    { apply (agent_label_In idx_agent idx_arity _ Hwf ka IA). exact Hagka. }
    assert (Houtf : outf = (0, 0)).
    { pose proof (enc_out_Abs M nil 0 0) as Ho. rewrite Hf in Ho. exact Ho. }
    assert (Htop_link0 : forall (f a : lambda) (ctx : list (list port_ref)) (k lvl : nat),
      In (mk_link (enc_k (encode_aux a (enc_ctx (encode_aux f ctx k lvl)) (enc_k (encode_aux f ctx k lvl)) (S lvl)), 0)
               (enc_out (encode_aux f ctx k lvl)))
      (nt_links (enc_net (encode_aux (App f a) ctx k lvl)))).
    { intros f a ctx k lvl. cbn [enc_net encode_aux]. simpl. right. left. reflexivity. }
    assert (H00 : exists l, In l (nt_links (enc_net (encode_aux (App (Abs M) N) nil 0 0))) /\ link_end l (0, 0) /\ link_end l (ka, 0)).
    { pose proof (Htop_link0 (Abs M) N nil 0 0) as Ht. rewrite Hf in Ht. cbn [enc_ctx enc_k enc_out] in Ht. rewrite Ha in Ht. cbn [enc_k enc_out] in Ht.
      exists (mk_link (ka, 0) outf). split; [exact Ht | split].
      - rewrite Houtf. apply (proj2 (mk_link_ends (ka, 0) (0, 0))).
      - apply (proj1 (mk_link_ends (ka, 0) outf)). }
    assert (HoutApp : enc_out (encode_aux (App (Abs M) N) nil 0 0) = (ka, 1)).
    { rewrite enc_out_App. rewrite Hf. cbn [enc_ctx enc_k]. rewrite Ha. reflexivity. }
    assert (Hif : interface idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) = (ka, 1) :: nil).
    { pose proof (idx_encode_interface_singleton (App (Abs M) N) (conj HM HN)) as Hsi.
      unfold encode in Hsi. rewrite HoutApp in Hsi. exact Hsi. }
    assert (Hnotused : ~ port_used idx_agent (enc_net (encode_aux (App (Abs M) N) nil 0 0)) (ka, 1)).
    { assert (Hin : In (ka, 1) (interface idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)))) by (rewrite Hif; left; reflexivity).
      destruct (interface_free idx_agent idx_arity _ Hwf (ka, 1) Hin) as [la [_ [_ Hnu]]]. exact Hnu. }
    assert (Honly : forall q, is_free idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) q -> q = (ka, 1)).
    { intros q Hfree. pose proof (free_in_interface idx_agent idx_arity _ Hwf q Hfree) as Hin.
      rewrite Hif in Hin. destruct Hin as [Heq | Hin]; [symmetry; exact Heq | destruct Hin]. }
    assert (Hiface : interface idx_agent idx_arity (raw_splice idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka rule_ia_ia) = binder_rewire 0 outa outb :: nil).
    { apply (splice_interface_entry (enc_net (encode_aux (App (Abs M) N) nil 0 0)) Hwf ka outb outa).
      - lia.
      - left. lia.
      - lia.
      - exact Houta0.
      - exact HoutaKa.
      - exact H01.
      - exact H02.
      - exact Hka2.
      - exact H00.
      - exact Hnotused.
      - exact Hlab0.
      - exact Hlabka.
      - exact Honly.
      - exact Hwfsp. }
    unfold decode. cbn [enc_ctx enc_k] in |- *. rewrite Ha in |- *. cbn [enc_k] in |- *. rewrite Hiface. unfold decode_port. rewrite Hdec2. reflexivity.
Qed.

(** The allocated bound of an encoding does not depend on the
    context: allocation only ever increases from [k]. *)
Lemma enc_k_ctx_indep : forall (t : lambda) (ctx1 ctx2 : list (list port_ref)) (k lvl : nat),
  enc_k (encode_aux t ctx1 k lvl) = enc_k (encode_aux t ctx2 k lvl).
Proof.
  induction t as [n | body IH | f IHf a IHa]; intros ctx1 ctx2 k lvl.
  - reflexivity.
  - destruct (length (occ_levels body 0 lvl)) as [|[|n']] eqn:Hlen.
    + simpl (encode_aux (Abs body) ctx1 k lvl). rewrite Hlen. cbv iota. cbn [enc_k].
      simpl (encode_aux (Abs body) ctx2 k lvl). rewrite Hlen. cbv iota. cbn [enc_k].
      f_equal. apply IH.
    + simpl (encode_aux (Abs body) ctx1 k lvl). rewrite Hlen. cbv iota. cbn [enc_k].
      simpl (encode_aux (Abs body) ctx2 k lvl). rewrite Hlen. cbv iota. cbn [enc_k].
      apply IH.
    + simpl (encode_aux (Abs body) ctx1 k lvl). rewrite Hlen. cbv iota.
      simpl (encode_aux (Abs body) ctx2 k lvl). rewrite Hlen. cbv iota.
      destruct (build_tree (occ_levels body 0 lvl) (S k) lvl) as [o | tnet troot tports tk] eqn:Htree.
      * cbn [enc_k]. apply IH.
      * cbn [enc_k]. apply IH.
  - simpl (encode_aux (App f a) ctx1 k lvl). cbn [enc_k].
    simpl (encode_aux (App f a) ctx2 k lvl). cbn [enc_k].
    f_equal.
    rewrite (IHf ctx1 ctx2 k lvl).
    apply IHa.
Qed.

(** For non-reference terms the output port is fresh, hence the
    same regardless of the context. *)
Lemma enc_out_nonref_ctx_indep : forall (t : lambda) (ctx1 ctx2 : list (list port_ref)) (k lvl : nat),
  (exists body, t = Abs body) \/ (exists f a, t = App f a) ->
  enc_out (encode_aux t ctx1 k lvl) = enc_out (encode_aux t ctx2 k lvl).
Proof.
  intros [n | body | f a] ctx1 ctx2 k lvl Hcase; destruct Hcase as [[body' Heq] | [f' [a' Heq]]]; try discriminate.
  - rewrite (enc_out_Abs body ctx1 k lvl), (enc_out_Abs body ctx2 k lvl). reflexivity.
  - rewrite (enc_out_App f a ctx1 k lvl), (enc_out_App f a ctx2 k lvl).
    f_equal. rewrite (enc_k_ctx_indep f ctx1 ctx2 k lvl). apply enc_k_ctx_indep.
Qed.

(** The output of a non-reference encoding is a fresh agent id,
    hence at least [k]. *)
Lemma enc_out_fst_pos : forall (t : lambda) (ctx : list (list port_ref)) (k lvl : nat),
  1 <= k -> (exists body, t = Abs body) \/ (exists f a, t = App f a) ->
  1 <= fst (enc_out (encode_aux t ctx k lvl)).
Proof.
  intros [n | body | f a] ctx k lvl Hk [[body' Heq] | [f' [a' Heq]]]; try discriminate.
  - rewrite (enc_out_Abs body ctx k lvl). simpl. lia.
  - rewrite (enc_out_App f a ctx k lvl). simpl.
    pose proof (idx_enc_k_ge a (enc_ctx (encode_aux f ctx k lvl)) (enc_k (encode_aux f ctx k lvl)) (S lvl)) as H1.
    pose proof (idx_enc_k_ge f ctx k lvl) as H2. lia.
Qed.

(** The [interface] of the beta splice: a singleton whose entry is
    the [idx_splice_entry] of the body at the parameters its
    [Abs]-encoding actually used. The three cases split on the
    number of occurrences of the bound variable in [M]. *)
Lemma idx_beta_splice_interface (M N : lambda) (HM : idx_in_range M 1) (HN : idx_in_range N 0) :
  (length (occ_levels M 0 0) = 0 ->
   interface idx_agent idx_arity (idx_beta_splice M N nil 0 0) =
   idx_splice_entry M (nil :: nil) 1 0
     (enc_out (encode_aux N nil (enc_k (encode_aux (Abs M) nil 0 0)) 1)) :: nil) /\
  (length (occ_levels M 0 0) = 1 ->
   interface idx_agent idx_arity (idx_beta_splice M N nil 0 0) =
   idx_splice_entry M (((0, 2) :: nil) :: nil) 1 0
     (enc_out (encode_aux N nil (enc_k (encode_aux (Abs M) nil 0 0)) 1)) :: nil) /\
  (2 <= length (occ_levels M 0 0) ->
   exists (tnet : Net idx_agent) (troot : port_ref) (tports : list port_ref) (tk : nat),
     build_tree (occ_levels M 0 0) 1 0 = NodeRes tnet troot tports tk /\
     interface idx_agent idx_arity (idx_beta_splice M N nil 0 0) =
     idx_splice_entry M (tports :: nil) tk 0
       (enc_out (encode_aux N nil (enc_k (encode_aux (Abs M) nil 0 0)) 1)) :: nil).
Proof.
  unfold idx_beta_splice.
  destruct (encode_aux (Abs M) nil 0 0) as [netf outf ctxf kf] eqn:Hf.
  destruct (encode_aux N ctxf kf 1) as [neta outa ctxa ka] eqn:Ha.
  assert (Hctxf_len : length ctxf = 0).
  { pose proof (idx_encode_aux_ctx_length (Abs M) nil 0 0) as Hlc. rewrite Hf in Hlc. exact Hlc. }
  destruct ctxf as [|e ctxf']; [| simpl in Hctxf_len; discriminate Hctxf_len].
  cbn [enc_ctx enc_k enc_out] in |- *. rewrite Ha in |- *. cbn [enc_k enc_out] in |- *.
  assert (HrangeApp : idx_in_range (App (Abs M) N) 0) by (simpl; split; [exact HM | exact HN]).
  assert (Hwf : well_formed idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0))).
  { apply idx_encode_wf_closed. exact HrangeApp. }
  assert (Hwfsp : well_formed idx_agent idx_arity
              (raw_splice idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka rule_ia_ia)).
  { assert (Hsp : well_formed idx_agent idx_arity
            (raw_splice idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0
               (enc_k (encode_aux N (enc_ctx (encode_aux (Abs M) nil 0 0))
                         (enc_k (encode_aux (Abs M) nil 0 0)) 1)) rule_ia_ia))
      by (apply idx_splice_wf_beta; assumption).
    rewrite Hf in Hsp. cbn [enc_ctx enc_k] in Hsp. rewrite Ha in Hsp. cbn [enc_k] in Hsp. exact Hsp. }
  assert (Hkf1 : 1 <= kf).
  { pose proof (idx_encode_aux_agent_range (Abs M) nil 0 0 0 IA (abs_agent_0_in M)) as [_ H1].
    rewrite Hf in H1. cbn [enc_k] in H1. lia. }
  assert (Hka_ge : kf <= ka).
  { pose proof (idx_enc_k_ge N nil kf 1) as Hge. rewrite Ha in Hge. cbn [enc_k] in Hge. exact Hge. }
  assert (Hfreshf : idx_ctx_fresh nil kf).
  { intros pr Hin. simpl in Hin. destruct Hin. }
  assert (Hnodupf : idx_ctx_nodup nil).
  { simpl. apply NoDup_nil. }
  assert (HadN : ctx_adequate N nil).
  { intros i Hi. simpl in Hi. lia. }
  assert (Houta_ge : kf <= fst outa).
  { pose proof (enc_out_fst_ge_nil N kf 1 Hfreshf Hnodupf HadN HN) as Hge. rewrite Ha in Hge. exact Hge. }
  assert (Houta_lt : fst outa < ka).
  { pose proof (enc_out_fst_lt N nil kf 1 Hfreshf Hnodupf HadN HN) as Hlt. rewrite Ha in Hlt. cbn [enc_k] in Hlt. exact Hlt. }
  assert (Houta0 : fst outa <> 0) by lia.
  assert (HoutaKa : fst outa <> ka) by lia.
  assert (Htop_link : exists l2, In l2 (nt_links (enc_net (encode_aux (App (Abs M) N) nil 0 0))) /\ link_end l2 (ka, 2) /\ link_end l2 outa).
  { pose proof (app_top_link (Abs M) N nil 0 0) as Htl0. rewrite Hf in Htl0. cbn [enc_ctx enc_k enc_out] in Htl0. rewrite Ha in Htl0. cbn [enc_k enc_out] in Htl0.
    exists (mk_link (ka, 2) outa). split; [exact Htl0 | split].
    - apply (proj1 (mk_link_ends (ka, 2) outa)).
    - apply (proj2 (mk_link_ends (ka, 2) outa)). }
  destruct Htop_link as [ltop [Hltop [Hltop1 Hltop2]]].
  assert (Hka2 : exists l, In l (nt_links (enc_net (encode_aux (App (Abs M) N) nil 0 0))) /\ link_end l (ka, 2) /\ link_end l outa).
  { exists ltop. split; [exact Hltop | split; [exact Hltop1 | exact Hltop2]]. }
  assert (Hlab0 : agent_label idx_agent (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 = Some IA).
  { apply (agent_label_In idx_agent idx_arity _ Hwf 0 IA).
    apply (enc_agents_subset_App_l (Abs M) N nil 0 0). exact (abs_agent_0_in M). }
  assert (Htop_agent : forall (f a : lambda) (ctx : list (list port_ref)) (k lvl : nat),
    In (enc_k (encode_aux a (enc_ctx (encode_aux f ctx k lvl)) (enc_k (encode_aux f ctx k lvl)) (S lvl)), IA)
    (nt_agents (enc_net (encode_aux (App f a) ctx k lvl)))).
  { intros f a ctx k lvl. cbn [enc_net encode_aux]. simpl. left. reflexivity. }
  assert (Hagka : In (ka, IA) (nt_agents (enc_net (encode_aux (App (Abs M) N) nil 0 0)))).
  { pose proof (Htop_agent (Abs M) N nil 0 0) as Ht. rewrite Hf in Ht. cbn [enc_ctx enc_k] in Ht. rewrite Ha in Ht. cbn [enc_k] in Ht. exact Ht. }
  assert (Hlabka : agent_label idx_agent (enc_net (encode_aux (App (Abs M) N) nil 0 0)) ka = Some IA).
  { apply (agent_label_In idx_agent idx_arity _ Hwf ka IA). exact Hagka. }
  assert (Houtf : outf = (0, 0)).
  { pose proof (enc_out_Abs M nil 0 0) as Ho. rewrite Hf in Ho. exact Ho. }
  assert (Htop_link0 : forall (f a : lambda) (ctx : list (list port_ref)) (k lvl : nat),
    In (mk_link (enc_k (encode_aux a (enc_ctx (encode_aux f ctx k lvl)) (enc_k (encode_aux f ctx k lvl)) (S lvl)), 0)
             (enc_out (encode_aux f ctx k lvl)))
    (nt_links (enc_net (encode_aux (App f a) ctx k lvl)))).
  { intros f a ctx k lvl. cbn [enc_net encode_aux]. simpl. right. left. reflexivity. }
  assert (H00 : exists l, In l (nt_links (enc_net (encode_aux (App (Abs M) N) nil 0 0))) /\ link_end l (0, 0) /\ link_end l (ka, 0)).
  { pose proof (Htop_link0 (Abs M) N nil 0 0) as Ht. rewrite Hf in Ht. cbn [enc_ctx enc_k enc_out] in Ht. rewrite Ha in Ht. cbn [enc_k enc_out] in Ht.
    exists (mk_link (ka, 0) outf). split; [exact Ht | split].
    - rewrite Houtf. apply (proj2 (mk_link_ends (ka, 0) (0, 0))).
    - apply (proj1 (mk_link_ends (ka, 0) outf)). }
  assert (HoutApp : enc_out (encode_aux (App (Abs M) N) nil 0 0) = (ka, 1)).
  { rewrite enc_out_App. rewrite Hf. cbn [enc_ctx enc_k]. rewrite Ha. reflexivity. }
  assert (Hif : interface idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) = (ka, 1) :: nil).
  { pose proof (idx_encode_interface_singleton (App (Abs M) N) (conj HM HN)) as Hsi.
    unfold encode in Hsi. rewrite HoutApp in Hsi. exact Hsi. }
  assert (Hnotused : ~ port_used idx_agent (enc_net (encode_aux (App (Abs M) N) nil 0 0)) (ka, 1)).
  { assert (Hin : In (ka, 1) (interface idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)))) by (rewrite Hif; left; reflexivity).
    destruct (interface_free idx_agent idx_arity _ Hwf (ka, 1) Hin) as [la [_ [_ Hnu]]]. exact Hnu. }
  assert (Honly : forall q, is_free idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) q -> q = (ka, 1)).
  { intros q Hfree. pose proof (free_in_interface idx_agent idx_arity _ Hwf q Hfree) as Hin.
    rewrite Hif in Hin. destruct Hin as [Heq | Hin]; [symmetry; exact Heq | destruct Hin]. }
  split; [| split].
  - intros Hlen.
    destruct (encode_aux M (nil :: nil) 1 0) as [netb outb ctxb kb] eqn:Hb.
    assert (Hnonref : (exists body, M = Abs body) \/ (exists f a, M = App f a)).
    { destruct M as [m | body | f a].
      - exfalso. simpl in HM. simpl in Hlen. destruct (Nat.eqb m 0) eqn:E; [discriminate Hlen | apply Nat.eqb_neq in E; lia].
      - left. exists body. reflexivity.
      - right. exists f. exists a. reflexivity. }
    assert (Hkf_eq : kf = S kb).
    { assert (Hk : enc_k (encode_aux (Abs M) nil 0 0) = S kb).
      { simpl (encode_aux (Abs M) nil 0 0). rewrite Hlen. cbv iota. rewrite Hb. reflexivity. }
      rewrite Hf in Hk. cbn [enc_k] in Hk. exact Hk. }
    assert (Houtb_ge : 1 <= fst outb).
    { pose proof (enc_out_fst_pos M (nil :: nil) 1 0 ltac:(lia) Hnonref) as Hg. rewrite Hb in Hg. exact Hg. }
    assert (Houtb_lt : fst outb < kb).
    { assert (Hfreshb : idx_ctx_fresh (nil :: nil) 1) by (intros pr Hin; simpl in Hin; destruct Hin).
      assert (Hnodupb : idx_ctx_nodup (nil :: nil)) by (simpl; apply NoDup_nil).
      assert (Hadb : ctx_adequate M (nil :: nil)).
      { intros i Hi. simpl in Hi. destruct i as [|i']; [|lia]. simpl. rewrite <- (occ_levels_length M 0 0). rewrite Hlen. simpl. lia. }
      pose proof (enc_out_fst_lt M (nil :: nil) 1 0 Hfreshb Hnodupb Hadb HM) as Hlt. rewrite Hb in Hlt. exact Hlt. }
    assert (Habs_net : netf = idx_add_link (idx_add_link (idx_add_agent (idx_add_agent netb kb IE) 0 IA) (mk_link (0, 1) outb)) (mk_link (0, 2) (kb, 0))).
    { assert (Htmp : enc_net (encode_aux (Abs M) nil 0 0) = idx_add_link (idx_add_link (idx_add_agent (idx_add_agent netb kb IE) 0 IA) (mk_link (0, 1) outb)) (mk_link (0, 2) (kb, 0))).
      { simpl (encode_aux (Abs M) nil 0 0). rewrite Hlen. cbv iota. cbn [enc_net]. repeat f_equal; try (exact (f_equal enc_net Hb)); try (exact (f_equal enc_k Hb)); try (exact (f_equal enc_out Hb)). }
      rewrite Hf in Htmp. simpl in Htmp. exact Htmp. }
    assert (H01 : exists l, In l (nt_links (enc_net (encode_aux (App (Abs M) N) nil 0 0))) /\ link_end l (0, 1) /\ link_end l outb).
    { exists (mk_link (0, 1) outb). split; [| split].
      + apply (enc_links_subset_App_l (Abs M) N nil 0 0). rewrite Hf. simpl. rewrite Habs_net. simpl. right. left. reflexivity.
      + apply (proj1 (mk_link_ends (0, 1) outb)).
      + apply (proj2 (mk_link_ends (0, 1) outb)). }
    assert (H02 : exists l, In l (nt_links (enc_net (encode_aux (App (Abs M) N) nil 0 0))) /\ link_end l (0, 2)).
    { exists (mk_link (0, 2) (kb, 0)). split; [| apply (proj1 (mk_link_ends (0, 2) (kb, 0)))].
      apply (enc_links_subset_App_l (Abs M) N nil 0 0). rewrite Hf. simpl. rewrite Habs_net. simpl. left. reflexivity. }
    assert (Hconv : binder_rewire 0 outa outb = idx_splice_entry M (nil :: nil) 1 0 outa).
    { pose proof (f_equal enc_out Hb) as Heq. cbn [enc_out] in Heq.
      destruct Hnonref as [[body Heq2] | [f [a Heq2]]]; subst M; cbn [idx_splice_entry].
      - unfold binder_rewire. destruct (Net.port_ref_eqb outb (0, 2)) eqn:E.
        + apply (proj1 (Net.port_ref_eqb_spec outb (0, 2))) in E. pose proof (f_equal fst E) as Hf2. simpl in Hf2. lia.
        + symmetry. exact Heq.
      - unfold binder_rewire. destruct (Net.port_ref_eqb outb (0, 2)) eqn:E.
        + apply (proj1 (Net.port_ref_eqb_spec outb (0, 2))) in E. pose proof (f_equal fst E) as Hf2. simpl in Hf2. lia.
        + symmetry. exact Heq. }
    assert (Hiface : interface idx_agent idx_arity (raw_splice idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka rule_ia_ia) = binder_rewire 0 outa outb :: nil).
    { apply (splice_interface_entry (enc_net (encode_aux (App (Abs M) N) nil 0 0)) Hwf ka outb outa).
      - lia.
      - left. lia.
      - lia.
      - exact Houta0.
      - exact HoutaKa.
      - exact H01.
      - exact H02.
      - exact Hka2.
      - exact H00.
      - exact Hnotused.
      - exact Hlab0.
      - exact Hlabka.
      - exact Honly.
      - exact Hwfsp. }
    rewrite Hconv in Hiface. exact Hiface.
  - intros Hlen.
    destruct (encode_aux M (((0, 2) :: nil) :: nil) 1 0) as [netb outb ctxb kb] eqn:Hb.
    assert (Hfreshb : idx_ctx_fresh (((0, 2) :: nil) :: nil) 1).
    { intros pr Hin. simpl in Hin. destruct Hin as [Heq | Hin]; [rewrite <- Heq; simpl; lia | destruct Hin]. }
    assert (Hnodupb : idx_ctx_nodup (((0, 2) :: nil) :: nil)).
    { simpl. apply NoDup_cons; [intros Hin; destruct Hin | apply NoDup_nil]. }
    assert (Hadb : ctx_adequate M (((0, 2) :: nil) :: nil)).
    { intros i Hi. simpl in Hi. destruct i as [|i']; [|lia].
      simpl. rewrite <- (occ_levels_length M 0 0). rewrite Hlen. simpl. lia. }
    assert (Hkf_eq : kf = kb).
    { assert (Hk : enc_k (encode_aux (Abs M) nil 0 0) = kb).
      { simpl (encode_aux (Abs M) nil 0 0). rewrite Hlen. cbv iota. cbn [enc_k]. exact (f_equal enc_k Hb). }
      rewrite Hf in Hk. cbn [enc_k] in Hk. exact Hk. }
    assert (Houtb_or : 1 <= fst outb \/ outb = (0, 2)).
    { pose proof (idx_encode_aux_net_ok M (((0, 2) :: nil) :: nil) 1 0 Hfreshb Hnodupb Hadb HM) as Hokb.
      cbv zeta in Hokb. cbn [enc_net enc_out enc_ctx enc_k] in Hokb. rewrite Hb in Hokb. cbn [enc_net enc_out enc_ctx enc_k] in Hokb.
      destruct (proj1 (nok_out_valid idx_agent idx_arity netb (flat_ctx (((0, 2) :: nil) :: nil)) (flat_ctx ctxb) outb 1 kb Hokb)) as [Hhas | Hin].
      - pose proof (nok_ids idx_agent idx_arity netb (flat_ctx (((0, 2) :: nil) :: nil)) (flat_ctx ctxb) outb 1 kb Hokb (fst outb) Hhas) as [H1 _]. left. exact H1.
      - right. simpl in Hin. destruct Hin as [Heq | Hin]; [symmetry; exact Heq | destruct Hin]. }
    assert (Houtb_lt : fst outb < kb).
    { pose proof (enc_out_fst_lt M (((0, 2) :: nil) :: nil) 1 0 Hfreshb Hnodupb Hadb HM) as Hlt. rewrite Hb in Hlt. exact Hlt. }
    assert (Habs_net : netf = idx_add_link (idx_add_agent netb 0 IA) (mk_link (0, 1) outb)).
    { assert (Htmp : enc_net (encode_aux (Abs M) nil 0 0) = idx_add_link (idx_add_agent netb 0 IA) (mk_link (0, 1) outb)).
      { simpl (encode_aux (Abs M) nil 0 0). rewrite Hlen. cbv iota. cbn [enc_net]. repeat f_equal; try (exact (f_equal enc_net Hb)); try (exact (f_equal enc_out Hb)). }
      rewrite Hf in Htmp. simpl in Htmp. exact Htmp. }
    assert (H01 : exists l, In l (nt_links (enc_net (encode_aux (App (Abs M) N) nil 0 0))) /\ link_end l (0, 1) /\ link_end l outb).
    { exists (mk_link (0, 1) outb). split; [| split].
      + apply (enc_links_subset_App_l (Abs M) N nil 0 0). rewrite Hf. simpl. rewrite Habs_net. simpl. left. reflexivity.
      + apply (proj1 (mk_link_ends (0, 1) outb)).
      + apply (proj2 (mk_link_ends (0, 1) outb)). }
    assert (H02 : exists l, In l (nt_links (enc_net (encode_aux (App (Abs M) N) nil 0 0))) /\ link_end l (0, 2)).
    { destruct (abs_binder2_incident M nil 0 0) as [l [Hin Hend]].
      exists l. split; [| exact Hend].
      apply (enc_links_subset_App_l (Abs M) N nil 0 0). exact Hin. }
    assert (Hconv : binder_rewire 0 outa outb = idx_splice_entry M (((0, 2) :: nil) :: nil) 1 0 outa).
    { pose proof (f_equal enc_out Hb) as Heq. cbn [enc_out] in Heq.
      destruct M as [m | body | f a].
      - assert (Hm0 : m = 0) by (simpl in HM; lia). subst m.
        assert (Houtb02 : outb = (0, 2)) by (symmetry; exact Heq).
        rewrite Houtb02. cbn [idx_splice_entry]. unfold binder_rewire.
        rewrite (proj2 (Net.port_ref_eqb_spec (0, 2) (0, 2)) eq_refl). reflexivity.
      - assert (Houtb_ge : 1 <= fst outb).
        { pose proof (enc_out_fst_pos (Abs body) (((0, 2) :: nil) :: nil) 1 0 ltac:(lia) (or_introl (ex_intro _ body eq_refl))) as Hg. rewrite Hb in Hg. exact Hg. }
        cbn [idx_splice_entry]. unfold binder_rewire. destruct (Net.port_ref_eqb outb (0, 2)) eqn:E.
        + apply (proj1 (Net.port_ref_eqb_spec outb (0, 2))) in E. pose proof (f_equal fst E) as Hf2. simpl in Hf2. lia.
        + symmetry. exact Heq.
      - assert (Houtb_ge : 1 <= fst outb).
        { pose proof (enc_out_fst_pos (App f a) (((0, 2) :: nil) :: nil) 1 0 ltac:(lia) (or_intror (ex_intro _ f (ex_intro _ a eq_refl)))) as Hg. rewrite Hb in Hg. exact Hg. }
        cbn [idx_splice_entry]. unfold binder_rewire. destruct (Net.port_ref_eqb outb (0, 2)) eqn:E.
        + apply (proj1 (Net.port_ref_eqb_spec outb (0, 2))) in E. pose proof (f_equal fst E) as Hf2. simpl in Hf2. lia.
        + symmetry. exact Heq. }
    assert (Hiface : interface idx_agent idx_arity (raw_splice idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka rule_ia_ia) = binder_rewire 0 outa outb :: nil).
    { apply (splice_interface_entry (enc_net (encode_aux (App (Abs M) N) nil 0 0)) Hwf ka outb outa).
      - lia.
      - destruct Houtb_or as [Hge | Heq]; [left; lia | right; exact Heq].
      - lia.
      - exact Houta0.
      - exact HoutaKa.
      - exact H01.
      - exact H02.
      - exact Hka2.
      - exact H00.
      - exact Hnotused.
      - exact Hlab0.
      - exact Hlabka.
      - exact Honly.
      - exact Hwfsp. }
    rewrite Hconv in Hiface. exact Hiface.
  - intros Hlen2.
    destruct (length (occ_levels M 0 0)) as [|[|n']] eqn:Hlen3; try lia.
    destruct (build_tree (occ_levels M 0 0) 1 0) as [o | tnet troot tports tk] eqn:Htree.
    + exfalso.
      pose proof (build_tree_aux_spec (length (occ_levels M 0 0)) (occ_levels M 0 0) 1 0 ltac:(lia) ltac:(lia)) as Hspec.
      change (build_tree_aux (length (occ_levels M 0 0)) (occ_levels M 0 0) 1 0) with (build_tree (occ_levels M 0 0) 1 0) in Hspec.
      rewrite Htree in Hspec. destruct Hspec as [Hl _]. lia.
    + destruct (encode_aux M (tports :: nil) tk 0) as [netb outb ctxb kb] eqn:Hb.
      pose proof (build_tree_node_spec (occ_levels M 0 0) 1 0 ltac:(lia)) as Hspec.
      destruct Hspec as [tnet0 [troot0 [tports0 [tk0 [Heq [Hpl [Hndp [Hroot0 [Hk [Hagb Hpb]]]]]]]]]].
      rewrite Htree in Heq. injection Heq as Htk Htp Htr Htn. subst tnet0 troot0 tports0 tk0.
      assert (Hnonref : (exists body, M = Abs body) \/ (exists f a, M = App f a)).
      { destruct M as [m | body | f a].
        - exfalso. simpl in Hlen3. destruct (Nat.eqb m 0) eqn:E; simpl in Hlen3; discriminate Hlen3.
        - left. exists body. reflexivity.
        - right. exists f. exists a. reflexivity. }
      assert (Hfreshb : idx_ctx_fresh (tports :: nil) tk).
      { intros pr Hin. unfold flat_ctx in Hin. simpl in Hin. rewrite app_nil_r in Hin.
        pose proof (Hpb pr Hin) as [_ Hlt]. exact Hlt. }
      assert (Hnodupb : idx_ctx_nodup (tports :: nil)).
      { unfold idx_ctx_nodup, flat_ctx. simpl. rewrite app_nil_r. exact Hndp. }
      assert (Hadb : ctx_adequate M (tports :: nil)).
      { intros i Hi. simpl in Hi. destruct i as [|i']; [|lia].
        change (nth_entry (tports :: nil) 0) with tports.
        rewrite <- (occ_levels_length M 0 0). rewrite Hpl. lia. }
      assert (Hkb : enc_k (encode_aux (Abs M) nil 0 0) = kb).
      { simpl (encode_aux (Abs M) nil 0 0). rewrite Hlen3. cbv iota. cbn [enc_k].
        change (build_tree_aux (length (occ_levels M 0 0)) (occ_levels M 0 0) 1 0) with (build_tree (occ_levels M 0 0) 1 0).
        rewrite Htree. cbn [tree_res_ports]. exact (f_equal enc_k Hb). }
      assert (Hkf_eq : kf = kb).
      { rewrite Hf in Hkb. cbn [enc_k] in Hkb. exact Hkb. }
      assert (Houtb_ge : 1 <= fst outb).
      { pose proof (idx_encode_aux_net_ok M (tports :: nil) tk 0 Hfreshb Hnodupb Hadb HM) as Hokb.
        cbv zeta in Hokb. cbn [enc_net enc_out enc_ctx enc_k] in Hokb. rewrite Hb in Hokb. cbn [enc_net enc_out enc_ctx enc_k] in Hokb.
        destruct (proj1 (nok_out_valid idx_agent idx_arity netb (flat_ctx (tports :: nil)) (flat_ctx ctxb) outb tk kb Hokb)) as [Hhas | Hin].
        - pose proof (nok_ids idx_agent idx_arity netb (flat_ctx (tports :: nil)) (flat_ctx ctxb) outb tk kb Hokb (fst outb) Hhas) as [H1 _]. lia.
        - unfold flat_ctx in Hin. simpl in Hin. rewrite app_nil_r in Hin. pose proof (Hpb outb Hin) as [Hge _]. exact Hge. }
      assert (Houtb_lt : fst outb < kb).
      { pose proof (enc_out_fst_lt M (tports :: nil) tk 0 Hfreshb Hnodupb Hadb HM) as Hlt. rewrite Hb in Hlt. exact Hlt. }
      assert (Habs_net : netf = idx_add_link (idx_add_link (idx_add_agent (idx_join tnet netb) 0 IA) (mk_link (0, 1) outb)) (mk_link (0, 2) troot)).
      { assert (Htmp : enc_net (encode_aux (Abs M) nil 0 0) = idx_add_link (idx_add_link (idx_add_agent (idx_join tnet netb) 0 IA) (mk_link (0, 1) outb)) (mk_link (0, 2) troot)).
        { simpl (encode_aux (Abs M) nil 0 0). rewrite Hlen3. cbv iota. rewrite Htree. cbn [enc_net]. rewrite Hb. cbn [enc_net enc_out enc_k]. reflexivity. }
        rewrite Hf in Htmp. simpl in Htmp. exact Htmp. }
      assert (H01 : exists l, In l (nt_links (enc_net (encode_aux (App (Abs M) N) nil 0 0))) /\ link_end l (0, 1) /\ link_end l outb).
      { exists (mk_link (0, 1) outb). split; [| split].
        + apply (enc_links_subset_App_l (Abs M) N nil 0 0). rewrite Hf. simpl. rewrite Habs_net. simpl. right. left. reflexivity.
        + apply (proj1 (mk_link_ends (0, 1) outb)).
        + apply (proj2 (mk_link_ends (0, 1) outb)). }
      assert (H02 : exists l, In l (nt_links (enc_net (encode_aux (App (Abs M) N) nil 0 0))) /\ link_end l (0, 2)).
      { exists (mk_link (0, 2) troot). split; [| apply (proj1 (mk_link_ends (0, 2) troot))].
        apply (enc_links_subset_App_l (Abs M) N nil 0 0). rewrite Hf. simpl. rewrite Habs_net. simpl. left. reflexivity. }
      assert (Hconv : binder_rewire 0 outa outb = idx_splice_entry M (tports :: nil) tk 0 outa).
      { pose proof (f_equal enc_out Hb) as Heq. cbn [enc_out] in Heq.
        destruct Hnonref as [[body Heq2] | [f [a Heq2]]]; subst M; cbn [idx_splice_entry].
        - unfold binder_rewire. destruct (Net.port_ref_eqb outb (0, 2)) eqn:E.
          + apply (proj1 (Net.port_ref_eqb_spec outb (0, 2))) in E. pose proof (f_equal fst E) as Hf2. simpl in Hf2. lia.
          + symmetry. exact Heq.
        - unfold binder_rewire. destruct (Net.port_ref_eqb outb (0, 2)) eqn:E.
          + apply (proj1 (Net.port_ref_eqb_spec outb (0, 2))) in E. pose proof (f_equal fst E) as Hf2. simpl in Hf2. lia.
          + symmetry. exact Heq. }
      assert (Hiface : interface idx_agent idx_arity (raw_splice idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 ka rule_ia_ia) = binder_rewire 0 outa outb :: nil).
      { apply (splice_interface_entry (enc_net (encode_aux (App (Abs M) N) nil 0 0)) Hwf ka outb outa).
        - lia.
        - left. lia.
        - lia.
        - exact Houta0.
        - exact HoutaKa.
        - exact H01.
        - exact H02.
        - exact Hka2.
        - exact H00.
        - exact Hnotused.
        - exact Hlab0.
        - exact Hlabka.
        - exact Honly.
        - exact Hwfsp. }
      exists tnet. exists troot. exists tports. exists tk.
      split; [reflexivity |]. rewrite Hconv in Hiface. exact Hiface.
Qed.

(** One [idx_system] step from the encoding of [(Abs M) N] to the
    beta splice: the [Abs] agent [0] and the application agent are
    an active pair labelled [IA, IA], and [rule_ia_ia] applies. *)
Lemma idx_beta_step (M N : lambda) (HM : idx_in_range M 1) (HN : idx_in_range N 0) :
  step idx_agent idx_system (encode (App (Abs M) N)) (idx_beta_splice M N nil 0 0).
Proof.
  unfold encode, idx_beta_splice.
  assert (HrangeApp : idx_in_range (App (Abs M) N) 0) by (simpl; split; [exact HM | exact HN]).
  assert (Hwf : well_formed idx_agent idx_arity (enc_net (encode_aux (App (Abs M) N) nil 0 0))).
  { apply idx_encode_wf_closed. exact HrangeApp. }
  assert (Hkf1 : 1 <= enc_k (encode_aux (Abs M) nil 0 0)).
  { pose proof (idx_encode_aux_agent_range (Abs M) nil 0 0 0 IA (abs_agent_0_in M)) as [_ H1]. lia. }
  assert (Hka1 : 1 <= enc_k (encode_aux N (enc_ctx (encode_aux (Abs M) nil 0 0))
                       (enc_k (encode_aux (Abs M) nil 0 0)) 1)).
  { pose proof (idx_enc_k_ge N (enc_ctx (encode_aux (Abs M) nil 0 0))
                 (enc_k (encode_aux (Abs M) nil 0 0)) 1) as Hge. lia. }
  assert (Hlab0 : agent_label idx_agent (enc_net (encode_aux (App (Abs M) N) nil 0 0)) 0 = Some IA).
  { apply (agent_label_In idx_agent idx_arity _ Hwf 0 IA).
    apply (enc_agents_subset_App_l (Abs M) N nil 0 0). exact (abs_agent_0_in M). }
  assert (Htop_agent : forall (f a : lambda) (ctx : list (list port_ref)) (k lvl : nat),
    In (enc_k (encode_aux a (enc_ctx (encode_aux f ctx k lvl)) (enc_k (encode_aux f ctx k lvl)) (S lvl)), IA)
    (nt_agents (enc_net (encode_aux (App f a) ctx k lvl)))).
  { intros f a ctx k lvl. cbn [enc_net encode_aux]. simpl. left. reflexivity. }
  assert (Hlabka : agent_label idx_agent (enc_net (encode_aux (App (Abs M) N) nil 0 0))
      (enc_k (encode_aux N (enc_ctx (encode_aux (Abs M) nil 0 0))
               (enc_k (encode_aux (Abs M) nil 0 0)) 1)) = Some IA).
  { apply (agent_label_In idx_agent idx_arity _ Hwf _ IA).
    exact (Htop_agent (Abs M) N nil 0 0). }
  assert (Htop_link0 : forall (f a : lambda) (ctx : list (list port_ref)) (k lvl : nat),
    In (mk_link (enc_k (encode_aux a (enc_ctx (encode_aux f ctx k lvl)) (enc_k (encode_aux f ctx k lvl)) (S lvl)), 0)
             (enc_out (encode_aux f ctx k lvl)))
    (nt_links (enc_net (encode_aux (App f a) ctx k lvl)))).
  { intros f a ctx k lvl. cbn [enc_net encode_aux]. simpl. right. left. reflexivity. }
  apply (step_intro idx_agent idx_system _ _ 0
    (enc_k (encode_aux N (enc_ctx (encode_aux (Abs M) nil 0 0))
             (enc_k (encode_aux (Abs M) nil 0 0)) 1)) IA IA rule_ia_ia).
  - exact Hwf.
  - unfold is_active_pair, has_agent. split; [lia | split; [| split]].
    + rewrite Hlab0. discriminate.
    + rewrite Hlabka. discriminate.
    + assert (Hin : In (mk_link (enc_k (encode_aux N (enc_ctx (encode_aux (Abs M) nil 0 0))
                                (enc_k (encode_aux (Abs M) nil 0 0)) 1), 0) (0, 0))
                   (nt_links (enc_net (encode_aux (App (Abs M) N) nil 0 0)))).
      { pose proof (Htop_link0 (Abs M) N nil 0 0) as Ht. rewrite (enc_out_Abs M nil 0 0) in Ht. exact Ht. }
      assert (Hmk : mk_link (enc_k (encode_aux N (enc_ctx (encode_aux (Abs M) nil 0 0))
                               (enc_k (encode_aux (Abs M) nil 0 0)) 1), 0) (0, 0)
                   = ((0, 0), (enc_k (encode_aux N (enc_ctx (encode_aux (Abs M) nil 0 0))
                                (enc_k (encode_aux (Abs M) nil 0 0)) 1), 0))).
      { unfold mk_link. destruct (PortRefOrder.leb (enc_k (encode_aux N (enc_ctx (encode_aux (Abs M) nil 0 0))
                                (enc_k (encode_aux (Abs M) nil 0 0)) 1), 0) (0, 0)) eqn:E.
        - apply (proj1 (PortRefOrder.leb_rel _ _ _ _)) in E. lia.
        - reflexivity. }
      unfold has_link. left. rewrite Hmk in Hin. exact Hin.
  - exact Hlab0.
  - exact Hlabka.
  - reflexivity.
  - reflexivity.
  - apply net_iso_reflexive. apply idx_splice_wf_beta; assumption.
Qed.

(** One indexed beta step, decoded: the encoding of [(Abs M) N]
    steps in one [idx_system] step to a net whose [decode] is the
    substitution [subst N M]. The step is the single [rule_ia_ia]
    splice at the [Abs] and application agents; the result is only
    required up to decode-equality, with the shared argument [N]
    appearing once per occurrence and stale tags allowed. The
    conjunction is [prod], not [/\\]: [step] is an inductive in
    [Type], so the Prop-only [/\\] cannot form. *)
Theorem beta_sim_decode_idx (M N : lambda) (HM : idx_in_range M 1) (HN : idx_in_range N 0) :
  { N' : Net idx_agent & prod (step idx_agent idx_system (encode (App (Abs M) N)) N')
                             (decode N' = subst N M) }.
Proof.
  exists (idx_beta_splice M N nil 0 0).
  split.
  - apply idx_beta_step; assumption.
  - unfold idx_beta_splice. exact (idx_splice_subst_decode_aux M N HM HN).
Qed.

(** Probe: the self-application redex [(\x. x x) (\y. y y)].
    One splice step decodes to the substituted term. *)
Example probe_self_app :
  decode (idx_beta_splice (App (Ref 0) (Ref 0)) (Abs (App (Ref 0) (Ref 0))) nil 0 0)
  = subst (Abs (App (Ref 0) (Ref 0))) (App (Ref 0) (Ref 0)).
Proof. vm_compute. reflexivity. Qed.

(** Probe: zero occurrences of the bound variable. *)
Example probe_occ0 :
  decode (idx_beta_splice (Abs (Ref 0)) (Abs (Ref 0)) nil 0 0)
  = subst (Abs (Ref 0)) (Abs (Ref 0)).
Proof. vm_compute. reflexivity. Qed.

(** Probe: one occurrence of the bound variable. *)
Example probe_occ1 :
  decode (idx_beta_splice (Ref 0) (Abs (Ref 0)) nil 0 0)
  = subst (Abs (Ref 0)) (Ref 0).
Proof. vm_compute. reflexivity. Qed.

(** Probe: two occurrences of the bound variable. *)
Example probe_occ2 :
  decode (idx_beta_splice (App (Ref 0) (Ref 0)) (Abs (Ref 0)) nil 0 0)
  = subst (Abs (Ref 0)) (App (Ref 0) (Ref 0)).
Proof. vm_compute. reflexivity. Qed.

(** Probe: three occurrences of the bound variable. *)
Example probe_occ3 :
  decode (idx_beta_splice (App (Ref 0) (App (Ref 0) (Ref 0))) (Abs (Ref 0)) nil 0 0)
  = subst (Abs (Ref 0)) (App (Ref 0) (App (Ref 0) (Ref 0))).
Proof. vm_compute. reflexivity. Qed.

(** Probe: the splice has a singleton interface, as [decode] requires. *)
Example probe_self_app_interface :
  interface idx_agent idx_arity
    (idx_beta_splice (App (Ref 0) (Ref 0)) (Abs (App (Ref 0) (Ref 0))) nil 0 0)
  = (2, 1) :: nil.
Proof. vm_compute. reflexivity. Qed.
