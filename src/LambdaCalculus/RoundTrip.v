(**
 * RoundTrip — the lambda-calculus / interaction-net round trip.
 *
 * Proves that the encoding
 * ([LamaGraph.LambdaCalculus.Encode.encode]) and the decoding
 * ([LamaGraph.LambdaCalculus.Decode.decode]) are inverses on closed terms:
 * for every well-scoped-in-an-empty-context term [l],
 * [decode (encode l) = l].
 *
 * **De Bruijn equality is the right notion.** The terms are de Bruijn-indexed
 * ([LamaGraph.LambdaCalculus.Huet.Terms.lambda]), so there is no α-renaming to
 * quotient by: the round trip is *plain* syntactic equality, not equality up to
 * renaming. This is what makes the statement [decode (encode l) = l] (rather
 * than [≈α]) both meaningful and provable.
 *
 * **Strategy.** The decoding reads the net's unique free port (its interface)
 * against the empty context. So the round trip reduces to two facts about the
 * encoding of a closed term:
 *
 *   * the encoded net is well-formed and its *only* free port is the output
 *     port ([encode_interface_singleton]); and
 *   * reading that output port with link-count fuel yields the original term
 *     ([LamaGraph.LambdaCalculus.Decode.decode_port_fuel_some]).
 *
 * The first fact is the main new work here: it follows from the encoding
 * invariant ([LamaGraph.LambdaCalculus.Encode.encode_ok_thm]) and the
 * observation that, in the encoding of a closed term, every agent port is a
 * link endpoint except the output port ([encode_aux_free_char]).
 *
 * This module sits in the [LambdaCalculus] layer of the
 * {@ docs/design.md} layout: it depends on [LamaGraph.INet],
 * [LamaGraph.LambdaCalculus.Agents], [LamaGraph.LambdaCalculus.Encode], and
 * [LamaGraph.LambdaCalculus.Decode], and is the equivalence half of the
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
Require Import LamaGraph.LambdaCalculus.Decode.
Require Import LamaGraph.LambdaCalculus.Huet.Terms.

(* [Net] opens [type_scope] (for [/\] and [\/]); [nat_scope] is opened last so
   that [+] and comparisons resolve to their [nat] meanings in term positions. *)
Open Scope type_scope.
Open Scope nat_scope.
Open Scope bool_scope.

Arguments mkNet {A} _ _.

(**************************************************************************)
(** ** Well-formedness of the closed encoding *)

(** With an empty context, relative well-formedness is exactly
    [well_formed]: the "dangling context end" allowance of [rel_wf] is
    vacuous, so each link end must name a present agent. *)
Lemma rel_wf_nil_well_formed (N : Net lam_agent) (Hrel : rel_wf N nil) :
  well_formed lam_agent lam_arity N.
Proof.
  destruct Hrel as [Hids Hlinks Hports Hcanon Hends].
  split.
  - exact Hids.
  - intros a b p q Hin.
    pose proof (Hlinks a b p q Hin) as Hlw.
    destruct Hlw as [Hla Hlb Hpa Hpb].
    split.
    + destruct Hla as [Ha | Hc].
      { exact Ha. }
      { exfalso. apply Hc. }
    + split.
      * destruct Hlb as [Hb | Hc].
        { exact Hb. }
        { exfalso. apply Hc. }
      * intros la lb Hla' Hlb'.
        split; [exact (Hpa la Hla') | exact (Hpb lb Hlb')].
  - exact Hports.
  - exact Hcanon.
  - exact Hends.
Qed.

(** The encoding of a closed term is a well-formed net. *)
Lemma encode_well_formed (l : lambda) (Hrange : in_range l 0) :
  well_formed lam_agent lam_arity (encode l).
Proof.
  pose proof (encode_ok_thm l nil 0 (fun pr Hpr => match Hpr with end) (@NoDup_nil port_ref) Hrange) as Hok.
  unfold encode_ok in Hok.
  destruct Hok as [Hnetok _].
  destruct Hnetok as [Hrel _ _ _ _ _ _].
  change (rel_wf (encode l) nil) in Hrel.
  exact (rel_wf_nil_well_formed (encode l) Hrel).
Qed.

(**************************************************************************)
(** ** Port-use monotonicity under net assembly *)

(** [port_used] is monotone under the assembly operations: a port used by a
    fragment stays used when the fragment is extended. The reverse direction
    (a port free in the extension is free in the fragment) is what transfers
    freeness down to sub-nets in the free-port characterization. *)

Lemma port_used_add_agent (N : Net lam_agent) (a : nat) (lbl : lam_agent) (pr : port_ref) :
  port_used lam_agent N pr -> port_used lam_agent (add_agent N a lbl) pr.
Proof.
  intro H. destruct H as [l [Hl Hle]].
  exists l. split.
  - unfold add_agent. simpl. exact Hl.
  - exact Hle.
Qed.

Lemma port_used_add_agent_rev (N : Net lam_agent) (a : nat) (lbl : lam_agent) (pr : port_ref) :
  ~ port_used lam_agent (add_agent N a lbl) pr -> ~ port_used lam_agent N pr.
Proof.
  intros H Hused. apply H. exact (port_used_add_agent N a lbl pr Hused).
Qed.

Lemma port_used_add_link (N : Net lam_agent) (l : port_ref * port_ref) (pr : port_ref) :
  port_used lam_agent N pr -> port_used lam_agent (add_link N l) pr.
Proof.
  intro H. destruct H as [l' [Hl Hle]].
  exists l'. split.
  - unfold add_link. simpl. right. exact Hl.
  - exact Hle.
Qed.

Lemma port_used_add_link_rev (N : Net lam_agent) (l : port_ref * port_ref) (pr : port_ref) :
  ~ port_used lam_agent (add_link N l) pr -> ~ port_used lam_agent N pr.
Proof.
  intros H Hused. apply H. exact (port_used_add_link N l pr Hused).
Qed.

(** A freshly added link uses its own ends. *)
Lemma port_used_added_link (N : Net lam_agent) (l : port_ref * port_ref) (pr : port_ref)
    (Hle : link_end l pr) :
  port_used lam_agent (add_link N l) pr.
Proof.
  exists l. split.
  - unfold add_link. simpl. left. reflexivity.
  - exact Hle.
Qed.

Lemma port_used_join_left (N1 N2 : Net lam_agent) (pr : port_ref) :
  port_used lam_agent N1 pr -> port_used lam_agent (join N1 N2) pr.
Proof.
  intro H. destruct H as [l [Hl Hle]].
  exists l. split.
  - unfold join. simpl. apply (proj2 (in_app_iff _ _ _)). left. exact Hl.
  - exact Hle.
Qed.

Lemma port_used_join_right (N1 N2 : Net lam_agent) (pr : port_ref) :
  port_used lam_agent N2 pr -> port_used lam_agent (join N1 N2) pr.
Proof.
  intro H. destruct H as [l [Hl Hle]].
  exists l. split.
  - unfold join. simpl. apply (proj2 (in_app_iff _ _ _)). right. exact Hl.
  - exact Hle.
Qed.

Lemma port_used_join_rev (N1 N2 : Net lam_agent) (pr : port_ref) :
  ~ port_used lam_agent (join N1 N2) pr -> ~ port_used lam_agent N1 pr
  /\ ~ port_used lam_agent N2 pr.
Proof.
  intro H. split.
  - intro H1. exact (H (port_used_join_left N1 N2 pr H1)).
  - intro H2. exact (H (port_used_join_right N1 N2 pr H2)).
Qed.

(**************************************************************************)
(** ** The encoding accounts for every used variable *)

(** A shared context slot's original port is used by the [D]-net: the
    duplicator installed for that slot has its input port [(d, 0)] linked to
    the slot's port, so the slot's port is a link end of the [D]-net. *)
Lemma prepare_Ds_uses_shared (ctx : list port_ref) (idx : nat) (f a : lambda) (k : nat) (n : nat)
    (Hlen : n < length ctx)
    (Hsh : Nat.ltb 0 (use_count f (idx + n)) = true
           /\ Nat.ltb 0 (use_count a (idx + n)) = true) :
  port_used lam_agent (ds_net (prepare_Ds_rec ctx idx f a k)) (nth_port ctx n).
Proof.
  revert idx n Hlen Hsh.
  induction ctx as [|p rest IH]; intros idx n Hlen Hsh; simpl in *.
  - exfalso. lia.
  - destruct n as [|n'].
    + (* n = 0: the head slot, at index [idx] *)
      rewrite Nat.add_0_r in Hsh.
      destruct (Nat.ltb 0 (use_count f idx)) eqn:Hf;
        destruct (Nat.ltb 0 (use_count a idx)) eqn:Ha; simpl.
      { (* both used: the head D at [dk], link [(dk, 0) - p] *)
        exists (mk_link (ds_k (prepare_Ds_rec rest (S idx) f a k), 0) p).
        split.
        - simpl.
          left. reflexivity.
        - exact (proj2 (mk_link_ends (ds_k (prepare_Ds_rec rest (S idx) f a k), 0) p)).
      }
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
      specialize (IH (S idx) n' Hlen' Hsh') as [l [Hl Hle]].
      destruct (Nat.ltb 0 (use_count f idx)) eqn:Hf;
        destruct (Nat.ltb 0 (use_count a idx)) eqn:Ha; simpl.
      { (* both used: head D, but the slot is in the tail *)
        exists l. split.
        - simpl.
          right. exact Hl.
        - exact Hle.
      }
      { exists l. split; [exact Hl | exact Hle]. }
      { exists l. split; [exact Hl | exact Hle]. }
      { exists l. split; [exact Hl | exact Hle]. }
Qed.

(** If [t] uses the variable at index [n], then the [n]-th context port is
    either a link end of the encoded fragment or is the fragment's output
    port. This is the port-level witness that the encoding "accounts for"
    every use of a variable: a used variable's context port cannot be left
    silently free. *)
Lemma encode_aux_uses_var (t : lambda) (ctx : list port_ref) (k : nat)
    (Hfresh : forall pr, In pr ctx -> fst pr < k)
    (Hnodup : NoDup ctx)
    (Hrange : in_range t (length ctx))
    (n : nat) (Hn : n < length ctx)
    (Huse : use_count t n > 0) :
  port_used lam_agent (enc_net (encode_aux t ctx k)) (nth_port ctx n)
  \/ nth_port ctx n = enc_out (encode_aux t ctx k).
Proof.
  revert Huse Hn Hrange Hnodup Hfresh.
  generalize dependent n.
  generalize dependent k.
  generalize dependent ctx.
  induction t as [i | body IHb | tf IHtf ta IHa];
    intros ctx k n Huse Hn Hrange Hnodup Hfresh.
  - (* t = Ref i: the only way to use [n] is [i = n], and then the output
       *is* the [n]-th context port. *)
    destruct (Nat.eqb i n) eqn:Heq.
    { right.
      assert (Hi : i = n). { apply (Nat.eqb_eq i n). exact Heq. }
      subst i.
      change (enc_out (encode_aux (Ref n) ctx k)) with (nth_port ctx n).
      symmetry. reflexivity. }
    { exfalso.
      assert (Huc : use_count (Ref i) n = 0).
      { cbn [use_count]. rewrite Heq. reflexivity. }
      rewrite Huc in Huse.
      lia. }
  - (* t = Abs body: the body uses index [S n]; the [n]-th port of the outer
       context is the [S n]-th port of the body's context. *)
    set (rb := encode_aux body ((k, 2) :: ctx) (S k)).
    assert (Huseb : use_count body (S n) > 0).
    { change (use_count (Abs body) n) with (use_count body (S n)) in Huse.
      exact Huse. }
    assert (Hnb : S n < length ((k, 2) :: ctx)).
    { change (length ((k, 2) :: ctx)) with (S (length ctx)). lia. }
    assert (Hfreshb : forall pr, In pr ((k, 2) :: ctx) -> fst pr < S k).
    { intros pr Hpr. destruct Hpr as [Hh | Hh].
      { subst pr. simpl. lia. }
      { apply Hfresh in Hh. lia. } }
    assert (Hnodupb : NoDup ((k, 2) :: ctx)).
    { apply NoDup_cons.
      { intro H. apply (Hfresh (k, 2)) in H. simpl in H. lia. }
      { exact Hnodup. } }
    assert (Hrangeb : in_range body (S (length ctx))).
    { change (in_range (Abs body) (length ctx)) in Hrange.
      cbn in Hrange. exact Hrange. }
    specialize (IHb ((k, 2) :: ctx) (S k) (S n) Huseb Hnb Hrangeb Hnodupb Hfreshb) as IHb'.
    change (nth_port ((k, 2) :: ctx) (S n)) with (nth_port ctx n) in IHb'.
    destruct (Nat.eqb (use_count body 0) 0) eqn:Huc.
    { (* E branch: the bound variable is unused, so an [E] agent is added;
         the net is [net4] *)
      simpl. rewrite Huc. simpl.
      destruct IHb' as [Hused | Hout].
      { (* the [n]-th port is used by the body fragment, hence by the full net *)
        left.
        exact (port_used_add_link _ _ (nth_port ctx n)
               (port_used_add_agent _ _ _ (nth_port ctx n)
                (port_used_add_link _ _ (nth_port ctx n)
                 (port_used_add_agent (enc_net rb) k A (nth_port ctx n) Hused)))).
      }
      { (* the [n]-th port is the body's output; the [Abs] links it to [(k, 1)] *)
        left.
        rewrite Hout.
        exact (port_used_add_link _ _ (enc_out rb)
               (port_used_add_agent _ _ _ (enc_out rb)
                (port_used_added_link _ _ (enc_out rb)
                 (proj2 (mk_link_ends (k, 1) (enc_out rb)))))).
      } }
    { (* no-E branch: the bound variable is used, so no [E] agent;
         the net is [net2] *)
      simpl. rewrite Huc. simpl.
      destruct IHb' as [Hused | Hout].
      { (* the [n]-th port is used by the body fragment, hence by the full net *)
        left.
        exact (port_used_add_link (add_agent (enc_net rb) k A)
               (mk_link (k, 1) (enc_out rb)) (nth_port ctx n)
               (port_used_add_agent (enc_net rb) k A (nth_port ctx n) Hused)).
      }
      { (* the [n]-th port is the body's output; the [Abs] links it to [(k, 1)] *)
        left.
        rewrite Hout.
        exact (port_used_added_link _ _ (enc_out rb)
               (proj2 (mk_link_ends (k, 1) (enc_out rb)))).
      } }
  - (* t = App func arg: some sub-term uses [n]; route through the
       duplicator-prepared contexts. *)
    set (rd := prepare_Ds_rec ctx 0 tf ta k).
    set (rf := encode_aux tf (ds_ctx_f rd) (ds_k rd)).
    set (ra := encode_aux ta (ds_ctx_a rd) (enc_k rf)).
    change (use_count (App tf ta) n) with (use_count tf n + use_count ta n) in Huse.
    destruct (use_count tf n) eqn:Huc_tf.
    { (* func does not use [n]: the argument does *)
      assert (Husea : use_count ta n > 0).
      { change (0 + use_count ta n > 0) in Huse. lia. }
      assert (Hns : ~ (Nat.ltb 0 (use_count tf (0 + n)) = true
                      /\ Nat.ltb 0 (use_count ta (0 + n)) = true)).
      { intro H.
        assert (Htf : use_count tf (0 + n) = 0).
        { change (use_count tf (0 + n)) with (use_count tf n).
          rewrite Huc_tf. reflexivity. }
        rewrite Htf in H. simpl in H.
        destruct H as [Hf Ha]. discriminate Hf. }
      assert (Hpas : nth_port (ds_ctx_a rd) n = nth_port ctx n).
      { exact (proj2 (prepare_Ds_nonshared ctx 0 tf ta k n Hn Hns)). }
      assert (Hna : n < length (ds_ctx_a rd)).
      { unfold rd. rewrite (proj2 (prepare_Ds_len ctx 0 tf ta k)). exact Hn. }
      assert (Hfresha : forall pr, In pr (ds_ctx_a rd) -> fst pr < enc_k rf).
      { intros pr Hpr.
        destruct (ds_ctx_a_elem ctx 0 tf ta k pr Hpr) as [Hc | Hd].
        { apply Hfresh in Hc.
          assert (Hdk : k <= ds_k rd). { exact (ds_k_ge ctx 0 tf ta k). }
          assert (Hkf : ds_k rd <= enc_k rf). { exact (enc_k_ge tf (ds_ctx_f rd) (ds_k rd)). }
          lia. }
        { destruct Hd as [d Hc]. destruct Hc as [Hd Hpr'].
          subst pr.
          destruct Hd as [Hdk' Hdmk].
          change (ds_k (prepare_Ds_rec ctx 0 tf ta k)) with (ds_k rd) in Hdmk.
          assert (Hkf : ds_k rd <= enc_k rf). { exact (enc_k_ge tf (ds_ctx_f rd) (ds_k rd)). }
          exact (Nat.lt_le_trans _ _ _ Hdmk Hkf). } }
      assert (Hnodupa : NoDup (ds_ctx_a rd)).
      { exact (ds_ctx_a_nodup ctx 0 tf ta k Hfresh Hnodup). }
      assert (Hrangea : in_range ta (length (ds_ctx_a rd))).
      { change (in_range (App tf ta) (length ctx)) in Hrange.
        cbn in Hrange.
        unfold rd.
        rewrite (proj2 (prepare_Ds_len ctx 0 tf ta k)).
        exact (proj2 Hrange). }
      specialize (IHa (ds_ctx_a rd) (enc_k rf) n Husea Hna Hrangea Hnodupa Hfresha) as IHa'.
      rewrite Hpas in IHa'.
      destruct IHa' as [Hused | Hout].
      { left.
        simpl.
        simpl in Hused.
        change (ds_ctx_a rd) with (ds_ctx_a (prepare_Ds_rec ctx 0 tf ta k)) in Hused.
        change (enc_k rf) with (enc_k (encode_aux tf (ds_ctx_f (prepare_Ds_rec ctx 0 tf ta k)) (ds_k (prepare_Ds_rec ctx 0 tf ta k)))) in Hused.
        apply port_used_add_link.
        apply port_used_add_link.
        apply port_used_add_agent.
        apply port_used_join_right.
        exact Hused.
      }
      { left.
        rewrite Hout.
        simpl.
        exact (port_used_added_link _ _ (enc_out ra)
               (proj2 (mk_link_ends ((enc_k ra), 2) (enc_out ra)))).
      } }
    { (* func uses [n] *)
      assert (Husef : use_count tf n > 0). { lia. }
      assert (Hnf : n < length (ds_ctx_f rd)).
      { unfold rd. rewrite (proj1 (prepare_Ds_len ctx 0 tf ta k)). exact Hn. }
      assert (Hfreshf : forall pr, In pr (ds_ctx_f rd) -> fst pr < ds_k rd).
      { exact (ds_ctx_f_fresh ctx 0 tf ta k Hfresh). }
      assert (Hnodupf : NoDup (ds_ctx_f rd)).
      { exact (ds_ctx_f_nodup ctx 0 tf ta k Hfresh Hnodup). }
      assert (Hrangef : in_range tf (length (ds_ctx_f rd))).
      { change (in_range (App tf ta) (length ctx)) in Hrange.
        cbn in Hrange.
        unfold rd.
        rewrite (proj1 (prepare_Ds_len ctx 0 tf ta k)).
        exact (proj1 Hrange). }
      destruct (Nat.ltb 0 (use_count ta n)) eqn:Ha.
      { (* [n] is shared: the [D]-net already uses the [n]-th context port *)
        left.
        assert (Hsh : Nat.ltb 0 (use_count tf (0 + n)) = true
                   /\ Nat.ltb 0 (use_count ta (0 + n)) = true).
        { split.
          - change (Nat.ltb 0 (use_count tf n) = true).
            apply Nat.ltb_lt. lia.
          - change (Nat.ltb 0 (use_count ta n) = true). exact Ha. }
        specialize (prepare_Ds_uses_shared ctx 0 tf ta k n Hn Hsh) as Hds.
        simpl.
        simpl in Hds.
        apply port_used_add_link.
        apply port_used_add_link.
        apply port_used_add_agent.
        exact (port_used_join_left _ _ (nth_port ctx n)
               (port_used_join_left _ _ (nth_port ctx n) Hds)).
      }
      { (* [n] is not shared by the argument: passed through unchanged *)
        assert (Hns : ~ (Nat.ltb 0 (use_count tf (0 + n)) = true
                        /\ Nat.ltb 0 (use_count ta (0 + n)) = true)).
        { intro H. simpl in H.
          destruct H as [Hf Ha'].
          rewrite Ha in Ha'. discriminate Ha'. }
        assert (Hpf : nth_port (ds_ctx_f rd) n = nth_port ctx n).
        { exact (proj1 (prepare_Ds_nonshared ctx 0 tf ta k n Hn Hns)). }
        specialize (IHtf (ds_ctx_f rd) (ds_k rd) n Husef Hnf Hrangef Hnodupf Hfreshf) as IHtf'.
        rewrite Hpf in IHtf'.
        destruct IHtf' as [Hused | Hout].
        { left.
          simpl.
          simpl in Hused.
          change (ds_ctx_f rd) with (ds_ctx_f (prepare_Ds_rec ctx 0 tf ta k)) in Hused.
          change (ds_k rd) with (ds_k (prepare_Ds_rec ctx 0 tf ta k)) in Hused.
          apply port_used_add_link.
          apply port_used_add_link.
          apply port_used_add_agent.
          apply port_used_join_left.
          apply port_used_join_right.
          exact Hused.
        }
        { left.
          rewrite Hout.
          simpl.
          apply port_used_add_link.
          exact (port_used_added_link _ _ (enc_out rf)
                 (proj2 (mk_link_ends ((enc_k ra), 0) (enc_out rf)))).
        } } }
Qed.

(**************************************************************************)
(** ** Structure of the [D]-net *)

(** Port [0] of every [D] agent is the source of its fan-out link, hence is
    used in the [D]-net. *)
Lemma ds_net_d0_used (ctx : list port_ref) (idx : nat) (f a : lambda) (k : nat) (d : nat)
    (H : k <= d < ds_k (prepare_Ds_rec ctx idx f a k)) :
  port_used lam_agent (ds_net (prepare_Ds_rec ctx idx f a k)) (d, 0).
Proof.
  revert H.
  generalize dependent idx.
  induction ctx as [|p rest IH]; intros idx H; simpl in *.
  - exfalso. destruct H as [Hlo Hhi]. lia.
  - set (r := prepare_Ds_rec rest (S idx) f a k).
    destruct (Nat.ltb 0 (use_count f idx)) eqn:Hf;
      destruct (Nat.ltb 0 (use_count a idx)) eqn:Ha; simpl.
    { (* shared: a new [D] at [ds_k r] *)
      set (dk := ds_k (prepare_Ds_rec rest (S idx) f a k)).
      simpl in H.
      change (k <= d < S dk) in H.
      destruct H as [Hlo Hhi].
      destruct (Nat.eqb d dk) eqn:Hd.
      { (* d = dk: the new [D]; its input port is linked to [p] *)
        apply Nat.eqb_eq in Hd. subst d.
        exists (mk_link (dk, 0) p).
        split.
        - simpl. left. reflexivity.
        - exact (proj1 (mk_link_ends (dk, 0) p)). }
      { (* d < dk: an old [D] *)
        apply Nat.eqb_neq in Hd.
        assert (Hr : k <= d < dk).
        { split.
          - exact Hlo.
          - lia. }
        exact (port_used_join_right
                 (mkNet ((dk, D) :: nil) (mk_link (dk, 0) p :: nil))
                 (ds_net (prepare_Ds_rec rest (S idx) f a k)) (d, 0)
                 (IH (S idx) Hr)). } }
    { (* not shared: the [D]-net is unchanged *)
      simpl in H.
      exact (IH (S idx) H). }
    { (* not shared *)
      simpl in H.
      exact (IH (S idx) H). }
    { (* not shared *)
      simpl in H.
      exact (IH (S idx) H). }
Qed.

(** Every [D] agent [d] in [k .. ds_k) was created for exactly one shared
    context slot [n]: both prepared contexts point slot [n] at the outputs of
    [d], and both sub-terms use that slot. *)
Lemma ds_agent_shared (ctx : list port_ref) (idx : nat) (f a : lambda) (k : nat) (d : nat)
    (H : k <= d < ds_k (prepare_Ds_rec ctx idx f a k)) :
  exists n, n < length ctx
    /\ nth_port (ds_ctx_f (prepare_Ds_rec ctx idx f a k)) n = (d, 1)
    /\ nth_port (ds_ctx_a (prepare_Ds_rec ctx idx f a k)) n = (d, 2)
    /\ Nat.ltb 0 (use_count f (idx + n)) = true
    /\ Nat.ltb 0 (use_count a (idx + n)) = true.
Proof.
  revert H.
  generalize dependent idx.
  induction ctx as [|p rest IH]; intros idx H; simpl in *.
  - exfalso. destruct H as [Hlo Hhi]. lia.
  - set (r := prepare_Ds_rec rest (S idx) f a k).
    destruct (Nat.ltb 0 (use_count f idx)) eqn:Hf;
      destruct (Nat.ltb 0 (use_count a idx)) eqn:Ha; simpl.
    { (* shared: a new [D] at [ds_k r] *)
      set (dk := ds_k (prepare_Ds_rec rest (S idx) f a k)).
      simpl in H.
      change (k <= d < S dk) in H.
      destruct H as [Hlo Hhi].
      destruct (Nat.eqb d dk) eqn:Hd.
      { (* d = dk: the new [D], created for slot 0 *)
        apply Nat.eqb_eq in Hd. subst d.
        exists 0.
        split.
        { lia. }
        { repeat split.
          - replace (idx + 0) with idx; [exact Hf | lia].
          - replace (idx + 0) with idx; [exact Ha | lia]. } }
      { (* d < dk: an old [D] *)
        apply Nat.eqb_neq in Hd.
        assert (Hr : k <= d < dk).
        { split.
          - exact Hlo.
          - lia. }
        specialize (IH (S idx) Hr) as Hsh.
        destruct Hsh as [n [Hn [Hnf [Hna [Huf Hua]]]]].
        exists (S n).
        split. { simpl in Hn. lia. }
        repeat split.
        - exact Hnf.
        - exact Hna.
        - replace (idx + S n) with (S idx + n); [exact Huf | lia].
        - replace (idx + S n) with (S idx + n); [exact Hua | lia]. } }
    { (* not shared: pass-through *)
      simpl in H.
      specialize (IH (S idx) H) as Hsh.
      destruct Hsh as [n [Hn [Hnf [Hna [Huf Hua]]]]].
      exists (S n).
      split. { simpl in Hn. lia. }
      repeat split.
      - exact Hnf.
      - exact Hna.
      - replace (idx + S n) with (S idx + n); [exact Huf | lia].
      - replace (idx + S n) with (S idx + n); [exact Hua | lia]. }
    { (* not shared *)
      simpl in H.
      specialize (IH (S idx) H) as Hsh.
      destruct Hsh as [n [Hn [Hnf [Hna [Huf Hua]]]]].
      exists (S n).
      split. { simpl in Hn. lia. }
      repeat split.
      - exact Hnf.
      - exact Hna.
      - replace (idx + S n) with (S idx + n); [exact Huf | lia].
      - replace (idx + S n) with (S idx + n); [exact Hua | lia]. }
    { (* not shared *)
      simpl in H.
      specialize (IH (S idx) H) as Hsh.
      destruct Hsh as [n [Hn [Hnf [Hna [Huf Hua]]]]].
      exists (S n).
      split. { simpl in Hn. lia. }
      repeat split.
      - exact Hnf.
      - exact Hna.
      - replace (idx + S n) with (S idx + n); [exact Huf | lia].
      - replace (idx + S n) with (S idx + n); [exact Hua | lia]. }
Qed.

(**************************************************************************)
(** ** The encoding leaves only the output port free *)

(** In the encoding of [t] against context [ctx] starting at counter [k],
    the *only* free agent port is the output port. Every other agent port
    is a link endpoint. This is the structural fact that makes the
    interface of a closed encoding a singleton. *)
Lemma encode_aux_free_char (t : lambda) (ctx : list port_ref) (k : nat)
    (Hfresh : forall pr, In pr ctx -> fst pr < k)
    (Hnodup : NoDup ctx)
    (Hrange : in_range t (length ctx))
    (pr : port_ref) :
  is_free lam_agent lam_arity (enc_net (encode_aux t ctx k)) pr
  -> pr = enc_out (encode_aux t ctx k).
Proof.
  revert Hfresh Hnodup Hrange pr.
  generalize dependent k.
  generalize dependent ctx.
  induction t as [i | body IHb | tf IHtf ta IHa];
    intros ctx k Hfresh Hnodup Hrange pr Hfree.
  - (* t = Ref i: the net is empty, so no port is free *)
    destruct Hfree as [la [Hlab [Hrange' Hunused]]].
    change (agent_label lam_agent (enc_net (encode_aux (Ref i) ctx k)) (agent_of pr)) with (@None lam_agent) in Hlab.
    discriminate Hlab.
  - (* t = Abs body *)
    set (rb := encode_aux body ((k, 2) :: ctx) (S k)).
    destruct Hfree as [la [Hlab [Hrange' Hunused]]].
    destruct (Nat.eqb (use_count body 0) 0) eqn:Huc.
    { (* E branch: bound variable unused, [E] agent added *)
      assert (Hunb : ~ port_used lam_agent (enc_net rb) pr).
      { intro Hpb.
        assert (Hp1 : port_used lam_agent (add_agent (enc_net rb) k A) pr).
        { exact (port_used_add_agent (enc_net rb) k A pr Hpb). }
        assert (Hp2 : port_used lam_agent
                 (add_link (add_agent (enc_net rb) k A) (mk_link (k, 1) (enc_out rb))) pr).
        { exact (port_used_add_link _ _ pr Hp1). }
        assert (Hp3 : port_used lam_agent
                 (add_agent (add_link (add_agent (enc_net rb) k A) (mk_link (k, 1) (enc_out rb)))
                            (enc_k rb) E) pr).
        { exact (port_used_add_agent _ _ _ pr Hp2). }
        assert (Hp4 : port_used lam_agent
                 (add_link (add_agent (add_link (add_agent (enc_net rb) k A)
                                                (mk_link (k, 1) (enc_out rb)))
                                              (enc_k rb) E)
                           (mk_link (k, 2) ((enc_k rb), 0))) pr).
        { exact (port_used_add_link _ _ pr Hp3). }
        simpl in Hunused. rewrite Huc in Hunused. simpl in Hunused.
        apply Hunused. exact Hp4. }
      destruct (Nat.eqb (agent_of pr) k) eqn:Hak.
      { (* agent_of pr = k: the [A] agent *)
        assert (Hk : agent_of pr = k). { apply (Nat.eqb_eq (agent_of pr) k). exact Hak. }
        rewrite Hk in Hlab.
        simpl in Hlab. rewrite Huc in Hlab. simpl in Hlab.
        assert (Hge : S k <= enc_k rb).
        { exact (enc_k_ge body ((k, 2) :: ctx) (S k)). }
        assert (Heqb : (k =? enc_k rb) = false).
        { destruct (k =? enc_k rb) eqn:Hq.
          { exfalso. apply (Nat.eqb_eq k (enc_k rb)) in Hq. subst. lia. }
          { reflexivity. } }
        rewrite (add_link_agent_label _ _ k) in Hlab.
        rewrite (add_agent_other_label _ k (enc_k rb) E Heqb) in Hlab.
        rewrite (add_link_agent_label _ _ k) in Hlab.
        rewrite (add_agent_label _ k A) in Hlab.
        injection Hlab. intros. subst la.
        destruct pr as [a p].
        assert (Ha : a = k). { exact Hk. }
        rewrite Ha in *.
        destruct p as [|p].
        { (* pr = (k, 0): the output port *)
          simpl. rewrite Huc. simpl. reflexivity. }
        { destruct p as [|p].
          { (* pr = (k, 1): linked to enc_out rb *)
            exfalso. apply Hunused.
            exists (mk_link (k, 1) (enc_out rb)).
            split.
            - simpl. rewrite Huc. simpl. right. simpl. left. reflexivity.
            - exact (proj1 (mk_link_ends (k, 1) (enc_out rb))). }
          { destruct p as [|p].
            { (* pr = (k, 2): linked to the [E] agent *)
              exfalso. apply Hunused.
              exists (mk_link (k, 2) ((enc_k rb), 0)).
              split.
              - simpl. rewrite Huc. simpl. left. reflexivity.
              - exact (proj1 (mk_link_ends (k, 2) ((enc_k rb), 0))). }
            { (* pr = (k, S (S p)): out of range for [A] (arity 2) *)
              exfalso. simpl in Hrange'. lia. } } } }
      { (* agent_of pr ≠ k *)
        simpl in Hlab. rewrite Huc in Hlab. simpl in Hlab.
        rewrite (add_link_agent_label _ _ (agent_of pr)) in Hlab.
        destruct (Nat.eqb (agent_of pr) (enc_k rb)) eqn:Haker.
        { (* agent_of pr = enc_k rb: the [E] agent *)
          assert (Hake : agent_of pr = enc_k rb).
          { apply (Nat.eqb_eq (agent_of pr) (enc_k rb)). exact Haker. }
          rewrite Hake in Hlab.
          rewrite (add_agent_label _ (enc_k rb) E) in Hlab.
          injection Hlab. intros. subst la.
          assert (Hport0 : port_of pr = 0).
          { simpl in Hrange'. lia. }
          assert (Hpr : pr = (enc_k rb, 0)).
          { destruct pr as [a p].
            simpl in Hake, Hport0.
            subst.
            reflexivity. }
          exfalso. apply Hunused.
          rewrite Hpr.
          exists (mk_link (k, 2) ((enc_k rb), 0)).
          split.
          - simpl. rewrite Huc. simpl. left. reflexivity.
          - exact (proj2 (mk_link_ends (k, 2) ((enc_k rb), 0))). }
        { (* agent_of pr ≠ enc_k rb: peel down to the body net *)
          rewrite (add_agent_other_label _ (agent_of pr) (enc_k rb) E Haker) in Hlab.
          rewrite (add_link_agent_label _ _ (agent_of pr)) in Hlab.
          rewrite (add_agent_other_label _ (agent_of pr) k A Hak) in Hlab.
          assert (Hfreeb : is_free lam_agent lam_arity (enc_net rb) pr).
          { exists la. split.
            - exact Hlab.
            - split.
              + exact Hrange'.
              + exact Hunb. }
          assert (Hfreshb : forall pr', In pr' ((k, 2) :: ctx) -> fst pr' < S k).
          { intros pr' Hpr'. destruct Hpr' as [Hh | Hh].
            { subst pr'. simpl. lia. }
            { apply Hfresh in Hh. lia. } }
          assert (Hnodupb : NoDup ((k, 2) :: ctx)).
          { apply NoDup_cons.
            { intro H. apply (Hfresh (k, 2)) in H. simpl in H. lia. }
            { exact Hnodup. } }
          assert (Hrangeb : in_range body (S (length ctx))).
          { exact Hrange. }
          specialize (IHb ((k, 2) :: ctx) (S k) Hfreshb Hnodupb Hrangeb
                     pr Hfreeb) as Hih.
          exfalso. apply Hunused.
          rewrite Hih.
          exists (mk_link (k, 1) (enc_out rb)).
          split.
          - simpl. rewrite Huc. simpl. right. simpl. left. reflexivity.
          - exact (proj2 (mk_link_ends (k, 1) (enc_out rb))). } } }
    { (* no-E branch: bound variable used, no [E] agent *)
      assert (Hunb : ~ port_used lam_agent (enc_net rb) pr).
      { intro Hpb.
        assert (Hp1 : port_used lam_agent (add_agent (enc_net rb) k A) pr).
        { exact (port_used_add_agent (enc_net rb) k A pr Hpb). }
        assert (Hp2 : port_used lam_agent
                 (add_link (add_agent (enc_net rb) k A) (mk_link (k, 1) (enc_out rb))) pr).
        { exact (port_used_add_link _ _ pr Hp1). }
        simpl in Hunused. rewrite Huc in Hunused. simpl in Hunused.
        apply Hunused. exact Hp2. }
      destruct (Nat.eqb (agent_of pr) k) eqn:Hak.
      { (* agent_of pr = k: the [A] agent *)
        assert (Hk : agent_of pr = k). { apply (Nat.eqb_eq (agent_of pr) k). exact Hak. }
        rewrite Hk in Hlab.
        simpl in Hlab. rewrite Huc in Hlab. simpl in Hlab.
        rewrite (add_link_agent_label _ _ k) in Hlab.
        rewrite (add_agent_label _ k A) in Hlab.
        injection Hlab. intros. subst la.
        destruct pr as [a p].
        assert (Ha : a = k). { exact Hk. }
        rewrite Ha in *.
        destruct p as [|p].
        { (* pr = (k, 0): the output port *)
          simpl. rewrite Huc. simpl. reflexivity. }
        { destruct p as [|p].
          { (* pr = (k, 1): linked to enc_out rb *)
            exfalso. apply Hunused.
            exists (mk_link (k, 1) (enc_out rb)).
            split.
            - simpl. rewrite Huc. simpl. left. reflexivity.
            - exact (proj1 (mk_link_ends (k, 1) (enc_out rb))). }
          { destruct p as [|p].
            { (* pr = (k, 2): used by the body via [encode_aux_uses_var] *)
              exfalso. apply Hunused.
              assert (Huseb : use_count body 0 > 0).
              { apply Nat.eqb_neq in Huc. lia. }
              assert (Hnb : 0 < length ((k, 2) :: ctx)). { simpl. lia. }
              assert (Hfreshb : forall pr', In pr' ((k, 2) :: ctx) -> fst pr' < S k).
              { intros pr' Hpr'. destruct Hpr' as [Hh | Hh].
                { subst pr'. simpl. lia. }
                { apply Hfresh in Hh. lia. } }
              assert (Hnodupb : NoDup ((k, 2) :: ctx)).
              { apply NoDup_cons.
                { intro H. apply (Hfresh (k, 2)) in H. simpl in H. lia. }
                { exact Hnodup. } }
              assert (Hrangeb : in_range body (S (length ctx))).
              { change (in_range (Abs body) (length ctx)) in Hrange.
                cbn in Hrange. exact Hrange. }
              specialize (encode_aux_uses_var body ((k, 2) :: ctx) (S k)
                         Hfreshb Hnodupb Hrangeb 0 Hnb Huseb) as Hchar.
              destruct Hchar as [Hused | Hout].
              { (* (k,2) is used by the body net, hence by the full net *)
                destruct Hused as [l [Hl Hle]].
                exists l. split.
                - simpl. rewrite Huc. simpl. right. exact Hl.
                - exact Hle. }
              { (* (k,2) = enc_out rb: linked to (k,1) *)
                simpl in Hout. rewrite Hout.
                exists (mk_link (k, 1) (enc_out rb)).
                split.
                - simpl. rewrite Huc. simpl. left. reflexivity.
                - exact (proj2 (mk_link_ends (k, 1) (enc_out rb))). } }
            { (* pr = (k, S (S p)): out of range for [A] (arity 2) *)
              exfalso. simpl in Hrange'. lia. } } } }
      { (* agent_of pr ≠ k *)
        simpl in Hlab. rewrite Huc in Hlab. simpl in Hlab.
        rewrite (add_link_agent_label _ _ (agent_of pr)) in Hlab.
        rewrite (add_agent_other_label _ (agent_of pr) k A Hak) in Hlab.
        assert (Hfreeb : is_free lam_agent lam_arity (enc_net rb) pr).
        { exists la. split.
          - exact Hlab.
          - split.
            + exact Hrange'.
            + exact Hunb. }
        assert (Hfreshb : forall pr', In pr' ((k, 2) :: ctx) -> fst pr' < S k).
        { intros pr' Hpr'. destruct Hpr' as [Hh | Hh].
          { subst pr'. simpl. lia. }
          { apply Hfresh in Hh. lia. } }
        assert (Hnodupb : NoDup ((k, 2) :: ctx)).
        { apply NoDup_cons.
          { intro H. apply (Hfresh (k, 2)) in H. simpl in H. lia. }
          { exact Hnodup. } }
        assert (Hrangeb : in_range body (S (length ctx))).
        { exact Hrange. }
        specialize (IHb ((k, 2) :: ctx) (S k) Hfreshb Hnodupb Hrangeb
                   pr Hfreeb) as Hih.
        exfalso. apply Hunused.
        rewrite Hih.
        exists (mk_link (k, 1) (enc_out rb)).
        split.
        - simpl. rewrite Huc. simpl. left. reflexivity.
        - exact (proj2 (mk_link_ends (k, 1) (enc_out rb))). } }
  - (* t = App tf ta *)
    rename tf into func, ta into arg.
    set (rd := prepare_Ds_rec ctx 0 func arg k).
    set (rf := encode_aux func (ds_ctx_f rd) (ds_k rd)).
    set (ra := encode_aux arg (ds_ctx_a rd) (enc_k rf)).
    set (N12 := join (ds_net rd) (enc_net rf)).
    set (net1 := join N12 (enc_net ra)).
    set (net2 := add_agent net1 (enc_k ra) A).
    set (l3 := mk_link ((enc_k ra), 0) (enc_out rf)).
    set (l4 := mk_link ((enc_k ra), 2) (enc_out ra)).
    set (N := add_link (add_link net2 l3) l4).
    destruct Hfree as [la [Hlab [Hrange' Hunused]]].
    simpl in Hlab.
    rewrite (add_link_agent_label _ _ (agent_of pr)) in Hlab.
    rewrite (add_link_agent_label _ _ (agent_of pr)) in Hlab.
    destruct (Nat.eqb (agent_of pr) (enc_k ra)) eqn:Haka.
    { (* agent_of pr = enc_k ra: the [A] agent *)
      assert (Hka : agent_of pr = enc_k ra).
      { apply (Nat.eqb_eq (agent_of pr) (enc_k ra)). exact Haka. }
      rewrite Hka in Hlab.
      rewrite (add_agent_label _ (enc_k ra) A) in Hlab.
      injection Hlab. intros. subst la.
      destruct pr as [a p].
      assert (Ha : a = enc_k ra). { simpl in Hka. exact Hka. }
      rewrite Ha in *.
      destruct p as [|p].
      { (* pr = (enc_k ra, 0): endpoint of [l3] *)
        exfalso. apply Hunused.
        exists l3. split.
        - simpl. right. simpl. left. reflexivity.
        - exact (proj1 (mk_link_ends ((enc_k ra), 0) (enc_out rf))). }
      { destruct p as [|p].
        { (* pr = (enc_k ra, 1): the output port *)
          simpl. reflexivity. }
        { destruct p as [|p].
          { (* pr = (enc_k ra, 2): endpoint of [l4] *)
            exfalso. apply Hunused.
            exists l4. split.
            - simpl. left. reflexivity.
            - exact (proj1 (mk_link_ends ((enc_k ra), 2) (enc_out ra))). }
          { (* pr = (enc_k ra, S (S (S p))): out of range for [A] *)
            exfalso. simpl in Hrange'. lia. } } } }
    { (* agent_of pr ≠ enc_k ra *)
      rewrite (add_agent_other_label _ (agent_of pr) (enc_k ra) A Haka) in Hlab.
      assert (Hlenf : length (ds_ctx_f rd) = length ctx).
      { exact (proj1 (prepare_Ds_len ctx 0 func arg k)). }
      assert (Hlena : length (ds_ctx_a rd) = length ctx).
      { exact (proj2 (prepare_Ds_len ctx 0 func arg k)). }
      assert (Hrangef0 : in_range func (length ctx)).
      { cbn in Hrange. exact (proj1 Hrange). }
      assert (Hrangea0 : in_range arg (length ctx)).
      { cbn in Hrange. exact (proj2 Hrange). }
      assert (Hrangef : in_range func (length (ds_ctx_f rd))).
      { rewrite Hlenf. exact Hrangef0. }
      assert (Hrangea : in_range arg (length (ds_ctx_a rd))).
      { rewrite Hlena. exact Hrangea0. }
      assert (Hfreshf : forall pr', In pr' (ds_ctx_f rd) -> fst pr' < ds_k rd).
      { exact (ds_ctx_f_fresh ctx 0 func arg k Hfresh). }
      assert (Hfresha : forall pr', In pr' (ds_ctx_a rd) -> fst pr' < ds_k rd).
      { exact (ds_ctx_a_fresh ctx 0 func arg k Hfresh). }
      assert (Hkge : ds_k rd <= enc_k rf).
      { exact (enc_k_ge func (ds_ctx_f rd) (ds_k rd)). }
      assert (Hfresha' : forall pr', In pr' (ds_ctx_a rd) -> fst pr' < enc_k rf).
      { intros pr' Hpr'. apply Hfresha in Hpr'. lia. }
      assert (Hnodupf : NoDup (ds_ctx_f rd)).
      { exact (ds_ctx_f_nodup ctx 0 func arg k Hfresh Hnodup). }
      assert (Hnodupa : NoDup (ds_ctx_a rd)).
      { exact (ds_ctx_a_nodup ctx 0 func arg k Hfresh Hnodup). }
      destruct (agent_label lam_agent N12 (agent_of pr)) as [la' | ] eqn:HL12.
      { (* present in [N12]: in the [rf] net or the [D]-net *)
        pose proof (agent_label_join_left N12 (enc_net ra) (agent_of pr) la' HL12) as Hj.
        change (agent_label lam_agent (join N12 (enc_net ra)) (agent_of pr) = Some la) in Hlab.
        rewrite Hj in Hlab.
        injection Hlab. intros. subst la.
        destruct (agent_label lam_agent (ds_net rd) (agent_of pr)) as [la'' | ] eqn:HD.
        { (* present in the [D]-net: a [D] agent *)
          pose proof (agent_label_join_left (ds_net rd) (enc_net rf) (agent_of pr) la'' HD) as Hj2.
          change (agent_label lam_agent (join (ds_net rd) (enc_net rf)) (agent_of pr) = Some la') in HL12.
          rewrite Hj2 in HL12.
          injection HL12. intros. subst la'.
          assert (Hund : ~ port_used lam_agent (ds_net rd) pr).
          { intro Hud.
            assert (Hp1 : port_used lam_agent N12 pr).
            { exact (port_used_join_left (ds_net rd) (enc_net rf) pr Hud). }
            assert (Hp2 : port_used lam_agent net1 pr).
            { exact (port_used_join_left N12 (enc_net ra) pr Hp1). }
            assert (Hp3 : port_used lam_agent net2 pr).
            { exact (port_used_add_agent net1 (enc_k ra) A pr Hp2). }
            assert (Hp4 : port_used lam_agent (add_link net2 l3) pr).
            { exact (port_used_add_link net2 l3 pr Hp3). }
            assert (Hp5 : port_used lam_agent N pr).
            { exact (port_used_add_link (add_link net2 l3) l4 pr Hp4). }
            apply Hunused. exact Hp5. }
          specialize (ds_net_ok ctx 0 func arg k Hfresh Hnodup pr Hund) as Hdsok.
          assert (Hd : k <= agent_of pr < ds_k rd).
          { apply (nok_ids (ds_net rd) ctx pr k (ds_k rd) Hdsok).
            unfold has_agent.
            rewrite HD.
            discriminate. }
          change (agent_label lam_agent (ds_net (prepare_Ds_rec ctx 0 func arg k)) (agent_of pr) = Some la'') in HD.
          rewrite (ds_D_label ctx 0 func arg k (agent_of pr) Hd) in HD.
          injection HD. intros. subst la''.
          simpl in Hrange'.
          destruct pr as [a p].
          simpl in Hd.
          destruct p as [|p].
          { (* pr = (a, 0): the [D] input port, linked in the [D]-net *)
            exfalso. apply Hunused.
            assert (Hd0 : port_used lam_agent (ds_net rd) (a, 0)).
            { exact (ds_net_d0_used ctx 0 func arg k a Hd). }
            assert (Hp1 : port_used lam_agent N12 (a, 0)).
            { exact (port_used_join_left (ds_net rd) (enc_net rf) (a, 0) Hd0). }
            assert (Hp2 : port_used lam_agent net1 (a, 0)).
            { exact (port_used_join_left N12 (enc_net ra) (a, 0) Hp1). }
            assert (Hp3 : port_used lam_agent net2 (a, 0)).
            { exact (port_used_add_agent net1 (enc_k ra) A (a, 0) Hp2). }
            assert (Hp4 : port_used lam_agent (add_link net2 l3) (a, 0)).
            { exact (port_used_add_link net2 l3 (a, 0) Hp3). }
            assert (Hp5 : port_used lam_agent N (a, 0)).
            { exact (port_used_add_link (add_link net2 l3) l4 (a, 0) Hp4). }
            exact Hp5. }
          { destruct p as [|p].
            { (* pr = (a, 1): feeds the [rf] net *)
              pose proof (ds_agent_shared ctx 0 func arg k a Hd) as Hsh.
              destruct Hsh as [n [Hn [Hnf [Hna [Huf Hua]]]]].
              assert (Hnlen : n < length (ds_ctx_f rd)).
              { unfold rd. rewrite (proj1 (prepare_Ds_len ctx 0 func arg k)). exact Hn. }
              assert (Husef : use_count func n > 0).
              { apply Nat.ltb_lt in Huf. exact Huf. }
              specialize (encode_aux_uses_var func (ds_ctx_f rd) (ds_k rd)
                         Hfreshf Hnodupf Hrangef n Hnlen Husef) as Hchar.
              destruct Hchar as [Hused | Hout].
              { (* (a, 1) is used by the [rf] net *)
                exfalso. apply Hunused.
                unfold rd in Hused.
                rewrite Hnf in Hused.
                assert (Hp1 : port_used lam_agent N12 (a, 1)).
                { exact (port_used_join_right (ds_net rd) (enc_net rf) (a, 1) Hused). }
                assert (Hp2 : port_used lam_agent net1 (a, 1)).
                { exact (port_used_join_left N12 (enc_net ra) (a, 1) Hp1). }
                assert (Hp3 : port_used lam_agent net2 (a, 1)).
                { exact (port_used_add_agent net1 (enc_k ra) A (a, 1) Hp2). }
                assert (Hp4 : port_used lam_agent (add_link net2 l3) (a, 1)).
                { exact (port_used_add_link net2 l3 (a, 1) Hp3). }
                assert (Hp5 : port_used lam_agent N (a, 1)).
                { exact (port_used_add_link (add_link net2 l3) l4 (a, 1) Hp4). }
                exact Hp5. }
              { (* (a, 1) = enc_out rf: endpoint of [l3] *)
                exfalso. apply Hunused.
                unfold rd in Hout.
                rewrite Hnf in Hout.
                rewrite Hout.
                exists l3. split.
                - simpl. right. simpl. left. reflexivity.
                - exact (proj2 (mk_link_ends ((enc_k ra), 0) (enc_out rf))). } } 
            { destruct p as [|p].
              { (* pr = (a, 2): feeds the [ra] net *)
                pose proof (ds_agent_shared ctx 0 func arg k a Hd) as Hsh.
                destruct Hsh as [n [Hn [Hnf [Hna [Huf Hua]]]]].
                assert (Hnlen : n < length (ds_ctx_a rd)).
                { unfold rd. rewrite (proj2 (prepare_Ds_len ctx 0 func arg k)). exact Hn. }
                assert (Husea : use_count arg n > 0).
                { apply Nat.ltb_lt in Hua. exact Hua. }
                specialize (encode_aux_uses_var arg (ds_ctx_a rd) (enc_k rf)
                           Hfresha' Hnodupa Hrangea n Hnlen Husea) as Hchar.
                destruct Hchar as [Hused | Hout].
                { (* (a, 2) is used by the [ra] net *)
                  exfalso. apply Hunused.
                  unfold rd in Hused.
                  rewrite Hna in Hused.
                  assert (Hp1 : port_used lam_agent net1 (a, 2)).
                  { exact (port_used_join_right N12 (enc_net ra) (a, 2) Hused). }
                  assert (Hp2 : port_used lam_agent net2 (a, 2)).
                  { exact (port_used_add_agent net1 (enc_k ra) A (a, 2) Hp1). }
                  assert (Hp3 : port_used lam_agent (add_link net2 l3) (a, 2)).
                  { exact (port_used_add_link net2 l3 (a, 2) Hp2). }
                  assert (Hp4 : port_used lam_agent N (a, 2)).
                  { exact (port_used_add_link (add_link net2 l3) l4 (a, 2) Hp3). }
                  exact Hp4. }
                { (* (a, 2) = enc_out ra: endpoint of [l4] *)
                  exfalso. apply Hunused.
                  unfold rd in Hout.
                  rewrite Hna in Hout.
                  rewrite Hout.
                  exists l4. split.
                  - simpl. left. reflexivity.
                  - exact (proj2 (mk_link_ends ((enc_k ra), 2) (enc_out ra))). } } 
              { (* pr = (a, S (S (S p))): out of range for [D] *)
                simpl in Hrange'.
                exfalso. lia. } } } }
        { (* absent from the [D]-net: the agent is in the [rf] net *)
          change (agent_label lam_agent (join (ds_net rd) (enc_net rf)) (agent_of pr) = Some la') in HL12.
          rewrite (agent_label_join_right (ds_net rd) (enc_net rf) (agent_of pr) HD) in HL12.
          assert (Hunrf : ~ port_used lam_agent (enc_net rf) pr).
          { intro Hprf.
            assert (Hp1 : port_used lam_agent N12 pr).
            { exact (port_used_join_right (ds_net rd) (enc_net rf) pr Hprf). }
            assert (Hp2 : port_used lam_agent net1 pr).
            { exact (port_used_join_left N12 (enc_net ra) pr Hp1). }
            assert (Hp3 : port_used lam_agent net2 pr).
            { exact (port_used_add_agent net1 (enc_k ra) A pr Hp2). }
            assert (Hp4 : port_used lam_agent (add_link net2 l3) pr).
            { exact (port_used_add_link net2 l3 pr Hp3). }
            assert (Hp5 : port_used lam_agent N pr).
            { exact (port_used_add_link (add_link net2 l3) l4 pr Hp4). }
            apply Hunused. exact Hp5. }
          assert (Hfreerf : is_free lam_agent lam_arity (enc_net rf) pr).
          { exists la'. split.
            - exact HL12.
            - split.
              + exact Hrange'.
              + exact Hunrf. }
          specialize (IHtf (ds_ctx_f rd) (ds_k rd) Hfreshf Hnodupf Hrangef
                     pr Hfreerf) as Hih.
          exfalso. apply Hunused.
          rewrite Hih.
          exists l3. split.
          - simpl. right. simpl. left. reflexivity.
          - exact (proj2 (mk_link_ends ((enc_k ra), 0) (enc_out rf))). }
      }
      { (* absent from [N12]: the agent is in the [ra] net *)
        pose proof (agent_label_join_right N12 (enc_net ra) (agent_of pr) HL12) as Hj3.
        change (agent_label lam_agent (join N12 (enc_net ra)) (agent_of pr) = Some la) in Hlab.
        rewrite Hj3 in Hlab.
        assert (Hunra : ~ port_used lam_agent (enc_net ra) pr).
        { intro Hpra.
          assert (Hp1 : port_used lam_agent net1 pr).
          { exact (port_used_join_right N12 (enc_net ra) pr Hpra). }
          assert (Hp2 : port_used lam_agent net2 pr).
          { exact (port_used_add_agent net1 (enc_k ra) A pr Hp1). }
          assert (Hp3 : port_used lam_agent (add_link net2 l3) pr).
          { exact (port_used_add_link net2 l3 pr Hp2). }
          assert (Hp4 : port_used lam_agent N pr).
          { exact (port_used_add_link (add_link net2 l3) l4 pr Hp3). }
          apply Hunused. exact Hp4. }
        assert (Hfreea : is_free lam_agent lam_arity (enc_net ra) pr).
        { exists la. split.
          - exact Hlab.
          - split.
            + exact Hrange'.
            + exact Hunra. }
        specialize (IHa (ds_ctx_a rd) (enc_k rf) Hfresha' Hnodupa Hrangea
                   pr Hfreea) as Hih.
        exfalso. apply Hunused.
        rewrite Hih.
        exists l4. split.
        - simpl. left. reflexivity.
        - exact (proj2 (mk_link_ends ((enc_k ra), 2) (enc_out ra))). }
    }

Qed.

(**************************************************************************)
(** ** The output port of a closed encoding is free *)

(** In the encoding of a closed term, the output port is a free port: the
    agent it names is present in the net, the port number is within that
    agent's arity, and the port is not an end of any link. The presence and
    arity bound come from [enc_out_valid] (the output agent is either present
    or is a context port — the latter is impossible for a closed net); the
    non-use comes from the [net_ok] invariant. Together with
    [encode_aux_free_char] (the output port is the *only* free port), this
    makes the interface of a closed encoding a singleton. *)
Lemma encode_out_free (l : lambda) (Hrange : in_range l 0) :
  is_free lam_agent lam_arity (encode l) (enc_out (encode_aux l nil 0)).
Proof.
  set (N := encode l).
  set (out := enc_out (encode_aux l nil 0)).
  change (is_free lam_agent lam_arity N out).
  pose proof (encode_ok_thm l nil 0 (fun pr Hpr => match Hpr with end) (@NoDup_nil port_ref) Hrange) as Hok.
  unfold encode_ok in Hok.
  destruct Hok as [Hnetok _].
  pose proof (nok_npu (enc_net (encode_aux l nil 0)) nil (enc_out (encode_aux l nil 0)) 0
               (enc_k (encode_aux l nil 0)) Hnetok) as Hnpu.
  change (~ port_used lam_agent N out) in Hnpu.
  pose proof (enc_out_valid l nil 0 Hrange) as Hvalid.
  change ((has_agent lam_agent N (fst out) \/ In out nil)
        /\ (forall la, agent_label lam_agent N (fst out) = Some la
               -> snd out <= lam_arity la)) in Hvalid.
  destruct Hvalid as [Hpres Hbound].
  destruct Hpres as [Hha | Hin].
  { (* the output agent is present: exhibit its label *)
    unfold has_agent in Hha.
    destruct (agent_label lam_agent N (fst out)) as [la | ] eqn:Hlab.
    { (* [Some la]: the output agent carries label [la] *)
      exists la.
      split.
      { change (agent_label lam_agent N (fst out) = Some la).
        exact Hlab. }
      { split.
        { exact (Hbound la eq_refl). }
        { exact Hnpu. } } }
    { (* [None]: contradicts presence *)
      exfalso. apply Hha. reflexivity. } }
  { (* [out] is a context port: impossible for a closed net *)
    exfalso. inversion Hin. }
Qed.

(**************************************************************************)
(** ** The interface of a closed encoding is a singleton *)

(** The interface of the encoding of a closed term is exactly the singleton
    list containing the output port. The output port is free
    ([encode_out_free]), hence in the interface ([free_in_interface]); every
    port in the interface is free ([interface_free]) and therefore equals the
    output port ([encode_aux_free_char]); and the interface has no duplicates
    ([interface_nodup]). A duplicate-free list that contains [out] and whose
    elements are all [out] is precisely [out :: nil]. *)
Lemma encode_interface_singleton (l : lambda) (Hrange : in_range l 0) :
  interface lam_agent lam_arity (encode l) = enc_out (encode_aux l nil 0) :: nil.
Proof.
  set (N := encode l).
  set (out := enc_out (encode_aux l nil 0)).
  change (interface lam_agent lam_arity N = out :: nil).
  pose proof (encode_well_formed l Hrange) as Hwf.
  change (well_formed lam_agent lam_arity N) in Hwf.
  pose proof (interface_nodup lam_agent lam_arity N Hwf) as Hnodup.
  change (NoDup (interface lam_agent lam_arity N)) in Hnodup.
  pose proof (encode_out_free l Hrange) as Houtfree.
  change (is_free lam_agent lam_arity N out) in Houtfree.
  pose proof (free_in_interface lam_agent lam_arity N Hwf out Houtfree) as Hin.
  change (In out (interface lam_agent lam_arity N)) in Hin.
  assert (Hall : forall pr, In pr (interface lam_agent lam_arity N) -> pr = out).
  { intros pr Hinpr.
    pose proof (interface_free lam_agent lam_arity N Hwf pr Hinpr) as Hfree.
    exact (encode_aux_free_char l nil 0
      (fun pr' Hpr' => match Hpr' with end) (@NoDup_nil port_ref) Hrange pr Hfree). }
  destruct (interface lam_agent lam_arity N) as [|p ps].
  { (* the interface is non-empty: it contains [out] *)
    exfalso. inversion Hin. }
  { (* the head is [out]; the tail is empty (no duplicates) *)
    assert (Hp : p = out).
    { apply Hall. left. reflexivity. }
    subst p.
    assert (Hps : ps = nil).
    { destruct ps as [|q qs].
      { reflexivity. }
      { assert (Hq : q = out).
        { apply Hall. right. left. reflexivity. }
        subst q.
        apply (proj1 (NoDup_cons_iff out (out :: qs))) in Hnodup.
        destruct Hnodup as [Hnot Hnd].
        exfalso.
        apply Hnot.
        left. reflexivity. } }
    subst ps.
    reflexivity. }
Qed.

(**************************************************************************)
(** ** The round trip *)

(** Decoding the encoding of a closed term yields the term itself. The decode
    reads the net's unique free port — its interface, a singleton by
    [encode_interface_singleton] — against the empty context; reading that
    output port with link-count fuel returns the original term
    ([LamaGraph.LambdaCalculus.Decode.decode_port_fuel_some]). Because the
    terms are de Bruijn-indexed, the equality is plain syntactic equality:
    there is no α-renaming to quotient by. *)
Theorem roundtrip (l : lambda) (Hrange : in_range l 0) :
  decode (encode l) = l.
Proof.
  set (out := enc_out (encode_aux l nil 0)).
  unfold decode.
  rewrite (encode_interface_singleton l Hrange).
  simpl.
  change (decode_port (encode l) out nil = l).
  unfold decode_port.
  pose proof (decode_port_fuel_some l nil 0
    (fun pr Hpr => match Hpr with end) (@NoDup_nil port_ref) Hrange) as Hsome.
  change (decode_port_fuel (length (nt_links (encode l))) (encode l) out nil = Some l) in Hsome.
  rewrite Hsome.
  simpl.
  reflexivity.
Qed.
