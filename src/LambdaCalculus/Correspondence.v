(**
 * Correspondence — the lambda ↔ interaction-net semantic preservation (S5b).
 *
 * This module establishes the interaction-net half of the round-trip
 * correctness result: for a normalizing closed lambda term [l], the
 * interaction-net normal form of its encoding decodes to the lambda-calculus
 * beta-normal form of [l]. Together with the round trip
 * ([LamaGraph.LambdaCalculus.RoundTrip.roundtrip], [decode (encode l) = l])
 * and the lambda-side normalization theory
 * ([LamaGraph.LambdaCalculus.SemPres]), this is the semantic-preservation
 * theorem of the (a, d, e) encoding.
 *
 * **Strategy — "encode commutes with normalization".** Rather than relating
 * the two reductions step-by-step and then invoking iso-invariance of
 * [decode], we prove that the interaction-net normal form of [encode l] *is*
 * the encoding of the lambda normal form, **by construction**:
 *
 *   [net_NF (encode l) = encode (lambda_nf l)]
 *
 * because [net_NF N H := proj1_sig H] and we construct the
 * [is_normalizable (encode l)] witness as [encode (lambda_nf l)]. The two
 * ingredients are:
 *
 *   * **NF preservation** ([encode_pres_nf]): a lambda normal form encodes to
 *     an interaction-net normal form — the only main-port↔main-port links in
 *     [encode l] are the beta-redexes (an application whose function is an
 *     abstraction), so [l] has no beta-redex iff [encode l] has no active pair.
 *   * **The reduction homomorphism** ([encode_sim_red]): lambda reduction is
 *     simulated by interaction-net reduction,
 *     [red l l' -> step_star (encode l) (encode l')]. A beta-contraction
 *     [(\x.b) a -> b[x:=a]] is implemented by firing the [rule_a_a] redex and
 *     the [D]/[E] interactions that perform the substitution; the context
 *     closures ([abs_red], [app_red_l], [app_red_r]) lift a sub-term reduction
 *     to the whole encoding.
 *
 * With these, [net_NF_encode l] witnesses [is_normalizable (encode l)] with
 * the value [encode (lambda_nf l)], and [sem_pres] follows from the round trip.
 *
 * **Untyped caveat.** The untyped lambda calculus is not strongly normalizing,
 * so [sem_pres] is stated for *normalizing* [l] (a [normalizes l] witness is
 * required); the interaction-net side normalizes whenever the lambda side does
 * (the reduction homomorphism transfers termination along the encoding).
 *
 * This module sits in the [LambdaCalculus] layer of the
 * {@ docs/design.md} layout: it depends on [LamaGraph.INet] (downward) and on
 * the sibling [Agents]/[Encode]/[Decode]/[RoundTrip]/[SemPres] modules.
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Lists.List.
Require Import Stdlib.micromega.Lia.
Require Import LamaGraph.LambdaCalculus.Huet.Terms.
Require Import LamaGraph.LambdaCalculus.Huet.Reduction.
Require Import LamaGraph.LambdaCalculus.Agents.
Require Import LamaGraph.LambdaCalculus.Encode.
Require Import LamaGraph.LambdaCalculus.Decode.
Require Import LamaGraph.LambdaCalculus.RoundTrip.
Require Import LamaGraph.LambdaCalculus.SemPres.
Require Import LamaGraph.INet.Net.
Require Import LamaGraph.INet.Step.
Require Import LamaGraph.INet.ListNet.

Open Scope nat_scope.

(**************************************************************************)
(** ** The interaction-net normal form of the (a, d, e) system *)

(** [net_NF N H] is the interaction-net normal form witnessed by
    [H : is_normalizable lam_agent lam_system N] — the first projection of the
    sigma, i.e. the normal form [N'] with [normalizes_to (encode l) N'].
    Well-defined up to [net_iso] by [nf_unique] (the #59 S4 confluence,
    instantiated over the (a, d, e) system); for our purposes the *witness we
    construct* is what matters, so we use it definitionally. *)
Definition net_NF (N : Net lam_agent)
    (H : is_normalizable lam_agent lam_system N) : Net lam_agent :=
  match H with existT _ N' _ => N' end.

(**************************************************************************)
(** ** Closedness is preserved by reduction *)

(** [in_range] (from [Encode]) is the well-scopedness predicate: [in_range t 0]
    means [t] is closed. Beta-reduction preserves closedness, which [sem_pres]
    needs to apply the round trip to [lambda_nf l]. *)

(** [in_range] is monotone in the context length: a term well-scoped in [n]
    variables is well-scoped in [S n]. Stated with [forall n] in the conclusion
    so the induction hypothesis is polymorphic in [n] (the [Abs] case needs the
    IH at [S n]). [in_range] is a fixpoint that does not reduce under
    [simpl]/[cbn] in the proof context, so each case uses an explicit [change]. *)
Lemma in_range_mono (t : lambda) : forall n, in_range t n -> in_range t (S n).
Proof.
  induction t.
  - intros n0 H. change (in_range (Ref n) (S n0)) with (n < S n0).
    change (in_range (Ref n) n0) with (n < n0) in H. lia.
  - intros n H. change (in_range (Abs t) (S n)) with (in_range t (S (S n))).
    change (in_range (Abs t) n) with (in_range t (S n)) in H. exact (IHt (S n) H).
  - intros n H.
    change (in_range (App t1 t2) (S n)) with (in_range t1 (S n) /\ in_range t2 (S n)).
    change (in_range (App t1 t2) n) with (in_range t1 n /\ in_range t2 n) in H.
    split; [exact (IHt1 n (proj1 H)) | exact (IHt2 n (proj2 H))].
Qed.

(** [lift_rec L k n] inserts [n] new binders at the free-variable level of [L],
    assuming [k] binders already sit above it. A free variable (index [>= k]) is
    shifted up by [n]; a bound variable (index [< k]) is untouched. The strong
    form tracks the binder depth [k] explicitly: if [L] is well-scoped with
    [k + m] variables ([k] locally bound, [m] outer), then [lift_rec L k n] is
    well-scoped with [k + m + n]. *)
Lemma lift_rec_in_range (L : lambda) :
  forall k n m, in_range L (k + m) -> in_range (lift_rec L k n) (k + m + n).
Proof.
  induction L.
  - intros k nn mm H.
    change (in_range (Ref n) (k + mm)) with (n < k + mm) in H.
    change (in_range (lift_rec (Ref n) k nn) (k + mm + nn)) with (relocate n k nn < k + mm + nn).
    unfold relocate. destruct (Test.test k n) as [Hle | Hgt].
    + lia.
    + lia.
  - intros k nn mm H.
    change (in_range (Abs L) (k + mm)) with (in_range L (S (k + mm))) in H.
    change (in_range (lift_rec (Abs L) k nn) (k + mm + nn)) with (in_range (Abs (lift_rec L (S k) nn)) (k + mm + nn)).
    change (in_range (Abs (lift_rec L (S k) nn)) (k + mm + nn)) with (in_range (lift_rec L (S k) nn) (S (k + mm + nn))).
    assert (Heq : S (k + mm) = (S k) + mm) by nia. rewrite Heq in H.
    apply (IHL (S k) nn mm). exact H.
  - intros k nn mm H.
    change (in_range (App L1 L2) (k + mm)) with (in_range L1 (k + mm) /\ in_range L2 (k + mm)) in H.
    destruct H as [HL1 HL2].
    change (in_range (lift_rec (App L1 L2) k nn) (k + mm + nn)) with (in_range (App (lift_rec L1 k nn) (lift_rec L2 k nn)) (k + mm + nn)).
    change (in_range (App (lift_rec L1 k nn) (lift_rec L2 k nn)) (k + mm + nn)) with (in_range (lift_rec L1 k nn) (k + mm + nn) /\ in_range (lift_rec L2 k nn) (k + mm + nn)).
    split; [apply (IHL1 k nn mm HL1) | apply (IHL2 k nn mm HL2)].
Qed.

(** Lifting a closed-enough term by [n] raises its required context by [n]:
    [lift n N = lift_rec N 0 n], so this is [lift_rec_in_range] at depth 0. *)
Lemma lift_in_range (N : lambda) (n k : nat) :
  in_range N k -> in_range (lift n N) (k + n).
Proof.
  intro H. change (lift n N) with (lift_rec N 0 n).
  apply (lift_rec_in_range N 0 n k). exact H.
Qed.

(** Substitution preserves the range: substituting [N] (well-scoped in [n])
    for variable [d] in [M] (well-scoped in [S (n + d)]) yields a term
    well-scoped in [n + d]. The [d = i] case of [insert_Ref] inserts
    [lift d N], which is well-scoped in [n + d] by [lift_in_range N d n].
    Stated with the depth [d] as a parameter so the induction hypothesis is
    polymorphic in it (the [Abs] case crosses a binder, [d -> S d]). At the
    top level ([d = 0]) this is the well-scopedness of the beta-reduct:
    [in_range M (S n) -> in_range N n -> in_range (subst_rec M N 0) n]. *)
Lemma subst_pres_in_range (M : lambda) :
  forall N n d, in_range M (S (n + d)) -> in_range N n -> in_range (subst_rec M N d) (n + d).
Proof.
  induction M; intros N k m Hm Hn.
  - change (in_range (Ref n) (S (k + m))) with (n < S (k + m)) in Hm.
    change (in_range (subst_rec (Ref n) N m) (k + m)) with (in_range (insert_Ref N n m) (k + m)).
    unfold insert_Ref. destruct (Test.compare m n) as [[Hlt | Heq] | Hgt].
    + change (in_range (insert_Ref N n m) (k + m)) with (in_range (Ref (pred n)) (k + m)).
      change (in_range (Ref (pred n)) (k + m)) with (pred n < k + m). lia.
    + change (in_range (insert_Ref N n m) (k + m)) with (in_range (lift m N) (k + m)).
      apply (lift_in_range N m k). exact Hn.
    + change (in_range (insert_Ref N n m) (k + m)) with (in_range (Ref n) (k + m)).
      change (in_range (Ref n) (k + m)) with (n < k + m). lia.
  - change (in_range (Abs M) (S (k + m))) with (in_range M (S (S (k + m)))) in Hm.
    change (in_range (subst_rec (Abs M) N m) (k + m)) with (in_range (Abs (subst_rec M N (S m))) (k + m)).
    change (in_range (Abs (subst_rec M N (S m))) (k + m)) with (in_range (subst_rec M N (S m)) (S (k + m))).
    replace (S (k + m)) with (k + S m) by nia.
    apply (IHM N k (S m)).
    + replace (S (k + S m)) with (S (S (k + m))) by nia. exact Hm.
    + exact Hn.
  - change (in_range (App M1 M2) (S (k + m))) with (in_range M1 (S (k + m)) /\ in_range M2 (S (k + m))) in Hm.
    destruct Hm as [H1 H2].
    change (in_range (subst_rec (App M1 M2) N m) (k + m)) with (in_range (App (subst_rec M1 N m) (subst_rec M2 N m)) (k + m)).
    change (in_range (App (subst_rec M1 N m) (subst_rec M2 N m)) (k + m)) with (in_range (subst_rec M1 N m) (k + m) /\ in_range (subst_rec M2 N m) (k + m)).
    split; [apply (IHM1 N k m H1); exact Hn | apply (IHM2 N k m H2); exact Hn].
Qed.

(**************************************************************************)
(** ** Reduction preserves well-scopedness *)

(** A single beta-reduction step preserves well-scopedness in any context
    [n]. The [beta] case is exactly [subst_pres_in_range] at depth 0 (the
    [n + 0] in its conclusion is normalized to [n] by [Nat.add_0_r]); the
    context closures ([abs_red], [app_red_l], [app_red_r]) lift the
    hypothesis by one binder or pass the context through. *)
Lemma red1_pres_in_range (l l' : lambda) (H : red1 l l') :
  forall n, in_range l n -> in_range l' n.
Proof.
  induction H; intros n Hc.
  - change (in_range (App (Abs M) N) n) with (in_range (Abs M) n /\ in_range N n) in Hc.
    destruct Hc as [HM HN].
    change (in_range (Abs M) n) with (in_range M (S n)) in HM.
    change (in_range (subst N M) n) with (in_range (subst_rec M N 0) n).
    rewrite <- Nat.add_0_r in HM.
    pose proof (subst_pres_in_range M N n 0 HM HN) as Hres.
    rewrite Nat.add_0_r in Hres.
    exact Hres.
  - change (in_range (Abs M) n) with (in_range M (S n)) in Hc.
    change (in_range (Abs N) n) with (in_range N (S n)).
    apply (IHred1 (S n)). exact Hc.
  - change (in_range (App M1 M2) n) with (in_range M1 n /\ in_range M2 n) in Hc.
    destruct Hc as [H1 H2].
    change (in_range (App N1 M2) n) with (in_range N1 n /\ in_range M2 n).
    split; [apply (IHred1 n) | exact H2]. exact H1.
  - change (in_range (App M1 M2) n) with (in_range M1 n /\ in_range M2 n) in Hc.
    destruct Hc as [H1 H2].
    change (in_range (App M1 N2) n) with (in_range M1 n /\ in_range N2 n).
    split; [exact H1 | apply (IHred1 n)]. exact H2.
Qed.

(** The same for the reflexive-transitive closure [red]. *)
Lemma red_pres_in_range (l l' : lambda) (H : red l l') :
  forall n, in_range l n -> in_range l' n.
Proof.
  induction H; intros n Hc.
  - apply (red1_pres_in_range M N H); exact Hc.
  - exact Hc.
  - apply (IHred1 n) in Hc. apply (IHred2 n) in Hc. exact Hc.
Qed.

(** In particular, beta-reduction preserves *closedness*: a closed term
    reduces only to closed terms. This is what lets [sem_pres] apply the round
    trip to [lambda_nf l] (which is reached from a closed [l] by [red]). *)
Lemma red_pres_closed (l l' : lambda) (H : red l l') :
  in_range l 0 -> in_range l' 0.
Proof.
  apply (red_pres_in_range l l' H 0).
Qed.

(**************************************************************************)
(** ** NF preservation: [encode] maps lambda NFs to IN NFs *)

(** [safe_ctx ctx] holds when every port in [ctx] is a non-main port
    (port number [<> 0]). For the encoding of a closed term, all context
    ports that arise during the recursion are non-main: the [Abs] case adds
    port [(k, 2)] and the [App] case's duplicator preparation adds ports
    [(d, 1)] and [(d, 2)]. This invariant is what lets us rule out
    main-port-to-main-port links that would arise from a [Ref] output. *)
Definition safe_ctx (ctx : list port_ref) : Prop :=
  forall p, In p ctx -> snd p <> 0.

Lemma safe_ctx_nil : safe_ctx nil.
Proof. intros p H. inversion H. Qed.

Lemma safe_ctx_cons (p : port_ref) (ctx : list port_ref) :
  snd p <> 0 -> safe_ctx ctx -> safe_ctx (p :: ctx).
Proof.
  intros Hp Hs p' H. destruct H as [H|H].
  - subst. exact Hp.
  - apply Hs. exact H.
Qed.

(** [NoDup] is preserved when prepending a port whose agent id is fresh
    (equal to [k], while all context ports have agent id [< k]). *)
Lemma nodup_cons_fresh (p : port_ref) (ctx : list port_ref) (k : nat)
    (Hp : fst p = k) (Hfresh : forall q, In q ctx -> fst q < k)
    (Hnodup : NoDup ctx) :
  NoDup (p :: ctx).
Proof.
  apply NoDup_cons.
  - intros H. apply Hfresh in H. rewrite Hp in H. nia.
  - exact Hnodup.
Qed.

(** Lambda-side normal-form decomposition: an [Abs] is in normal form iff
    its body is; an [App] is in normal form iff both sub-terms are. *)
Lemma nf_Abs (b : lambda) :
  SemPres.is_normal_form (Abs b) -> SemPres.is_normal_form b.
Proof.
  intros Hnf Hred. apply Hnf. destruct Hred as [N HredN].
  exists (Abs N). apply abs_red. exact HredN.
Qed.

Lemma nf_App (f a : lambda) :
  SemPres.is_normal_form (App f a) ->
  SemPres.is_normal_form f /\ SemPres.is_normal_form a.
Proof.
  intros Hnf. split.
  - intros Hred. apply Hnf. destruct Hred as [N HredN].
    exists (App N a). apply app_red_l. exact HredN.
  - intros Hred. apply Hnf. destruct Hred as [N HredN].
    exists (App f N). apply app_red_r. exact HredN.
Qed.

(** The output port of [encode_aux t ctx k] is a non-main port whenever [t]
    is not an [Abs]: a [Ref] output is a context port (non-main by [Hsafe]),
    and an [App] output is port 1. The [Abs] case is excluded by [Hnot_abs]. *)
Lemma enc_out_nonmain (t : lambda) (ctx : list port_ref) (k : nat)
    (Hsafe : safe_ctx ctx)
    (Hfresh : forall p, In p ctx -> fst p < k)
    (Hnodup : NoDup ctx)
    (Hrange : in_range t (length ctx))
    (Hnot_abs : ~ exists M, t = Abs M) :
  let r := encode_aux t ctx k in
  snd (enc_out r) <> 0.
Proof.
  induction t; simpl; intros.
  - apply Hsafe. apply nth_port_In. exact Hrange.
  - exfalso. apply Hnot_abs. exists t. reflexivity.
  - nia.
Qed.

(** If the main port [(a, 0)] of agent [a] is not an endpoint of any link,
    then [a] cannot participate in an active pair. *)
Lemma no_active_if_port_unused (N : Net lam_agent) (a : nat) :
  ~ port_used lam_agent N (a, 0) ->
  forall b, ~ is_active_pair lam_agent lam_arity N a b.
Proof.
  intros Hunused b Hap.
  unfold is_active_pair in Hap.
  destruct Hap as [Hneq Hrest].
  destruct Hrest as [Ha Hrest2].
  destruct Hrest2 as [Hb Hlink].
  unfold has_link in Hlink.
  destruct Hlink as [Hlink1|Hlink2].
  - exfalso. apply Hunused. exists ((a, 0), (b, 0)). split.
    + exact Hlink1.
    + left. reflexivity.
  - exfalso. apply Hunused. exists ((b, 0), (a, 0)). split.
    + exact Hlink2.
    + right. reflexivity.
Qed.

(** [Hfresh] lifts when prepending a fresh port: if all ports in [ctx] have
    agent id [< k] and [p] has agent id [= k], then all ports in [p :: ctx]
    have agent id [< S k]. *)
Lemma fresh_cons (p : port_ref) (ctx : list port_ref) (k : nat)
    (Hp : fst p = k) (Hfresh : forall q, In q ctx -> fst q < k) :
  forall q, In q (p :: ctx) -> fst q < S k.
Proof.
  intros q Hq. destruct Hq as [Hq|Hq].
  - subst. nia.
  - apply Hfresh in Hq. nia.
Qed.

(** A [mk_link] whose one endpoint has port [<> 0] cannot join two main
    ports: in either canonical orientation, that endpoint carries the
    non-zero port. *)
Lemma mk_link_nonmain_endpoint (a b p q : nat) :
  p <> 0 ->
  ~(snd (fst (mk_link (a, p) (b, q))) = 0 /\
     snd (snd (mk_link (a, p) (b, q))) = 0).
Proof.
  intros Hp H. destruct H as [H1 H2].
  unfold mk_link in H1, H2.
  destruct (PortRefOrder.leb (a, p) (b, q)) eqn:Hleb.
  - change (p = 0) in H1.
    apply Hp in H1. contradiction.
  - change (p = 0) in H2.
    apply Hp in H2. contradiction.
Qed.

(** In a [rel_wf] net whose context is [safe_ctx], a main-port link
    ([has_link N (a, 0) (b, 0)]) has both endpoints as *agent* ports: a link
    end that is a context port is non-main (by [safe_ctx]), so it cannot be a
    main-port link end. This is what lets an active pair in a composite net be
    charged to the sub-net that owns its link — the pair's agents are agents of
    that sub-net, not of the surrounding context. *)
Lemma main_link_ends_are_agents (N : Net lam_agent) (ctx : list port_ref)
    (Hrel : rel_wf N ctx) (Hsafe : safe_ctx ctx) (a b : nat)
    (Hlink : has_link lam_agent N (a, 0) (b, 0)) :
  has_agent lam_agent N a /\ has_agent lam_agent N b.
Proof.
  unfold has_link in Hlink.
  destruct Hlink as [Hlink | Hlink].
  - pose proof (rwf_links N ctx Hrel a b 0 0 Hlink) as Hlwf.
    destruct Hlwf as [Hlwa Hlwb].
    split.
    + destruct Hlwa as [Hha | Hinc].
      * exact Hha.
      * exfalso. apply (Hsafe (a, 0) Hinc). reflexivity.
    + destruct Hlwb as [Hhb | Hinc].
      * exact Hhb.
      * exfalso. apply (Hsafe (b, 0) Hinc). reflexivity.
  - pose proof (rwf_links N ctx Hrel b a 0 0 Hlink) as Hlwf.
    destruct Hlwf as [Hlwa Hlwb].
    split.
    + destruct Hlwb as [Hha | Hinc].
      * exact Hha.
      * exfalso. apply (Hsafe (a, 0) Hinc). reflexivity.
    + destruct Hlwa as [Hhb | Hinc].
      * exact Hhb.
      * exfalso. apply (Hsafe (b, 0) Hinc). reflexivity.
Qed.

(** [safe_ctx] is inherited by the tail: dropping the head of a safe context
    leaves a safe context. Needed to lift the [safe_ctx] premise across the
    [prepare_Ds_rec] induction (which steps on the context head). *)
Lemma safe_ctx_tail (p : port_ref) (rest : list port_ref) :
  safe_ctx (p :: rest) -> safe_ctx rest.
Proof. intros H q Hq. apply H. right. exact Hq. Qed.

(** The prepared contexts [ds_ctx_f] and [ds_ctx_a] are safe: every port they
    contain is either an original context port (safe by hypothesis) or a [D]
    output port (port [1] on the function side, port [2] on the argument side),
    both non-main. This is what lets [main_link_ends_are_agents] be applied to
    the [func]/[arg] sub-nets of an [App] encoding. *)
Lemma ds_ctx_safe (ctx : list port_ref) (idx : nat) (f a : lambda) (k : nat)
    (Hsafe : safe_ctx ctx) :
  safe_ctx (ds_ctx_f (prepare_Ds_rec ctx idx f a k))
  /\ safe_ctx (ds_ctx_a (prepare_Ds_rec ctx idx f a k)).
Proof.
  generalize dependent idx.
  induction ctx as [|p rest IH]; intros idx.
  - simpl. split; [intros q Hq; inversion Hq | intros q Hq; inversion Hq].
  - pose proof (safe_ctx_tail p rest Hsafe) as Hsafe_r.
    destruct (Nat.ltb 0 (use_count f idx)) eqn:Hf;
        destruct (Nat.ltb 0 (use_count a idx)) eqn:Ha.
    + simpl. rewrite Hf, Ha. simpl.
      split.
      { intros q Hq. destruct Hq as [Hq|Hq].
        - subst q. simpl. lia.
        - apply (proj1 (IH Hsafe_r (S idx))). exact Hq. }
      { intros q Hq. destruct Hq as [Hq|Hq].
        - subst q. simpl. lia.
        - apply (proj2 (IH Hsafe_r (S idx))). exact Hq. }
    + simpl. rewrite Hf, Ha. simpl.
      split.
      { intros q Hq. destruct Hq as [Hq|Hq].
        - subst q. apply Hsafe. left. reflexivity.
        - apply (proj1 (IH Hsafe_r (S idx))). exact Hq. }
      { intros q Hq. destruct Hq as [Hq|Hq].
        - subst q. apply Hsafe. left. reflexivity.
        - apply (proj2 (IH Hsafe_r (S idx))). exact Hq. }
    + simpl. rewrite Hf, Ha. simpl.
      split.
      { intros q Hq. destruct Hq as [Hq|Hq].
        - subst q. apply Hsafe. left. reflexivity.
        - apply (proj1 (IH Hsafe_r (S idx))). exact Hq. }
      { intros q Hq. destruct Hq as [Hq|Hq].
        - subst q. apply Hsafe. left. reflexivity.
        - apply (proj2 (IH Hsafe_r (S idx))). exact Hq. }
    + simpl. rewrite Hf, Ha. simpl.
      split.
      { intros q Hq. destruct Hq as [Hq|Hq].
        - subst q. apply Hsafe. left. reflexivity.
        - apply (proj1 (IH Hsafe_r (S idx))). exact Hq. }
      { intros q Hq. destruct Hq as [Hq|Hq].
        - subst q. apply Hsafe. left. reflexivity.
        - apply (proj2 (IH Hsafe_r (S idx))). exact Hq. }
Qed.

(** An [App] in normal form cannot have an [Abs] as its function:
    [App (Abs M) a] is a beta-redex, so it reduces in one step. This is the
    lambda-side fact that rules out the one main-port-to-main-port link the
    [App] encoding can create (the [A] agent's input port wired to the
    function's output). *)
Lemma nf_App_not_abs_func (f a : lambda) :
  SemPres.is_normal_form (App f a) -> ~ exists M, f = Abs M.
Proof.
  intros Hnf [M Hf]. subst f.
  apply Hnf. exists (subst a M). apply beta.
Qed.

(**************************************************************************)
(** ** NF preservation: an active pair in the encoding implies a redex *)

(** [main_link_peel2] peels two non-main links off the front of a link list:
    if a main-port link is in [nl2 :: nl1 :: tail] and neither [nl2] nor [nl1]
    is a main-port link, then it is in [tail]. This charges an active pair in a
    composite net to the sub-net that owns its link. *)
Lemma main_link_peel2 (nl2 nl1 : port_ref * port_ref) (tail : list (port_ref * port_ref))
    (Hnm2 : ~ (snd (fst nl2) = 0 /\ snd (snd nl2) = 0))
    (Hnm1 : ~ (snd (fst nl1) = 0 /\ snd (snd nl1) = 0)) (a b : nat) :
  (or (In ((a, 0), (b, 0)) (nl2 :: nl1 :: tail)) (In ((b, 0), (a, 0)) (nl2 :: nl1 :: tail))) ->
  (or (In ((a, 0), (b, 0)) tail) (In ((b, 0), (a, 0)) tail)).
Proof.
  intro H. destruct H as [H|H].
  - destruct H as [Heq|H].
    + exfalso. apply Hnm2. split; [rewrite Heq; reflexivity | rewrite Heq; reflexivity].
    + destruct H as [Heq|H].
      * exfalso. apply Hnm1. split; [rewrite Heq; reflexivity | rewrite Heq; reflexivity].
      * left. exact H.
  - destruct H as [Heq|H].
    + exfalso. apply Hnm2. split; [rewrite Heq; reflexivity | rewrite Heq; reflexivity].
    + destruct H as [Heq|H].
      * exfalso. apply Hnm1. split; [rewrite Heq; reflexivity | rewrite Heq; reflexivity].
      * right. exact H.
Qed.

(** [main_link_peel1] is the single-link version of [main_link_peel2]. *)
Lemma main_link_peel1 (nl1 : port_ref * port_ref) (tail : list (port_ref * port_ref))
    (Hnm1 : ~ (snd (fst nl1) = 0 /\ snd (snd nl1) = 0)) (a b : nat) :
  (or (In ((a, 0), (b, 0)) (nl1 :: tail)) (In ((b, 0), (a, 0)) (nl1 :: tail))) ->
  (or (In ((a, 0), (b, 0)) tail) (In ((b, 0), (a, 0)) tail)).
Proof.
  intro H. destruct H as [H|H].
  - destruct H as [Heq|H].
    + exfalso. apply Hnm1. split; [rewrite Heq; reflexivity | rewrite Heq; reflexivity].
    + left. exact H.
  - destruct H as [Heq|H].
    + exfalso. apply Hnm1. split; [rewrite Heq; reflexivity | rewrite Heq; reflexivity].
    + right. exact H.
Qed.

(** [mk_link_nonmain_pr] is the [port_ref]-valued companion of
    [mk_link_nonmain_endpoint]: if the *second* endpoint of a link has a
    non-zero port, the link is not a main-port-to-main-port link. Stated over
    [port_ref]s (rather than separate [nat] ports) so it applies directly to
    links whose endpoint is a context port. *)
Lemma mk_link_nonmain_pr (e1 e2 : port_ref) (H : snd e2 <> 0) :
  ~ (snd (fst (mk_link e1 e2)) = 0 /\ snd (snd (mk_link e1 e2)) = 0).
Proof.
  intros Hboth. destruct Hboth as [H1 H2].
  unfold mk_link in H1, H2.
  destruct (PortRefOrder.leb e1 e2) eqn:Hleb.
  - simpl in H2. apply H in H2. exact H2.
  - simpl in H1. apply H in H1. exact H1.
Qed.

(** [mk_link_not_both_main] is the most general form: if *either* endpoint of a
    link has a non-zero port, the link is not a main-port-to-main-port link.
    Stated over [port_ref]s so it applies directly to encoding links without
    eta-expanding a context port. *)
Lemma mk_link_not_both_main (e1 e2 : port_ref) :
  (snd e1 <> 0 \/ snd e2 <> 0) -> ~ (snd (fst (mk_link e1 e2)) = 0 /\ snd (snd (mk_link e1 e2)) = 0).
Proof.
  intros H Hboth. destruct Hboth as [H1 H2].
  unfold mk_link in H1, H2.
  destruct (PortRefOrder.leb e1 e2) eqn:Hleb.
  - simpl in H1, H2.
    destruct H as [Hne|Hne].
    + apply Hne in H1. exact H1.
    + apply Hne in H2. exact H2.
  - simpl in H1, H2.
    destruct H as [Hne|Hne].
    + apply Hne in H2. exact H2.
    + apply Hne in H1. exact H1.
Qed.

(** [mk_link_both_main] is the converse direction used for the beta-redex: if a
    link [mk_link e1 e2] *is* a main-port-to-main-port link (both endpoints on
    port 0), then the second endpoint [e2] is on port 0. In the [App] encoding
    [link1 = mk_link ((enc_k ra), 0) (enc_out rf)], this recovers
    [snd (enc_out rf) = 0], i.e. the function's output is a main port, which
    (by [enc_out_nonmain]) means the function is an [Abs]. *)
Lemma mk_link_both_main (e1 e2 : port_ref) :
  (snd (fst (mk_link e1 e2)) = 0 /\ snd (snd (mk_link e1 e2)) = 0) -> snd e2 = 0.
Proof.
  intros Hboth. destruct Hboth as [H1 H2].
  unfold mk_link in H1, H2.
  destruct (PortRefOrder.leb e1 e2) eqn:Hleb.
  - simpl in H2. exact H2.
  - simpl in H1. exact H1.
Qed.

(** [ds_net_no_main_link] — the duplicator-preparation net [ds_net] contains
    no main-port-to-main-port link: every link it creates joins a [D] agent's
    port 0 to a *context* port, and a [safe_ctx] context port has a non-zero
    port number. This lets the [App] case rule out the [ds_net] component when
    chasing a main-port link through the joined encoding. Generalized over the
    de Bruijn index [idx] so the induction on [ctx] (which advances the index)
    can reuse the IH. *)
Lemma ds_net_no_main_link (ctx : list port_ref) (idx : nat) (f a : lambda) (k : nat)
    (Hsafe : safe_ctx ctx) :
  forall l, In l (nt_links (ds_net (prepare_Ds_rec ctx idx f a k))) ->
  ~ (snd (fst l) = 0 /\ snd (snd l) = 0).
Proof.
  revert idx.
  induction ctx as [|p rest IHctx]; intros idx l Hl.
  - simpl in Hl. inversion Hl.
  - simpl in Hl.
    destruct (Nat.ltb 0 (use_count f idx)) eqn:Hf;
        destruct (Nat.ltb 0 (use_count a idx)) eqn:Ha.
    + (* both [f] and [a] use [idx]: a [D] agent is created, linking
          [mk_link (d_id, 0) p] (a context port, hence non-main) in front. *)
      simpl in Hl.
      destruct Hl as [Hl|Hl].
      * rewrite <- Hl.
        apply (mk_link_nonmain_pr (ds_k (prepare_Ds_rec rest (S idx) f a k), 0) p).
        apply Hsafe. left. reflexivity.
      * apply (IHctx (fun p' Hin => Hsafe p' (or_intror Hin)) (S idx) l Hl).
    + (* only [f] uses [idx]: no [D] agent, [ds_net] is the tail's. *)
      simpl in Hl.
      apply (IHctx (fun p' Hin => Hsafe p' (or_intror Hin)) (S idx) l Hl).
    + (* only [a] uses [idx]: no [D] agent, [ds_net] is the tail's. *)
      simpl in Hl.
      apply (IHctx (fun p' Hin => Hsafe p' (or_intror Hin)) (S idx) l Hl).
    + (* neither uses [idx]: no [D] agent, [ds_net] is the tail's. *)
      simpl in Hl.
      apply (IHctx (fun p' Hin => Hsafe p' (or_intror Hin)) (S idx) l Hl).
Qed.

(** [tail_no_ds] — a main-port link in [l1 ++ l2 ++ l3] that is not in [l1]
    (which has no main-port links) must be in [l2] or [l3]. The 2-level
    conclusion keeps the statement within the parser's nesting tolerance. *)
Lemma tail_no_ds (l1 l2 l3 : list (port_ref * port_ref)) (a b : nat)
    (Hn1 : forall l, In l l1 -> ~ (snd (fst l) = 0 /\ snd (snd l) = 0)) :
  (or (In ((a, 0), (b, 0)) (l1 ++ l2 ++ l3)) (In ((b, 0), (a, 0)) (l1 ++ l2 ++ l3))) ->
  or (or (In ((a, 0), (b, 0)) l2) (In ((b, 0), (a, 0)) l2))
     (or (In ((a, 0), (b, 0)) l3) (In ((b, 0), (a, 0)) l3)).
Proof.
  intro H. destruct H as [H|H].
  - apply in_app_or in H. destruct H as [H|H].
    + exfalso. apply (Hn1 ((a, 0), (b, 0)) H). split; reflexivity.
    + apply in_app_or in H. destruct H as [H|H].
      * left. left. exact H.
      * right. left. exact H.
  - apply in_app_or in H. destruct H as [H|H].
    + exfalso. apply (Hn1 ((b, 0), (a, 0)) H). split; reflexivity.
    + apply in_app_or in H. destruct H as [H|H].
      * left. right. exact H.
      * right. right. exact H.
Qed.

(** [tail_no_ds_l] is the left-associative variant of [tail_no_ds]: it works
    with [(l1 ++ l2) ++ l3] (the form produced by [cbn] on
    [nt_links (join (join _ _) _)]) rather than [l1 ++ l2 ++ l3]. *)
Lemma tail_no_ds_l (l1 l2 l3 : list (port_ref * port_ref)) (a b : nat)
    (Hn1 : forall l, In l l1 -> ~ (snd (fst l) = 0 /\ snd (snd l) = 0)) :
  (or (In ((a, 0), (b, 0)) ((l1 ++ l2) ++ l3)) (In ((b, 0), (a, 0)) ((l1 ++ l2) ++ l3))) ->
  or (or (In ((a, 0), (b, 0)) l2) (In ((b, 0), (a, 0)) l2))
     (or (In ((a, 0), (b, 0)) l3) (In ((b, 0), (a, 0)) l3)).
Proof.
  intro H. destruct H as [H|H].
  - rewrite <- app_assoc in H. apply (tail_no_ds l1 l2 l3 a b Hn1). left. exact H.
  - rewrite <- app_assoc in H. apply (tail_no_ds l1 l2 l3 a b Hn1). right. exact H.
Qed.

(** [app_tail_charge] discharges the "the active pair's main link lies in a
    sub-net" obligation of the [App] case of [encode_aux_ap_implies_not_nf].
    Once [tail_no_ds] has ruled out the [ds_net] component, a main-port link
    [((a,0),(b,0))] (or its reverse) lying in the function sub-net's links or
    the argument sub-net's links is charged to that sub-net: its endpoints are
    agents of the sub-net ([main_link_ends_are_agents]), so the sub-net itself
    contains an active pair, and the corresponding induction hypothesis
    contradicts normal-formhood. The sub-nets are recomputed from [t1]/[t2]
    (rather than passed as nets) so the active-pair witness matches the
    induction hypothesis's own [enc_net (encode_aux ...)] definitionally. *)
Lemma app_tail_charge
  (t1 t2 : lambda)
  (ctx_f ctx_a : list port_ref) (k_f k_a : nat)
  (Hsafe_f : safe_ctx ctx_f) (Hsafe_a : safe_ctx ctx_a)
  (Hfresh_f : forall p, In p ctx_f -> fst p < k_f)
  (Hfresh_a : forall p, In p ctx_a -> fst p < k_a)
  (Hnodup_f : NoDup ctx_f) (Hnodup_a : NoDup ctx_a)
  (Hrange_f : in_range t1 (length ctx_f)) (Hrange_a : in_range t2 (length ctx_a))
  (Hrel_f : rel_wf (enc_net (encode_aux t1 ctx_f k_f)) ctx_f)
  (Hrel_a : rel_wf (enc_net (encode_aux t2 ctx_a k_a)) ctx_a)
  (IHt1 : forall ctx k, safe_ctx ctx -> (forall p, In p ctx -> fst p < k) -> NoDup ctx -> in_range t1 (length ctx) ->
    let r := encode_aux t1 ctx k in (exists a b, is_active_pair lam_agent lam_arity (enc_net r) a b) -> ~ SemPres.is_normal_form t1)
  (IHt2 : forall ctx k, safe_ctx ctx -> (forall p, In p ctx -> fst p < k) -> NoDup ctx -> in_range t2 (length ctx) ->
    let r := encode_aux t2 ctx k in (exists a b, is_active_pair lam_agent lam_arity (enc_net r) a b) -> ~ SemPres.is_normal_form t2)
  (Hnf_t1 : SemPres.is_normal_form t1) (Hnf_t2 : SemPres.is_normal_form t2)
  (a b : nat) (Hneq : a <> b)
  (Htail : or (or (In ((a, 0), (b, 0)) (nt_links (enc_net (encode_aux t1 ctx_f k_f))))
                  (In ((b, 0), (a, 0)) (nt_links (enc_net (encode_aux t1 ctx_f k_f)))))
              (or (In ((a, 0), (b, 0)) (nt_links (enc_net (encode_aux t2 ctx_a k_a))))
                  (In ((b, 0), (a, 0)) (nt_links (enc_net (encode_aux t2 ctx_a k_a)))))) : False.
Proof.
  set (Nf := enc_net (encode_aux t1 ctx_f k_f)).
  set (Na := enc_net (encode_aux t2 ctx_a k_a)).
  destruct Htail as [Hl2|Hl3].
  - destruct Hl2 as [H|H].
    + set (Hlink := or_introl (B := In ((b, 0), (a, 0)) (nt_links Nf)) H).
      pose proof (main_link_ends_are_agents Nf ctx_f Hrel_f Hsafe_f a b Hlink) as Hends.
      pose proof (conj Hneq (conj (proj1 Hends) (conj (proj2 Hends) Hlink))) as Hap.
      pose proof (IHt1 ctx_f k_f Hsafe_f Hfresh_f Hnodup_f Hrange_f (ex_intro _ a (ex_intro _ b Hap))) as Hnot.
      exact (Hnot Hnf_t1).
    + set (Hlink := or_intror (A := In ((a, 0), (b, 0)) (nt_links Nf)) H).
      pose proof (main_link_ends_are_agents Nf ctx_f Hrel_f Hsafe_f a b Hlink) as Hends.
      pose proof (conj Hneq (conj (proj1 Hends) (conj (proj2 Hends) Hlink))) as Hap.
      pose proof (IHt1 ctx_f k_f Hsafe_f Hfresh_f Hnodup_f Hrange_f (ex_intro _ a (ex_intro _ b Hap))) as Hnot.
      exact (Hnot Hnf_t1).
  - destruct Hl3 as [H|H].
    + set (Hlink := or_introl (B := In ((b, 0), (a, 0)) (nt_links Na)) H).
      pose proof (main_link_ends_are_agents Na ctx_a Hrel_a Hsafe_a a b Hlink) as Hends.
      pose proof (conj Hneq (conj (proj1 Hends) (conj (proj2 Hends) Hlink))) as Hap.
      pose proof (IHt2 ctx_a k_a Hsafe_a Hfresh_a Hnodup_a Hrange_a (ex_intro _ a (ex_intro _ b Hap))) as Hnot.
      exact (Hnot Hnf_t2).
    + set (Hlink := or_intror (A := In ((a, 0), (b, 0)) (nt_links Na)) H).
      pose proof (main_link_ends_are_agents Na ctx_a Hrel_a Hsafe_a a b Hlink) as Hends.
      pose proof (conj Hneq (conj (proj1 Hends) (conj (proj2 Hends) Hlink))) as Hap.
      pose proof (IHt2 ctx_a k_a Hsafe_a Hfresh_a Hnodup_a Hrange_a (ex_intro _ a (ex_intro _ b Hap))) as Hnot.
      exact (Hnot Hnf_t2).
Qed.

(** [app_link_disj] discharges the reshaped active-link disjunction of the
    [App] case of [encode_aux_ap_implies_not_nf]. After [cbn] turns
    [has_link] into a flat disjunction over [link2], [link1], and the tail
    (in both orientations), each case is handed to a dedicated handler:
    [link2] is never main-to-main ([Hnm2]); [link1] main-to-main is a
    beta-redex ([Hlink1_main]); a tail link is charged to a sub-net
    ([Htail]). Factoring this out keeps the main proof within the bullet
    budget. *)
Lemma app_link_disj
  (a b : nat) (Hneq : a <> b)
  (link1 link2 : port_ref * port_ref)
  (tail : list (port_ref * port_ref))
  (Hnm2 : ~ (snd (fst link2) = 0 /\ snd (snd link2) = 0))
  (Hlink1_main : (snd (fst link1) = 0 /\ snd (snd link1) = 0) -> False)
  (Htail : (or (In ((a, 0), (b, 0)) tail) (In ((b, 0), (a, 0)) tail)) -> False) :
  (or (or (link2 = (a, 0, (b, 0))) (or (link1 = (a, 0, (b, 0))) (In ((a, 0), (b, 0)) tail)))
      (or (link2 = (b, 0, (a, 0))) (or (link1 = (b, 0, (a, 0))) (In ((b, 0), (a, 0)) tail)))) -> False.
Proof.
  intro H. destruct H as [HX|HY].
  - destruct HX as [H|H].
    + exfalso. apply Hnm2. rewrite H. split; reflexivity.
    + destruct H as [H|H].
      * exfalso. apply Hlink1_main. rewrite H. split; reflexivity.
      * apply Htail. left. exact H.
  - destruct HY as [H|H].
    + exfalso. apply Hnm2. rewrite H. split; reflexivity.
    + destruct H as [H|H].
      * exfalso. apply Hlink1_main. rewrite H. split; reflexivity.
      * apply Htail. right. exact H.
Qed.

(** [encode_aux_ap_implies_not_nf] is the interaction-net half of NF
    preservation: if the encoding of [t] contains an active pair, then [t] is
    not a lambda normal form. The only main-port-to-main-port links the
    encoding creates are the beta-redexes (an [Abs] body wired to its binder,
    or an [App] whose function is an [Abs]); every other link touches a
    non-main port, so an active pair can only arise from a redex. *)
Lemma encode_aux_ap_implies_not_nf (t : lambda) :
  forall ctx k,
    safe_ctx ctx ->
    (forall p, In p ctx -> fst p < k) ->
    NoDup ctx ->
    in_range t (length ctx) ->
    let r := encode_aux t ctx k in
    (exists a b, is_active_pair lam_agent lam_arity (enc_net r) a b) ->
    ~ SemPres.is_normal_form t.
Proof.
  induction t; intros ctx k Hsafe Hfresh Hnodup Hrange r Hap.
  - (* Ref case: empty net, no agent, hence no active pair *)
    exfalso.
    destruct Hap as [a H]. destruct H as [b Hpair].
    unfold is_active_pair in Hpair.
    destruct Hpair as [_ [Ha _]].
    change (enc_net r) with (@mkNet lam_agent nil nil) in Ha.
    unfold has_agent in Ha.
    cbn in Ha.
    apply Ha. reflexivity.
  - (* Abs body *)
    intro HnfAbs.
    change (in_range t (S (length ctx))) in Hrange.
    simpl in r, Hap.
    destruct Hap as [a H]. destruct H as [b Hpair].
    unfold is_active_pair in Hpair.
    destruct Hpair as [Hneq Hrest]. destruct Hrest as [Ha Hrest2].
    destruct Hrest2 as [Hb Hlink].
    set (rb := (encode_aux t ((k, 2) :: ctx) (S k))).
    assert (Hnodup2 : NoDup ((k, 2) :: ctx)).
    { apply (nodup_cons_fresh (k, 2) ctx k). reflexivity. exact Hfresh. exact Hnodup. }
    assert (Hfresh2 : forall p, In p ((k, 2) :: ctx) -> fst p < S k).
    { apply (fresh_cons (k, 2) ctx k). reflexivity. exact Hfresh. }
    assert (Hport2 : snd (k, 2) <> 0). { intros H. simpl in H. discriminate H. }
    pose proof (safe_ctx_cons (k, 2) ctx Hport2 Hsafe) as Hsafe_rb.
    pose proof (encode_ok_thm t ((k, 2) :: ctx) (S k) Hfresh2 Hnodup2 Hrange) as Hsub.
    unfold encode_ok in Hsub.
    destruct Hsub as [Hnetok _].
    destruct Hnetok as [Hrel_rb _ _ _ _ _ _].
    destruct (Nat.eqb (use_count t 0) 0) as [Huc|Huc] eqn:Huc.
    + (* E branch *)
      simpl in r, Hlink.
      unfold has_link in Hlink.
      set (nl2 := mk_link (k, 2) (enc_k (encode_aux t ((k, 2) :: ctx) (S k)), 0)).
      set (nl1 := mk_link (k, 1) (enc_out (encode_aux t ((k, 2) :: ctx) (S k)))).
      set (tail := nt_links (enc_net (encode_aux t ((k, 2) :: ctx) (S k)))).
      change (nt_links (enc_net r)) with (nl2 :: nl1 :: tail) in Hlink.
      change (nt_links (enc_net r)) with (nl2 :: nl1 :: tail) in Hlink.
      assert (Hnm2 : ~ (snd (fst nl2) = 0 /\ snd (snd nl2) = 0)).
      { apply (mk_link_nonmain_endpoint k (enc_k (encode_aux t ((k, 2) :: ctx) (S k))) 2 0). lia. }
      assert (Hnm1 : ~ (snd (fst nl1) = 0 /\ snd (snd nl1) = 0)).
      { intros H. destruct H as [H1 H2].
        change (snd (fst nl1)) with (snd (fst (mk_link (k, 1) (enc_out (encode_aux t ((k, 2) :: ctx) (S k)))))) in H1.
        change (snd (snd nl1)) with (snd (snd (mk_link (k, 1) (enc_out (encode_aux t ((k, 2) :: ctx) (S k)))))) in H2.
        unfold mk_link in H1, H2.
        destruct (PortRefOrder.leb (k, 1) (enc_out (encode_aux t ((k, 2) :: ctx) (S k)))) eqn:Hleb.
        - simpl in H1. lia.
        - simpl in H2. lia. }
      pose proof (main_link_peel2 nl2 nl1 tail Hnm2 Hnm1 a b Hlink) as Hlink2.
      pose proof (main_link_ends_are_agents (enc_net (encode_aux t ((k, 2) :: ctx) (S k))) ((k, 2) :: ctx) Hrel_rb Hsafe_rb a b Hlink2) as Hends.
      pose proof (conj Hneq (conj (proj1 Hends) (conj (proj2 Hends) Hlink2))) as Hap_rb.
      pose proof (IHt ((k, 2) :: ctx) (S k) Hsafe_rb Hfresh2 Hnodup2 Hrange (ex_intro _ a (ex_intro _ b Hap_rb))) as Hnot_body.
      apply Hnot_body.
      apply nf_Abs. exact HnfAbs.
    + (* no-E branch *)
      simpl in r, Hlink.
      unfold has_link in Hlink.
      set (nl1 := mk_link (k, 1) (enc_out (encode_aux t ((k, 2) :: ctx) (S k)))).
      set (tail := nt_links (enc_net (encode_aux t ((k, 2) :: ctx) (S k)))).
      change (nt_links (enc_net r)) with (nl1 :: tail) in Hlink.
      change (nt_links (enc_net r)) with (nl1 :: tail) in Hlink.
      assert (Hnm1 : ~ (snd (fst nl1) = 0 /\ snd (snd nl1) = 0)).
      { intros H. destruct H as [H1 H2].
        change (snd (fst nl1)) with (snd (fst (mk_link (k, 1) (enc_out (encode_aux t ((k, 2) :: ctx) (S k)))))) in H1.
        change (snd (snd nl1)) with (snd (snd (mk_link (k, 1) (enc_out (encode_aux t ((k, 2) :: ctx) (S k)))))) in H2.
        unfold mk_link in H1, H2.
        destruct (PortRefOrder.leb (k, 1) (enc_out (encode_aux t ((k, 2) :: ctx) (S k)))) eqn:Hleb.
        - simpl in H1. lia.
        - simpl in H2. lia. }
      pose proof (main_link_peel1 nl1 tail Hnm1 a b Hlink) as Hlink2.
      pose proof (main_link_ends_are_agents (enc_net (encode_aux t ((k, 2) :: ctx) (S k))) ((k, 2) :: ctx) Hrel_rb Hsafe_rb a b Hlink2) as Hends.
      pose proof (conj Hneq (conj (proj1 Hends) (conj (proj2 Hends) Hlink2))) as Hap_rb.
      pose proof (IHt ((k, 2) :: ctx) (S k) Hsafe_rb Hfresh2 Hnodup2 Hrange (ex_intro _ a (ex_intro _ b Hap_rb))) as Hnot_body.
      apply Hnot_body.
      apply nf_Abs. exact HnfAbs.
  - (* App case: the only new main-port link is link1 (a beta-redex when the
        function is an Abs); link2 and every sub-net link touch a non-main
        port, so an active pair forces the function to be an Abs, contradicting
        normal-formhood of the application. *)
    intro HnfApp.
    simpl in r, Hap.
    destruct Hap as [a H]. destruct H as [b Hpair].
    unfold is_active_pair in Hpair.
    destruct Hpair as [Hneq Hrest]. destruct Hrest as [Ha Hrest2].
    destruct Hrest2 as [Hb Hlink].
    set (rd := prepare_Ds_rec ctx 0 t1 t2 k).
    set (rf := encode_aux t1 (ds_ctx_f rd) (ds_k rd)).
    set (ra := encode_aux t2 (ds_ctx_a rd) (enc_k rf)).
    set (link1 := mk_link ((enc_k ra), 0) (enc_out rf)).
    set (link2 := mk_link ((enc_k ra), 2) (enc_out ra)).
    set (tail := nt_links (ds_net rd) ++ nt_links (enc_net rf) ++ nt_links (enc_net ra)).
    (* Sub-encoding prerequisites: safety, freshness, no-duplication, range,
        and the relational well-formedness of the two sub-nets. *)
    destruct Hrange as [Hrange_f0 Hrange_a0].
    pose proof (ds_ctx_safe ctx 0 t1 t2 k Hsafe) as Hsafe_fa.
    destruct Hsafe_fa as [Hsafe_f Hsafe_a].
    pose proof (ds_ctx_f_fresh ctx 0 t1 t2 k Hfresh) as Hfresh_f.
    pose proof (ds_ctx_f_nodup ctx 0 t1 t2 k Hfresh Hnodup) as Hnodup_f.
    pose proof (ds_ctx_a_fresh ctx 0 t1 t2 k Hfresh) as Hfresh_a0.
    pose proof (ds_ctx_a_nodup ctx 0 t1 t2 k Hfresh Hnodup) as Hnodup_a.
    pose proof (proj1 (prepare_Ds_len ctx 0 t1 t2 k)) as Hlen_f.
    pose proof (proj2 (prepare_Ds_len ctx 0 t1 t2 k)) as Hlen_a.
    rewrite <- Hlen_f in Hrange_f0.
    rewrite <- Hlen_a in Hrange_a0.
    rename Hrange_f0 into Hrange_f.
    rename Hrange_a0 into Hrange_a.
    pose proof (fun pr Hin => Nat.lt_le_trans _ _ _ (Hfresh_a0 pr Hin) (enc_k_ge t1 (ds_ctx_f rd) (ds_k rd))) as Hfresh_a.
    pose proof (encode_ok_thm t1 (ds_ctx_f rd) (ds_k rd) Hfresh_f Hnodup_f Hrange_f) as Hsub_f.
    unfold encode_ok in Hsub_f.
    destruct Hsub_f as [Hnetok_f _].
    destruct Hnetok_f as [Hrel_rf _ _ _ _ _ _].
    pose proof (encode_ok_thm t2 (ds_ctx_a rd) (enc_k rf) Hfresh_a Hnodup_a Hrange_a) as Hsub_a.
    unfold encode_ok in Hsub_a.
    destruct Hsub_a as [Hnetok_a _].
    destruct Hnetok_a as [Hrel_ra _ _ _ _ _ _].
    (* link2 joins the application agent's port 2 to the argument's output;
        port 2 is non-main, so link2 is never a main-port-to-main-port link. *)
    assert (Hnm2 : ~ (snd (fst link2) = 0 /\ snd (snd link2) = 0)).
    { apply (mk_link_not_both_main ((enc_k ra), 2) (enc_out ra)). left. simpl. lia. }
    (* Reshape Hlink into a flat 6-way disjunction over link2, link1, and the
        tail (in both orientations) via [cbn], then discharge each case by
        proof term (no bullets, avoiding the depth limit): link2 is never
        main-to-main; link1 main-to-main is a beta-redex (the function is an
        Abs, contradicting NF); a tail link is charged to a sub-net via
        [tail_no_ds_l] (left-associative, matching [cbn]'s output) and
        discharged by the IH. *)
    unfold has_link in Hlink.
    cbn in Hlink.
    refine (match Hlink with
      | or_introl HX => match HX with
          | or_introl H =>
              Hnm2 (conj (f_equal (fun l => snd (fst l)) H)
                         (f_equal (fun l => snd (snd l)) H))
          | or_intror H => match H with
              | or_introl H =>
                  (enc_out_nonmain t1 (ds_ctx_f rd) (ds_k rd) Hsafe_f Hfresh_f Hnodup_f Hrange_f (nf_App_not_abs_func t1 t2 HnfApp))
                    (mk_link_both_main ((enc_k ra), 0) (enc_out rf)
                       (conj (f_equal (fun l => snd (fst l)) H)
                              (f_equal (fun l => snd (snd l)) H)))
              | or_intror H =>
                  app_tail_charge t1 t2 (ds_ctx_f rd) (ds_ctx_a rd) (ds_k rd) (enc_k rf)
                    Hsafe_f Hsafe_a Hfresh_f Hfresh_a Hnodup_f Hnodup_a
                    Hrange_f Hrange_a Hrel_rf Hrel_ra IHt1 IHt2
                    (proj1 (nf_App t1 t2 HnfApp)) (proj2 (nf_App t1 t2 HnfApp))
                    a b Hneq
                    (tail_no_ds_l (nt_links (ds_net rd)) (nt_links (enc_net rf)) (nt_links (enc_net ra))
                       a b (ds_net_no_main_link ctx 0 t1 t2 k Hsafe) (or_introl H))
            end
        end
      | or_intror HY => match HY with
          | or_introl H =>
              Hnm2 (conj (f_equal (fun l => snd (fst l)) H)
                         (f_equal (fun l => snd (snd l)) H))
          | or_intror H => match H with
              | or_introl H =>
                  (enc_out_nonmain t1 (ds_ctx_f rd) (ds_k rd) Hsafe_f Hfresh_f Hnodup_f Hrange_f (nf_App_not_abs_func t1 t2 HnfApp))
                    (mk_link_both_main ((enc_k ra), 0) (enc_out rf)
                       (conj (f_equal (fun l => snd (fst l)) H)
                              (f_equal (fun l => snd (snd l)) H)))
              | or_intror H =>
                  app_tail_charge t1 t2 (ds_ctx_f rd) (ds_ctx_a rd) (ds_k rd) (enc_k rf)
                    Hsafe_f Hsafe_a Hfresh_f Hfresh_a Hnodup_f Hnodup_a
                    Hrange_f Hrange_a Hrel_rf Hrel_ra IHt1 IHt2
                    (proj1 (nf_App t1 t2 HnfApp)) (proj2 (nf_App t1 t2 HnfApp))
                    a b Hneq
                    (tail_no_ds_l (nt_links (ds_net rd)) (nt_links (enc_net rf)) (nt_links (enc_net ra))
                       a b (ds_net_no_main_link ctx 0 t1 t2 k Hsafe) (or_intror H))
            end
        end
    end).
Qed.

(**************************************************************************)
(** ** NF preservation *)

(** A lambda normal form encodes to an interaction-net normal form. This is
    the contrapositive of [encode_aux_ap_implies_not_nf] at the top level
    ([ctx = nil], [k = 0]): if [encode l] had an active pair, then [l] would
    not be a lambda NF. *)
Lemma encode_pres_nf (l : lambda) (Hnf : SemPres.is_normal_form l) (Hrange : in_range l 0) :
  is_normal_form lam_agent lam_arity (encode l).
Proof.
  unfold is_normal_form.
  intros a b Hap.
  change (encode l) with (enc_net (encode_aux l nil 0)) in Hap.
  pose proof (encode_aux_ap_implies_not_nf l nil 0
    safe_ctx_nil
    (fun p Hp => False_rect _ Hp)
    (@NoDup_nil _)
    Hrange
    (ex_intro _ a (ex_intro _ b Hap))) as Hnot.
  exact (Hnot Hnf).
Qed.
