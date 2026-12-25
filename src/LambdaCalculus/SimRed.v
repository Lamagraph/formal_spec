(**
 * SimRed — the reduction homomorphism (S5b, L1).
 *
 * Proves that lambda reduction is simulated by interaction-net reduction:
 * [red1 l l' -> step_star (encode l) (encode l')]. The contextual statement
 * threads the encoding context ([ctx], [k]) so the induction hypothesis
 * applies to sub-terms in their enclosing context.
 *
 * **Modularity lemmas.** The encoding is modular: a compound term's encoding
 * is built from its sub-terms' encodings by adding fresh agents and links.
 * A reduction in a sub-term's encoding lifts to the whole encoding because
 * the fresh agents/links added by the enclosing constructor are not part of
 * any active pair in the sub-term. The lemmas below establish this lifting.
 *
 * **The fresh-agent commutation.** In the encoding the fresh agent id [k] is
 * *smaller* than every agent id of the sub-net (counters increase downward),
 * so [k <= max_agent_id N]. Under this condition [max_agent_id] is unchanged
 * by [add_agent N k A], and therefore [fresh_id] / [freshen_pr] are unchanged.
 * The rewiring and wire materialization depend on [N] only through
 * [max_agent_id] and [nt_links] (both unchanged), so [raw_splice] commutes
 * with a fresh [add_agent] *definitionally*: the fresh agent simply survives
 * the [splice_agents] filter and is prepended to the result. The lemmas below
 * establish this commutation and its consequences for [step] / [step_star].
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Sorting.Permutation.
Require Import Stdlib.Logic.FunctionalExtensionality.
Require Import Stdlib.micromega.Lia.
Require Import LamaGraph.LambdaCalculus.Huet.Terms.
Require Import LamaGraph.LambdaCalculus.Huet.Reduction.
Require Import LamaGraph.LambdaCalculus.Agents.
Require Import LamaGraph.LambdaCalculus.Encode.
Require Import LamaGraph.INet.Net.
Require Import LamaGraph.INet.Agent.
Require Import LamaGraph.INet.NetIso.
Require Import LamaGraph.INet.Step.
Require Import LamaGraph.INet.RawSplice.
Require Import LamaGraph.INet.SpliceWf.
Require Import LamaGraph.INet.SpliceLookup.
Require Import LamaGraph.INet.Rewire.
Require Import LamaGraph.INet.WireResolve.
Require Import LamaGraph.INet.Boundary.
Require Import LamaGraph.INet.Freshen.

Open Scope nat_scope.

(**************************************************************************)
(** ** The fresh-agent commutation of [raw_splice] *)

(** [max_agent_id] is unchanged by prepending an agent whose id is not larger
    than the current maximum. *)
Lemma max_agent_id_add_agent_le (N : Net lam_agent) (k : nat)
    (Hkmax : k <= max_agent_id lam_agent N) :
  max_agent_id lam_agent (add_agent N k A) = max_agent_id lam_agent N.
Proof.
  unfold max_agent_id, add_agent.
  simpl.
  set (l := map fst (nt_agents N)).
  change (list_max (k :: l) = list_max l).
  unfold list_max.
  simpl.
  apply Nat.max_r.
  exact Hkmax.
Qed.

(** [fresh_id] is unchanged by a fresh [add_agent] whose id is not larger than
    the current maximum (it depends on [max_agent_id] only). *)
Lemma fresh_id_add_agent_le (N : Net lam_agent) (k x : nat)
    (Hkmax : k <= max_agent_id lam_agent N) :
  fresh_id lam_agent (add_agent N k A) x = fresh_id lam_agent N x.
Proof.
  unfold fresh_id.
  rewrite (max_agent_id_add_agent_le N k Hkmax).
  reflexivity.
Qed.

(** [negb (n =? m) = true] when [n <> m]. *)
Lemma negb_eqb_true (k a : nat) (H : k <> a) : negb (Nat.eqb k a) = true.
Proof.
  destruct (Nat.eqb_spec k a) as [Heq | Hneq].
  - exfalso. apply H. exact Heq.
  - simpl. reflexivity.
Qed.

(** The [splice_agents] of a net with a fresh agent [k] prepended (with
    [k <= max_agent_id N] and [k] distinct from the fired pair) is the fresh
    agent prepended to the [splice_agents] of the original net: the fresh
    agent survives the filter and the freshened RHS block is unchanged. *)
Lemma splice_agents_add_agent_le (N : Net lam_agent) (k a1 a2 : nat)
    (Hkmax : k <= max_agent_id lam_agent N)
    (Hk1 : k <> a1) (Hk2 : k <> a2)
    (r : Rule lam_agent) :
  splice_agents lam_agent (add_agent N k A) a1 a2 r
    = (k, A) :: splice_agents lam_agent N a1 a2 r.
Proof.
  unfold splice_agents, add_agent.
  set (P := fun p : nat * lam_agent => negb (Nat.eqb (fst p) a1) && negb (Nat.eqb (fst p) a2)).
  cbn.
  assert (Hpt : P (k, A) = true).
  { change (negb (Nat.eqb k a1) && negb (Nat.eqb k a2) = true).
    apply (proj2 (andb_true_iff _ _)).
    split.
    - exact (negb_eqb_true k a1 Hk1).
    - exact (negb_eqb_true k a2 Hk2). }
  rewrite Hpt.
  cbn.
  f_equal.
  f_equal.
  f_equal.
  apply functional_extensionality.
  intros p.
  f_equal.
  change (Nat.max k (max_agent_id lam_agent N) + 1 + fst p = max_agent_id lam_agent N + 1 + fst p).
  rewrite (Nat.max_r k (max_agent_id lam_agent N) Hkmax).
  reflexivity.
Qed.

(** [freshen_pr] is unchanged by a fresh [add_agent] whose id is not larger
    than the current maximum (it depends on [max_agent_id] only). *)
Lemma freshen_pr_add_agent_le (N : Net lam_agent) (k : nat) (pr : port_ref)
    (Hkmax : k <= max_agent_id lam_agent N) :
  freshen_pr lam_agent (add_agent N k A) pr = freshen_pr lam_agent N pr.
Proof.
  unfold freshen_pr.
  f_equal.
  apply (fresh_id_add_agent_le N k (fst pr) Hkmax).
Qed.

(** [rewire_at_bound] is unchanged by a fresh [add_agent] whose id is not
    larger than the current maximum: the only net-dependent branch is
    [freshen_pr], which is unchanged. *)
Lemma rewire_at_bound_add_agent_le (N : Net lam_agent) (k : nat)
    (i : nat) (e : port_ref) (Hkmax : k <= max_agent_id lam_agent N)
    (r : Rule lam_agent) :
  rewire_at_bound lam_agent lam_arity (add_agent N k A) r i e
    = rewire_at_bound lam_agent lam_arity N r i e.
Proof.
  unfold rewire_at_bound.
  destruct (conn_of_bound lam_agent (ru_conn r) i) as [c |].
  - destruct (handoff_port lam_agent c) as [pr |].
    + apply freshen_pr_add_agent_le. exact Hkmax.
    + reflexivity.
  - reflexivity.
Qed.

(** [rewire_endpoint] is unchanged by a fresh [add_agent] whose id is not
    larger than the current maximum: the only net-dependent branch is
    [rewire_at_bound], which is unchanged. *)
Lemma rewire_endpoint_add_agent_le (N : Net lam_agent) (k a1 a2 : nat)
    (e : port_ref) (Hkmax : k <= max_agent_id lam_agent N)
    (r : Rule lam_agent) :
  rewire_endpoint lam_agent lam_arity (add_agent N k A) a1 a2 r e
    = rewire_endpoint lam_agent lam_arity N a1 a2 r e.
Proof.
  unfold rewire_endpoint.
  destruct e as [x p].
  simpl.
  case (Nat.eqb x a1) as [Hx1 | Hx1].
  { simpl.
    case (match p with 0 => false | S _ => true end
         && (p <=? lam_arity (fst (ru_lhs r)))) as [Hle | Hle].
    { simpl.
      apply rewire_at_bound_add_agent_le. exact Hkmax.
    }
    { simpl.
      reflexivity.
    }
  }
  { simpl.
    case (Nat.eqb x a2) as [Hx2 | Hx2].
    { simpl.
      case (match p with 0 => false | S _ => true end
           && (p <=? lam_arity (snd (ru_lhs r)))) as [Hle | Hle].
      { simpl.
        apply rewire_at_bound_add_agent_le. exact Hkmax.
      }
      { simpl.
        reflexivity.
      }
    }
    { simpl.
      reflexivity.
    }
  }
Qed.

(** [far_endpoint] is unchanged by a fresh [add_agent] (it depends on
    [nt_links] only, which [add_agent] leaves unchanged). *)
Lemma far_endpoint_add_agent_le (N : Net lam_agent) (k : nat)
    (Hkmax : k <= max_agent_id lam_agent N) (e : port_ref) :
  far_endpoint lam_agent (add_agent N k A) e = far_endpoint lam_agent N e.
Proof.
  unfold far_endpoint, add_agent.
  simpl.
  reflexivity.
Qed.

(** [nt_links] is unchanged by [add_agent] (it only prepends to
    [nt_agents]). *)
Lemma nt_links_add_agent (N : Net lam_agent) (k : nat) :
  nt_links (add_agent N k A) = nt_links N.
Proof.
  unfold add_agent.
  simpl.
  reflexivity.
Qed.

(** The hand-off lookup (the [None] branch of [wire_partner_of] in
    [resolve_wire_endpoint_ho]) is unchanged by a fresh [add_agent]: it depends
    on the net only through [freshen_pr], which is pointwise unchanged. The
    proof abstracts the match as a function [F] of the [freshen_pr] function,
    so the goal becomes [F (freshen_pr (add_agent N k A)) = F (freshen_pr N)],
    closed by [f_equal] + [functional_extensionality] + [freshen_pr_add_agent_le]. *)
Lemma handoff_expr_add_agent_le (N : Net lam_agent) (k : nat)
    (Hkmax : k <= max_agent_id lam_agent N)
    (aa ab a1 a2 : nat) (r : Rule lam_agent) (e : port_ref) :
  (match bound_pos_of aa ab a1 a2 e with
   | None => None
   | Some i =>
       match conn_of_bound lam_agent (ru_conn r) i with
       | None => None
       | Some c =>
           match handoff_port lam_agent c with
           | None => None
           | Some pr => Some (freshen_pr lam_agent (add_agent N k A) pr)
           end
       end
   end)
  = (match bound_pos_of aa ab a1 a2 e with
     | None => None
     | Some i =>
         match conn_of_bound lam_agent (ru_conn r) i with
         | None => None
         | Some c =>
             match handoff_port lam_agent c with
             | None => None
             | Some pr => Some (freshen_pr lam_agent N pr)
             end
         end
     end).
Proof.
  set (F := fun (f : port_ref -> port_ref) =>
    match bound_pos_of aa ab a1 a2 e with
    | None => None
    | Some i =>
        match conn_of_bound lam_agent (ru_conn r) i with
        | None => None
        | Some c =>
            match handoff_port lam_agent c with
            | None => None
            | Some pr => Some (f pr)
            end
        end
    end).
  change (F (freshen_pr lam_agent (add_agent N k A)) = F (freshen_pr lam_agent N)).
  f_equal.
  apply functional_extensionality.
  intros pr.
  apply freshen_pr_add_agent_le.
  exact Hkmax.
Qed.

(** [resolve_wire_endpoint_ho] is unchanged by a fresh [add_agent] whose id is
    not larger than the current maximum. The net enters the resolver only
    through [far_endpoint] (via [nt_links], unchanged) and [freshen_pr]
    (pointwise unchanged); the recursive call is handled by the induction
    hypothesis. The proof makes the step-case body explicit with [change] so
    that the [case] splits on the common scrutinees go through. *)
Lemma resolve_wire_endpoint_ho_add_agent_le (N : Net lam_agent) (k : nat)
    (Hkmax : k <= max_agent_id lam_agent N)
    (a1 a2 : nat) (r : Rule lam_agent) (n : nat) (b : port_ref) :
  resolve_wire_endpoint_ho lam_agent lam_arity (add_agent N k A) a1 a2 r n b
    = resolve_wire_endpoint_ho lam_agent lam_arity N a1 a2 r n b.
Proof.
  generalize dependent b.
  induction n as [|n' IH].
  { simpl. reflexivity. }
  { intros b0.
    simpl.
    change (match far_endpoint_in lam_agent (nt_links N) b0 with
      | None => None
      | Some e =>
          if is_bound_port (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 e then
            match wire_partner_of lam_agent lam_arity a1 a2 r e with
            | None =>
                match bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 e with
                | None => None
                | Some i =>
                    match conn_of_bound lam_agent (ru_conn r) i with
                    | None => None
                    | Some c =>
                        match handoff_port lam_agent c with
                        | None => None
                        | Some pr => Some (freshen_pr lam_agent (add_agent N k A) pr)
                        end
                    end
                end
            | Some e' => resolve_wire_endpoint_ho lam_agent lam_arity (add_agent N k A) a1 a2 r n' e'
            end
          else Some e
      end =
      match far_endpoint_in lam_agent (nt_links N) b0 with
      | None => None
      | Some e =>
          if is_bound_port (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 e then
            match wire_partner_of lam_agent lam_arity a1 a2 r e with
            | None =>
                match bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 e with
                | None => None
                | Some i =>
                    match conn_of_bound lam_agent (ru_conn r) i with
                    | None => None
                    | Some c =>
                        match handoff_port lam_agent c with
                        | None => None
                        | Some pr => Some (freshen_pr lam_agent N pr)
                        end
                    end
                end
            | Some e' => resolve_wire_endpoint_ho lam_agent lam_arity N a1 a2 r n' e'
            end
          else Some e
      end).
    case (far_endpoint_in lam_agent (nt_links N) b0) as [e | ].
    { case (is_bound_port (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 e) as [Hbp | Hbp].
      { case (wire_partner_of lam_agent lam_arity a1 a2 r e) as [e' | ].
        { exact (IH e'). }
        { exact (handoff_expr_add_agent_le N k Hkmax
                 (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r)))
                 a1 a2 r e). }
      }
      { reflexivity. }
    }
    { reflexivity. }
  }
Qed.

(** [rewire_link] is unchanged by a fresh [add_agent] (it applies
    [rewire_endpoint] to both endpoints, each unchanged). *)
Lemma rewire_link_add_agent_le (N : Net lam_agent) (k a1 a2 : nat)
    (l : port_ref * port_ref) (Hkmax : k <= max_agent_id lam_agent N)
    (r : Rule lam_agent) :
  rewire_link lam_agent lam_arity (add_agent N k A) a1 a2 r l
    = rewire_link lam_agent lam_arity N a1 a2 r l.
Proof.
  unfold rewire_link.
  f_equal.
  - apply rewire_endpoint_add_agent_le. exact Hkmax.
  - apply rewire_endpoint_add_agent_le. exact Hkmax.
Qed.

(** [wire_link] is unchanged by a fresh [add_agent]: the net enters only
    through the two [resolve_wire_endpoint_ho] calls, each unchanged. *)
Lemma wire_link_add_agent_le (N : Net lam_agent) (k a1 a2 : nat)
    (Hkmax : k <= max_agent_id lam_agent N)
    (r : Rule lam_agent) (c : connection lam_agent) :
  wire_link lam_agent lam_arity (add_agent N k A) a1 a2 r c
    = wire_link lam_agent lam_arity N a1 a2 r c.
Proof.
  unfold wire_link.
  destruct (wire_positions lam_agent c) as [[i j] | ].
  { simpl.
    rewrite (resolve_wire_endpoint_ho_add_agent_le N k Hkmax a1 a2 r
             (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
             (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i)).
    rewrite (resolve_wire_endpoint_ho_add_agent_le N k Hkmax a1 a2 r
             (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
             (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 j)).
    reflexivity.
  }
  { reflexivity. }
Qed.

(** [wire_links] is unchanged by a fresh [add_agent] (pointwise on
    [wire_link], which is unchanged). *)
Lemma wire_links_add_agent_le (N : Net lam_agent) (k a1 a2 : nat)
    (Hkmax : k <= max_agent_id lam_agent N)
    (r : Rule lam_agent) :
  wire_links lam_agent lam_arity (add_agent N k A) a1 a2 r
    = wire_links lam_agent lam_arity N a1 a2 r.
Proof.
  unfold wire_links.
  f_equal.
  f_equal.
  apply functional_extensionality.
  intros c.
  rewrite (wire_link_add_agent_le N k a1 a2 Hkmax r c).
  reflexivity.
Qed.

(** [splice_links] is unchanged by a fresh [add_agent]: the rewired links use
    [rewire_link] (unchanged) over [nt_links] (unchanged), the freshened RHS
    links use [freshen_pr] (pointwise unchanged), and the wire links are
    unchanged. *)
Lemma splice_links_add_agent_le (N : Net lam_agent) (k a1 a2 : nat)
    (Hkmax : k <= max_agent_id lam_agent N)
    (r : Rule lam_agent) :
  splice_links lam_agent lam_arity (add_agent N k A) a1 a2 r
    = splice_links lam_agent lam_arity N a1 a2 r.
Proof.
  unfold splice_links.
  simpl.
  f_equal.
  { (* first component: the rewired [nt_links N]; the [filter] argument is
       identical on both sides, so [f_equal] keeps only the map-function goal *)
    f_equal.
    apply functional_extensionality.
    intros l.
    f_equal.
    { apply rewire_endpoint_add_agent_le. exact Hkmax. }
    { apply rewire_endpoint_add_agent_le. exact Hkmax. }
  }
  { (* second component (freshened RHS links) ++ wire links *)
    f_equal.
    { (* the [nt_links (ru_rhs r)] argument is identical, so [f_equal] keeps
         only the map-function goal *)
      f_equal.
      apply functional_extensionality.
      intros l.
      f_equal.
      { apply freshen_pr_add_agent_le. exact Hkmax. }
      { apply freshen_pr_add_agent_le. exact Hkmax. }
    }
    { apply wire_links_add_agent_le. exact Hkmax. }
  }
Qed.

(** [raw_splice] commutes with a fresh [add_agent] whose id is not larger than
    the current maximum: the fresh agent survives the [splice_agents] filter
    (prepended to the result) and the [splice_links] are unchanged. This is the
    key commutation for the lifting lemmas. *)
Lemma raw_splice_add_agent_comm (N : Net lam_agent) (k a1 a2 : nat)
    (Hkmax : k <= max_agent_id lam_agent N)
    (Hk1 : k <> a1) (Hk2 : k <> a2)
    (r : Rule lam_agent) :
  raw_splice lam_agent lam_arity (add_agent N k A) a1 a2 r
    = add_agent (raw_splice lam_agent lam_arity N a1 a2 r) k A.
Proof.
  unfold raw_splice, add_agent.
  f_equal.
  - apply splice_agents_add_agent_le.
    exact Hkmax. exact Hk1. exact Hk2.
  - apply splice_links_add_agent_le.
    exact Hkmax.
Qed.

(**************************************************************************)
(** ** Lifting [step] / [step_star] through a fresh [add_agent] *)

(** A fresh [add_agent] (id [k] <> [a]) leaves the label of [a] unchanged:
    the prepended [(k, A)] is skipped by the left-to-right lookup. *)
Lemma add_agent_pres_agent_label (N : Net lam_agent) (k a : nat) (α : lam_agent)
    (H : agent_label lam_agent N a = Some α) (Hk : k <> a) :
  agent_label lam_agent (add_agent N k A) a = Some α.
Proof.
  unfold add_agent, agent_label.
  simpl.
  destruct (Nat.eqb k a) eqn:Hb.
  { exfalso. apply Hk. apply (proj1 (Nat.eqb_eq k a)). exact Hb. }
  simpl.
  exact H.
Qed.

(** A fresh [add_agent] (id [k] distinct from [a], [b]) preserves the active
    pair ([a], [b]): the labels of [a] and [b] are unchanged and the links are
    untouched. *)
Lemma add_agent_pres_active_pair (N : Net lam_agent) (k a b : nat)
    (H : is_active_pair lam_agent lam_arity N a b) (Hk1 : k <> a) (Hk2 : k <> b) :
  is_active_pair lam_agent lam_arity (add_agent N k A) a b.
Proof.
  unfold is_active_pair, add_agent, has_agent, agent_label.
  destruct H as [Hab Hrest].
  destruct Hrest as [Ha Hrest].
  destruct Hrest as [Hb Hl].
  repeat split.
  - exact Hab.
  - simpl.
    destruct (Nat.eqb k a) eqn:Hb1.
    { exfalso. apply Hk1. apply (proj1 (Nat.eqb_eq k a)). exact Hb1. }
    simpl.
    exact Ha.
  - simpl.
    destruct (Nat.eqb k b) eqn:Hb2.
    { exfalso. apply Hk2. apply (proj1 (Nat.eqb_eq k b)). exact Hb2. }
    simpl.
    exact Hb.
  - simpl.
    exact Hl.
Qed.

(** Prepending an agent never removes one: an agent of [N] is still an agent of
    [add_agent N k A] (no freshness needed — the lookup may find [a] at the head
    [(k, A)] or in the tail). *)
Lemma add_agent_pres_has_agent (N : Net lam_agent) (k a : nat) :
  has_agent lam_agent N a -> has_agent lam_agent (add_agent N k A) a.
Proof.
  intros Hha.
  unfold has_agent, agent_label, add_agent in *.
  simpl in *.
  destruct (Nat.eqb k a) eqn:Hb.
  { intro Hc. discriminate Hc. }
  { simpl. exact Hha. }
Qed.

(** Conversely, when [k <> a], the label of [a] in [add_agent N k A] is the
    label in [N] (the head [(k, A)] is skipped). *)
Lemma add_agent_pres_agent_label_inv (N : Net lam_agent) (k a : nat) (α : lam_agent)
    (H : agent_label lam_agent (add_agent N k A) a = Some α) (Hk : k <> a) :
  agent_label lam_agent N a = Some α.
Proof.
  unfold add_agent, agent_label in H.
  simpl in H.
  destruct (Nat.eqb k a) eqn:Hb.
  { exfalso. apply Hk. apply (proj1 (Nat.eqb_eq k a)). exact Hb. }
  simpl in H.
  exact H.
Qed.

(** Adding a fresh agent ([k] not in [N]) preserves well-formedness: the only
    change is the prepended [(k, A)]; links and their ports are untouched, and
    existing agents keep their labels (so port bounds are unchanged). *)
Lemma add_agent_pres_wf (N : Net lam_agent) (k : nat)
    (H : well_formed lam_agent lam_arity N) (Hfresh : ~ has_agent lam_agent N k) :
  well_formed lam_agent lam_arity (add_agent N k A).
Proof.
  destruct H as [Hids Hlinks Hports Hcan Hends].
  refine (mkWellFormed lam_agent lam_arity (add_agent N k A) _ _ _ _ _).
  - (* wf_ids *)
    unfold add_agent.
    simpl.
    apply NoDup_cons.
    { intros Hk.
      apply Hfresh.
      exact (proj2 (has_agent_In lam_agent N k) Hk). }
    exact Hids.
  - (* wf_links *)
    intros a b p q Hl.
    unfold add_agent in Hl.
    simpl in Hl.
    pose (Hlink := Hlinks a b p q Hl).
    destruct Hlink as [Hha [Hhb Hbounds]].
    split.
    { apply add_agent_pres_has_agent. exact Hha. }
    { split.
      { apply add_agent_pres_has_agent. exact Hhb. }
      { intros x y Hx Hy.
        apply Hbounds.
        { assert (Hak : k <> a).
          { intros Heq. subst k. apply Hfresh. exact Hha. }
          apply (add_agent_pres_agent_label_inv N k a x).
          exact Hx. exact Hak. }
        { assert (Hbk : k <> b).
          { intros Heq. subst k. apply Hfresh. exact Hhb. }
          apply (add_agent_pres_agent_label_inv N k b y).
          exact Hy. exact Hbk. } } }
  - (* wf_ports *)
    intros pr l1 l2 Hl1 Hl2 Hneq.
    unfold add_agent in Hl1, Hl2.
    simpl in Hl1, Hl2.
    apply (Hports pr l1 l2 Hl1 Hl2 Hneq).
  - (* wf_canonical *)
    intros l Hl.
    unfold add_agent in Hl.
    simpl in Hl.
    apply (Hcan l Hl).
  - (* wf_ends *)
    intros l Hl.
    unfold add_agent in Hl.
    simpl in Hl.
    apply (Hends l Hl).
Qed.

(** Pointwise equality on a list implies equality of the mapped lists. *)
Lemma map_congr {A B} (f g : A -> B) (l : list A)
    (H : forall x, In x l -> f x = g x) :
  map f l = map g l.
Proof.
  induction l as [|x l IH]; simpl.
  - reflexivity.
  - f_equal.
    + apply H. left. reflexivity.
    + apply IH. intros y Hy. apply H. right. exact Hy.
Qed.

(** Conversely, when [a <> k], an agent of [add_agent N k A] is an agent of [N]
    (the head [(k, A)] is skipped). *)
Lemma add_agent_pres_has_agent_inv (N : Net lam_agent) (k a : nat)
    (H : has_agent lam_agent (add_agent N k A) a) (Hk : a <> k) :
  has_agent lam_agent N a.
Proof.
  unfold has_agent, agent_label, add_agent in H.
  change (agent_label_lookup lam_agent a (nt_agents N) <> None).
  simpl in H.
  destruct (Nat.eqb k a) eqn:Hb.
  { exfalso. apply Hk. symmetry. apply (proj1 (Nat.eqb_eq k a)). exact Hb. }
  simpl in H.
  exact H.
Qed.

(** A net isomorphism lifts over a fresh [add_agent]: extending [ni_map] by
    [k ~> k] gives an isomorphism between the two extended nets, provided [k]
    is fresh in both and [N] is well-formed (so link endpoints are agents). *)
Lemma net_iso_add_agent (N N' : Net lam_agent) (k : nat)
    (H : net_iso lam_agent lam_arity N N')
    (HfreshN : ~ has_agent lam_agent N k)
    (HfreshN' : ~ has_agent lam_agent N' k)
    (Hwf : well_formed lam_agent lam_arity N) :
  net_iso lam_agent lam_arity (add_agent N k A) (add_agent N' k A).
Proof.
  set (f := fun x => if Nat.eqb x k then k else ni_map H x).
  assert (Hf_k : f k = k).
  { unfold f. rewrite Nat.eqb_refl. reflexivity. }
  assert (Hf_ne : forall x, x <> k -> f x = ni_map H x).
  { intros x Hx. unfold f. destruct (Nat.eqb x k) eqn:Hb.
    - exfalso. apply Hx. apply (proj1 (Nat.eqb_eq x k)). exact Hb.
    - reflexivity. }
  assert (Hnk : forall a, has_agent lam_agent N a -> a <> k).
  { intros a Ha Heq. subst a. apply HfreshN. exact Ha. }
  refine (mkNetIso f _ _ _).
  - (* ni_agents *)
    unfold add_agent. simpl.
    rewrite Hf_k.
    apply Permutation_cons.
    { reflexivity. }
    replace (map (fun p => (f (fst p), snd p)) (nt_agents N))
       with (map (fun p => (ni_map H (fst p), snd p)) (nt_agents N)).
    { exact (ni_agents H). }
    apply map_congr.
    intros p Hp. simpl.
    f_equal.
    symmetry.
    apply Hf_ne.
    apply Hnk.
    apply (proj2 (has_agent_In lam_agent N (fst p))).
    apply (In_map fst (nt_agents N) p).
    exact Hp.
  - (* ni_inj *)
    intros a1 a2 Ha1 Ha2 Heq.
    destruct (Nat.eqb a1 k) eqn:Hb1; destruct (Nat.eqb a2 k) eqn:Hb2.
    + apply (proj1 (Nat.eqb_eq a1 k)) in Hb1.
      apply (proj1 (Nat.eqb_eq a2 k)) in Hb2.
      rewrite Hb1, Hb2. reflexivity.
    + exfalso.
      apply (proj1 (Nat.eqb_eq a1 k)) in Hb1. subst a1.
      apply (proj1 (Nat.eqb_neq a2 k)) in Hb2.
      rewrite Hf_k in Heq.
      rewrite (Hf_ne a2 Hb2) in Heq.
      apply HfreshN'.
      rewrite Heq.
      apply (net_iso_agent_fwd lam_agent lam_arity N N' H a2).
      apply (add_agent_pres_has_agent_inv N k a2 Ha2 Hb2).
    + exfalso.
      apply (proj1 (Nat.eqb_neq a1 k)) in Hb1.
      apply (proj1 (Nat.eqb_eq a2 k)) in Hb2. subst a2.
      rewrite (Hf_ne a1 Hb1) in Heq.
      rewrite Hf_k in Heq.
      apply HfreshN'.
      rewrite <- Heq.
      apply (net_iso_agent_fwd lam_agent lam_arity N N' H a1).
      apply (add_agent_pres_has_agent_inv N k a1 Ha1 Hb1).
    + apply (ni_inj H).
      * apply (add_agent_pres_has_agent_inv N k a1 Ha1 (proj1 (Nat.eqb_neq a1 k) Hb1)).
      * apply (add_agent_pres_has_agent_inv N k a2 Ha2 (proj1 (Nat.eqb_neq a2 k) Hb2)).
      * rewrite (Hf_ne a1 (proj1 (Nat.eqb_neq a1 k) Hb1)) in Heq.
        rewrite (Hf_ne a2 (proj1 (Nat.eqb_neq a2 k) Hb2)) in Heq.
        exact Heq.
  - (* ni_links *)
    unfold add_agent. simpl.
    replace (map (fun l => mk_link (f (fst (fst l)), snd (fst l)) (f (fst (snd l)), snd (snd l))) (nt_links N))
       with (map (fun l => mk_link (ni_map H (fst (fst l)), snd (fst l)) (ni_map H (fst (snd l)), snd (snd l))) (nt_links N)).
    { exact (ni_links H). }
    apply map_congr.
    intros l Hl. simpl.
    destruct l as [[a p] [b q]]. simpl.
    assert (Hag : has_agent lam_agent N a /\ has_agent lam_agent N b).
    { apply (wf_link_agents lam_agent lam_arity N Hwf a b p q Hl). }
    f_equal.
    + f_equal. symmetry. apply Hf_ne. apply Hnk. apply (proj1 Hag).
    + f_equal. symmetry. apply Hf_ne. apply Hnk. apply (proj2 Hag).
Qed.

(** A fresh id [k] ([k <= max_agent_id N], [k] not an agent of [N]) stays
    fresh after a splice: surviving agents keep their ids and the freshened
    RHS ids are strictly above [max_agent_id N], hence above [k]. *)
Lemma raw_splice_not_has_agent (N : Net lam_agent) (a b : nat) (r : Rule lam_agent) (k : nat)
    (Hkmax : k <= max_agent_id lam_agent N)
    (Hfresh : ~ has_agent lam_agent N k) :
  ~ has_agent lam_agent (raw_splice lam_agent lam_arity N a b r) k.
Proof.
  intro Hk.
  unfold has_agent, agent_label, raw_splice, splice_agents in Hk.
  simpl in Hk.
  assert (Hf : agent_label_lookup lam_agent k
                 (filter (fun p => negb (Nat.eqb (fst p) a) && negb (Nat.eqb (fst p) b)) (nt_agents N))
               = None).
  { apply (agent_label_lookup_None lam_agent k).
    intros Hin.
    apply in_map_iff in Hin.
    destruct Hin as [p [Hpk Hp]].
    apply filter_In in Hp.
    destruct Hp as [Hp _].
    apply Hfresh.
    apply (proj2 (has_agent_In lam_agent N k)).
    rewrite <- Hpk.
    apply (In_map fst (nt_agents N) p).
    exact Hp. }
  assert (Hm : agent_label_lookup lam_agent k
                 (map (fun p => (fresh_id lam_agent N (fst p), snd p)) (nt_agents (ru_rhs r)))
               = None).
  { apply (agent_label_lookup_None lam_agent k).
    intros Hin.
    apply in_map_iff in Hin.
    destruct Hin as [x [Hxk Hx]].
    apply in_map_iff in Hx.
    destruct Hx as [p [Hpx _]].
    assert (Hfid : fresh_id lam_agent N (fst p) = k).
    { assert (H1 := f_equal fst Hpx).
      simpl in H1.
      rewrite Hxk in H1.
      exact H1. }
    assert (Hgt := fresh_id_gt_max lam_agent N (fst p)).
    lia. }
  rewrite (agent_label_lookup_app lam_agent k
             (filter (fun p => negb (Nat.eqb (fst p) a) && negb (Nat.eqb (fst p) b)) (nt_agents N))
             (map (fun p => (fresh_id lam_agent N (fst p), snd p)) (nt_agents (ru_rhs r)))) in Hk.
  rewrite Hf, Hm in Hk.
  simpl in Hk.
  apply Hk. reflexivity.
Qed.

(** One step lifts through a fresh [add_agent] with [k <= max_agent_id N]:
    the same pair fires in the extended net, and the definitional
    [raw_splice]/[add_agent] commutation plus [net_iso_add_agent] supply the
    isomorphism premise. *)
Lemma step_add_agent (N N' : Net lam_agent) (k : nat)
    (H : step lam_agent lam_system N N')
    (Hkmax : k <= max_agent_id lam_agent N)
    (Hfresh : ~ has_agent lam_agent N k)
    (Hfresh' : ~ has_agent lam_agent N' k) :
  step lam_agent lam_system (add_agent N k A) (add_agent N' k A).
Proof.
  destruct H as [N N' a b α β r Hwf Hap Hla Hlb Hr Hlhs Hiso].
  assert (Hka : k <> a).
  { destruct Hap as [_ [Ha _]]. intro Heq. subst a. apply Hfresh. exact Ha. }
  assert (Hkb : k <> b).
  { destruct Hap as [_ [_ [Hb _]]]. intro Heq. subst b. apply Hfresh. exact Hb. }
  assert (Hfresh_sp : ~ has_agent lam_agent (raw_splice lam_agent lam_arity N a b r) k).
  { exact (raw_splice_not_has_agent N a b r k Hkmax Hfresh). }
  assert (Hrhs : well_formed lam_agent lam_arity (ru_rhs r)).
  { exact (sys_valid_wf lam_agent lam_system α β r Hr). }
  assert (Hconn : conn_valid lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r)).
  { exact (sys_valid_conn lam_agent lam_system α β r Hr). }
  assert (Hwf_sp : well_formed lam_agent lam_arity (raw_splice lam_agent lam_arity N a b r)).
  { exact (raw_splice_wf lam_agent lam_arity N a b r α β Hla Hlb Hlhs Hwf Hap Hrhs Hconn). }
  refine (step_intro lam_agent lam_system (add_agent N k A) (add_agent N' k A)
           a b α β r _ _ _ _ Hr Hlhs _).
  - exact (add_agent_pres_wf N k Hwf Hfresh).
  - exact (add_agent_pres_active_pair N k a b Hap Hka Hkb).
  - exact (add_agent_pres_agent_label N k a α Hla Hka).
  - exact (add_agent_pres_agent_label N k b β Hlb Hkb).
  - change (sys_arity lam_system) with lam_arity.
    rewrite (raw_splice_add_agent_comm N k a b Hkmax Hka Hkb r).
    exact (net_iso_add_agent (raw_splice lam_agent lam_arity N a b r) N' k Hiso Hfresh_sp Hfresh' Hwf_sp).
Qed.

(** A star sequence starting from an agent-free net is empty. *)
Lemma step_star_empty (N M : Net lam_agent)
    (H : step_star lam_agent lam_system N M) (Hnil : nt_agents N = nil) :
  M = N.
Proof.
  destruct H as [N | N N' M Hstep Hstar].
  - reflexivity.
  - exfalso.
    destruct Hstep as [N N' a b α β r Hwf Hap _ _ _ _ _].
    destruct Hap as [_ [Ha _]].
    apply (proj1 (has_agent_In lam_agent N a)) in Ha.
    rewrite Hnil in Ha. simpl in Ha. destruct Ha.
Qed.

(** Star lifting through a fresh [add_agent], under a lower-bound invariant
    on the derivation: every agent id occurring in any prefix net [Q] is
    [>= S k] (so [k] stays fresh and [k <= max_agent_id Q] whenever [Q] is
    nonempty). This is the invariant the [encode_aux] body nets satisfy
    relative to their frame id. *)
Lemma step_star_add_agent (N M : Net lam_agent) (k : nat)
    (H : step_star lam_agent lam_system N M)
    (Hfresh : ~ has_agent lam_agent N k)
    (Hfresh' : ~ has_agent lam_agent M k)
    (Hkmax : k <= max_agent_id lam_agent N)
    (Hbound : forall Q, step_star lam_agent lam_system N Q ->
              forall a, has_agent lam_agent Q a -> S k <= a) :
  step_star lam_agent lam_system (add_agent N k A) (add_agent M k A).
Proof.
  induction H as [N | N N' M Hstep Hstar IH].
  - exact (step_star_refl lam_agent lam_system (add_agent N k A)).
  - assert (Hfresh'N : ~ has_agent lam_agent N' k).
    { intro Hk.
      assert (Hge := Hbound N' (step_star_step lam_agent lam_system N N' Hstep) k Hk).
      lia. }
    destruct (Nat.leb k (max_agent_id lam_agent N')) eqn:E.
    + apply Nat.leb_le in E.
      apply (step_star_cons lam_agent lam_system (add_agent N k A)
             (add_agent N' k A) (add_agent M k A)
             (step_add_agent N N' k Hstep Hkmax Hfresh Hfresh'N)).
      apply IH.
      * exact Hfresh'N.
      * exact Hfresh'.
      * exact E.
      * intros Q HQ a Ha.
        apply (Hbound Q).
        { exact (step_star_trans lam_agent lam_system N N' Q
                   (step_star_step lam_agent lam_system N N' Hstep) HQ). }
        exact Ha.
    + apply Nat.leb_gt in E.
      assert (Hnil : nt_agents N' = nil).
      { destruct (nt_agents N') as [|p l] eqn:En.
        - reflexivity.
        - exfalso.
          assert (Ha : has_agent lam_agent N' (fst p)).
          { apply (proj2 (has_agent_In lam_agent N' (fst p))).
            rewrite En. simpl. left. reflexivity. }
          assert (Hge := Hbound N' (step_star_step lam_agent lam_system N N' Hstep) (fst p) Ha).
          assert (Hle := agent_id_le_max_agent_id lam_agent N' (fst p) Ha).
          lia. }
      assert (HM : M = N').
      { exact (step_star_empty N' M Hstar Hnil). }
      subst M.
      apply (step_star_cons lam_agent lam_system (add_agent N k A)
             (add_agent N' k A) (add_agent N' k A)
             (step_add_agent N N' k Hstep Hkmax Hfresh Hfresh'N)).
      exact (step_star_refl lam_agent lam_system (add_agent N' k A)).
Qed.
