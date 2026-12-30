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
Require Import Stdlib.Logic.Classical.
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
Require Import LamaGraph.INet.WireResolveProps.
Require Import LamaGraph.INet.RewireValid.
Require Import LamaGraph.INet.WireSeparation.
Require Import LamaGraph.INet.Rewrite.
Require Import LamaGraph.INet.Boundary.
Require Import LamaGraph.INet.ResolveWalk.
Require Import LamaGraph.INet.HalfSwap.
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

(**************************************************************************)
(** ** Lifting through a fresh [add_link] *)

(** A [bound_pos_of] lookup for a port of an agent other than [a1]/[a2] is
    [None] (boundary positions belong to the fired pair only). *)
Lemma bound_pos_of_none_of_ne (Ar_alpha Ar_beta a1 a2 x p : nat)
    (Hx1 : x <> a1) (Hx2 : x <> a2) :
  bound_pos_of Ar_alpha Ar_beta a1 a2 (x, p) = None.
Proof.
  unfold bound_pos_of.
  destruct (Nat.eqb x a1) eqn:H1.
  - exfalso. apply Hx1. apply (proj1 (Nat.eqb_eq x a1)). exact H1.
  - destruct (Nat.eqb x a2) eqn:H2.
    + exfalso. apply Hx2. apply (proj1 (Nat.eqb_eq x a2)). exact H2.
    + reflexivity.
Qed.

(** A port of an agent other than [a1]/[a2] is not a wire boundary position. *)
Lemma is_wire_bound_pos_false_of_ne (A : Type) (Ar : A -> nat) (a1 a2 : nat)
    (r : Rule A) (x p : nat) (Hx1 : x <> a1) (Hx2 : x <> a2) :
  is_wire_bound_pos A Ar a1 a2 r (x, p) = false.
Proof.
  unfold is_wire_bound_pos.
  rewrite (bound_pos_of_none_of_ne (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 x p Hx1 Hx2).
  reflexivity.
Qed.

(** A link whose both endpoint agents avoid [a1] and [a2] is not incident to
    a wire boundary position. *)
Lemma link_incident_wire_bound_false_of_ne (a1 a2 : nat) (r : Rule lam_agent)
    (l : port_ref * port_ref)
    (Hag : fst (fst l) <> a1 /\ fst (fst l) <> a2 /\ fst (snd l) <> a1 /\ fst (snd l) <> a2) :
  link_incident_wire_bound lam_agent lam_arity a1 a2 r l = false.
Proof.
  destruct l as [[x p] [y q]]. simpl in Hag.
  destruct Hag as [Hx1 [Hx2 [Hy1 Hy2]]].
  unfold link_incident_wire_bound. simpl.
  rewrite (is_wire_bound_pos_false_of_ne lam_agent lam_arity a1 a2 r x p Hx1 Hx2).
  rewrite (is_wire_bound_pos_false_of_ne lam_agent lam_arity a1 a2 r y q Hy1 Hy2).
  reflexivity.
Qed.

(** A link whose both endpoint agents avoid [a1] and [a2] is not the
    main-main link of the pair. *)
Lemma is_main_main_link_false_of_ne (a1 a2 : nat) (l : port_ref * port_ref)
    (Hag : fst (fst l) <> a1 /\ fst (fst l) <> a2 /\ fst (snd l) <> a1 /\ fst (snd l) <> a2) :
  is_main_main_link a1 a2 l = false.
Proof.
  destruct l as [[x p] [y q]]. simpl in Hag.
  destruct Hag as [Hx1 [Hx2 [Hy1 Hy2]]].
  unfold is_main_main_link.
  destruct (Nat.eqb x a1) eqn:H1.
  - exfalso. apply Hx1. apply (proj1 (Nat.eqb_eq x a1)). exact H1.
  - destruct (Nat.eqb x a2) eqn:H2.
    + exfalso. apply Hx2. apply (proj1 (Nat.eqb_eq x a2)). exact H2.
    + reflexivity.
Qed.

(** [rewire_endpoint] keeps a port of an agent other than [a1]/[a2]. *)
Lemma rewire_endpoint_fix_of_ne (A : Type) (Ar : A -> nat) (N : Net A)
    (a1 a2 : nat) (r : Rule A) (x p : nat) (Hx1 : x <> a1) (Hx2 : x <> a2) :
  rewire_endpoint A Ar N a1 a2 r (x, p) = (x, p).
Proof.
  unfold rewire_endpoint.
  destruct (Nat.eqb x a1) eqn:H1.
  - exfalso. apply Hx1. apply (proj1 (Nat.eqb_eq x a1)). exact H1.
  - destruct (Nat.eqb x a2) eqn:H2.
    + exfalso. apply Hx2. apply (proj1 (Nat.eqb_eq x a2)). exact H2.
    + reflexivity.
Qed.

(** [rewire_link] fixes a link whose both endpoint agents avoid [a1]/[a2]. *)
Lemma rewire_link_fix_of_ne (a1 a2 : nat) (r : Rule lam_agent)
    (N : Net lam_agent) (l : port_ref * port_ref)
    (Hag : fst (fst l) <> a1 /\ fst (fst l) <> a2 /\ fst (snd l) <> a1 /\ fst (snd l) <> a2) :
  rewire_link lam_agent lam_arity N a1 a2 r l = l.
Proof.
  destruct l as [[x p] [y q]]. simpl in Hag.
  destruct Hag as [Hx1 [Hx2 [Hy1 Hy2]]].
  unfold rewire_link. cbn [fst snd].
  rewrite (rewire_endpoint_fix_of_ne lam_agent lam_arity N a1 a2 r x p Hx1 Hx2).
  rewrite (rewire_endpoint_fix_of_ne lam_agent lam_arity N a1 a2 r y q Hy1 Hy2).
  reflexivity.
Qed.

(** [freshen_pr] is unchanged by [add_link] ([add_link] does not change the
    agent list, hence not [max_agent_id]). *)
Lemma freshen_pr_add_link (N : Net lam_agent) (l0 : port_ref * port_ref) (pr : port_ref) :
  freshen_pr lam_agent (add_link N l0) pr = freshen_pr lam_agent N pr.
Proof.
  reflexivity.
Qed.

(** [rewire_at_bound] is unchanged by [add_link] (it depends on the net only
    through [freshen_pr]). *)
Lemma rewire_at_bound_add_link (N : Net lam_agent) (l0 : port_ref * port_ref)
    (r : Rule lam_agent) (i : nat) (e : port_ref) :
  rewire_at_bound lam_agent lam_arity (add_link N l0) r i e
    = rewire_at_bound lam_agent lam_arity N r i e.
Proof.
  unfold rewire_at_bound.
  destruct (conn_of_bound lam_agent (ru_conn r) i) as [c|]; [|reflexivity].
  destruct (handoff_port lam_agent c) as [pr|]; [|reflexivity].
  rewrite (freshen_pr_add_link N l0 pr).
  reflexivity.
Qed.

(** [rewire_endpoint] is unchanged by [add_link]. *)
Lemma rewire_endpoint_add_link (N : Net lam_agent) (l0 : port_ref * port_ref)
    (a1 a2 : nat) (r : Rule lam_agent) (e : port_ref) :
  rewire_endpoint lam_agent lam_arity (add_link N l0) a1 a2 r e
    = rewire_endpoint lam_agent lam_arity N a1 a2 r e.
Proof.
  destruct e as [x p]. simpl.
  destruct (Nat.eqb x a1) eqn:H1.
  - destruct (Nat.leb 1 p && Nat.leb p (lam_arity (fst (ru_lhs r)))) eqn:H2.
    + rewrite (rewire_at_bound_add_link N l0 r (p - 1) (x, p)).
      reflexivity.
    + reflexivity.
  - destruct (Nat.eqb x a2) eqn:H3.
    + destruct (Nat.leb 1 p && Nat.leb p (lam_arity (snd (ru_lhs r)))) eqn:H4.
      * rewrite (rewire_at_bound_add_link N l0 r (lam_arity (fst (ru_lhs r)) + (p - 1)) (x, p)).
        reflexivity.
      * reflexivity.
    + reflexivity.
Qed.

(** [rewire_link] is unchanged by [add_link]. *)
Lemma rewire_link_add_link (N : Net lam_agent) (l0 : port_ref * port_ref)
    (a1 a2 : nat) (r : Rule lam_agent) (l : port_ref * port_ref) :
  rewire_link lam_agent lam_arity (add_link N l0) a1 a2 r l
    = rewire_link lam_agent lam_arity N a1 a2 r l.
Proof.
  unfold rewire_link. cbn [fst snd].
  rewrite (rewire_endpoint_add_link N l0 a1 a2 r (fst l)).
  rewrite (rewire_endpoint_add_link N l0 a1 a2 r (snd l)).
  reflexivity.
Qed.

(** The far-endpoint search skips a link that does not end at [e]. *)
Lemma far_endpoint_in_add_link (links : list (port_ref * port_ref))
    (l0 : port_ref * port_ref) (e : port_ref) (Hne : link_end_b l0 e = false) :
  far_endpoint_in lam_agent (l0 :: links) e = far_endpoint_in lam_agent links e.
Proof.
  simpl.
  rewrite Hne.
  reflexivity.
Qed.

(** The hand-off lookup (the [None] branch of [wire_partner_of] in
    [resolve_wire_endpoint_ho]) is unchanged by [add_link]: it depends on the
    net only through [freshen_pr], which is pointwise unchanged. *)
Lemma handoff_expr_add_link (N : Net lam_agent) (l0 : port_ref * port_ref)
    (aa ab a1 a2 : nat) (r : Rule lam_agent) (e : port_ref) :
  (match bound_pos_of aa ab a1 a2 e with
   | None => None
   | Some i =>
       match conn_of_bound lam_agent (ru_conn r) i with
       | None => None
       | Some c =>
           match handoff_port lam_agent c with
           | None => None
           | Some pr => Some (freshen_pr lam_agent (add_link N l0) pr)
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
  reflexivity.
Qed.

(** A link whose endpoint agents both differ from [fst e] does not end at [e]. *)
Lemma link_end_b_false_of_agent_ne (l0 : port_ref * port_ref) (e : port_ref)
    (Hx : fst (fst l0) <> fst e) (Hy : fst (snd l0) <> fst e) :
  link_end_b l0 e = false.
Proof.
  destruct l0 as [[x p] [y q]]. destruct e as [z s]. simpl in *.
  unfold link_end_b. simpl.
  destruct (Nat.eqb x z) eqn:Hx1.
  - exfalso. apply Hx. apply (proj1 (Nat.eqb_eq x z)). exact Hx1.
  - destruct (Nat.eqb y z) eqn:Hy1.
    + exfalso. apply Hy. apply (proj1 (Nat.eqb_eq y z)). exact Hy1.
    + reflexivity.
Qed.

(** The wire partner of a bound port is itself a bound port (its agent is
    [a1] or [a2]). *)
Lemma wire_partner_of_is_bound (A : Type) (Ar : A -> nat) (a1 a2 : nat)
    (r : Rule A) (e e' : port_ref)
    (H : wire_partner_of A Ar a1 a2 r e = Some e') :
  fst e' = a1 \/ fst e' = a2.
Proof.
  unfold wire_partner_of in H.
  destruct (bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 e) as [i|]; [|discriminate H].
  destruct (conn_of_bound A (ru_conn r) i) as [c|]; [|discriminate H].
  destruct (wire_positions A c) as [[j k]|]; [|discriminate H].
  destruct (port_ref_eqb e (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 j)) eqn:He.
  - injection H as H'. subst e'.
    unfold bound_port_of_pos. simpl.
    destruct (Nat.ltb k (Ar (fst (ru_lhs r)))).
    + left. reflexivity.
    + right. reflexivity.
  - injection H as H'. subst e'.
    unfold bound_port_of_pos. simpl.
    destruct (Nat.ltb j (Ar (fst (ru_lhs r)))).
    + left. reflexivity.
    + right. reflexivity.
Qed.

(** [resolve_wire_endpoint_ho] is unchanged by [add_link] when the added
    link's endpoint agents avoid [a1]/[a2] and the starting port is not an
    end of the added link: the walk only ever visits boundary ports (agents
    [a1]/[a2]) and far endpoints of links of [N], neither of which is an end
    of the added link. *)
Lemma resolve_wire_endpoint_ho_add_link (N : Net lam_agent) (l0 : port_ref * port_ref)
    (a1 a2 : nat) (r : Rule lam_agent) (n : nat) (b : port_ref)
    (Hag : fst (fst l0) <> a1 /\ fst (fst l0) <> a2 /\ fst (snd l0) <> a1 /\ fst (snd l0) <> a2)
    (Hbl : link_end_b l0 b = false) :
  resolve_wire_endpoint_ho lam_agent lam_arity (add_link N l0) a1 a2 r n b
    = resolve_wire_endpoint_ho lam_agent lam_arity N a1 a2 r n b.
Proof.
  revert b Hbl.
  induction n as [|n' IH].
  { intros b Hbl. simpl. reflexivity. }
  { intros b0 Hbl0.
    simpl.
    change (far_endpoint lam_agent (add_link N l0) b0) with (far_endpoint_in lam_agent (l0 :: nt_links N) b0).
    rewrite (far_endpoint_in_add_link (nt_links N) l0 b0 Hbl0).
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
                        | Some pr => Some (freshen_pr lam_agent (add_link N l0) pr)
                        end
                    end
                end
            | Some e' => resolve_wire_endpoint_ho lam_agent lam_arity (add_link N l0) a1 a2 r n' e'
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
      { destruct (wire_partner_of lam_agent lam_arity a1 a2 r e) as [e' | ] eqn:He'.
        { apply IH.
          destruct Hag as [Hx1 [Hx2 [Hy1 Hy2]]].
          destruct e' as [z s].
          assert (Hbnd : z = a1 \/ z = a2).
          { assert (Hb := wire_partner_of_is_bound lam_agent lam_arity a1 a2 r e (z, s) He').
            simpl in Hb. exact Hb. }
          destruct Hbnd as [Hz | Hz]; subst z.
          - apply (link_end_b_false_of_agent_ne l0 (a1, s) Hx1 Hy1).
          - apply (link_end_b_false_of_agent_ne l0 (a2, s) Hx2 Hy2). }
        { exact (handoff_expr_add_link N l0
                 (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r)))
                 a1 a2 r e). } }
      { reflexivity. } }
    { reflexivity. } }
Qed.

(** The agent of a boundary port is [a1] or [a2]. *)
Lemma bound_port_of_pos_agent (aa ab a1 a2 i : nat) :
  fst (bound_port_of_pos aa ab a1 a2 i) = a1 \/ fst (bound_port_of_pos aa ab a1 a2 i) = a2.
Proof.
  unfold bound_port_of_pos. simpl.
  destruct (Nat.ltb i aa).
  - left. reflexivity.
  - right. reflexivity.
Qed.

(** A boundary port is not an end of a link whose endpoint agents avoid
    [a1]/[a2]. *)
Lemma link_end_b_false_of_bound_port (l0 : port_ref * port_ref) (a1 a2 : nat)
    (Hag : fst (fst l0) <> a1 /\ fst (fst l0) <> a2 /\ fst (snd l0) <> a1 /\ fst (snd l0) <> a2)
    (aa ab i : nat) :
  link_end_b l0 (bound_port_of_pos aa ab a1 a2 i) = false.
Proof.
  destruct Hag as [Hx1 [Hx2 [Hy1 Hy2]]].
  destruct (bound_port_of_pos_agent aa ab a1 a2 i) as [Hz | Hz].
  - apply (link_end_b_false_of_agent_ne l0 (bound_port_of_pos aa ab a1 a2 i)).
    + rewrite Hz. exact Hx1.
    + rewrite Hz. exact Hy1.
  - apply (link_end_b_false_of_agent_ne l0 (bound_port_of_pos aa ab a1 a2 i)).
    + rewrite Hz. exact Hx2.
    + rewrite Hz. exact Hy2.
Qed.

(** [wire_link] is unchanged by [add_link] when the added link's endpoint
    agents avoid [a1]/[a2]: both resolution calls start at boundary ports. *)
Lemma wire_link_add_link (N : Net lam_agent) (l0 : port_ref * port_ref)
    (a1 a2 : nat) (r : Rule lam_agent) (c : connection lam_agent)
    (Hag : fst (fst l0) <> a1 /\ fst (fst l0) <> a2 /\ fst (snd l0) <> a1 /\ fst (snd l0) <> a2) :
  wire_link lam_agent lam_arity (add_link N l0) a1 a2 r c
    = wire_link lam_agent lam_arity N a1 a2 r c.
Proof.
  unfold wire_link.
  destruct (wire_positions lam_agent c) as [[i j]|]; [|reflexivity].
  rewrite (resolve_wire_endpoint_ho_add_link N l0 a1 a2 r (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
             (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i)
             Hag (link_end_b_false_of_bound_port l0 a1 a2 Hag (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) i)).
  rewrite (resolve_wire_endpoint_ho_add_link N l0 a1 a2 r (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
             (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 j)
             Hag (link_end_b_false_of_bound_port l0 a1 a2 Hag (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) j)).
  reflexivity.
Qed.

(** Pointwise equality of the mapped function on a list implies equality of
    [flat_map]. *)
Lemma flat_map_congr {A B} (f g : A -> list B) (l : list A)
    (H : forall x, In x l -> f x = g x) :
  flat_map f l = flat_map g l.
Proof.
  induction l as [|x l IH]; simpl.
  - reflexivity.
  - rewrite (H x).
    + f_equal. apply IH. intros y Hy. apply H. right. exact Hy.
    + left. reflexivity.
Qed.

(** [wire_links] is unchanged by [add_link] when the added link's endpoint
    agents avoid [a1]/[a2]. *)
Lemma wire_links_add_link (N : Net lam_agent) (l0 : port_ref * port_ref)
    (a1 a2 : nat) (r : Rule lam_agent)
    (Hag : fst (fst l0) <> a1 /\ fst (fst l0) <> a2 /\ fst (snd l0) <> a1 /\ fst (snd l0) <> a2) :
  wire_links lam_agent lam_arity (add_link N l0) a1 a2 r
    = wire_links lam_agent lam_arity N a1 a2 r.
Proof.
  unfold wire_links.
  f_equal.
  apply flat_map_congr.
  intros c _.
  rewrite (wire_link_add_link N l0 a1 a2 r c Hag).
  reflexivity.
Qed.

(** The kept-link filter of [splice_links] keeps a link whose endpoint
    agents avoid [a1]/[a2]. *)
Lemma splice_keep_add_link (a1 a2 : nat) (r : Rule lam_agent)
    (l0 : port_ref * port_ref)
    (Hag : fst (fst l0) <> a1 /\ fst (fst l0) <> a2 /\ fst (snd l0) <> a1 /\ fst (snd l0) <> a2) :
  negb (is_main_main_link a1 a2 l0)
  && negb (link_incident_wire_bound lam_agent lam_arity a1 a2 r l0) = true.
Proof.
  rewrite (is_main_main_link_false_of_ne a1 a2 l0 Hag).
  rewrite (link_incident_wire_bound_false_of_ne a1 a2 r l0 Hag).
  reflexivity.
Qed.

(** [splice_links] prepends a canonical link whose endpoint agents avoid
    [a1]/[a2], unchanged. *)
Lemma splice_links_add_link (N : Net lam_agent) (l0 : port_ref * port_ref)
    (a1 a2 : nat) (r : Rule lam_agent)
    (Hag : fst (fst l0) <> a1 /\ fst (fst l0) <> a2 /\ fst (snd l0) <> a1 /\ fst (snd l0) <> a2)
    (Hcan : l0 = mk_link (fst l0) (snd l0)) :
  splice_links lam_agent lam_arity (add_link N l0) a1 a2 r
    = l0 :: splice_links lam_agent lam_arity N a1 a2 r.
Proof.
  assert (Hfil : filter (fun l : port_ref * port_ref => negb (is_main_main_link a1 a2 l)
                          && negb (link_incident_wire_bound lam_agent lam_arity a1 a2 r l))
                        (l0 :: nt_links N)
              = l0 :: filter (fun l : port_ref * port_ref => negb (is_main_main_link a1 a2 l)
                          && negb (link_incident_wire_bound lam_agent lam_arity a1 a2 r l))
                        (nt_links N)).
  { change ((if negb (is_main_main_link a1 a2 l0) && negb (link_incident_wire_bound lam_agent lam_arity a1 a2 r l0)
            then l0 :: filter (fun l : port_ref * port_ref => negb (is_main_main_link a1 a2 l)
                               && negb (link_incident_wire_bound lam_agent lam_arity a1 a2 r l)) (nt_links N)
            else filter (fun l : port_ref * port_ref => negb (is_main_main_link a1 a2 l)
                               && negb (link_incident_wire_bound lam_agent lam_arity a1 a2 r l)) (nt_links N))
            = l0 :: filter (fun l : port_ref * port_ref => negb (is_main_main_link a1 a2 l)
                               && negb (link_incident_wire_bound lam_agent lam_arity a1 a2 r l)) (nt_links N)).
    rewrite (splice_keep_add_link a1 a2 r l0 Hag).
    reflexivity. }
  assert (Hmap1 : map (fun l : port_ref * port_ref =>
      mk_link (fst (rewire_link lam_agent lam_arity (add_link N l0) a1 a2 r l))
              (snd (rewire_link lam_agent lam_arity (add_link N l0) a1 a2 r l)))
      (filter (fun l : port_ref * port_ref => negb (is_main_main_link a1 a2 l)
               && negb (link_incident_wire_bound lam_agent lam_arity a1 a2 r l)) (nt_links N))
    = map (fun l : port_ref * port_ref =>
      mk_link (fst (rewire_link lam_agent lam_arity N a1 a2 r l))
              (snd (rewire_link lam_agent lam_arity N a1 a2 r l)))
      (filter (fun l : port_ref * port_ref => negb (is_main_main_link a1 a2 l)
               && negb (link_incident_wire_bound lam_agent lam_arity a1 a2 r l)) (nt_links N))).
  { apply map_congr.
    intros l _.
    rewrite (rewire_link_add_link N l0 a1 a2 r l).
    reflexivity. }
  assert (Hmap2 : map (fun l : port_ref * port_ref =>
      mk_link (freshen_pr lam_agent (add_link N l0) (fst l)) (freshen_pr lam_agent (add_link N l0) (snd l)))
      (nt_links (ru_rhs r))
    = map (fun l : port_ref * port_ref =>
      mk_link (freshen_pr lam_agent N (fst l)) (freshen_pr lam_agent N (snd l)))
      (nt_links (ru_rhs r))).
  { apply map_congr.
    intros l _.
    rewrite (freshen_pr_add_link N l0 (fst l)).
    rewrite (freshen_pr_add_link N l0 (snd l)).
    reflexivity. }
  unfold splice_links.
  change (nt_links (add_link N l0)) with (l0 :: nt_links N).
  rewrite Hfil.
  cbn [map].
  rewrite (rewire_link_add_link N l0 a1 a2 r l0).
  rewrite (rewire_link_fix_of_ne a1 a2 r N l0 Hag).
  rewrite <- Hcan.
  rewrite Hmap1, Hmap2.
  rewrite (wire_links_add_link N l0 a1 a2 r Hag).
  reflexivity.
Qed.

(** [raw_splice] prepends a canonical link whose endpoint agents avoid
    [a1]/[a2], unchanged. *)
Lemma raw_splice_add_link_comm (N : Net lam_agent) (l0 : port_ref * port_ref)
    (a1 a2 : nat) (r : Rule lam_agent)
    (Hag : fst (fst l0) <> a1 /\ fst (fst l0) <> a2 /\ fst (snd l0) <> a1 /\ fst (snd l0) <> a2)
    (Hcan : l0 = mk_link (fst l0) (snd l0)) :
  raw_splice lam_agent lam_arity (add_link N l0) a1 a2 r
    = add_link (raw_splice lam_agent lam_arity N a1 a2 r) l0.
Proof.
  unfold raw_splice, add_link.
  f_equal.
  apply splice_links_add_link; assumption.
Qed.

(** Prepending a link preserves active pairs: the agents are unchanged and the
    main-main link is still present in the extended link list. *)
Lemma add_link_pres_active_pair (N : Net lam_agent) (l0 : port_ref * port_ref) (a b : nat)
    (H : is_active_pair lam_agent lam_arity N a b) :
  is_active_pair lam_agent lam_arity (add_link N l0) a b.
Proof.
  destruct H as [Hab [Ha [Hb Hl]]].
  unfold is_active_pair in *.
  repeat split.
  - exact Hab.
  - exact Ha.
  - exact Hb.
  - unfold has_link, add_link in *.
    simpl in *.
    destruct Hl as [Hl | Hl].
    + left. right. exact Hl.
    + right. right. exact Hl.
Qed.

(** Prepending a link between two free ports (canonical, distinct ends)
    preserves well-formedness: the agents are unchanged, the new link's ends
    are agents with in-range ports by freeness, and no port is used twice
    because both ends were free. *)
Lemma add_link_pres_wf (N : Net lam_agent) (l0 : port_ref * port_ref)
    (H : well_formed lam_agent lam_arity N)
    (Hfree1 : is_free lam_agent lam_arity N (fst l0))
    (Hfree2 : is_free lam_agent lam_arity N (snd l0))
    (Hcan : l0 = mk_link (fst l0) (snd l0))
    (Hends : fst l0 <> snd l0) :
  well_formed lam_agent lam_arity (add_link N l0).
Proof.
  destruct H as [Hids Hlinks Hports HcanH HendsH].
  destruct Hfree1 as [la1 [Hla1 [Hb1 Hpu1]]].
  destruct Hfree2 as [la2 [Hla2 [Hb2 Hpu2]]].
  refine (mkWellFormed lam_agent lam_arity (add_link N l0) _ _ _ _ _).
  - exact Hids.
  - intros a b p q Hl.
    unfold add_link in Hl. simpl in Hl.
    destruct Hl as [Heq | Hl].
    + subst l0.
      simpl in Hla1, Hla2, Hb1, Hb2.
      change (has_agent lam_agent N a /\ has_agent lam_agent N b /\ forall x y : lam_agent,
                agent_label lam_agent N a = Some x -> agent_label lam_agent N b = Some y ->
                p <= lam_arity x /\ q <= lam_arity y).
      split; [|split].
      * intro Hc. rewrite Hla1 in Hc. discriminate Hc.
      * intro Hc. rewrite Hla2 in Hc. discriminate Hc.
      * intros x y Ha' Hb'.
        assert (Hx : x = la1) by congruence.
        assert (Hy : y = la2) by congruence.
        rewrite Hx, Hy.
        split; assumption.
    + exact (Hlinks a b p q Hl).
  - intros pr l1 l2 Hl1 Hl2 Hneq.
    unfold add_link in Hl1, Hl2. simpl in Hl1, Hl2.
    destruct Hl1 as [Heq1 | Hl1]; destruct Hl2 as [Heq2 | Hl2].
    + exfalso. congruence.
    + subst l1. intros [Hend1 Hend2].
      destruct Hend1 as [Heq | Heq]; subst pr.
      * apply Hpu1. exists l2. split; [exact Hl2 | exact Hend2].
      * apply Hpu2. exists l2. split; [exact Hl2 | exact Hend2].
    + subst l2. intros [Hend1 Hend2].
      destruct Hend2 as [Heq | Heq]; subst pr.
      * apply Hpu1. exists l1. split; [exact Hl1 | exact Hend1].
      * apply Hpu2. exists l1. split; [exact Hl1 | exact Hend1].
    + exact (Hports pr l1 l2 Hl1 Hl2 Hneq).
  - intros l Hl.
    unfold add_link in Hl. simpl in Hl.
    destruct Hl as [Heq | Hl].
    + subst l. exact Hcan.
    + exact (HcanH l Hl).
  - intros l Hl.
    unfold add_link in Hl. simpl in Hl.
    destruct Hl as [Heq | Hl].
    + subst l. exact Hends.
    + exact (HendsH l Hl).
Qed.

(** A net isomorphism lifts over [add_link]: the same map transports the base
    nets, and the added link is transported by the same map. *)
Lemma net_iso_add_link (N N' : Net lam_agent) (l0 l0' : port_ref * port_ref)
    (H : net_iso lam_agent lam_arity N N')
    (Hl : l0' = mk_link (ni_map H (fst (fst l0)), snd (fst l0))
                        (ni_map H (fst (snd l0)), snd (snd l0))) :
  net_iso lam_agent lam_arity (add_link N l0) (add_link N' l0').
Proof.
  refine (mkNetIso (ni_map H) _ _ _).
  - unfold add_link. simpl. exact (ni_agents H).
  - exact (ni_inj H).
  - unfold add_link. simpl.
    rewrite Hl.
    apply Permutation_cons.
    { reflexivity. }
    exact (ni_links H).
Qed.

(**************************************************************************)
(** ** The [add_link] chain under the mixed (agent-fresh or port-0) condition

    A link whose endpoint is either at an agent other than [a1]/[a2] or at a
    main port (port 0) is untouched by a splice at ([a1], [a2]): port 0 is
    never a boundary position and is never rewired. This is the condition the
    [Abs] frame link [(k, 1) - (enc_out rb)] satisfies: [k] is fresh for the
    body net and [enc_out rb] is a main port. *)

(** [bound_pos_of] is [None] at port 0 (boundary positions are aux ports). *)
Lemma bound_pos_of_none_of_port0 (Ar_alpha Ar_beta a1 a2 x : nat) :
  bound_pos_of Ar_alpha Ar_beta a1 a2 (x, 0) = None.
Proof.
  unfold bound_pos_of.
  destruct (Nat.eqb x a1); destruct (Nat.eqb x a2); reflexivity.
Qed.

(** A port of a non-pair agent, or a main port, is not a wire boundary
    position. *)
Lemma is_wire_bound_pos_false_of_mixed (A : Type) (Ar : A -> nat) (a1 a2 : nat)
    (r : Rule A) (x p : nat)
    (H : x <> a1 /\ x <> a2 \/ p = 0) :
  is_wire_bound_pos A Ar a1 a2 r (x, p) = false.
Proof.
  unfold is_wire_bound_pos.
  destruct H as [[Hx1 Hx2] | Hp].
  - rewrite (bound_pos_of_none_of_ne (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 x p Hx1 Hx2).
    reflexivity.
  - subst p.
    rewrite (bound_pos_of_none_of_port0 (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 x).
    reflexivity.
Qed.

(** A link whose endpoints are each non-pair or main ports is not incident to
    a wire boundary position. *)
Lemma link_incident_wire_bound_false_of_mixed (a1 a2 : nat) (r : Rule lam_agent)
    (l : port_ref * port_ref)
    (Hag : (fst (fst l) <> a1 /\ fst (fst l) <> a2 \/ snd (fst l) = 0)
           /\ (fst (snd l) <> a1 /\ fst (snd l) <> a2 \/ snd (snd l) = 0)) :
  link_incident_wire_bound lam_agent lam_arity a1 a2 r l = false.
Proof.
  destruct l as [[x p] [y q]]. simpl in Hag.
  destruct Hag as [H1 H2].
  unfold link_incident_wire_bound. simpl.
  rewrite (is_wire_bound_pos_false_of_mixed lam_agent lam_arity a1 a2 r x p H1).
  rewrite (is_wire_bound_pos_false_of_mixed lam_agent lam_arity a1 a2 r y q H2).
  reflexivity.
Qed.

(** [rewire_endpoint] keeps a main port. *)
Lemma rewire_endpoint_fix_of_port0 (A : Type) (Ar : A -> nat) (N : Net A)
    (a1 a2 : nat) (r : Rule A) (x : nat) :
  rewire_endpoint A Ar N a1 a2 r (x, 0) = (x, 0).
Proof.
  unfold rewire_endpoint.
  destruct (Nat.eqb x a1); destruct (Nat.eqb x a2); reflexivity.
Qed.

(** [rewire_endpoint] keeps a port of a non-pair agent or a main port. *)
Lemma rewire_endpoint_fix_of_mixed (A : Type) (Ar : A -> nat) (N : Net A)
    (a1 a2 : nat) (r : Rule A) (x p : nat)
    (H : x <> a1 /\ x <> a2 \/ p = 0) :
  rewire_endpoint A Ar N a1 a2 r (x, p) = (x, p).
Proof.
  destruct H as [[Hx1 Hx2] | Hp].
  - apply (rewire_endpoint_fix_of_ne A Ar N a1 a2 r x p Hx1 Hx2).
  - subst p. apply (rewire_endpoint_fix_of_port0 A Ar N a1 a2 r x).
Qed.

(** [rewire_link] fixes a link whose endpoints are each non-pair or main
    ports. *)
Lemma rewire_link_fix_of_mixed (a1 a2 : nat) (r : Rule lam_agent)
    (N : Net lam_agent) (l : port_ref * port_ref)
    (Hag : (fst (fst l) <> a1 /\ fst (fst l) <> a2 \/ snd (fst l) = 0)
           /\ (fst (snd l) <> a1 /\ fst (snd l) <> a2 \/ snd (snd l) = 0)) :
  rewire_link lam_agent lam_arity N a1 a2 r l = l.
Proof.
  destruct l as [[x p] [y q]]. simpl in Hag.
  destruct Hag as [H1 H2].
  unfold rewire_link. cbn [fst snd].
  rewrite (rewire_endpoint_fix_of_mixed lam_agent lam_arity N a1 a2 r x p H1).
  rewrite (rewire_endpoint_fix_of_mixed lam_agent lam_arity N a1 a2 r y q H2).
  reflexivity.
Qed.

(** A link does not end at [e] when each endpoint differs from [e] in agent
    or port. *)
Lemma link_end_b_false_of_mixed (l0 : port_ref * port_ref) (e : port_ref)
    (H1 : fst (fst l0) <> fst e \/ snd (fst l0) <> snd e)
    (H2 : fst (snd l0) <> fst e \/ snd (snd l0) <> snd e) :
  link_end_b l0 e = false.
Proof.
  destruct l0 as [[x p] [y q]]. destruct e as [z s]. simpl in *.
  unfold link_end_b. simpl.
  destruct (Nat.eqb x z) eqn:Ex; destruct (Nat.eqb p s) eqn:Ep;
  destruct (Nat.eqb y z) eqn:Ey; destruct (Nat.eqb q s) eqn:Eq;
  try reflexivity; exfalso;
  destruct H1 as [Hx | Hp]; destruct H2 as [Hy | Hq];
  first
    [ apply Hx; apply (proj1 (Nat.eqb_eq x z)); exact Ex
    | apply Hp; apply (proj1 (Nat.eqb_eq p s)); exact Ep
    | apply Hy; apply (proj1 (Nat.eqb_eq y z)); exact Ey
    | apply Hq; apply (proj1 (Nat.eqb_eq q s)); exact Eq ].
Qed.

(** Boundary ports have port at least 1. *)
Lemma bound_port_of_pos_port_pos (aa ab a1 a2 i : nat) :
  1 <= snd (bound_port_of_pos aa ab a1 a2 i).
Proof.
  unfold bound_port_of_pos. destruct (Nat.ltb i aa); simpl; lia.
Qed.

(** The wire partner of a bound port is a boundary port (port at least 1). *)
Lemma wire_partner_of_port_pos (A : Type) (Ar : A -> nat) (a1 a2 : nat)
    (r : Rule A) (e e' : port_ref)
    (H : wire_partner_of A Ar a1 a2 r e = Some e') :
  1 <= snd e'.
Proof.
  unfold wire_partner_of in H.
  destruct (bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 e) as [i|]; [|discriminate H].
  destruct (conn_of_bound A (ru_conn r) i) as [c|]; [|discriminate H].
  destruct (wire_positions A c) as [[j k]|]; [|discriminate H].
  destruct (port_ref_eqb e (bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 j)) eqn:He.
  - injection H as H'. subst e'. apply (bound_port_of_pos_port_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 k).
  - injection H as H'. subst e'. apply (bound_port_of_pos_port_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 j).
Qed.

(** A link whose first endpoint agent avoids [a1]/[a2] is not the main-main
    link. *)
Lemma is_main_main_link_false_of_first_ne (a1 a2 : nat) (l : port_ref * port_ref)
    (Hx1 : fst (fst l) <> a1) (Hx2 : fst (fst l) <> a2) :
  is_main_main_link a1 a2 l = false.
Proof.
  destruct l as [[x p] [y q]]. simpl in Hx1, Hx2.
  unfold is_main_main_link.
  destruct (Nat.eqb x a1) eqn:H1.
  - exfalso. apply Hx1. apply (proj1 (Nat.eqb_eq x a1)). exact H1.
  - destruct (Nat.eqb x a2) eqn:H2.
    + exfalso. apply Hx2. apply (proj1 (Nat.eqb_eq x a2)). exact H2.
    + reflexivity.
Qed.

(** A boundary port is not an end of a link whose endpoints are each
    non-pair or main ports. *)
Lemma link_end_b_false_of_bound_port_mixed (l0 : port_ref * port_ref) (a1 a2 : nat)
    (Hag : (fst (fst l0) <> a1 /\ fst (fst l0) <> a2 \/ snd (fst l0) = 0)
           /\ (fst (snd l0) <> a1 /\ fst (snd l0) <> a2 \/ snd (snd l0) = 0))
    (aa ab i : nat) :
  link_end_b l0 (bound_port_of_pos aa ab a1 a2 i) = false.
Proof.
  destruct Hag as [H1 H2].
  assert (Hport : 1 <= snd (bound_port_of_pos aa ab a1 a2 i)).
  { apply (bound_port_of_pos_port_pos aa ab a1 a2 i). }
  destruct (bound_port_of_pos_agent aa ab a1 a2 i) as [Hz | Hz].
  - apply (link_end_b_false_of_mixed l0 (bound_port_of_pos aa ab a1 a2 i)).
    + destruct H1 as [[Hx1 Hx2] | Hp].
      * left. rewrite Hz. exact Hx1.
      * right. rewrite Hp. lia.
    + destruct H2 as [[Hy1 Hy2] | Hp].
      * left. rewrite Hz. exact Hy1.
      * right. rewrite Hp. lia.
  - apply (link_end_b_false_of_mixed l0 (bound_port_of_pos aa ab a1 a2 i)).
    + destruct H1 as [[Hx1 Hx2] | Hp].
      * left. rewrite Hz. exact Hx2.
      * right. rewrite Hp. lia.
    + destruct H2 as [[Hy1 Hy2] | Hp].
      * left. rewrite Hz. exact Hy2.
      * right. rewrite Hp. lia.
Qed.

(** [resolve_wire_endpoint_ho] is unchanged by [add_link] when the added
    link's endpoints are each non-pair or main ports and the starting port is
    not an end of the added link. *)
Lemma resolve_wire_endpoint_ho_add_link_mixed (N : Net lam_agent) (l0 : port_ref * port_ref)
    (a1 a2 : nat) (r : Rule lam_agent) (n : nat) (b : port_ref)
    (Hag : (fst (fst l0) <> a1 /\ fst (fst l0) <> a2 \/ snd (fst l0) = 0)
           /\ (fst (snd l0) <> a1 /\ fst (snd l0) <> a2 \/ snd (snd l0) = 0))
    (Hbl : link_end_b l0 b = false) :
  resolve_wire_endpoint_ho lam_agent lam_arity (add_link N l0) a1 a2 r n b
    = resolve_wire_endpoint_ho lam_agent lam_arity N a1 a2 r n b.
Proof.
  revert b Hbl.
  induction n as [|n' IH].
  { intros b Hbl. simpl. reflexivity. }
  { intros b0 Hbl0.
    simpl.
    change (far_endpoint lam_agent (add_link N l0) b0) with (far_endpoint_in lam_agent (l0 :: nt_links N) b0).
    rewrite (far_endpoint_in_add_link (nt_links N) l0 b0 Hbl0).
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
                        | Some pr => Some (freshen_pr lam_agent (add_link N l0) pr)
                        end
                    end
                end
            | Some e' => resolve_wire_endpoint_ho lam_agent lam_arity (add_link N l0) a1 a2 r n' e'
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
      { destruct (wire_partner_of lam_agent lam_arity a1 a2 r e) as [e' | ] eqn:He'.
        { apply IH.
          destruct Hag as [H1 H2].
          destruct e' as [z s].
          assert (Hbnd : z = a1 \/ z = a2).
          { assert (Hb := wire_partner_of_is_bound lam_agent lam_arity a1 a2 r e (z, s) He').
            simpl in Hb. exact Hb. }
          assert (Hport : 1 <= s).
          { assert (Hp := wire_partner_of_port_pos lam_agent lam_arity a1 a2 r e (z, s) He').
            simpl in Hp. exact Hp. }
          destruct Hbnd as [Hz | Hz]; subst z.
          - apply (link_end_b_false_of_mixed l0 (a1, s)).
            + destruct H1 as [[Hx1 Hx2] | Hp1].
              * left. exact Hx1.
              * right. rewrite Hp1. simpl. lia.
            + destruct H2 as [[Hy1 Hy2] | Hp2].
              * left. exact Hy1.
              * right. rewrite Hp2. simpl. lia.
          - apply (link_end_b_false_of_mixed l0 (a2, s)).
            + destruct H1 as [[Hx1 Hx2] | Hp1].
              * left. exact Hx2.
              * right. rewrite Hp1. simpl. lia.
            + destruct H2 as [[Hy1 Hy2] | Hp2].
              * left. exact Hy2.
              * right. rewrite Hp2. simpl. lia. }
        { exact (handoff_expr_add_link N l0
                 (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r)))
                 a1 a2 r e). } }
      { reflexivity. } }
    { reflexivity. } }
Qed.

(** [wire_link] is unchanged by [add_link] when the added link's endpoints
    are each non-pair or main ports. *)
Lemma wire_link_add_link_mixed (N : Net lam_agent) (l0 : port_ref * port_ref)
    (a1 a2 : nat) (r : Rule lam_agent) (c : connection lam_agent)
    (Hag : (fst (fst l0) <> a1 /\ fst (fst l0) <> a2 \/ snd (fst l0) = 0)
           /\ (fst (snd l0) <> a1 /\ fst (snd l0) <> a2 \/ snd (snd l0) = 0)) :
  wire_link lam_agent lam_arity (add_link N l0) a1 a2 r c
    = wire_link lam_agent lam_arity N a1 a2 r c.
Proof.
  unfold wire_link.
  destruct (wire_positions lam_agent c) as [[i j]|]; [|reflexivity].
  rewrite (resolve_wire_endpoint_ho_add_link_mixed N l0 a1 a2 r (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
             (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i)
             Hag (link_end_b_false_of_bound_port_mixed l0 a1 a2 Hag (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) i)).
  rewrite (resolve_wire_endpoint_ho_add_link_mixed N l0 a1 a2 r (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
             (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 j)
             Hag (link_end_b_false_of_bound_port_mixed l0 a1 a2 Hag (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) j)).
  reflexivity.
Qed.

(** [wire_links] is unchanged by [add_link] when the added link's endpoints
    are each non-pair or main ports. *)
Lemma wire_links_add_link_mixed (N : Net lam_agent) (l0 : port_ref * port_ref)
    (a1 a2 : nat) (r : Rule lam_agent)
    (Hag : (fst (fst l0) <> a1 /\ fst (fst l0) <> a2 \/ snd (fst l0) = 0)
           /\ (fst (snd l0) <> a1 /\ fst (snd l0) <> a2 \/ snd (snd l0) = 0)) :
  wire_links lam_agent lam_arity (add_link N l0) a1 a2 r
    = wire_links lam_agent lam_arity N a1 a2 r.
Proof.
  unfold wire_links.
  f_equal.
  apply flat_map_congr.
  intros c _.
  rewrite (wire_link_add_link_mixed N l0 a1 a2 r c Hag).
  reflexivity.
Qed.

(** The kept-link filter of [splice_links] keeps a link whose endpoints are
    each non-pair or main ports (and whose first endpoint agent avoids the
    pair, so it is not the main-main link). *)
Lemma splice_keep_add_link_mixed (a1 a2 : nat) (r : Rule lam_agent)
    (l0 : port_ref * port_ref)
    (Hag : (fst (fst l0) <> a1 /\ fst (fst l0) <> a2 \/ snd (fst l0) = 0)
           /\ (fst (snd l0) <> a1 /\ fst (snd l0) <> a2 \/ snd (snd l0) = 0))
    (Hmm1 : fst (fst l0) <> a1) (Hmm2 : fst (fst l0) <> a2) :
  negb (is_main_main_link a1 a2 l0)
  && negb (link_incident_wire_bound lam_agent lam_arity a1 a2 r l0) = true.
Proof.
  rewrite (is_main_main_link_false_of_first_ne a1 a2 l0 Hmm1 Hmm2).
  rewrite (link_incident_wire_bound_false_of_mixed a1 a2 r l0 Hag).
  reflexivity.
Qed.

(** [splice_links] prepends a canonical link whose endpoints are each
    non-pair or main ports (first endpoint agent avoiding the pair),
    unchanged. *)
Lemma splice_links_add_link_mixed (N : Net lam_agent) (l0 : port_ref * port_ref)
    (a1 a2 : nat) (r : Rule lam_agent)
    (Hag : (fst (fst l0) <> a1 /\ fst (fst l0) <> a2 \/ snd (fst l0) = 0)
           /\ (fst (snd l0) <> a1 /\ fst (snd l0) <> a2 \/ snd (snd l0) = 0))
    (Hmm1 : fst (fst l0) <> a1) (Hmm2 : fst (fst l0) <> a2)
    (Hcan : l0 = mk_link (fst l0) (snd l0)) :
  splice_links lam_agent lam_arity (add_link N l0) a1 a2 r
    = l0 :: splice_links lam_agent lam_arity N a1 a2 r.
Proof.
  assert (Hfil : filter (fun l : port_ref * port_ref => negb (is_main_main_link a1 a2 l)
                          && negb (link_incident_wire_bound lam_agent lam_arity a1 a2 r l))
                        (l0 :: nt_links N)
              = l0 :: filter (fun l : port_ref * port_ref => negb (is_main_main_link a1 a2 l)
                          && negb (link_incident_wire_bound lam_agent lam_arity a1 a2 r l))
                        (nt_links N)).
  { change ((if negb (is_main_main_link a1 a2 l0) && negb (link_incident_wire_bound lam_agent lam_arity a1 a2 r l0)
            then l0 :: filter (fun l : port_ref * port_ref => negb (is_main_main_link a1 a2 l)
                               && negb (link_incident_wire_bound lam_agent lam_arity a1 a2 r l)) (nt_links N)
            else filter (fun l : port_ref * port_ref => negb (is_main_main_link a1 a2 l)
                               && negb (link_incident_wire_bound lam_agent lam_arity a1 a2 r l)) (nt_links N))
            = l0 :: filter (fun l : port_ref * port_ref => negb (is_main_main_link a1 a2 l)
                               && negb (link_incident_wire_bound lam_agent lam_arity a1 a2 r l)) (nt_links N)).
    rewrite (splice_keep_add_link_mixed a1 a2 r l0 Hag Hmm1 Hmm2).
    reflexivity. }
  assert (Hmap1 : map (fun l : port_ref * port_ref =>
      mk_link (fst (rewire_link lam_agent lam_arity (add_link N l0) a1 a2 r l))
              (snd (rewire_link lam_agent lam_arity (add_link N l0) a1 a2 r l)))
      (filter (fun l : port_ref * port_ref => negb (is_main_main_link a1 a2 l)
               && negb (link_incident_wire_bound lam_agent lam_arity a1 a2 r l)) (nt_links N))
    = map (fun l : port_ref * port_ref =>
      mk_link (fst (rewire_link lam_agent lam_arity N a1 a2 r l))
              (snd (rewire_link lam_agent lam_arity N a1 a2 r l)))
      (filter (fun l : port_ref * port_ref => negb (is_main_main_link a1 a2 l)
               && negb (link_incident_wire_bound lam_agent lam_arity a1 a2 r l)) (nt_links N))).
  { apply map_congr.
    intros l _.
    rewrite (rewire_link_add_link N l0 a1 a2 r l).
    reflexivity. }
  assert (Hmap2 : map (fun l : port_ref * port_ref =>
      mk_link (freshen_pr lam_agent (add_link N l0) (fst l)) (freshen_pr lam_agent (add_link N l0) (snd l)))
      (nt_links (ru_rhs r))
    = map (fun l : port_ref * port_ref =>
      mk_link (freshen_pr lam_agent N (fst l)) (freshen_pr lam_agent N (snd l)))
      (nt_links (ru_rhs r))).
  { apply map_congr.
    intros l _.
    rewrite (freshen_pr_add_link N l0 (fst l)).
    rewrite (freshen_pr_add_link N l0 (snd l)).
    reflexivity. }
  unfold splice_links.
  change (nt_links (add_link N l0)) with (l0 :: nt_links N).
  rewrite Hfil.
  cbn [map].
  rewrite (rewire_link_add_link N l0 a1 a2 r l0).
  rewrite (rewire_link_fix_of_mixed a1 a2 r N l0 Hag).
  rewrite <- Hcan.
  rewrite Hmap1, Hmap2.
  rewrite (wire_links_add_link_mixed N l0 a1 a2 r Hag).
  reflexivity.
Qed.

(** [raw_splice] prepends a canonical link whose endpoints are each
    non-pair or main ports (first endpoint agent avoiding the pair),
    unchanged. *)
Lemma raw_splice_add_link_comm_mixed (N : Net lam_agent) (l0 : port_ref * port_ref)
    (a1 a2 : nat) (r : Rule lam_agent)
    (Hag : (fst (fst l0) <> a1 /\ fst (fst l0) <> a2 \/ snd (fst l0) = 0)
           /\ (fst (snd l0) <> a1 /\ fst (snd l0) <> a2 \/ snd (snd l0) = 0))
    (Hmm1 : fst (fst l0) <> a1) (Hmm2 : fst (fst l0) <> a2)
    (Hcan : l0 = mk_link (fst l0) (snd l0)) :
  raw_splice lam_agent lam_arity (add_link N l0) a1 a2 r
    = add_link (raw_splice lam_agent lam_arity N a1 a2 r) l0.
Proof.
  unfold raw_splice, add_link.
  f_equal.
  apply splice_links_add_link_mixed; assumption.
Qed.

(** One step lifts through a fresh [add_link] whose endpoints are free and
    each non-pair or main ports relative to the fired pair: the same pair
    fires in the extended net, the link survives the splice unchanged
    ([raw_splice_add_link_comm_mixed]), and [net_iso_add_link] transports it.
    The target link is the [ni_map]-transport of the source link. *)
Definition step_add_link (N N' : Net lam_agent) (l0 : port_ref * port_ref)
    (H : step lam_agent lam_system N N')
    (Hfree1 : is_free lam_agent lam_arity N (fst l0))
    (Hfree2 : is_free lam_agent lam_arity N (snd l0))
    (Hcan : l0 = mk_link (fst l0) (snd l0))
    (Hends : fst l0 <> snd l0)
    (Hag : forall a b, is_active_pair lam_agent lam_arity N a b ->
            ((fst (fst l0) <> a /\ fst (fst l0) <> b \/ snd (fst l0) = 0)
             /\ (fst (snd l0) <> a /\ fst (snd l0) <> b \/ snd (snd l0) = 0)
             /\ fst (fst l0) <> a /\ fst (fst l0) <> b)) :
  { l0' : port_ref * port_ref & step lam_agent lam_system (add_link N l0) (add_link N' l0') }.
Proof.
  destruct H as [N N' a b alpha beta r Hwf Hap Hla Hlb Hr Hlhs Hiso].
  destruct (Hag a b Hap) as [Hag1 [Hag2 [Hmm1 Hmm2]]].
  exists (mk_link (ni_map Hiso (fst (fst l0)), snd (fst l0))
                  (ni_map Hiso (fst (snd l0)), snd (snd l0))).
  refine (step_intro lam_agent lam_system (add_link N l0)
           (add_link N' (mk_link (ni_map Hiso (fst (fst l0)), snd (fst l0))
                                 (ni_map Hiso (fst (snd l0)), snd (snd l0))))
           a b alpha beta r _ _ _ _ Hr Hlhs _).
  - exact (add_link_pres_wf N l0 Hwf Hfree1 Hfree2 Hcan Hends).
  - exact (add_link_pres_active_pair N l0 a b Hap).
  - exact Hla.
  - exact Hlb.
  - change (sys_arity lam_system) with lam_arity.
    rewrite (raw_splice_add_link_comm_mixed N l0 a b r (conj Hag1 Hag2) Hmm1 Hmm2 Hcan).
    apply (net_iso_add_link (raw_splice lam_agent lam_arity N a b r) N' l0
             (mk_link (ni_map Hiso (fst (fst l0)), snd (fst l0))
                      (ni_map Hiso (fst (snd l0)), snd (snd l0))) Hiso).
    reflexivity.
Qed.

(** [mk_link (k, 1) (x, 0)] is the pair in that order when [k < x]
    (agent id decides the lexicographic order). *)
Lemma mk_link_frame_lt (k x : nat) (H : k < x) :
  mk_link (k, 1) (x, 0) = ((k, 1), (x, 0)).
Proof.
  unfold mk_link, PortRefOrder.leb.
  destruct (Nat.eqb k x) eqn:E.
  - exfalso. apply (proj1 (Nat.eqb_eq k x)) in E. lia.
  - destruct (Nat.ltb k x) eqn:L.
    + reflexivity.
    + exfalso. apply (proj1 (Nat.ltb_ge k x)) in L. lia.
Qed.

(** Freeness lifts through [add_agent] for ports of other agents. *)
Lemma is_free_add_agent (N : Net lam_agent) (k : nat) (lbl : lam_agent) (pr : port_ref)
    (Hk : fst pr <> k)
    (Hfree : is_free lam_agent lam_arity N pr) :
  is_free lam_agent lam_arity (add_agent N k lbl) pr.
Proof.
  destruct Hfree as [la [Hla [Hb Hpu]]].
  exists la. split; [|split].
  - unfold add_agent, agent_label. simpl.
    destruct (Nat.eqb k (agent_of pr)) eqn:E.
    + exfalso. apply Hk. apply (proj1 (Nat.eqb_eq k (agent_of pr))) in E. symmetry. exact E.
    + exact Hla.
  - exact Hb.
  - intro Hpu'. apply Hpu. exact Hpu'.
Qed.

(** The fresh agent's port 1 is free in [add_agent N k A] ([k] fresh, [N]
    well-formed). *)
Lemma is_free_add_agent_head (N : Net lam_agent) (k : nat)
    (Hfresh : ~ has_agent lam_agent N k)
    (Hwf : well_formed lam_agent lam_arity N) :
  is_free lam_agent lam_arity (add_agent N k A) (k, 1).
Proof.
  exists A.
  split; [|split].
  - unfold add_agent, agent_label. simpl. rewrite Nat.eqb_refl. reflexivity.
  - unfold lam_arity. simpl. lia.
  - intros [l [Hl Hend]].
    unfold add_agent in Hl. simpl in Hl.
    destruct l as [[a p] [b q]]. simpl in Hend.
    destruct (wf_link_agents lam_agent lam_arity N Hwf a b p q Hl) as [Ha Hb].
    destruct Hend as [Heq | Heq]; injection Heq as Ha' _; [subst a | subst b];
    apply Hfresh; assumption.
Qed.

(** An active pair in [add_agent N k A] does not involve the fresh agent [k]. *)
Lemma active_pair_add_agent_ne (N : Net lam_agent) (k a b : nat)
    (Hwf : well_formed lam_agent lam_arity N)
    (Hfresh : ~ has_agent lam_agent N k)
    (H : is_active_pair lam_agent lam_arity (add_agent N k A) a b) :
  a <> k /\ b <> k.
Proof.
  destruct H as [_ [_ [_ Hl]]].
  unfold has_link, add_agent in Hl. simpl in Hl.
  split.
  - intro Heq. subst a. apply Hfresh.
    destruct Hl as [Hl | Hl].
    + apply (proj1 (wf_link_agents lam_agent lam_arity N Hwf k b 0 0 Hl)).
    + apply (proj2 (wf_link_agents lam_agent lam_arity N Hwf b k 0 0 Hl)).
  - intro Heq. subst b. apply Hfresh.
    destruct Hl as [Hl | Hl].
    + apply (proj2 (wf_link_agents lam_agent lam_arity N Hwf a k 0 0 Hl)).
    + apply (proj1 (wf_link_agents lam_agent lam_arity N Hwf k a 0 0 Hl)).
Qed.

(**************************************************************************)
(** ** The [Abs] frame link through a step *)

(** [mk_link (k, 1) (y, p)] is the pair in that order when [k < y]. *)
Lemma mk_link_frame_lt_p (k y p : nat) (H : k < y) :
  mk_link (k, 1) (y, p) = ((k, 1), (y, p)).
Proof.
  unfold mk_link, PortRefOrder.leb.
  destruct (Nat.eqb k y) eqn:E.
  - exfalso. apply (proj1 (Nat.eqb_eq k y)) in E. lia.
  - destruct (Nat.ltb k y) eqn:L.
    + reflexivity.
    + exfalso. apply (proj1 (Nat.ltb_ge k y)) in L. lia.
Qed.

(** A net isomorphism lifts over a frame link [((k, 1), (x, p))]: the map
    fixes the fresh frame agent [k] (fresh in both nets) and transports the
    other endpoint by [ni_map]. *)
Lemma net_iso_add_link_frame (N N' : Net lam_agent) (k x : nat) (p : nat)
    (H : net_iso lam_agent lam_arity N N')
    (HfreshN : ~ has_agent lam_agent N k) (HfreshN' : ~ has_agent lam_agent N' k)
    (Hwf : well_formed lam_agent lam_arity N) (Hx : has_agent lam_agent N x) :
  net_iso lam_agent lam_arity (add_link N ((k, 1), (x, p)))
                              (add_link N' (mk_link (k, 1) (ni_map H x, p))).
Proof.
  set (f := fun v => if Nat.eqb v k then k else ni_map H v).
  assert (Hf_k : f k = k).
  { unfold f. rewrite Nat.eqb_refl. reflexivity. }
  assert (Hf_ne : forall v, v <> k -> f v = ni_map H v).
  { intros v Hv. unfold f. destruct (Nat.eqb v k) eqn:Hb.
    - exfalso. apply Hv. apply (proj1 (Nat.eqb_eq v k)). exact Hb.
    - reflexivity. }
  assert (Hxk : x <> k).
  { intro Heq. subst x. apply HfreshN. exact Hx. }
  assert (Hnk : forall a, has_agent lam_agent N a -> a <> k).
  { intros a Ha Heq. subst a. apply HfreshN. exact Ha. }
  refine (mkNetIso f _ _ _).
  - unfold add_link. simpl.
    replace (map (fun q : nat * lam_agent => (f (fst q), snd q)) (nt_agents N))
       with (map (fun q : nat * lam_agent => (ni_map H (fst q), snd q)) (nt_agents N)).
    { exact (ni_agents H). }
    apply map_congr.
    intros q Hq. simpl.
    f_equal. symmetry. apply Hf_ne. apply Hnk.
    apply (proj2 (has_agent_In lam_agent N (fst q))).
    apply (In_map fst (nt_agents N) q). exact Hq.
  - intros a1 a2 Ha1 Ha2 Heq.
    destruct (Nat.eqb a1 k) eqn:Hb1; destruct (Nat.eqb a2 k) eqn:Hb2.
    + apply (proj1 (Nat.eqb_eq a1 k)) in Hb1.
      apply (proj1 (Nat.eqb_eq a2 k)) in Hb2.
      rewrite Hb1, Hb2. reflexivity.
    + exfalso.
      apply (proj1 (Nat.eqb_eq a1 k)) in Hb1. subst a1.
      apply (proj1 (Nat.eqb_neq a2 k)) in Hb2.
      rewrite Hf_k in Heq.
      rewrite (Hf_ne a2 Hb2) in Heq.
      apply HfreshN'. rewrite Heq.
      apply (net_iso_agent_fwd lam_agent lam_arity N N' H a2).
      exact Ha2.
    + exfalso.
      apply (proj1 (Nat.eqb_neq a1 k)) in Hb1.
      apply (proj1 (Nat.eqb_eq a2 k)) in Hb2. subst a2.
      rewrite (Hf_ne a1 Hb1) in Heq.
      rewrite Hf_k in Heq.
      apply HfreshN'. rewrite <- Heq.
      apply (net_iso_agent_fwd lam_agent lam_arity N N' H a1).
      exact Ha1.
    + apply (ni_inj H).
      * exact Ha1.
      * exact Ha2.
      * rewrite (Hf_ne a1 (proj1 (Nat.eqb_neq a1 k) Hb1)) in Heq.
        rewrite (Hf_ne a2 (proj1 (Nat.eqb_neq a2 k) Hb2)) in Heq.
        exact Heq.
  - unfold add_link. simpl.
    assert (Hmap : map (fun l : nat * nat * (nat * nat) => mk_link (f (fst (fst l)), snd (fst l)) (f (fst (snd l)), snd (snd l))) (nt_links N)
                   = map (fun l : nat * nat * (nat * nat) => mk_link (ni_map H (fst (fst l)), snd (fst l)) (ni_map H (fst (snd l)), snd (snd l))) (nt_links N)).
    { apply map_congr.
      intros l Hl.
      destruct l as [[a q] [b r0]]. simpl.
      assert (Hag : has_agent lam_agent N a /\ has_agent lam_agent N b).
      { apply (wf_link_agents lam_agent lam_arity N Hwf a b q r0 Hl). }
      f_equal.
      + f_equal. apply Hf_ne. apply (Hnk a). apply (proj1 Hag).
      + f_equal. apply Hf_ne. apply (Hnk b). apply (proj2 Hag). }
    rewrite Hmap.
    apply Permutation_cons.
    { rewrite Hf_k. rewrite (Hf_ne x Hxk). reflexivity. }
    exact (ni_links H).
Qed.

(** Freeness of a port of an agent other than the fired pair survives a
    splice: kept links rewire only boundary ports, freshened links and wire
    links use fresh ids or ports already used in the source net. *)
Lemma raw_splice_pres_free_nonpair (N : Net lam_agent) (a1 a2 : nat) (r : Rule lam_agent) (y p : nat)
    (Hfree : is_free lam_agent lam_arity N (y, p))
    (Hy1 : y <> a1) (Hy2 : y <> a2) (Hneq : a1 <> a2)
    (Hwf : well_formed lam_agent lam_arity N) :
  is_free lam_agent lam_arity (raw_splice lam_agent lam_arity N a1 a2 r) (y, p).
Proof.
  destruct Hfree as [la [Hla [Hrange Hpu]]].
  change (agent_of (y, p)) with y in Hla.
  change (port_of (y, p)) with p in Hrange.
  assert (Hy_agent : has_agent lam_agent N y).
  { unfold has_agent. rewrite Hla. discriminate. }
  assert (Hle : y <= max_agent_id lam_agent N).
  { exact (agent_id_le_max_agent_id lam_agent N y Hy_agent). }
  exists la.
  split; [|split].
  - change (agent_of (y, p)) with y.
    exact (raw_splice_agent_label_kept lam_agent lam_arity N a1 a2 r Hwf y la Hy1 Hy2 Hla).
  - change (port_of (y, p)) with p. exact Hrange.
  - intros [l [Hl Hend]].
    unfold raw_splice, splice_links in Hl.
    simpl in Hl.
    apply in_app_iff in Hl. destruct Hl as [Hl | Hl].
    + apply in_map_iff in Hl.
      destruct Hl as [l0 [Hl0 Hl0in]].
      apply filter_In in Hl0in.
      destruct Hl0in as [Hl0in _].
      rewrite <- Hl0 in Hend. unfold link_end, mk_link in Hend.
      destruct (PortRefOrder.leb (rewire_endpoint lam_agent lam_arity N a1 a2 r (fst l0))
                                 (rewire_endpoint lam_agent lam_arity N a1 a2 r (snd l0))); simpl in Hend.
      * destruct Hend as [Hend | Hend].
        -- destruct (rewire_endpoint_cases lam_agent lam_arity N a1 a2 r Hneq (fst l0)) as [Hrw | [pr0 Hrw]].
           ++ apply Hpu. exists l0. split; [exact Hl0in | left; rewrite <- Hrw; exact Hend].
           ++ assert (Hgt := fresh_id_gt_max lam_agent N (fst pr0)).
              rewrite Hrw in Hend.
              assert (Hfy : fresh_id lam_agent N (fst pr0) = y).
              { simpl in Hend. injection Hend as Hfy _. exact Hfy. }
              lia.
        -- destruct (rewire_endpoint_cases lam_agent lam_arity N a1 a2 r Hneq (snd l0)) as [Hrw | [pr0 Hrw]].
           ++ apply Hpu. exists l0. split; [exact Hl0in | right; rewrite <- Hrw; exact Hend].
           ++ assert (Hgt := fresh_id_gt_max lam_agent N (fst pr0)).
              rewrite Hrw in Hend.
              assert (Hfy : fresh_id lam_agent N (fst pr0) = y).
              { simpl in Hend. injection Hend as Hfy _. exact Hfy. }
              lia.
      * destruct Hend as [Hend | Hend].
        -- destruct (rewire_endpoint_cases lam_agent lam_arity N a1 a2 r Hneq (snd l0)) as [Hrw | [pr0 Hrw]].
           ++ apply Hpu. exists l0. split; [exact Hl0in | right; rewrite <- Hrw; exact Hend].
           ++ assert (Hgt := fresh_id_gt_max lam_agent N (fst pr0)).
              rewrite Hrw in Hend.
              assert (Hfy : fresh_id lam_agent N (fst pr0) = y).
              { simpl in Hend. injection Hend as Hfy _. exact Hfy. }
              lia.
        -- destruct (rewire_endpoint_cases lam_agent lam_arity N a1 a2 r Hneq (fst l0)) as [Hrw | [pr0 Hrw]].
           ++ apply Hpu. exists l0. split; [exact Hl0in | left; rewrite <- Hrw; exact Hend].
           ++ assert (Hgt := fresh_id_gt_max lam_agent N (fst pr0)).
              rewrite Hrw in Hend.
              assert (Hfy : fresh_id lam_agent N (fst pr0) = y).
              { simpl in Hend. injection Hend as Hfy _. exact Hfy. }
              lia.
    + apply in_app_iff in Hl. destruct Hl as [Hl | Hl].
      * apply in_map_iff in Hl.
        destruct Hl as [l0 [Hl0 _]].
        rewrite <- Hl0 in Hend. unfold link_end, mk_link in Hend.
        destruct (PortRefOrder.leb (freshen_pr lam_agent N (fst l0)) (freshen_pr lam_agent N (snd l0))); simpl in Hend.
        -- destruct Hend as [Hend | Hend].
          ++ assert (Hfy : fresh_id lam_agent N (fst (fst l0)) = y).
             { unfold freshen_pr in Hend. simpl in Hend. injection Hend as Hfy _. exact Hfy. }
             pose proof (fresh_id_gt_max lam_agent N (fst (fst l0))) as Hgt. lia.
          ++ assert (Hfy : fresh_id lam_agent N (fst (snd l0)) = y).
             { unfold freshen_pr in Hend. simpl in Hend. injection Hend as Hfy _. exact Hfy. }
             pose proof (fresh_id_gt_max lam_agent N (fst (snd l0))) as Hgt. lia.
        -- destruct Hend as [Hend | Hend].
          ++ assert (Hfy : fresh_id lam_agent N (fst (snd l0)) = y).
             { unfold freshen_pr in Hend. simpl in Hend. injection Hend as Hfy _. exact Hfy. }
             pose proof (fresh_id_gt_max lam_agent N (fst (snd l0))) as Hgt. lia.
          ++ assert (Hfy : fresh_id lam_agent N (fst (fst l0)) = y).
             { unfold freshen_pr in Hend. simpl in Hend. injection Hend as Hfy _. exact Hfy. }
             pose proof (fresh_id_gt_max lam_agent N (fst (fst l0))) as Hgt. lia.
      * apply In_remove_dup_links in Hl.
        unfold wire_links in Hl.
        apply in_flat_map in Hl.
        destruct Hl as [c [Hc Hwl]].
        destruct (wire_link lam_agent lam_arity N a1 a2 r c) as [l' | ] eqn:Hwl_eq.
        { simpl in Hwl. destruct Hwl as [Heq | []]. subst l'.
          destruct (wire_link_Some_char lam_agent lam_arity N a1 a2 r c l Hwl_eq)
            as [i [j [qi [qj [Hwp [Hri [Hrj Hl_mk]]]]]]].
          rewrite Hl_mk in Hend. unfold link_end, mk_link in Hend.
          destruct (PortRefOrder.leb qi qj); simpl in Hend.
          - destruct Hend as [Hend | Hend].
            + assert (Hsplit := resolve_ho_split lam_agent lam_arity N a1 a2 r
                 (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
                 (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i) qi Hri).
              destruct Hsplit as [Hplain | Hfresh].
              * destruct (resolve_wire_endpoint_Some_in_N lam_agent lam_arity N a1 a2 r
                            (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
                            (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i) qi Hplain)
                   as [li [Hli Hend_li]].
                apply Hpu. exists li. split; [exact Hli | rewrite <- Hend; exact Hend_li].
              * destruct Hfresh as [pr0 [[c0 [Hc0 Hhp0]] Hfresh_eq]].
                rewrite Hend in Hfresh_eq. unfold freshen_pr in Hfresh_eq. simpl in Hfresh_eq.
                assert (Hfy : fresh_id lam_agent N (fst pr0) = y).
                { injection Hfresh_eq as Hfy _. symmetry. exact Hfy. }
                pose proof (fresh_id_gt_max lam_agent N (fst pr0)) as Hgt. lia.
            + assert (Hsplit := resolve_ho_split lam_agent lam_arity N a1 a2 r
                 (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
                 (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 j) qj Hrj).
              destruct Hsplit as [Hplain | Hfresh].
              * destruct (resolve_wire_endpoint_Some_in_N lam_agent lam_arity N a1 a2 r
                            (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
                            (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 j) qj Hplain)
                   as [li [Hli Hend_li]].
                apply Hpu. exists li. split; [exact Hli | rewrite <- Hend; exact Hend_li].
              * destruct Hfresh as [pr0 [[c0 [Hc0 Hhp0]] Hfresh_eq]].
                rewrite Hend in Hfresh_eq. unfold freshen_pr in Hfresh_eq. simpl in Hfresh_eq.
                assert (Hfy : fresh_id lam_agent N (fst pr0) = y).
                { injection Hfresh_eq as Hfy _. symmetry. exact Hfy. }
                pose proof (fresh_id_gt_max lam_agent N (fst pr0)) as Hgt. lia.
          - destruct Hend as [Hend | Hend].
            + assert (Hsplit := resolve_ho_split lam_agent lam_arity N a1 a2 r
                 (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
                 (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 j) qj Hrj).
              destruct Hsplit as [Hplain | Hfresh].
              * destruct (resolve_wire_endpoint_Some_in_N lam_agent lam_arity N a1 a2 r
                            (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
                            (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 j) qj Hplain)
                   as [li [Hli Hend_li]].
                apply Hpu. exists li. split; [exact Hli | rewrite <- Hend; exact Hend_li].
              * destruct Hfresh as [pr0 [[c0 [Hc0 Hhp0]] Hfresh_eq]].
                rewrite Hend in Hfresh_eq. unfold freshen_pr in Hfresh_eq. simpl in Hfresh_eq.
                assert (Hfy : fresh_id lam_agent N (fst pr0) = y).
                { injection Hfresh_eq as Hfy _. symmetry. exact Hfy. }
                pose proof (fresh_id_gt_max lam_agent N (fst pr0)) as Hgt. lia.
            + assert (Hsplit := resolve_ho_split lam_agent lam_arity N a1 a2 r
                 (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
                 (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i) qi Hri).
              destruct Hsplit as [Hplain | Hfresh].
              * destruct (resolve_wire_endpoint_Some_in_N lam_agent lam_arity N a1 a2 r
                            (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
                            (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i) qi Hplain)
                   as [li [Hli Hend_li]].
                apply Hpu. exists li. split; [exact Hli | rewrite <- Hend; exact Hend_li].
              * destruct Hfresh as [pr0 [[c0 [Hc0 Hhp0]] Hfresh_eq]].
                rewrite Hend in Hfresh_eq. unfold freshen_pr in Hfresh_eq. simpl in Hfresh_eq.
                assert (Hfy : fresh_id lam_agent N (fst pr0) = y).
                { injection Hfresh_eq as Hfy _. symmetry. exact Hfy. }
                pose proof (fresh_id_gt_max lam_agent N (fst pr0)) as Hgt. lia. }
        { simpl in Hwl. destruct Hwl. }
Qed.

(** A fresh hand-off target produced by [resolve_wire_endpoint_ho] comes from
    a link of [N] ending at a boundary port whose connection hands off to
    that target. *)
Lemma resolve_ho_fresh_link (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat)
    (r : Rule A) (Hwf : well_formed A Ar N) :
  forall n b e, resolve_wire_endpoint_ho A Ar N a1 a2 r n b = Some e ->
    is_fresh_handoff_target A Ar N r e ->
    exists j f li pr, bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 f = Some j
                   /\ exists c, conn_of_bound A (ru_conn r) j = Some c /\ In c (ru_conn r)
                              /\ handoff_port A c = Some pr /\ e = freshen_pr A N pr
                   /\ In li (nt_links N) /\ link_end li f.
Proof.
  induction n as [|n' IH]; intros b e Hres Hfresh.
  - inversion Hres.
  - simpl in Hres.
    destruct (far_endpoint A N b) as [f | ] eqn:Hfe; [|inversion Hres].
    destruct (is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 f) eqn:Hib.
    + destruct (wire_partner_of A Ar a1 a2 r f) as [fp | ] eqn:Hwp.
      * exact (IH fp e Hres Hfresh).
      * destruct (bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 f) as [i | ] eqn:Hbp.
        -- destruct (conn_of_bound A (ru_conn r) i) as [c | ] eqn:Hcb; [|inversion Hres].
           destruct (handoff_port A c) as [pr | ] eqn:Hhp; [|inversion Hres].
           change (Some (freshen_pr A N pr) = Some e) in Hres.
           injection Hres as He. subst e.
           destruct (far_endpoint_in_Some A (nt_links N) b f Hfe) as [li [Hli [Hli_b Hli_f]]].
           exists i, f, li, pr. split; [exact Hbp | ].
           exists c. split; [exact Hcb | split].
           { exact (proj1 (find_some (fun c0 : connection A => conn_contains_bound A c0 i) (ru_conn r) Hcb)). }
           { split; [exact Hhp | split; [reflexivity | split; [exact Hli | exact Hli_f]]]. }
        -- inversion Hres.
    + change (Some f = Some e) in Hres. injection Hres as He. subst e.
      exfalso.
      destruct Hfresh as [pr [[c0 [Hc0 Hhp0]] Hfresh_eq]].
      unfold freshen_pr in Hfresh_eq. simpl in Hfresh_eq.
      destruct f as [u v]. simpl in Hfresh_eq. injection Hfresh_eq as Hfy _.
      destruct (far_endpoint_in_Some A (nt_links N) b (u, v) Hfe) as [li [Hli [Hli_b Hli_f]]].
      assert (Hag : has_agent A N u).
      { destruct li as [[x p] [y q]]. simpl in Hli_f.
        destruct (wf_link_agents A Ar N Hwf x y p q Hli) as [Hx Hy].
        destruct Hli_f as [Heq | Heq]; injection Heq as He _; [subst x | subst y]; assumption. }
      pose proof (fresh_id_gt_max A N (fst pr)) as Hgt.
      pose proof (agent_id_le_max_agent_id A N u Hag) as Hle. lia.
Qed.

(** [freshen_pr] is injective in the port reference ([fresh_id] is
    [max_agent_id + 1 + x]). *)
Lemma freshen_pr_inj (N : Net lam_agent) (pr1 pr2 : port_ref)
    (H : freshen_pr lam_agent N pr1 = freshen_pr lam_agent N pr2) : pr1 = pr2.
Proof.
  destruct pr1 as [u1 v1]. destruct pr2 as [u2 v2].
  unfold freshen_pr, fresh_id in H. simpl in H.
  injection H as H1 H2. f_equal; lia.
Qed.

(** A hand-off port determines its connection uniquely (the [agent_flat]
    list of a [conn_valid] rule is duplicate-free). *)
Lemma handoff_port_unique_conn (r : Rule lam_agent)
    (Hconn : conn_valid lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r))
    (Hrhs : well_formed lam_agent lam_arity (ru_rhs r))
    (c1 c2 : connection lam_agent) (pr : port_ref)
    (Hin1 : In c1 (ru_conn r)) (Hin2 : In c2 (ru_conn r))
    (Hhp1 : handoff_port lam_agent c1 = Some pr)
    (Hhp2 : handoff_port lam_agent c2 = Some pr) : c1 = c2.
Proof.
  apply NNPP. intro Hneq.
  assert (Hnd : NoDup (agent_flat lam_agent (ru_conn r))).
  { exact (conn_valid_agent_nodup lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn Hrhs). }
  rewrite (agent_flat_unfold lam_agent (ru_conn r)) in Hnd.
  apply (flat_map_nodup_disjoint_segments (connection lam_agent) port_ref
           (agent_ports_of lam_agent) (ru_conn r) c1 c2 pr Hnd Hin1 Hin2 Hneq).
  - exact (handoff_port_Some_in_ports lam_agent c1 pr Hhp1).
  - exact (handoff_port_Some_in_ports lam_agent c2 pr Hhp2).
Qed.

(** If rewiring an endpoint of an agent of [N] lands on a freshened port,
    the endpoint was a boundary port whose connection is a hand-off to that
    port. *)
Lemma rewire_endpoint_fresh_inv (N : Net lam_agent) (a1 a2 : nat) (r : Rule lam_agent)
    (Ha1 : has_agent lam_agent N a1) (Ha2 : has_agent lam_agent N a2)
    (e pr' : port_ref) (He : has_agent lam_agent N (fst e))
    (H : rewire_endpoint lam_agent lam_arity N a1 a2 r e = freshen_pr lam_agent N pr') :
  exists i c, bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 e = Some i
              /\ conn_of_bound lam_agent (ru_conn r) i = Some c
              /\ In c (ru_conn r) /\ handoff_port lam_agent c = Some pr'.
Proof.
  assert (Hle1 : a1 <= max_agent_id lam_agent N).
  { exact (agent_id_le_max_agent_id lam_agent N a1 Ha1). }
  assert (Hle2 : a2 <= max_agent_id lam_agent N).
  { exact (agent_id_le_max_agent_id lam_agent N a2 Ha2). }
  destruct e as [x p]. simpl in He.
  assert (Hle : x <= max_agent_id lam_agent N).
  { exact (agent_id_le_max_agent_id lam_agent N x He). }
  unfold rewire_endpoint in H.
  destruct (Nat.eqb x a1) eqn:Hx1.
  - apply (proj1 (Nat.eqb_eq x a1)) in Hx1. subst x.
    destruct (Nat.leb 1 p && Nat.leb p (lam_arity (fst (ru_lhs r)))) eqn:Hrange.
    + apply (proj1 (andb_true_iff _ _)) in Hrange.
      destruct Hrange as [Hlo Hhi].
      destruct (rewire_at_bound_cases lam_agent lam_arity N r (p - 1) (a1, p)) as [Hkeep | [pr0 Hfresh]].
      * rewrite Hkeep in H. destruct pr' as [u v]. unfold freshen_pr in H. simpl in H.
        injection H as H1 _. pose proof (fresh_id_gt_max lam_agent N u) as Hgt. lia.
      * assert (Hpr : pr0 = pr').
        { rewrite Hfresh in H. apply (freshen_pr_inj N pr0 pr'). exact H. }
        subst pr0.
        destruct (conn_of_bound lam_agent (ru_conn r) (p - 1)) as [c | ] eqn:Hc.
        -- destruct (handoff_port lam_agent c) as [pr1 | ] eqn:Hhp.
           ++ assert (Hpr : pr1 = pr').
              { assert (Hr : rewire_at_bound lam_agent lam_arity N r (p - 1) (a1, p) = freshen_pr lam_agent N pr1).
                { exact (rewire_at_bound_handoff lam_agent lam_arity N r (p - 1) (a1, p) c pr1 Hc Hhp). }
                rewrite Hr in Hfresh. apply (freshen_pr_inj N pr1 pr'). exact Hfresh. }
              subst pr1.
              exists (p - 1), c.
              split; [|split; [|split]].
              +++ unfold bound_pos_of. rewrite Nat.eqb_refl.
                  assert (Hr : (1 <=? p) && (p <=? lam_arity (fst (ru_lhs r))) = true).
                  { apply andb_true_iff. split; assumption. }
                  rewrite Hr. reflexivity.
              +++ exact Hc.
              +++ exact (proj1 (find_some (fun c0 : connection lam_agent => conn_contains_bound lam_agent c0 (p - 1)) (ru_conn r) Hc)).
              +++ exact Hhp.
           ++ unfold rewire_at_bound in Hfresh. rewrite Hc, Hhp in Hfresh. simpl in Hfresh.
              destruct pr' as [u v]. unfold freshen_pr in Hfresh. simpl in Hfresh.
              injection Hfresh as H1 _. pose proof (fresh_id_gt_max lam_agent N u) as Hgt. lia.
        -- unfold rewire_at_bound in Hfresh. rewrite Hc in Hfresh. simpl in Hfresh.
           destruct pr' as [u v]. unfold freshen_pr in Hfresh. simpl in Hfresh.
           injection Hfresh as H1 _. pose proof (fresh_id_gt_max lam_agent N u) as Hgt. lia.
    + destruct pr' as [u v]. unfold freshen_pr in H. simpl in H.
      injection H as H1 _. pose proof (fresh_id_gt_max lam_agent N u) as Hgt. lia.
  - destruct (Nat.eqb x a2) eqn:Hx2.
    + apply (proj1 (Nat.eqb_eq x a2)) in Hx2. subst x.
      destruct (Nat.leb 1 p && Nat.leb p (lam_arity (snd (ru_lhs r)))) eqn:Hrange.
      * apply (proj1 (andb_true_iff _ _)) in Hrange.
        destruct Hrange as [Hlo Hhi].
        destruct (rewire_at_bound_cases lam_agent lam_arity N r (lam_arity (fst (ru_lhs r)) + (p - 1)) (a2, p)) as [Hkeep | [pr0 Hfresh]].
        -- rewrite Hkeep in H. destruct pr' as [u v]. unfold freshen_pr in H. simpl in H.
           injection H as H1 _. pose proof (fresh_id_gt_max lam_agent N u) as Hgt. lia.
        -- assert (Hpr : pr0 = pr').
           { rewrite Hfresh in H. apply (freshen_pr_inj N pr0 pr'). exact H. }
           subst pr0.
           destruct (conn_of_bound lam_agent (ru_conn r) (lam_arity (fst (ru_lhs r)) + (p - 1))) as [c | ] eqn:Hc.
           ++ destruct (handoff_port lam_agent c) as [pr1 | ] eqn:Hhp.
              ** assert (Hpr : pr1 = pr').
                 { assert (Hr : rewire_at_bound lam_agent lam_arity N r (lam_arity (fst (ru_lhs r)) + (p - 1)) (a2, p) = freshen_pr lam_agent N pr1).
                   { exact (rewire_at_bound_handoff lam_agent lam_arity N r (lam_arity (fst (ru_lhs r)) + (p - 1)) (a2, p) c pr1 Hc Hhp). }
                   rewrite Hr in Hfresh. apply (freshen_pr_inj N pr1 pr'). exact Hfresh. }
                 subst pr1.
                 exists (lam_arity (fst (ru_lhs r)) + (p - 1)), c.
                 split; [|split; [|split]].
                 +++ unfold bound_pos_of. rewrite Hx1. rewrite Nat.eqb_refl.
                     assert (Hr : (1 <=? p) && (p <=? lam_arity (snd (ru_lhs r))) = true).
                     { apply andb_true_iff. split; assumption. }
                     rewrite Hr. reflexivity.
                 +++ exact Hc.
                 +++ exact (proj1 (find_some (fun c0 : connection lam_agent => conn_contains_bound lam_agent c0 (lam_arity (fst (ru_lhs r)) + (p - 1))) (ru_conn r) Hc)).
                 +++ exact Hhp.
              ** unfold rewire_at_bound in Hfresh. rewrite Hc, Hhp in Hfresh. simpl in Hfresh.
                 destruct pr' as [u v]. unfold freshen_pr in Hfresh. simpl in Hfresh.
                 injection Hfresh as H1 _. pose proof (fresh_id_gt_max lam_agent N u) as Hgt. lia.
           ++ unfold rewire_at_bound in Hfresh. rewrite Hc in Hfresh. simpl in Hfresh.
              destruct pr' as [u v]. unfold freshen_pr in Hfresh. simpl in Hfresh.
              injection Hfresh as H1 _. pose proof (fresh_id_gt_max lam_agent N u) as Hgt. lia.
      * destruct pr' as [u v]. unfold freshen_pr in H. simpl in H.
        injection H as H1 _. pose proof (fresh_id_gt_max lam_agent N u) as Hgt. lia.
    + destruct pr' as [u v]. unfold freshen_pr in H. simpl in H.
      injection H as H1 _. pose proof (fresh_id_gt_max lam_agent N u) as Hgt. lia.
Qed.

(** A freshened hand-off target stays free after a splice when the boundary
    port of the corresponding hand-off connection is free in the source net:
    no kept link, freshened RHS link, or materialized wire can end there, by
    uniqueness of hand-off connections and of boundary positions. *)
Lemma raw_splice_pres_free_handoff (N : Net lam_agent) (a1 a2 : nat) (r : Rule lam_agent)
    (Hwf : well_formed lam_agent lam_arity N)
    (Hconn : conn_valid lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r))
    (Hrhs : well_formed lam_agent lam_arity (ru_rhs r))
    (Ha1 : has_agent lam_agent N a1) (Ha2 : has_agent lam_agent N a2)
    (Hneq : a1 <> a2)
    (pr f : port_ref) (i : nat) (c : connection lam_agent)
    (Hfree_f : is_free lam_agent lam_arity N f)
    (Hbp : bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 f = Some i)
    (Hcb : conn_of_bound lam_agent (ru_conn r) i = Some c)
    (Hcin : In c (ru_conn r))
    (Hhp : handoff_port lam_agent c = Some pr) :
  is_free lam_agent lam_arity (raw_splice lam_agent lam_arity N a1 a2 r) (freshen_pr lam_agent N pr).
Proof.
  assert (Hin : In pr (interface lam_agent lam_arity (ru_rhs r))).
  { apply (Permutation_in pr (conn_valid_agent lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn)).
    exact (handoff_port_in_agent_flat lam_agent (ru_conn r) c pr Hcin Hhp). }
  destruct (interface_free lam_agent lam_arity (ru_rhs r) Hrhs pr Hin) as [la [Hla [Hrange Hpu_rhs]]].
  change (agent_of pr) with (fst pr) in Hla.
  change (port_of pr) with (snd pr) in Hrange.
  destruct pr as [u v]. simpl in Hla, Hrange.
  exists la. split; [|split].
  - unfold agent_label in Hla.
    exact (raw_splice_agent_label_fresh lam_agent lam_arity N a1 a2 r Hrhs u la
             (agent_label_lookup_Some_In lam_agent u (nt_agents (ru_rhs r)) la Hla)).
  - exact Hrange.
  - intros [l [Hl Hend]].
    unfold raw_splice, splice_links in Hl. simpl in Hl.
    apply in_app_iff in Hl. destruct Hl as [Hl | Hl].
    + apply in_map_iff in Hl.
      destruct Hl as [l0 [Hl0 Hl0in]].
      apply filter_In in Hl0in. destruct Hl0in as [Hl0in _].
      rewrite <- Hl0 in Hend. unfold link_end, mk_link in Hend.
      destruct (PortRefOrder.leb (rewire_endpoint lam_agent lam_arity N a1 a2 r (fst l0))
                                 (rewire_endpoint lam_agent lam_arity N a1 a2 r (snd l0))); simpl in Hend.
      * destruct Hend as [Hend | Hend].
        -- assert (Hag : has_agent lam_agent N (fst (fst l0))).
           { destruct l0 as [[x p] [y q]].
             destruct (wf_link_agents lam_agent lam_arity N Hwf x y p q Hl0in) as [Hx _]. exact Hx. }
           destruct (rewire_endpoint_fresh_inv N a1 a2 r Ha1 Ha2 (fst l0) (u, v) Hag Hend)
             as [i' [c' [Hbp' [Hcb' [Hcin' Hhp']]]]].
           assert (Hii : i = i').
           { exact (handoff_ports_distinct_positions lam_agent lam_arity r Hconn Hrhs i i' c c' Hcb Hcb' Hcin Hcin' (u, v) (u, v) Hhp Hhp' eq_refl). }
           assert (Hi_range : i < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r))).
           { exact (bound_pos_of_Some_range _ _ _ _ f i Hbp). }
           assert (Hi'_range : i' < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r))).
           { exact (bound_pos_of_Some_range _ _ _ _ (fst l0) i' Hbp'). }
           assert (Hfe : f = fst l0).
           { rewrite (bound_pos_of_Some_inv _ _ _ _ Hneq f i Hi_range Hbp).
             rewrite Hii.
             rewrite (bound_pos_of_Some_inv _ _ _ _ Hneq (fst l0) i' Hi'_range Hbp'). reflexivity. }
           rewrite Hfe in Hfree_f.
           destruct Hfree_f as [la0 [Hlab [Hrang Hpu_f]]].
           apply Hpu_f. exists l0. split; [exact Hl0in | left; reflexivity].
        -- assert (Hag : has_agent lam_agent N (fst (snd l0))).
           { destruct l0 as [[x p] [y q]].
             destruct (wf_link_agents lam_agent lam_arity N Hwf x y p q Hl0in) as [_ Hy]. exact Hy. }
           destruct (rewire_endpoint_fresh_inv N a1 a2 r Ha1 Ha2 (snd l0) (u, v) Hag Hend)
             as [i' [c' [Hbp' [Hcb' [Hcin' Hhp']]]]].
           assert (Hii : i = i').
           { exact (handoff_ports_distinct_positions lam_agent lam_arity r Hconn Hrhs i i' c c' Hcb Hcb' Hcin Hcin' (u, v) (u, v) Hhp Hhp' eq_refl). }
           assert (Hi_range : i < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r))).
           { exact (bound_pos_of_Some_range _ _ _ _ f i Hbp). }
           assert (Hi'_range : i' < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r))).
           { exact (bound_pos_of_Some_range _ _ _ _ (snd l0) i' Hbp'). }
           assert (Hfe : f = snd l0).
           { rewrite (bound_pos_of_Some_inv _ _ _ _ Hneq f i Hi_range Hbp).
             rewrite Hii.
             rewrite (bound_pos_of_Some_inv _ _ _ _ Hneq (snd l0) i' Hi'_range Hbp'). reflexivity. }
           rewrite Hfe in Hfree_f.
           destruct Hfree_f as [la0 [Hlab [Hrang Hpu_f]]].
           apply Hpu_f. exists l0. split; [exact Hl0in | right; reflexivity].
      * destruct Hend as [Hend | Hend].
        -- assert (Hag : has_agent lam_agent N (fst (snd l0))).
           { destruct l0 as [[x p] [y q]].
             destruct (wf_link_agents lam_agent lam_arity N Hwf x y p q Hl0in) as [_ Hy]. exact Hy. }
           destruct (rewire_endpoint_fresh_inv N a1 a2 r Ha1 Ha2 (snd l0) (u, v) Hag Hend)
             as [i' [c' [Hbp' [Hcb' [Hcin' Hhp']]]]].
           assert (Hii : i = i').
           { exact (handoff_ports_distinct_positions lam_agent lam_arity r Hconn Hrhs i i' c c' Hcb Hcb' Hcin Hcin' (u, v) (u, v) Hhp Hhp' eq_refl). }
           assert (Hi_range : i < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r))).
           { exact (bound_pos_of_Some_range _ _ _ _ f i Hbp). }
           assert (Hi'_range : i' < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r))).
           { exact (bound_pos_of_Some_range _ _ _ _ (snd l0) i' Hbp'). }
           assert (Hfe : f = snd l0).
           { rewrite (bound_pos_of_Some_inv _ _ _ _ Hneq f i Hi_range Hbp).
             rewrite Hii.
             rewrite (bound_pos_of_Some_inv _ _ _ _ Hneq (snd l0) i' Hi'_range Hbp'). reflexivity. }
           rewrite Hfe in Hfree_f.
           destruct Hfree_f as [la0 [Hlab [Hrang Hpu_f]]].
           apply Hpu_f. exists l0. split; [exact Hl0in | right; reflexivity].
        -- assert (Hag : has_agent lam_agent N (fst (fst l0))).
           { destruct l0 as [[x p] [y q]].
             destruct (wf_link_agents lam_agent lam_arity N Hwf x y p q Hl0in) as [Hx _]. exact Hx. }
           destruct (rewire_endpoint_fresh_inv N a1 a2 r Ha1 Ha2 (fst l0) (u, v) Hag Hend)
             as [i' [c' [Hbp' [Hcb' [Hcin' Hhp']]]]].
           assert (Hii : i = i').
           { exact (handoff_ports_distinct_positions lam_agent lam_arity r Hconn Hrhs i i' c c' Hcb Hcb' Hcin Hcin' (u, v) (u, v) Hhp Hhp' eq_refl). }
           assert (Hi_range : i < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r))).
           { exact (bound_pos_of_Some_range _ _ _ _ f i Hbp). }
           assert (Hi'_range : i' < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r))).
           { exact (bound_pos_of_Some_range _ _ _ _ (fst l0) i' Hbp'). }
           assert (Hfe : f = fst l0).
           { rewrite (bound_pos_of_Some_inv _ _ _ _ Hneq f i Hi_range Hbp).
             rewrite Hii.
             rewrite (bound_pos_of_Some_inv _ _ _ _ Hneq (fst l0) i' Hi'_range Hbp'). reflexivity. }
           rewrite Hfe in Hfree_f.
           destruct Hfree_f as [la0 [Hlab [Hrang Hpu_f]]].
           apply Hpu_f. exists l0. split; [exact Hl0in | left; reflexivity].
    + apply in_app_iff in Hl. destruct Hl as [Hl | Hl].
      * apply in_map_iff in Hl.
        destruct Hl as [l0 [Hl0 Hl0in]].
        rewrite <- Hl0 in Hend. unfold link_end, mk_link in Hend.
        destruct (PortRefOrder.leb (freshen_pr lam_agent N (fst l0)) (freshen_pr lam_agent N (snd l0))); simpl in Hend.
        -- destruct Hend as [Hend | Hend].
          ++ assert (Hpr : fst l0 = (u, v)).
             { apply (freshen_pr_inj N (fst l0) (u, v)). exact Hend. }
             apply Hpu_rhs. exists l0. split; [exact Hl0in | left; exact Hpr].
          ++ assert (Hpr : snd l0 = (u, v)).
             { apply (freshen_pr_inj N (snd l0) (u, v)). exact Hend. }
             apply Hpu_rhs. exists l0. split; [exact Hl0in | right; exact Hpr].
        -- destruct Hend as [Hend | Hend].
          ++ assert (Hpr : snd l0 = (u, v)).
             { apply (freshen_pr_inj N (snd l0) (u, v)). exact Hend. }
             apply Hpu_rhs. exists l0. split; [exact Hl0in | right; exact Hpr].
          ++ assert (Hpr : fst l0 = (u, v)).
             { apply (freshen_pr_inj N (fst l0) (u, v)). exact Hend. }
             apply Hpu_rhs. exists l0. split; [exact Hl0in | left; exact Hpr].
      * apply In_remove_dup_links in Hl.
        unfold wire_links in Hl.
        apply in_flat_map in Hl.
        destruct Hl as [c0 [Hc0 Hwl]].
        destruct (wire_link lam_agent lam_arity N a1 a2 r c0) as [l' | ] eqn:Hwl_eq.
        { simpl in Hwl. destruct Hwl as [Heq | []]. subst l'.
          destruct (wire_link_Some_char lam_agent lam_arity N a1 a2 r c0 l Hwl_eq)
            as [i0 [j0 [qi [qj [Hwp [Hri [Hrj Hl_mk]]]]]]].
          rewrite Hl_mk in Hend. unfold link_end, mk_link in Hend.
          destruct (PortRefOrder.leb qi qj); simpl in Hend.
          - destruct Hend as [Hend | Hend].
            + destruct (resolve_ho_split lam_agent lam_arity N a1 a2 r
                   (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
                   (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i0) qi Hri)
                 as [Hplain | Hfresh].
              * destruct (resolve_wire_endpoint_Some_in_N lam_agent lam_arity N a1 a2 r
                            (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
                            (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i0) qi Hplain)
                   as [li [Hli Hend_li]].
                rewrite Hend in Hend_li. unfold freshen_pr in Hend_li. simpl in Hend_li.
                destruct li as [[x p] [y q]].
                destruct (wf_link_agents lam_agent lam_arity N Hwf x y p q Hli) as [Hx Hy].
                destruct Hend_li as [Heq | Heq]; injection Heq as He _; [subst x | subst y].
                -- pose proof (fresh_id_gt_max lam_agent N u) as Hgt.
                   pose proof (agent_id_le_max_agent_id lam_agent N (fresh_id lam_agent N u) Hx) as Hle. lia.
                -- pose proof (fresh_id_gt_max lam_agent N u) as Hgt.
                   pose proof (agent_id_le_max_agent_id lam_agent N (fresh_id lam_agent N u) Hy) as Hle. lia.
              * destruct (resolve_ho_fresh_link lam_agent lam_arity N a1 a2 r Hwf
                            (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
                            (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i0) qi Hri Hfresh)
                   as [j1 [f' [li [pr1 [Hbp' Hrest]]]]].
                destruct Hrest as [c' [Hcb' [Hcin' [Hhp1' [Heq1' [Hli Hli_f']]]]]].
                assert (Hpr1 : pr1 = (u, v)).
                { apply (freshen_pr_inj N pr1 (u, v)). rewrite <- Heq1'. exact Hend. }
                rewrite Hpr1 in Hhp1'.
                assert (Hii : i = j1).
                { exact (handoff_ports_distinct_positions lam_agent lam_arity r Hconn Hrhs i j1 c c' Hcb Hcb' Hcin Hcin' (u, v) (u, v) Hhp Hhp1' eq_refl). }
                assert (Hi_range : i < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r))).
                { exact (bound_pos_of_Some_range _ _ _ _ f i Hbp). }
                assert (Hj_range : j1 < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r))).
                { exact (bound_pos_of_Some_range _ _ _ _ f' j1 Hbp'). }
                assert (Hfe : f = f').
                { rewrite (bound_pos_of_Some_inv _ _ _ _ Hneq f i Hi_range Hbp).
                  rewrite Hii.
                  rewrite (bound_pos_of_Some_inv _ _ _ _ Hneq f' j1 Hj_range Hbp'). reflexivity. }
                rewrite Hfe in Hfree_f.
                destruct Hfree_f as [la0 [Hlab [Hrang Hpu_f]]].
                apply Hpu_f. exists li. split; [exact Hli | exact Hli_f'].
            + destruct (resolve_ho_split lam_agent lam_arity N a1 a2 r
                   (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
                   (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 j0) qj Hrj)
                 as [Hplain | Hfresh].
              * destruct (resolve_wire_endpoint_Some_in_N lam_agent lam_arity N a1 a2 r
                            (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
                            (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 j0) qj Hplain)
                   as [li [Hli Hend_li]].
                rewrite Hend in Hend_li. unfold freshen_pr in Hend_li. simpl in Hend_li.
                destruct li as [[x p] [y q]].
                destruct (wf_link_agents lam_agent lam_arity N Hwf x y p q Hli) as [Hx Hy].
                destruct Hend_li as [Heq | Heq]; injection Heq as He _; [subst x | subst y].
                -- pose proof (fresh_id_gt_max lam_agent N u) as Hgt.
                   pose proof (agent_id_le_max_agent_id lam_agent N (fresh_id lam_agent N u) Hx) as Hle. lia.
                -- pose proof (fresh_id_gt_max lam_agent N u) as Hgt.
                   pose proof (agent_id_le_max_agent_id lam_agent N (fresh_id lam_agent N u) Hy) as Hle. lia.
              * destruct (resolve_ho_fresh_link lam_agent lam_arity N a1 a2 r Hwf
                            (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
                            (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 j0) qj Hrj Hfresh)
                   as [j1 [f' [li [pr1 [Hbp' Hrest]]]]].
                destruct Hrest as [c' [Hcb' [Hcin' [Hhp1' [Heq1' [Hli Hli_f']]]]]].
                assert (Hpr1 : pr1 = (u, v)).
                { apply (freshen_pr_inj N pr1 (u, v)). rewrite <- Heq1'. exact Hend. }
                rewrite Hpr1 in Hhp1'.
                assert (Hii : i = j1).
                { exact (handoff_ports_distinct_positions lam_agent lam_arity r Hconn Hrhs i j1 c c' Hcb Hcb' Hcin Hcin' (u, v) (u, v) Hhp Hhp1' eq_refl). }
                assert (Hi_range : i < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r))).
                { exact (bound_pos_of_Some_range _ _ _ _ f i Hbp). }
                assert (Hj_range : j1 < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r))).
                { exact (bound_pos_of_Some_range _ _ _ _ f' j1 Hbp'). }
                assert (Hfe : f = f').
                { rewrite (bound_pos_of_Some_inv _ _ _ _ Hneq f i Hi_range Hbp).
                  rewrite Hii.
                  rewrite (bound_pos_of_Some_inv _ _ _ _ Hneq f' j1 Hj_range Hbp'). reflexivity. }
                rewrite Hfe in Hfree_f.
                destruct Hfree_f as [la0 [Hlab [Hrang Hpu_f]]].
                apply Hpu_f. exists li. split; [exact Hli | exact Hli_f'].
          - destruct Hend as [Hend | Hend].
            + destruct (resolve_ho_split lam_agent lam_arity N a1 a2 r
                   (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
                   (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 j0) qj Hrj)
                 as [Hplain | Hfresh].
              * destruct (resolve_wire_endpoint_Some_in_N lam_agent lam_arity N a1 a2 r
                            (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
                            (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 j0) qj Hplain)
                   as [li [Hli Hend_li]].
                rewrite Hend in Hend_li. unfold freshen_pr in Hend_li. simpl in Hend_li.
                destruct li as [[x p] [y q]].
                destruct (wf_link_agents lam_agent lam_arity N Hwf x y p q Hli) as [Hx Hy].
                destruct Hend_li as [Heq | Heq]; injection Heq as He _; [subst x | subst y].
                -- pose proof (fresh_id_gt_max lam_agent N u) as Hgt.
                   pose proof (agent_id_le_max_agent_id lam_agent N (fresh_id lam_agent N u) Hx) as Hle. lia.
                -- pose proof (fresh_id_gt_max lam_agent N u) as Hgt.
                   pose proof (agent_id_le_max_agent_id lam_agent N (fresh_id lam_agent N u) Hy) as Hle. lia.
              * destruct (resolve_ho_fresh_link lam_agent lam_arity N a1 a2 r Hwf
                            (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
                            (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 j0) qj Hrj Hfresh)
                   as [j1 [f' [li [pr1 [Hbp' Hrest]]]]].
                destruct Hrest as [c' [Hcb' [Hcin' [Hhp1' [Heq1' [Hli Hli_f']]]]]].
                assert (Hpr1 : pr1 = (u, v)).
                { apply (freshen_pr_inj N pr1 (u, v)). rewrite <- Heq1'. exact Hend. }
                rewrite Hpr1 in Hhp1'.
                assert (Hii : i = j1).
                { exact (handoff_ports_distinct_positions lam_agent lam_arity r Hconn Hrhs i j1 c c' Hcb Hcb' Hcin Hcin' (u, v) (u, v) Hhp Hhp1' eq_refl). }
                assert (Hi_range : i < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r))).
                { exact (bound_pos_of_Some_range _ _ _ _ f i Hbp). }
                assert (Hj_range : j1 < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r))).
                { exact (bound_pos_of_Some_range _ _ _ _ f' j1 Hbp'). }
                assert (Hfe : f = f').
                { rewrite (bound_pos_of_Some_inv _ _ _ _ Hneq f i Hi_range Hbp).
                  rewrite Hii.
                  rewrite (bound_pos_of_Some_inv _ _ _ _ Hneq f' j1 Hj_range Hbp'). reflexivity. }
                rewrite Hfe in Hfree_f.
                destruct Hfree_f as [la0 [Hlab [Hrang Hpu_f]]].
                apply Hpu_f. exists li. split; [exact Hli | exact Hli_f'].
            + destruct (resolve_ho_split lam_agent lam_arity N a1 a2 r
                   (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
                   (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i0) qi Hri)
                 as [Hplain | Hfresh].
              * destruct (resolve_wire_endpoint_Some_in_N lam_agent lam_arity N a1 a2 r
                            (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
                            (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i0) qi Hplain)
                   as [li [Hli Hend_li]].
                rewrite Hend in Hend_li. unfold freshen_pr in Hend_li. simpl in Hend_li.
                destruct li as [[x p] [y q]].
                destruct (wf_link_agents lam_agent lam_arity N Hwf x y p q Hli) as [Hx Hy].
                destruct Hend_li as [Heq | Heq]; injection Heq as He _; [subst x | subst y].
                -- pose proof (fresh_id_gt_max lam_agent N u) as Hgt.
                   pose proof (agent_id_le_max_agent_id lam_agent N (fresh_id lam_agent N u) Hx) as Hle. lia.
                -- pose proof (fresh_id_gt_max lam_agent N u) as Hgt.
                   pose proof (agent_id_le_max_agent_id lam_agent N (fresh_id lam_agent N u) Hy) as Hle. lia.
              * destruct (resolve_ho_fresh_link lam_agent lam_arity N a1 a2 r Hwf
                            (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
                            (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i0) qi Hri Hfresh)
                   as [j1 [f' [li [pr1 [Hbp' Hrest]]]]].
                destruct Hrest as [c' [Hcb' [Hcin' [Hhp1' [Heq1' [Hli Hli_f']]]]]].
                assert (Hpr1 : pr1 = (u, v)).
                { apply (freshen_pr_inj N pr1 (u, v)). rewrite <- Heq1'. exact Hend. }
                rewrite Hpr1 in Hhp1'.
                assert (Hii : i = j1).
                { exact (handoff_ports_distinct_positions lam_agent lam_arity r Hconn Hrhs i j1 c c' Hcb Hcb' Hcin Hcin' (u, v) (u, v) Hhp Hhp1' eq_refl). }
                assert (Hi_range : i < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r))).
                { exact (bound_pos_of_Some_range _ _ _ _ f i Hbp). }
                assert (Hj_range : j1 < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r))).
                { exact (bound_pos_of_Some_range _ _ _ _ f' j1 Hbp'). }
                assert (Hfe : f = f').
                { rewrite (bound_pos_of_Some_inv _ _ _ _ Hneq f i Hi_range Hbp).
                  rewrite Hii.
                  rewrite (bound_pos_of_Some_inv _ _ _ _ Hneq f' j1 Hj_range Hbp'). reflexivity. }
                rewrite Hfe in Hfree_f.
                destruct Hfree_f as [la0 [Hlab [Hrang Hpu_f]]].
                apply Hpu_f. exists li. split; [exact Hli | exact Hli_f'].
          }
          simpl in Hwl. destruct Hwl.
Qed.

(** [conn_contains_bound] witnesses a member of the connection's
    [bound_seg]. *)
Lemma conn_contains_bound_in_bound_seg (A : Type) (c : connection A) (i : nat)
    (H : conn_contains_bound A c i = true) : In i (bound_seg A c).
Proof.
  destruct c as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2]; simpl in H; simpl.
  - apply orb_true_iff in H. destruct H as [H|H].
    + apply (proj1 (Nat.eqb_eq i1 i)) in H. subst i1. left. reflexivity.
    + apply (proj1 (Nat.eqb_eq i2 i)) in H. subst i2. right. left. reflexivity.
  - apply (proj1 (Nat.eqb_eq i1 i)) in H. subst i1. left. reflexivity.
  - apply (proj1 (Nat.eqb_eq i2 i)) in H. subst i2. left. reflexivity.
  - discriminate H.
Qed.

(** Under [conn_valid], the connection found by [conn_of_bound] is the unique
    connection containing the boundary position. *)
Lemma conn_of_bound_unique (A : Type) (Ar : A -> nat) (lhs : A * A) (rhs : Net A)
    (conn : list (connection A))
    (Hconn : conn_valid A Ar lhs rhs conn)
    (i : nat) (c c' : connection A)
    (Hc' : conn_of_bound A conn i = Some c')
    (Hc : In c conn) (Hcb : conn_contains_bound A c i = true) :
  c' = c.
Proof.
  unfold conn_of_bound in Hc'.
  pose proof (proj1 (find_some (fun c0 : connection A => conn_contains_bound A c0 i) conn Hc')) as Hcin'.
  pose proof (proj2 (find_some (fun c0 : connection A => conn_contains_bound A c0 i) conn Hc')) as Hcb'.
  apply NNPP. intro Hneq.
  assert (Hnd : NoDup (bound_flat A conn)).
  { exact (conn_valid_bound_nodup A Ar lhs rhs conn Hconn). }
  unfold bound_flat in Hnd.
  apply (flat_map_nodup_disjoint_segments (connection A) nat (bound_seg A) conn c' c i Hnd Hcin' Hc Hneq).
  - exact (conn_contains_bound_in_bound_seg A c' i Hcb').
  - exact (conn_contains_bound_in_bound_seg A c i Hcb).
Qed.

(** A boundary position occurring in a wire connection is a wire boundary
    position. *)
Lemma is_wire_bound_pos_of_wire_positions (a1 a2 : nat) (r : Rule lam_agent)
    (Hconn : conn_valid lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r))
    (Hneq : a1 <> a2)
    (c : connection lam_agent) (Hc : In c (ru_conn r))
    (j k : nat) (Hj : j < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
    (Hwp : wire_positions lam_agent c = Some (j, k)) :
  is_wire_bound_pos lam_agent lam_arity a1 a2 r
    (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 j) = true.
Proof.
  assert (Hpos : bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2
                   (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 j) = Some j).
  { exact (bound_pos_of_bound_port_of_pos _ _ _ _ Hneq j Hj). }
  destruct (conn_of_bound lam_agent (ru_conn r) j) as [c' | ] eqn:Hcob.
  - rewrite (is_wire_bound_pos_of_conn lam_agent lam_arity a1 a2 r j _ Hpos c' Hcob).
    assert (Hc'eq : c' = c).
    { apply (conn_of_bound_unique lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn j c c' Hcob Hc).
      destruct c as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2]; simpl in Hwp; try discriminate Hwp.
      simpl. injection Hwp as H1 _. subst i1. apply orb_true_iff. left. apply Nat.eqb_refl. }
    subst c'. unfold is_wire_conn.
    destruct c as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2]; simpl in Hwp; try discriminate Hwp.
    reflexivity.
  - exfalso.
    destruct (conn_of_bound_Some lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn j Hj)
      as [c0 [Hc0 _]]. rewrite Hc0 in Hcob. discriminate Hcob.
Qed.

(** A hand-off connection is not a wire. *)
Lemma is_wire_conn_false_of_handoff (A : Type) (c : connection A) (pr : port_ref)
    (H : handoff_port A c = Some pr) : is_wire_conn A c = false.
Proof.
  destruct (is_wire_conn A c) eqn:E.
  - exfalso. pose proof (is_wire_conn_no_handoff A c E) as Hnone. rewrite H in Hnone. discriminate Hnone.
  - reflexivity.
Qed.

(** Wire-connection positions are in range for [conn_valid] rules. *)
Lemma wire_position_lt (r : Rule lam_agent)
    (Hconn : conn_valid lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r))
    (c : connection lam_agent) (Hc : In c (ru_conn r))
    (j k : nat) (Hwp : wire_positions lam_agent c = Some (j, k)) :
  j < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r))
  /\ k < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)).
Proof.
  assert (Hperm : Permutation (bound_flat lam_agent (ru_conn r))
                              (seq 0 (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r))))).
  { exact (conn_valid_bound lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn). }
  assert (Hj : In j (bound_flat lam_agent (ru_conn r))).
  { unfold bound_flat. apply in_flat_map. exists c. split; [exact Hc | ].
    destruct c as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2]; simpl in Hwp; try discriminate Hwp.
    all: simpl. all: injection Hwp as H1 H2. all: subst i1. all: subst i2. all: left. all: reflexivity. }
  assert (Hk : In k (bound_flat lam_agent (ru_conn r))).
  { unfold bound_flat. apply in_flat_map. exists c. split; [exact Hc | ].
    destruct c as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2]; simpl in Hwp; try discriminate Hwp.
    all: simpl. all: injection Hwp as H1 H2. all: subst i1. all: subst i2. all: right. all: left. all: reflexivity. }
  apply (Permutation_in _ Hperm) in Hj. apply in_seq in Hj.
  apply (Permutation_in _ Hperm) in Hk. apply in_seq in Hk.
  split; lia.
Qed.

(** The second position of a wire connection is also a wire boundary
    position. *)
Lemma is_wire_bound_pos_of_wire_positions2 (a1 a2 : nat) (r : Rule lam_agent)
    (Hconn : conn_valid lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r))
    (Hneq : a1 <> a2)
    (c : connection lam_agent) (Hc : In c (ru_conn r))
    (j k : nat) (Hk : k < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
    (Hwp : wire_positions lam_agent c = Some (j, k)) :
  is_wire_bound_pos lam_agent lam_arity a1 a2 r
    (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 k) = true.
Proof.
  assert (Hpos : bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2
                   (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 k) = Some k).
  { exact (bound_pos_of_bound_port_of_pos _ _ _ _ Hneq k Hk). }
  destruct (conn_of_bound lam_agent (ru_conn r) k) as [c' | ] eqn:Hcob.
  - rewrite (is_wire_bound_pos_of_conn lam_agent lam_arity a1 a2 r k _ Hpos c' Hcob).
    assert (Hc'eq : c' = c).
    { apply (conn_of_bound_unique lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn k c c' Hcob Hc).
      destruct c as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2]; simpl in Hwp; try discriminate Hwp.
      simpl. injection Hwp as _ H2. subst i2. apply orb_true_iff. right. apply Nat.eqb_refl. }
    subst c'. unfold is_wire_conn.
    destruct c as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2]; simpl in Hwp; try discriminate Hwp.
    reflexivity.
  - exfalso.
    destruct (conn_of_bound_Some lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn k Hk)
      as [c0 [Hc0 _]]. rewrite Hc0 in Hcob. discriminate Hcob.
Qed.

(** The wire partner of a boundary port is itself a wire boundary position. *)
Lemma wire_partner_is_wire_bound (a1 a2 : nat) (r : Rule lam_agent)
    (Hconn : conn_valid lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r))
    (Hneq : a1 <> a2) (e e' : port_ref)
    (Hwp : wire_partner_of lam_agent lam_arity a1 a2 r e = Some e') :
  is_wire_bound_pos lam_agent lam_arity a1 a2 r e' = true.
Proof.
  unfold wire_partner_of in Hwp.
  destruct (bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 e) as [i|] eqn:Hbp; [|discriminate Hwp].
  destruct (conn_of_bound lam_agent (ru_conn r) i) as [c|] eqn:Hcob; [|discriminate Hwp].
  destruct (wire_positions lam_agent c) as [[j k]|] eqn:Hwpc; [|discriminate Hwp].
  assert (Hcin : In c (ru_conn r)).
  { exact (proj1 (find_some (fun c0 : connection lam_agent => conn_contains_bound lam_agent c0 i) (ru_conn r) Hcob)). }
  destruct (wire_position_lt r Hconn c Hcin j k Hwpc) as [Hj Hk].
  simpl in Hwp.
  destruct (port_ref_eqb e (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 j)) eqn:Heq.
  - injection Hwp as Heq'. subst e'.
    exact (is_wire_bound_pos_of_wire_positions2 a1 a2 r Hconn Hneq c Hcin j k Hk Hwpc).
  - injection Hwp as Heq'. subst e'.
    exact (is_wire_bound_pos_of_wire_positions a1 a2 r Hconn Hneq c Hcin j k Hj Hwpc).
Qed.

(** The frame link of a hand-off boundary port ends at no wire boundary
    position: its fresh end is at a non-pair agent and its boundary end is a
    hand-off, not a wire. *)
Lemma link_end_b_frame_handoff_false (a1 a2 : nat) (r : Rule lam_agent)
    (k : nat) (y p : nat) (b : port_ref)
    (Hk1 : k <> a1) (Hk2 : k <> a2)
    (Hwb : is_wire_bound_pos lam_agent lam_arity a1 a2 r b = true)
    (Hwb_yp : is_wire_bound_pos lam_agent lam_arity a1 a2 r (y, p) = false) :
  link_end_b (mk_link (k, 1) (y, p)) b = false.
Proof.
  destruct b as [x q].
  assert (Hx : x = a1 \/ x = a2).
  { unfold is_wire_bound_pos in Hwb.
    destruct (bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 (x, q)) as [i|] eqn:Hbp; [|discriminate Hwb].
    unfold bound_pos_of in Hbp.
    destruct (Nat.eqb x a1) eqn:E1.
    - left. apply (proj1 (Nat.eqb_eq x a1)). exact E1.
    - destruct (Nat.eqb x a2) eqn:E2.
      + right. apply (proj1 (Nat.eqb_eq x a2)). exact E2.
      + discriminate Hbp. }
  unfold link_end_b, mk_link.
  destruct (PortRefOrder.leb (k, 1) (y, p)); cbn [fst snd].
  - destruct Hx as [Hx | Hx]; subst x.
    + destruct (Nat.eqb k a1) eqn:E1; [exfalso; apply Hk1; apply (proj1 (Nat.eqb_eq k a1)); exact E1 | ].
      destruct (Nat.eqb y a1) eqn:Ey; [|reflexivity].
      destruct (Nat.eqb p q) eqn:Ep; [|reflexivity].
      exfalso. apply (proj1 (Nat.eqb_eq y a1)) in Ey. subst y.
      apply (proj1 (Nat.eqb_eq p q)) in Ep. subst p.
      rewrite Hwb_yp in Hwb. discriminate Hwb.
    + destruct (Nat.eqb k a2) eqn:E1; [exfalso; apply Hk2; apply (proj1 (Nat.eqb_eq k a2)); exact E1 | ].
      destruct (Nat.eqb y a2) eqn:Ey; [|reflexivity].
      destruct (Nat.eqb p q) eqn:Ep; [|reflexivity].
      exfalso. apply (proj1 (Nat.eqb_eq y a2)) in Ey. subst y.
      apply (proj1 (Nat.eqb_eq p q)) in Ep. subst p.
      rewrite Hwb_yp in Hwb. discriminate Hwb.
  - destruct Hx as [Hx | Hx]; subst x.
    + destruct (Nat.eqb k a1) eqn:E1; [exfalso; apply Hk1; apply (proj1 (Nat.eqb_eq k a1)); exact E1 | ].
      destruct (Nat.eqb y a1) eqn:Ey; [|reflexivity].
      destruct (Nat.eqb p q) eqn:Ep; [|reflexivity].
      exfalso. apply (proj1 (Nat.eqb_eq y a1)) in Ey. subst y.
      apply (proj1 (Nat.eqb_eq p q)) in Ep. subst p.
      rewrite Hwb_yp in Hwb. discriminate Hwb.
    + destruct (Nat.eqb k a2) eqn:E1; [exfalso; apply Hk2; apply (proj1 (Nat.eqb_eq k a2)); exact E1 | ].
      destruct (Nat.eqb y a2) eqn:Ey; [|reflexivity].
      destruct (Nat.eqb p q) eqn:Ep; [|reflexivity].
      exfalso. apply (proj1 (Nat.eqb_eq y a2)) in Ey. subst y.
      apply (proj1 (Nat.eqb_eq p q)) in Ep. subst p.
      rewrite Hwb_yp in Hwb. discriminate Hwb.
Qed.

(** The wire-resolution walk is unchanged by adding a frame link at a
    hand-off boundary port, for starts at wire boundary positions. *)
Lemma resolve_wire_endpoint_ho_add_link_handoff (N : Net lam_agent) (k : nat) (y p : nat)
    (a1 a2 : nat) (r : Rule lam_agent)
    (Hconn : conn_valid lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r))
    (Hneq : a1 <> a2)
    (Hk1 : k <> a1) (Hk2 : k <> a2)
    (i : nat) (c : connection lam_agent) (pr : port_ref)
    (Hbp : bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 (y, p) = Some i)
    (Hcb : conn_of_bound lam_agent (ru_conn r) i = Some c)
    (Hhp : handoff_port lam_agent c = Some pr) :
  forall n b, is_wire_bound_pos lam_agent lam_arity a1 a2 r b = true ->
    resolve_wire_endpoint_ho lam_agent lam_arity (add_link N (mk_link (k, 1) (y, p))) a1 a2 r n b
      = resolve_wire_endpoint_ho lam_agent lam_arity N a1 a2 r n b.
Proof.
  assert (Hwb_yp : is_wire_bound_pos lam_agent lam_arity a1 a2 r (y, p) = false).
  { rewrite (is_wire_bound_pos_of_conn lam_agent lam_arity a1 a2 r i (y, p) Hbp c Hcb).
    exact (is_wire_conn_false_of_handoff lam_agent c pr Hhp). }
  induction n as [|n' IH]; intros b Hwb.
  { simpl. reflexivity. }
  { simpl.
    change (far_endpoint lam_agent (add_link N (mk_link (k, 1) (y, p))) b) with (far_endpoint_in lam_agent (mk_link (k, 1) (y, p) :: nt_links N) b).
    rewrite (far_endpoint_in_add_link (nt_links N) (mk_link (k, 1) (y, p)) b
               (link_end_b_frame_handoff_false a1 a2 r k y p b Hk1 Hk2 Hwb Hwb_yp)).
    change (match far_endpoint_in lam_agent (nt_links N) b with
      | None => None
      | Some e =>
          if is_bound_port (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 e then
            match wire_partner_of lam_agent lam_arity a1 a2 r e with
            | None =>
                match bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 e with
                | None => None
                | Some i0 =>
                    match conn_of_bound lam_agent (ru_conn r) i0 with
                    | None => None
                    | Some c0 =>
                        match handoff_port lam_agent c0 with
                        | None => None
                        | Some pr0 => Some (freshen_pr lam_agent (add_link N (mk_link (k, 1) (y, p))) pr0)
                        end
                    end
                end
            | Some e' => resolve_wire_endpoint_ho lam_agent lam_arity (add_link N (mk_link (k, 1) (y, p))) a1 a2 r n' e'
            end
          else Some e
      end =
      match far_endpoint_in lam_agent (nt_links N) b with
      | None => None
      | Some e =>
          if is_bound_port (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 e then
            match wire_partner_of lam_agent lam_arity a1 a2 r e with
            | None =>
                match bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 e with
                | None => None
                | Some i0 =>
                    match conn_of_bound lam_agent (ru_conn r) i0 with
                    | None => None
                    | Some c0 =>
                        match handoff_port lam_agent c0 with
                        | None => None
                        | Some pr0 => Some (freshen_pr lam_agent N pr0)
                        end
                    end
                end
            | Some e' => resolve_wire_endpoint_ho lam_agent lam_arity N a1 a2 r n' e'
            end
          else Some e
      end).
    case (far_endpoint_in lam_agent (nt_links N) b) as [e | ].
    { case (is_bound_port (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 e) as [_ | ].
      { destruct (wire_partner_of lam_agent lam_arity a1 a2 r e) as [e' | ] eqn:He'.
        { apply IH. exact (wire_partner_is_wire_bound a1 a2 r Hconn Hneq e e' He'). }
        { exact (handoff_expr_add_link N (mk_link (k, 1) (y, p))
                 (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r)))
                 a1 a2 r e). } }
      { reflexivity. } }
    { reflexivity. } }
Qed.

(** The materialized wire link for a connection is unchanged by adding a
    frame link at a hand-off boundary port. *)
Lemma wire_link_add_link_handoff (N : Net lam_agent) (k : nat) (y p : nat)
    (a1 a2 : nat) (r : Rule lam_agent)
    (Hconn : conn_valid lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r))
    (Hneq : a1 <> a2)
    (Hk1 : k <> a1) (Hk2 : k <> a2)
    (i : nat) (c0 : connection lam_agent) (pr : port_ref)
    (Hbp : bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 (y, p) = Some i)
    (Hcb : conn_of_bound lam_agent (ru_conn r) i = Some c0)
    (Hhp : handoff_port lam_agent c0 = Some pr) (c : connection lam_agent) (Hc : In c (ru_conn r)) :
  wire_link lam_agent lam_arity (add_link N (mk_link (k, 1) (y, p))) a1 a2 r c
    = wire_link lam_agent lam_arity N a1 a2 r c.
Proof.
  unfold wire_link.
  destruct (wire_positions lam_agent c) as [[j j']|] eqn:Hwpc; [|reflexivity].
  cbv zeta.
  destruct (wire_position_lt r Hconn c Hc j j' Hwpc) as [Hj Hj'].
  rewrite (resolve_wire_endpoint_ho_add_link_handoff N k y p a1 a2 r Hconn Hneq Hk1 Hk2 i c0 pr Hbp Hcb Hhp
             (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
             (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 j)
             (is_wire_bound_pos_of_wire_positions a1 a2 r Hconn Hneq c Hc j j' Hj Hwpc)).
  rewrite (resolve_wire_endpoint_ho_add_link_handoff N k y p a1 a2 r Hconn Hneq Hk1 Hk2 i c0 pr Hbp Hcb Hhp
             (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
             (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 j')
             (is_wire_bound_pos_of_wire_positions2 a1 a2 r Hconn Hneq c Hc j j' Hj' Hwpc)).
  reflexivity.
Qed.

(** The wire materialization is unchanged by adding a frame link at a
    hand-off boundary port. *)
Lemma wire_links_add_link_handoff (N : Net lam_agent) (k : nat) (y p : nat)
    (a1 a2 : nat) (r : Rule lam_agent)
    (Hconn : conn_valid lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r))
    (Hneq : a1 <> a2)
    (Hk1 : k <> a1) (Hk2 : k <> a2)
    (i : nat) (c0 : connection lam_agent) (pr : port_ref)
    (Hbp : bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 (y, p) = Some i)
    (Hcb : conn_of_bound lam_agent (ru_conn r) i = Some c0)
    (Hhp : handoff_port lam_agent c0 = Some pr) :
  wire_links lam_agent lam_arity (add_link N (mk_link (k, 1) (y, p))) a1 a2 r
    = wire_links lam_agent lam_arity N a1 a2 r.
Proof.
  unfold wire_links.
  f_equal.
  apply flat_map_congr.
  intros c Hc.
  rewrite (wire_link_add_link_handoff N k y p a1 a2 r Hconn Hneq Hk1 Hk2 i c0 pr Hbp Hcb Hhp c Hc).
  reflexivity.
Qed.

(** [rewire_endpoint] on the boundary end of a frame link redirects it to
    the freshened hand-off partner, independently of the added link. *)
Lemma rewire_endpoint_frame_handoff (N : Net lam_agent) (l0 : port_ref * port_ref)
    (a1 a2 : nat) (r : Rule lam_agent)
    (i : nat) (c : connection lam_agent) (pr : port_ref) (y p : nat)
    (Hbp : bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 (y, p) = Some i)
    (Hcb : conn_of_bound lam_agent (ru_conn r) i = Some c)
    (Hhp : handoff_port lam_agent c = Some pr) :
  rewire_endpoint lam_agent lam_arity (add_link N l0) a1 a2 r (y, p) = freshen_pr lam_agent N pr.
Proof.
  unfold bound_pos_of in Hbp.
  destruct (Nat.eqb y a1) eqn:E1.
  - assert (Hy : y = a1). { apply (proj1 (Nat.eqb_eq y a1)). exact E1. } subst y.
    destruct (Nat.leb 1 p && Nat.leb p (lam_arity (fst (ru_lhs r)))) eqn:Er.
    + injection Hbp as Hi. subst i.
      unfold rewire_endpoint. rewrite E1. rewrite Er.
      rewrite (rewire_at_bound_add_link N l0 r (p - 1) (a1, p)).
      exact (rewire_at_bound_handoff lam_agent lam_arity N r (p - 1) (a1, p) c pr Hcb Hhp).
    + discriminate Hbp.
  - destruct (Nat.eqb y a2) eqn:E2.
    + assert (Hy : y = a2). { apply (proj1 (Nat.eqb_eq y a2)). exact E2. } subst y.
      destruct (Nat.leb 1 p && Nat.leb p (lam_arity (snd (ru_lhs r)))) eqn:Er.
      * injection Hbp as Hi. subst i.
        unfold rewire_endpoint. rewrite E1. rewrite E2. rewrite Er.
        rewrite (rewire_at_bound_add_link N l0 r (lam_arity (fst (ru_lhs r)) + (p - 1)) (a2, p)).
        exact (rewire_at_bound_handoff lam_agent lam_arity N r (lam_arity (fst (ru_lhs r)) + (p - 1)) (a2, p) c pr Hcb Hhp).
      * discriminate Hbp.
    + discriminate Hbp.
Qed.

(** A frame link [mk_link (k, 1) (y, p)] is never the main–main link: one
    end has port [1]. *)
Lemma is_main_main_link_frame_false (a1 a2 : nat) (k y p : nat) :
  is_main_main_link a1 a2 (mk_link (k, 1) (y, p)) = false.
Proof.
  unfold is_main_main_link, mk_link.
  destruct (PortRefOrder.leb (k, 1) (y, p)); simpl.
  all: destruct (Nat.eqb k a1), (Nat.eqb k a2), (Nat.eqb y a1), (Nat.eqb y a2), (Nat.eqb p 0); reflexivity.
Qed.

(** The kept-link filter keeps a frame link whose boundary end is a hand-off
    (not a wire) position and whose fresh end avoids the pair. *)
Lemma splice_keep_add_link_handoff (a1 a2 : nat) (r : Rule lam_agent) (k : nat) (y p : nat)
    (Hk1 : k <> a1) (Hk2 : k <> a2)
    (Hwb_yp : is_wire_bound_pos lam_agent lam_arity a1 a2 r (y, p) = false) :
  negb (is_main_main_link a1 a2 (mk_link (k, 1) (y, p)))
  && negb (link_incident_wire_bound lam_agent lam_arity a1 a2 r (mk_link (k, 1) (y, p))) = true.
Proof.
  rewrite (is_main_main_link_frame_false a1 a2 k y p).
  unfold link_incident_wire_bound, mk_link.
  destruct (PortRefOrder.leb (k, 1) (y, p)); cbn [fst snd].
  - rewrite (is_wire_bound_pos_false_of_ne lam_agent lam_arity a1 a2 r k 1 Hk1 Hk2).
    rewrite Hwb_yp. reflexivity.
  - rewrite (is_wire_bound_pos_false_of_ne lam_agent lam_arity a1 a2 r k 1 Hk1 Hk2).
    rewrite Hwb_yp. reflexivity.
Qed.

(** [splice_links] prepends the rewired frame link when the frame link's
    second endpoint is a hand-off boundary port: the endpoint is redirected
    to the freshened hand-off partner. *)
Lemma splice_links_add_link_handoff (N : Net lam_agent) (k : nat) (y p : nat)
    (a1 a2 : nat) (r : Rule lam_agent)
    (Hconn : conn_valid lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r))
    (Hneq : a1 <> a2)
    (Hk1 : k <> a1) (Hk2 : k <> a2)
    (i : nat) (c0 : connection lam_agent) (pr : port_ref)
    (Hbp : bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 (y, p) = Some i)
    (Hcb : conn_of_bound lam_agent (ru_conn r) i = Some c0)
    (Hhp : handoff_port lam_agent c0 = Some pr) :
  splice_links lam_agent lam_arity (add_link N (mk_link (k, 1) (y, p))) a1 a2 r
    = mk_link (k, 1) (freshen_pr lam_agent N pr) :: splice_links lam_agent lam_arity N a1 a2 r.
Proof.
  assert (Hwb_yp : is_wire_bound_pos lam_agent lam_arity a1 a2 r (y, p) = false).
  { rewrite (is_wire_bound_pos_of_conn lam_agent lam_arity a1 a2 r i (y, p) Hbp c0 Hcb).
    exact (is_wire_conn_false_of_handoff lam_agent c0 pr Hhp). }
  assert (Hfil : filter (fun l : port_ref * port_ref => negb (is_main_main_link a1 a2 l)
                            && negb (link_incident_wire_bound lam_agent lam_arity a1 a2 r l))
                          (mk_link (k, 1) (y, p) :: nt_links N)
                = mk_link (k, 1) (y, p) :: filter (fun l : port_ref * port_ref => negb (is_main_main_link a1 a2 l)
                            && negb (link_incident_wire_bound lam_agent lam_arity a1 a2 r l))
                          (nt_links N)).
  { change ((if negb (is_main_main_link a1 a2 (mk_link (k, 1) (y, p)))
                   && negb (link_incident_wire_bound lam_agent lam_arity a1 a2 r (mk_link (k, 1) (y, p)))
             then mk_link (k, 1) (y, p) :: filter (fun l : port_ref * port_ref => negb (is_main_main_link a1 a2 l)
                                && negb (link_incident_wire_bound lam_agent lam_arity a1 a2 r l)) (nt_links N)
             else filter (fun l : port_ref * port_ref => negb (is_main_main_link a1 a2 l)
                                && negb (link_incident_wire_bound lam_agent lam_arity a1 a2 r l)) (nt_links N))
             = mk_link (k, 1) (y, p) :: filter (fun l : port_ref * port_ref => negb (is_main_main_link a1 a2 l)
                                && negb (link_incident_wire_bound lam_agent lam_arity a1 a2 r l)) (nt_links N)).
    rewrite (splice_keep_add_link_handoff a1 a2 r k y p Hk1 Hk2 Hwb_yp).
    reflexivity. }
  assert (Hmap1 : map (fun l : port_ref * port_ref =>
      mk_link (fst (rewire_link lam_agent lam_arity (add_link N (mk_link (k, 1) (y, p))) a1 a2 r l))
              (snd (rewire_link lam_agent lam_arity (add_link N (mk_link (k, 1) (y, p))) a1 a2 r l)))
      (filter (fun l : port_ref * port_ref => negb (is_main_main_link a1 a2 l)
               && negb (link_incident_wire_bound lam_agent lam_arity a1 a2 r l)) (nt_links N))
    = map (fun l : port_ref * port_ref =>
      mk_link (fst (rewire_link lam_agent lam_arity N a1 a2 r l))
              (snd (rewire_link lam_agent lam_arity N a1 a2 r l)))
      (filter (fun l : port_ref * port_ref => negb (is_main_main_link a1 a2 l)
               && negb (link_incident_wire_bound lam_agent lam_arity a1 a2 r l)) (nt_links N))).
  { apply map_congr.
    intros l _.
    rewrite (rewire_link_add_link N (mk_link (k, 1) (y, p)) a1 a2 r l).
    reflexivity. }
  assert (Hmap2 : map (fun l : port_ref * port_ref =>
      mk_link (freshen_pr lam_agent (add_link N (mk_link (k, 1) (y, p))) (fst l))
              (freshen_pr lam_agent (add_link N (mk_link (k, 1) (y, p))) (snd l)))
      (nt_links (ru_rhs r))
    = map (fun l : port_ref * port_ref =>
      mk_link (freshen_pr lam_agent N (fst l)) (freshen_pr lam_agent N (snd l)))
      (nt_links (ru_rhs r))).
  { apply map_congr.
    intros l _.
    rewrite (freshen_pr_add_link N (mk_link (k, 1) (y, p)) (fst l)).
    rewrite (freshen_pr_add_link N (mk_link (k, 1) (y, p)) (snd l)).
    reflexivity. }
  assert (Hhead : mk_link (fst (rewire_link lam_agent lam_arity (add_link N (mk_link (k, 1) (y, p))) a1 a2 r (mk_link (k, 1) (y, p))))
                          (snd (rewire_link lam_agent lam_arity (add_link N (mk_link (k, 1) (y, p))) a1 a2 r (mk_link (k, 1) (y, p))))
                = mk_link (k, 1) (freshen_pr lam_agent N pr)).
  { unfold rewire_link, mk_link. destruct (PortRefOrder.leb (k, 1) (y, p)); cbn [fst snd].
    - rewrite (rewire_endpoint_fix_of_ne lam_agent lam_arity _ a1 a2 r k 1 Hk1 Hk2).
      rewrite (rewire_endpoint_frame_handoff N _ a1 a2 r i c0 pr y p Hbp Hcb Hhp).
      reflexivity.
    - rewrite (rewire_endpoint_frame_handoff N _ a1 a2 r i c0 pr y p Hbp Hcb Hhp).
      rewrite (rewire_endpoint_fix_of_ne lam_agent lam_arity _ a1 a2 r k 1 Hk1 Hk2).
      change (mk_link (freshen_pr lam_agent N pr) (k, 1) = mk_link (k, 1) (freshen_pr lam_agent N pr)).
      apply mk_link_comm. }
  unfold splice_links.
  change (nt_links (add_link N (mk_link (k, 1) (y, p)))) with (mk_link (k, 1) (y, p) :: nt_links N).
  rewrite Hfil.
  cbn [map].
  rewrite Hhead.
  rewrite Hmap1, Hmap2.
  rewrite (wire_links_add_link_handoff N k y p a1 a2 r Hconn Hneq Hk1 Hk2 i c0 pr Hbp Hcb Hhp).
  reflexivity.
Qed.

(** [raw_splice] commutes with adding a frame link at a hand-off boundary
    port, rewiring the frame link to the freshened hand-off partner. *)
Lemma raw_splice_add_link_comm_handoff (N : Net lam_agent) (k : nat) (y p : nat)
    (a1 a2 : nat) (r : Rule lam_agent)
    (Hconn : conn_valid lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r))
    (Hneq : a1 <> a2)
    (Hk1 : k <> a1) (Hk2 : k <> a2)
    (i : nat) (c0 : connection lam_agent) (pr : port_ref)
    (Hbp : bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 (y, p) = Some i)
    (Hcb : conn_of_bound lam_agent (ru_conn r) i = Some c0)
    (Hhp : handoff_port lam_agent c0 = Some pr) :
  raw_splice lam_agent lam_arity (add_link N (mk_link (k, 1) (y, p))) a1 a2 r
    = add_link (raw_splice lam_agent lam_arity N a1 a2 r) (mk_link (k, 1) (freshen_pr lam_agent N pr)).
Proof.
  unfold raw_splice, add_link.
  f_equal.
  apply (splice_links_add_link_handoff N k y p a1 a2 r Hconn Hneq Hk1 Hk2 i c0 pr Hbp Hcb Hhp).
Qed.

(** A [mk_link] ends at both of its endpoints. *)
Lemma link_end_b_mk_link_true_1 (x y : port_ref) :
  link_end_b (mk_link x y) x = true.
Proof.
  destruct x as [a p]; destruct y as [b q].
  unfold link_end_b, mk_link.
  destruct (PortRefOrder.leb (a, p) (b, q)); simpl; rewrite !Nat.eqb_refl; simpl.
  all: destruct (Nat.eqb a b), (Nat.eqb p q), (Nat.eqb b a), (Nat.eqb q p); reflexivity.
Qed.

Lemma link_end_b_mk_link_true_2 (x y : port_ref) :
  link_end_b (mk_link x y) y = true.
Proof.
  destruct x as [a p]; destruct y as [b q].
  unfold link_end_b, mk_link.
  destruct (PortRefOrder.leb (a, p) (b, q)); simpl; rewrite !Nat.eqb_refl; simpl.
  all: destruct (Nat.eqb a b), (Nat.eqb p q), (Nat.eqb b a), (Nat.eqb q p); reflexivity.
Qed.

(** A [mk_link] ends at no other port. *)
Lemma link_end_b_mk_link_false_of_ne (x y b : port_ref) (Hx : b <> x) (Hy : b <> y) :
  link_end_b (mk_link x y) b = false.
Proof.
  destruct x as [a p]; destruct y as [c q]; destruct b as [d r].
  unfold link_end_b, mk_link.
  destruct (PortRefOrder.leb (a, p) (c, q)); simpl.
  all: apply (proj2 (orb_false_iff _ _)); split.
  all: destruct (Nat.eqb a d) eqn:E1; destruct (Nat.eqb c d) eqn:E2;
       destruct (Nat.eqb p r) eqn:E3; destruct (Nat.eqb q r) eqn:E4; simpl; try reflexivity.
  all: exfalso.
  all: first [apply Hx; apply (proj1 (Nat.eqb_eq a d)) in E1; apply (proj1 (Nat.eqb_eq p r)) in E3; subst; reflexivity
            | apply Hy; apply (proj1 (Nat.eqb_eq c d)) in E2; apply (proj1 (Nat.eqb_eq q r)) in E4; subst; reflexivity].
Qed.

(** The far endpoint of the first end of a prepended [mk_link] is its second
    end. *)
Lemma far_endpoint_in_mk_link_1 (x y : port_ref) (links : list (port_ref * port_ref)) :
  far_endpoint_in lam_agent (mk_link x y :: links) x = Some y.
Proof.
  destruct x as [a p]; destruct y as [b q].
  simpl. rewrite (link_end_b_mk_link_true_1 (a, p) (b, q)).
  unfold mk_link.
  destruct (PortRefOrder.leb (a, p) (b, q)).
  - destruct (port_ref_eqb (a, p) (a, p)) eqn:E; [reflexivity | ].
    exfalso. rewrite (proj2 (port_ref_eqb_spec (a, p) (a, p)) eq_refl) in E. discriminate E.
  - destruct (port_ref_eqb (b, q) (a, p)) eqn:E.
    + apply (proj1 (port_ref_eqb_spec (b, q) (a, p))) in E. injection E as Eb Eq. subst b q. reflexivity.
    + reflexivity.
Qed.

Lemma far_endpoint_in_mk_link_2 (x y : port_ref) (links : list (port_ref * port_ref)) :
  far_endpoint_in lam_agent (mk_link x y :: links) y = Some x.
Proof.
  destruct x as [a p]; destruct y as [b q].
  simpl. rewrite (link_end_b_mk_link_true_2 (a, p) (b, q)).
  unfold mk_link.
  destruct (PortRefOrder.leb (a, p) (b, q)).
  - destruct (port_ref_eqb (a, p) (b, q)) eqn:E.
    + apply (proj1 (port_ref_eqb_spec (a, p) (b, q))) in E. injection E as Eb Eq. subst b q. reflexivity.
    + reflexivity.
  - destruct (port_ref_eqb (b, q) (b, q)) eqn:E; [reflexivity | ].
    exfalso. rewrite (proj2 (port_ref_eqb_spec (b, q) (b, q)) eq_refl) in E. discriminate E.
Qed.

(** If a wire connection pairs boundary positions [i] and [i'], any port
    whose wire partner is the port at position [i] is the port at position
    [i']. *)
Lemma wire_partner_of_eq_of_bound (a1 a2 : nat) (r : Rule lam_agent)
    (Hconn : conn_valid lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r))
    (Hneq : a1 <> a2)
    (i i' : nat) (c : connection lam_agent) (Hc : In c (ru_conn r))
    (Hwp : wire_positions lam_agent c = Some (i, i'))
    (Hi : i < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
    (Hi' : i' < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
    (e : port_ref)
    (He : wire_partner_of lam_agent lam_arity a1 a2 r e
          = Some (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i)) :
  e = bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i'.
Proof.
  assert (Hcob_i : conn_of_bound lam_agent (ru_conn r) i = Some c).
  { destruct (conn_of_bound lam_agent (ru_conn r) i) as [c'|] eqn:Hcob.
    - assert (Hc'eq : c' = c).
      { apply (conn_of_bound_unique lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn i c c' Hcob Hc).
        destruct c as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2]; simpl in Hwp; try discriminate Hwp.
        simpl. injection Hwp as H1 _. subst i1. apply orb_true_iff. left. apply Nat.eqb_refl. }
      subst c'. reflexivity.
    - exfalso.
      destruct (conn_of_bound_Some lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn i Hi)
        as [c0 [Hc0 _]]. rewrite Hc0 in Hcob. discriminate Hcob. }
  unfold wire_partner_of in He.
  destruct (bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 e) as [ie|] eqn:Hbp; [|discriminate He].
  destruct (conn_of_bound lam_agent (ru_conn r) ie) as [ce|] eqn:Hcob_e; [|discriminate He].
  destruct (wire_positions lam_agent ce) as [[je ke]|] eqn:Hwp_e; [|discriminate He].
  assert (Hce_in : In ce (ru_conn r)).
  { exact (proj1 (find_some (fun c0 : connection lam_agent => conn_contains_bound lam_agent c0 ie) (ru_conn r) Hcob_e)). }
  destruct (wire_position_lt r Hconn ce Hce_in je ke Hwp_e) as [Hje Hke].
  simpl in He.
  destruct (port_ref_eqb e (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 je)) eqn:Hje_eq.
  - apply (proj1 (port_ref_eqb_spec e (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 je))) in Hje_eq.
    injection He as Hke_i. subst e.
    assert (Hke_eq : ke = i).
    { assert (E1 := bound_pos_of_bound_port_of_pos _ _ _ _ Hneq ke Hke).
      assert (E2 := bound_pos_of_bound_port_of_pos _ _ _ _ Hneq i Hi).
      rewrite Hke_i in E1. rewrite E1 in E2. injection E2 as Hke_eq. exact Hke_eq. }
    subst ke.
    assert (Hce_eq : c = ce).
    { apply (conn_of_bound_unique lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn i ce c Hcob_i Hce_in).
      destruct ce as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2]; simpl in Hwp_e; try discriminate Hwp_e.
      simpl. injection Hwp_e as _ H2. subst i2. apply orb_true_iff. right. apply Nat.eqb_refl. }
    subst ce. rewrite Hwp in Hwp_e. injection Hwp_e as Hje_eq2 Hi_eq. subst je. subst i'. reflexivity.
  - injection He as Hje_i.
    assert (Hje_eq2 : je = i).
    { assert (E1 := bound_pos_of_bound_port_of_pos _ _ _ _ Hneq je Hje).
      assert (E2 := bound_pos_of_bound_port_of_pos _ _ _ _ Hneq i Hi).
      rewrite Hje_i in E1. rewrite E1 in E2. injection E2 as Hje_eq2. exact Hje_eq2. }
    subst je.
    assert (Hce_eq : c = ce).
    { apply (conn_of_bound_unique lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn i ce c Hcob_i Hce_in).
      destruct ce as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2]; simpl in Hwp_e; try discriminate Hwp_e.
      simpl. injection Hwp_e as H1 _. subst i1. apply orb_true_iff. left. apply Nat.eqb_refl. }
    subst ce. rewrite Hwp in Hwp_e. injection Hwp_e as Hke_eq2. subst ke.
    pose proof (proj2 (find_some (fun c0 : connection lam_agent => conn_contains_bound lam_agent c0 ie) (ru_conn r) Hcob_e)) as Hcb_ie.
    assert (Hie : ie = i' \/ ie = i).
    { destruct c as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2]; simpl in Hwp, Hcb_ie; try discriminate Hwp.
      injection Hwp as Hi1 Hi2. subst i1 i2. apply orb_true_iff in Hcb_ie.
      destruct Hcb_ie as [H|H].
      - apply (proj1 (Nat.eqb_eq i ie)) in H. right. symmetry. exact H.
      - apply (proj1 (Nat.eqb_eq i' ie)) in H. left. symmetry. exact H. }
    destruct Hie as [Hie|Hie].
    + subst ie. apply (bound_pos_of_Some_inv _ _ _ _ Hneq e i' Hi'). exact Hbp.
    + subst ie. exfalso.
      assert (He_eq : e = bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i).
      { apply (bound_pos_of_Some_inv _ _ _ _ Hneq e i Hi). exact Hbp. }
      rewrite He_eq in Hje_eq.
      rewrite (proj2 (port_ref_eqb_spec _ _) eq_refl) in Hje_eq. discriminate Hje_eq.
Qed.

(** Resolving from a boundary port other than the frame link's endpoint is
    unchanged by adding the frame link at a wire boundary port, when the
    partner side of the wire resolves in one step to a non-boundary port:
    the walk can never divert through the frame link. *)
Lemma resolve_ho_add_link_wire_other (N : Net lam_agent) (k : nat) (y p : nat)
    (a1 a2 : nat) (r : Rule lam_agent)
    (Hwf : well_formed lam_agent lam_arity N)
    (Hconn : conn_valid lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r))
    (Hneq : a1 <> a2)
    (Hk1 : k <> a1) (Hk2 : k <> a2)
    (i i' : nat) (c : connection lam_agent) (Hc : In c (ru_conn r))
    (Hwp : wire_positions lam_agent c = Some (i, i'))
    (Hi : i < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
    (Hi' : i' < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
    (Hbp : bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 (y, p) = Some i)
    (f : port_ref)
    (Hfar : far_endpoint_in lam_agent (nt_links N)
              (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i') = Some f)
    (Hfnb : bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 f = None) :
  forall n b i0, bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 b = Some i0
    -> b <> (y, p) ->
    resolve_wire_endpoint_ho lam_agent lam_arity (add_link N (mk_link (k, 1) (y, p))) a1 a2 r n b
      = resolve_wire_endpoint_ho lam_agent lam_arity N a1 a2 r n b.
Proof.
  assert (Hyp_eq : (y, p) = bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i).
  { apply (bound_pos_of_Some_inv _ _ _ _ Hneq (y, p) i Hi). exact Hbp. }
  induction n as [|n' IH]; intros b i0 Hb Hbne.
  { simpl. reflexivity. }
  { simpl.
    assert (Hbk : b <> (k, 1)).
    { destruct b as [x q]. intro Hbk_eq. injection Hbk_eq as Hx _. subst x.
      unfold bound_pos_of in Hb.
      destruct (Nat.eqb k a1) eqn:E1.
      - exfalso. apply Hk1. apply (proj1 (Nat.eqb_eq k a1)). exact E1.
      - destruct (Nat.eqb k a2) eqn:E2.
        + exfalso. apply Hk2. apply (proj1 (Nat.eqb_eq k a2)). exact E2.
        + discriminate Hb. }
    change (far_endpoint lam_agent (add_link N (mk_link (k, 1) (y, p))) b) with (far_endpoint_in lam_agent (mk_link (k, 1) (y, p) :: nt_links N) b).
    rewrite (far_endpoint_in_add_link (nt_links N) (mk_link (k, 1) (y, p)) b
               (link_end_b_mk_link_false_of_ne (k, 1) (y, p) b Hbk Hbne)).
    change (match far_endpoint_in lam_agent (nt_links N) b with
      | None => None
      | Some e =>
          if is_bound_port (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 e then
            match wire_partner_of lam_agent lam_arity a1 a2 r e with
            | None =>
                match bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 e with
                | None => None
                | Some i0 =>
                    match conn_of_bound lam_agent (ru_conn r) i0 with
                    | None => None
                    | Some c0 =>
                        match handoff_port lam_agent c0 with
                        | None => None
                        | Some pr0 => Some (freshen_pr lam_agent (add_link N (mk_link (k, 1) (y, p))) pr0)
                        end
                    end
                end
            | Some e' => resolve_wire_endpoint_ho lam_agent lam_arity (add_link N (mk_link (k, 1) (y, p))) a1 a2 r n' e'
            end
          else Some e
      end =
      match far_endpoint_in lam_agent (nt_links N) b with
      | None => None
      | Some e =>
          if is_bound_port (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 e then
            match wire_partner_of lam_agent lam_arity a1 a2 r e with
            | None =>
                match bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 e with
                | None => None
                | Some i0 =>
                    match conn_of_bound lam_agent (ru_conn r) i0 with
                    | None => None
                    | Some c0 =>
                        match handoff_port lam_agent c0 with
                        | None => None
                        | Some pr0 => Some (freshen_pr lam_agent N pr0)
                        end
                    end
                end
            | Some e' => resolve_wire_endpoint_ho lam_agent lam_arity N a1 a2 r n' e'
            end
          else Some e
      end).
    destruct (far_endpoint_in lam_agent (nt_links N) b) as [e | ] eqn:Hfe.
    { case (is_bound_port (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 e) as [_ | ].
      { destruct (wire_partner_of lam_agent lam_arity a1 a2 r e) as [e' | ] eqn:He'.
        - assert (He'_bd : exists i0', bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 e' = Some i0').
          { assert (Hwb : is_wire_bound_pos lam_agent lam_arity a1 a2 r e' = true).
            { exact (wire_partner_is_wire_bound a1 a2 r Hconn Hneq e e' He'). }
            unfold is_wire_bound_pos in Hwb.
            destruct (bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 e') as [i0'|] eqn:Hb0; [exists i0'; reflexivity | discriminate Hwb]. }
          destruct He'_bd as [i0' He'_bd].
          assert (He'_ne : e' <> (y, p)).
          { intro He'_yp. subst e'.
            assert (Hf'_eq : e = bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i').
            { apply (wire_partner_of_eq_of_bound a1 a2 r Hconn Hneq i i' c Hc Hwp Hi Hi' e).
              rewrite <- Hyp_eq. exact He'. }
            subst e.
            assert (Hsym : far_endpoint lam_agent N (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i') = Some b).
            { apply (far_endpoint_sym lam_agent lam_arity N Hwf b (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i')).
              change (far_endpoint_in lam_agent (nt_links N) b) with (far_endpoint lam_agent N b). exact Hfe. }
            change (far_endpoint_in lam_agent (nt_links N) (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i')) with (far_endpoint lam_agent N (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i')) in Hfar.
            rewrite Hfar in Hsym. injection Hsym as Hbf. subst b.
            rewrite Hfnb in Hb. discriminate Hb. }
          apply (IH e' i0' He'_bd He'_ne).
        - exact (handoff_expr_add_link N (mk_link (k, 1) (y, p))
                 (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r)))
                 a1 a2 r e). }
      { reflexivity. } }
    { reflexivity. } }
Qed.

(** A wire connection distinct from the frame wire connection uses neither of
    its positions for the frame position [i]: each boundary position occurs in
    exactly one connection. *)
Lemma wire_pos_ne_frame (a1 a2 : nat) (r : Rule lam_agent)
    (Hconn : conn_valid lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r))
    (Hneq : a1 <> a2)
    (i i' : nat) (c : connection lam_agent) (Hc : In c (ru_conn r))
    (Hwp : wire_positions lam_agent c = Some (i, i'))
    (Hi : i < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
    (Hi' : i' < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
    (c' : connection lam_agent) (Hc' : In c' (ru_conn r)) (Hne : c' <> c)
    (j k : nat) (Hwp' : wire_positions lam_agent c' = Some (j, k)) :
  j <> i /\ k <> i.
Proof.
  assert (Hcob_i : conn_of_bound lam_agent (ru_conn r) i = Some c).
  { destruct (conn_of_bound lam_agent (ru_conn r) i) as [c0|] eqn:Hcob.
    - assert (Hc0eq : c0 = c).
      { apply (conn_of_bound_unique lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn i c c0 Hcob Hc).
        destruct c as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2]; simpl in Hwp; try discriminate Hwp.
        simpl. injection Hwp as H1 _. subst i1. apply orb_true_iff. left. apply Nat.eqb_refl. }
      subst c0. reflexivity.
    - exfalso.
      destruct (conn_of_bound_Some lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn i Hi)
        as [c0 [Hc0 _]]. rewrite Hc0 in Hcob. discriminate Hcob. }
  destruct (wire_position_lt r Hconn c' Hc' j k Hwp') as [Hj Hk].
  split.
  - intro Hji. subst j.
    destruct (conn_of_bound lam_agent (ru_conn r) i) as [c0|] eqn:Hcob_j; [|discriminate Hcob_i].
    assert (Hc0_c : c0 = c).
    { apply (conn_of_bound_unique lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn i c c0 Hcob_j Hc).
      destruct c as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2]; simpl in Hwp; try discriminate Hwp.
      simpl. injection Hwp as H1 _. subst i1. apply orb_true_iff. left. apply Nat.eqb_refl. }
    assert (Hc0_c' : c0 = c').
    { apply (conn_of_bound_unique lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn i c' c0 Hcob_j Hc').
      destruct c' as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2]; simpl in Hwp'; try discriminate Hwp'.
      simpl. injection Hwp' as H1 _. subst i1. apply orb_true_iff. left. apply Nat.eqb_refl. }
    apply Hne. rewrite <- Hc0_c'. exact Hc0_c.
  - intro Hki. subst k.
    destruct (conn_of_bound lam_agent (ru_conn r) i) as [c0|] eqn:Hcob_k; [|discriminate Hcob_i].
    assert (Hc0_c : c0 = c).
    { apply (conn_of_bound_unique lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn i c c0 Hcob_k Hc).
      destruct c as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2]; simpl in Hwp; try discriminate Hwp.
      simpl. injection Hwp as H1 _. subst i1. apply orb_true_iff. left. apply Nat.eqb_refl. }
    assert (Hc0_c' : c0 = c').
    { apply (conn_of_bound_unique lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn i c' c0 Hcob_k Hc').
      destruct c' as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2]; simpl in Hwp'; try discriminate Hwp'.
      simpl. injection Hwp' as _ H2. subst i2. apply orb_true_iff. right. apply Nat.eqb_refl. }
    apply Hne. rewrite <- Hc0_c'. exact Hc0_c.
Qed.

(** One-step resolution: if the far endpoint is a non-boundary port, the
    walk stops there immediately. *)
Lemma resolve_ho_one (N : Net lam_agent) (a1 a2 : nat) (r : Rule lam_agent)
    (n : nat) (Hn : 0 < n) (b e : port_ref)
    (Hfar : far_endpoint lam_agent N b = Some e)
    (Hnb : bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 e = None) :
  resolve_wire_endpoint_ho lam_agent lam_arity N a1 a2 r n b = Some e.
Proof.
  destruct n as [|n']; [lia|].
  simpl. rewrite Hfar.
  unfold is_bound_port. rewrite Hnb. reflexivity.
Qed.

(** Adding the frame link at a wire boundary port does not change the wire
    link materialized by any other connection. *)
Lemma wire_link_add_link_wire_other (N : Net lam_agent) (k : nat) (y p : nat)
    (a1 a2 : nat) (r : Rule lam_agent)
    (Hwf : well_formed lam_agent lam_arity N)
    (Hconn : conn_valid lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r))
    (Hneq : a1 <> a2)
    (Hk1 : k <> a1) (Hk2 : k <> a2)
    (i i' : nat) (c : connection lam_agent) (Hc : In c (ru_conn r))
    (Hwp : wire_positions lam_agent c = Some (i, i'))
    (Hi : i < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
    (Hi' : i' < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
    (Hbp : bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 (y, p) = Some i)
    (f : port_ref)
    (Hfar : far_endpoint_in lam_agent (nt_links N)
              (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i') = Some f)
    (Hfnb : bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 f = None)
    (c' : connection lam_agent) (Hc' : In c' (ru_conn r)) (Hne : c' <> c) :
  wire_link lam_agent lam_arity (add_link N (mk_link (k, 1) (y, p))) a1 a2 r c'
    = wire_link lam_agent lam_arity N a1 a2 r c'.
Proof.
  assert (Hyp_eq : (y, p) = bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i).
  { apply (bound_pos_of_Some_inv _ _ _ _ Hneq (y, p) i Hi). exact Hbp. }
  unfold wire_link.
  destruct (wire_positions lam_agent c') as [[j k2]|] eqn:Hwp'; [|reflexivity].
  destruct (wire_position_lt r Hconn c' Hc' j k2 Hwp') as [Hj Hk2r].
  destruct (wire_pos_ne_frame a1 a2 r Hconn Hneq i i' c Hc Hwp Hi Hi' c' Hc' Hne j k2 Hwp') as [Hj_ne Hk2_ne].
  assert (Hbj_ne : bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 j <> (y, p)).
  { intro Heq. rewrite Hyp_eq in Heq.
    assert (E1 := bound_pos_of_bound_port_of_pos _ _ _ _ Hneq j Hj).
    assert (E2 := bound_pos_of_bound_port_of_pos _ _ _ _ Hneq i Hi).
    rewrite Heq in E1. rewrite E1 in E2. injection E2 as Heq_ji. apply Hj_ne. exact Heq_ji. }
  assert (Hbk_ne : bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 k2 <> (y, p)).
  { intro Heq. rewrite Hyp_eq in Heq.
    assert (E1 := bound_pos_of_bound_port_of_pos _ _ _ _ Hneq k2 Hk2r).
    assert (E2 := bound_pos_of_bound_port_of_pos _ _ _ _ Hneq i Hi).
    rewrite Heq in E1. rewrite E1 in E2. injection E2 as Heq_ki. apply Hk2_ne. exact Heq_ki. }
  rewrite (resolve_ho_add_link_wire_other N k y p a1 a2 r Hwf Hconn Hneq Hk1 Hk2 i i' c Hc Hwp Hi Hi' Hbp f Hfar Hfnb
             (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
             (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 j) j
             (bound_pos_of_bound_port_of_pos _ _ _ _ Hneq j Hj) Hbj_ne).
  rewrite (resolve_ho_add_link_wire_other N k y p a1 a2 r Hwf Hconn Hneq Hk1 Hk2 i i' c Hc Hwp Hi Hi' Hbp f Hfar Hfnb
             (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
             (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 k2) k2
             (bound_pos_of_bound_port_of_pos _ _ _ _ Hneq k2 Hk2r) Hbk_ne).
  reflexivity.
Qed.

(** The frame wire connection materializes as the link from the fresh frame
    port to the resolved far endpoint in the added net, and as nothing in [N]
    (the frame endpoint was dangling there). *)
Lemma wire_link_add_link_wire_frame (N : Net lam_agent) (k : nat) (y p : nat)
    (a1 a2 : nat) (r : Rule lam_agent)
    (Hwf : well_formed lam_agent lam_arity N)
    (Hconn : conn_valid lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r))
    (Hneq : a1 <> a2)
    (Hk1 : k <> a1) (Hk2 : k <> a2)
    (i i' : nat) (c : connection lam_agent) (Hc : In c (ru_conn r))
    (Hwp : wire_positions lam_agent c = Some (i, i'))
    (Hi : i < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
    (Hi' : i' < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
    (Hbp : bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 (y, p) = Some i)
    (f : port_ref)
    (Hfar : far_endpoint_in lam_agent (nt_links N)
              (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i') = Some f)
    (Hfnb : bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 f = None)
    (Hfar_yp : far_endpoint_in lam_agent (nt_links N) (y, p) = None) :
  wire_link lam_agent lam_arity (add_link N (mk_link (k, 1) (y, p))) a1 a2 r c = Some (mk_link (k, 1) f)
  /\ wire_link lam_agent lam_arity N a1 a2 r c = None.
Proof.
  assert (Hyp_eq : (y, p) = bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i).
  { apply (bound_pos_of_Some_inv _ _ _ _ Hneq (y, p) i Hi). exact Hbp. }
  assert (Hcob_i : conn_of_bound lam_agent (ru_conn r) i = Some c).
  { destruct (conn_of_bound lam_agent (ru_conn r) i) as [c0|] eqn:Hcob.
    - assert (Hc0eq : c0 = c).
      { apply (conn_of_bound_unique lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn i c c0 Hcob Hc).
        destruct c as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2]; simpl in Hwp; try discriminate Hwp.
        simpl. injection Hwp as H1 _. subst i1. apply orb_true_iff. left. apply Nat.eqb_refl. }
      subst c0. reflexivity.
    - exfalso.
      destruct (conn_of_bound_Some lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn i Hi)
        as [c0 [Hc0 _]]. rewrite Hc0 in Hcob. discriminate Hcob. }
  assert (Hii : i <> i').
  { intro Hii. subst i'.
    assert (Hwp_i : wire_partner_of lam_agent lam_arity a1 a2 r
                      (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i)
                    = Some (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i)).
    { unfold wire_partner_of.
      rewrite (bound_pos_of_bound_port_of_pos _ _ _ _ Hneq i Hi).
      rewrite Hcob_i. rewrite Hwp.
      rewrite (proj2 (port_ref_eqb_spec _ _) eq_refl). reflexivity. }
    apply (wire_partner_distinct lam_agent lam_arity a1 a2 r Hneq Hconn) in Hwp_i.
    apply Hwp_i. reflexivity. }
  assert (Hk1_nb : bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 (k, 1) = None).
  { unfold bound_pos_of.
    destruct (Nat.eqb k a1) eqn:E1.
    - exfalso. apply Hk1. apply (proj1 (Nat.eqb_eq k a1)). exact E1.
    - destruct (Nat.eqb k a2) eqn:E2.
      + exfalso. apply Hk2. apply (proj1 (Nat.eqb_eq k a2)). exact E2.
      + reflexivity. }
  assert (Hbi_k : bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i' <> (k, 1)).
  { unfold bound_port_of_pos.
    destruct (Nat.ltb i' (lam_arity (fst (ru_lhs r)))).
    - intro Heq. injection Heq as Hx _. apply Hk1. symmetry. exact Hx.
    - intro Heq. injection Heq as Hx _. apply Hk2. symmetry. exact Hx. }
  assert (Hbi_yp : bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i' <> (y, p)).
  { intro Heq. rewrite Hyp_eq in Heq.
    assert (E1 := bound_pos_of_bound_port_of_pos _ _ _ _ Hneq i' Hi').
    assert (E2 := bound_pos_of_bound_port_of_pos _ _ _ _ Hneq i Hi).
    rewrite Heq in E1. rewrite E1 in E2. injection E2 as Heq_ii. apply Hii. symmetry. exact Heq_ii. }
  assert (Hpos : 0 < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r))). { lia. }
  assert (Hres_i : resolve_wire_endpoint_ho lam_agent lam_arity (add_link N (mk_link (k, 1) (y, p))) a1 a2 r
                     (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
                     (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i) = Some (k, 1)).
  { apply (resolve_ho_one _ _ _ _ (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r))) Hpos _ (k, 1)).
    - change (far_endpoint lam_agent (add_link N (mk_link (k, 1) (y, p)))
                (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i))
        with (far_endpoint_in lam_agent (mk_link (k, 1) (y, p) :: nt_links N)
                (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i)).
      rewrite <- Hyp_eq.
      exact (far_endpoint_in_mk_link_2 (k, 1) (y, p) (nt_links N)).
    - exact Hk1_nb. }
  assert (Hres_i' : resolve_wire_endpoint_ho lam_agent lam_arity (add_link N (mk_link (k, 1) (y, p))) a1 a2 r
                      (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
                      (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i') = Some f).
  { apply (resolve_ho_one _ _ _ _ (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r))) Hpos _ f).
    - change (far_endpoint lam_agent (add_link N (mk_link (k, 1) (y, p)))
                (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i'))
        with (far_endpoint_in lam_agent (mk_link (k, 1) (y, p) :: nt_links N)
                (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i')).
      rewrite (far_endpoint_in_add_link (nt_links N) (mk_link (k, 1) (y, p))
                 (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i')
                 (link_end_b_mk_link_false_of_ne (k, 1) (y, p)
                    (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i') Hbi_k Hbi_yp)).
      exact Hfar.
    - exact Hfnb. }
  assert (Hres_i_N : resolve_wire_endpoint_ho lam_agent lam_arity N a1 a2 r
                       (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
                       (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i) = None).
  { destruct (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r))) as [|n'] eqn:En; [lia|].
    simpl. change (far_endpoint lam_agent N
                      (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i))
      with (far_endpoint_in lam_agent (nt_links N)
              (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i)).
    rewrite <- Hyp_eq. rewrite Hfar_yp. reflexivity. }
  split.
  - unfold wire_link. rewrite Hwp. rewrite Hres_i, Hres_i'. reflexivity.
  - unfold wire_link. rewrite Hwp. rewrite Hres_i_N. reflexivity.
Qed.

(** A resolved endpoint of a hand-off-aware walk in a well-formed net never
    has the fresh frame agent [k] as its agent: a non-boundary terminal is a
    link end of [N], and a hand-off terminal is freshened above
    [max_agent_id]. *)
Lemma resolve_ho_Some_fst_ne (N : Net lam_agent) (a1 a2 : nat) (r : Rule lam_agent)
    (Hwf : well_formed lam_agent lam_arity N)
    (k : nat) (Hfresh : ~ has_agent lam_agent N k) (Hkmax : k <= max_agent_id lam_agent N) :
  forall n b e, resolve_wire_endpoint_ho lam_agent lam_arity N a1 a2 r n b = Some e
    -> fst e <> k.
Proof.
  induction n as [|n' IH]; intros b e H.
  - discriminate H.
  - simpl in H.
    destruct (far_endpoint lam_agent N b) as [e0|] eqn:Hfe; [|discriminate H].
    destruct (is_bound_port (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 e0) eqn:Hbp.
    + destruct (wire_partner_of lam_agent lam_arity a1 a2 r e0) as [e'|] eqn:Hwp.
      * exact (IH e' e H).
      * destruct (bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 e0) as [i0|] eqn:Hpos; [|discriminate H].
        destruct (conn_of_bound lam_agent (ru_conn r) i0) as [c0|] eqn:Hcob; [|discriminate H].
        destruct (handoff_port lam_agent c0) as [pr|] eqn:Hhp; [|discriminate H].
        injection H as He. subst e.
        unfold freshen_pr. simpl. intro Hk.
        pose proof (fresh_id_gt_max lam_agent N (fst pr)). lia.
    + injection H as He. subst e.
      apply (far_endpoint_in_Some lam_agent (nt_links N) b e0) in Hfe.
      destruct Hfe as [li [Hli [_ Hle]]].
      destruct li as [[x1 u1] [x2 u2]].
      destruct (wf_link_agents lam_agent lam_arity N Hwf x1 x2 u1 u2 Hli) as [Hx1 Hx2].
      destruct Hle as [Heq|Heq]; cbn [fst] in Heq; subst e0; simpl.
      * intro Hk. apply Hfresh. rewrite <- Hk. exact Hx1.
      * intro Hk. apply Hfresh. rewrite <- Hk. exact Hx2.
Qed.

(** At a wire boundary port the frame link is dropped by [splice_links] and
    reappears as the materialized wire link: up to [Permutation] the wire
    links of the added net are the frame link plus those of [N]. *)
Lemma wire_links_add_link_wire (N : Net lam_agent) (k : nat) (y p : nat)
    (a1 a2 : nat) (r : Rule lam_agent)
    (Hwf : well_formed lam_agent lam_arity N)
    (Hconn : conn_valid lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r))
    (Hneq : a1 <> a2)
    (Hk1 : k <> a1) (Hk2 : k <> a2)
    (Hfresh : ~ has_agent lam_agent N k) (Hkmax : k <= max_agent_id lam_agent N)
    (i i' : nat) (c : connection lam_agent) (Hc : In c (ru_conn r))
    (Hwp : wire_positions lam_agent c = Some (i, i'))
    (Hi : i < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
    (Hi' : i' < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
    (Hbp : bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 (y, p) = Some i)
    (f : port_ref)
    (Hfar : far_endpoint_in lam_agent (nt_links N)
              (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i') = Some f)
    (Hfnb : bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 f = None)
    (Hfar_yp : far_endpoint_in lam_agent (nt_links N) (y, p) = None) :
  Permutation (wire_links lam_agent lam_arity (add_link N (mk_link (k, 1) (y, p))) a1 a2 r)
              (mk_link (k, 1) f :: wire_links lam_agent lam_arity N a1 a2 r).
Proof.
  destruct (wire_link_add_link_wire_frame N k y p a1 a2 r Hwf Hconn Hneq Hk1 Hk2 i i' c Hc Hwp Hi Hi' Hbp f Hfar Hfnb Hfar_yp)
    as [Hframe_add Hframe_N].
  assert (Hnot_in : ~ In (mk_link (k, 1) f) (wire_links lam_agent lam_arity N a1 a2 r)).
  { intro Hin. unfold wire_links in Hin.
    apply In_remove_dup_links in Hin.
    apply in_flat_map in Hin.
    destruct Hin as [c' [Hc' Hin']].
    destruct (wire_link lam_agent lam_arity N a1 a2 r c') as [l|] eqn:Hwl; [|simpl in Hin'; contradiction].
    simpl in Hin'. destruct Hin' as [Hin'|Hin']; [|contradiction].
    subst l.
    destruct (wire_link_Some_char lam_agent lam_arity N a1 a2 r c' (mk_link (k, 1) f) Hwl)
      as [i0 [j0 [qi [qj [Hwp' [Hres_i [Hres_j Hl_mk]]]]]]].
    assert (Hfst : fst qi = k \/ fst qj = k).
    { unfold mk_link in Hl_mk.
      destruct (PortRefOrder.leb (k, 1) f); destruct (PortRefOrder.leb qi qj); simpl in Hl_mk;
        injection Hl_mk as H1 H2.
      - left. rewrite <- H1. reflexivity.
      - right. rewrite <- H1. reflexivity.
      - right. rewrite <- H2. reflexivity.
      - left. rewrite <- H2. reflexivity. }
    destruct Hfst as [Hfst|Hfst].
    - apply (resolve_ho_Some_fst_ne N a1 a2 r Hwf k Hfresh Hkmax _ _ _ Hres_i). exact Hfst.
    - apply (resolve_ho_Some_fst_ne N a1 a2 r Hwf k Hfresh Hkmax _ _ _ Hres_j). exact Hfst. }
  apply NoDup_Permutation.
  - exact (NoDup_remove_dup_links _).
  - apply NoDup_cons.
    + exact Hnot_in.
    + exact (NoDup_remove_dup_links _).
  - intro x. split.
    + intro Hin. unfold wire_links in Hin.
      apply In_remove_dup_links in Hin.
      apply in_flat_map in Hin.
      destruct Hin as [c' [Hc' Hin']].
      destruct (classic (c' = c)) as [Hcc|Hcc].
      * subst c'. left.
        rewrite Hframe_add in Hin'. simpl in Hin'.
        destruct Hin' as [Hin'|Hin']; [exact Hin' | contradiction].
      * right. unfold wire_links.
        apply (In_In_remove_dup_links x (flat_map (fun c0 => match wire_link lam_agent lam_arity N a1 a2 r c0 with
                | None => nil | Some l => l :: nil end) (ru_conn r))).
        apply in_flat_map. exists c'. split; [exact Hc'|].
        rewrite <- (wire_link_add_link_wire_other N k y p a1 a2 r Hwf Hconn Hneq Hk1 Hk2 i i' c Hc Hwp Hi Hi' Hbp f Hfar Hfnb c' Hc' Hcc).
        exact Hin'.
    + intro Hin. destruct Hin as [Hin|Hin].
      * subst x. unfold wire_links.
        apply (In_In_remove_dup_links (mk_link (k, 1) f)
          (flat_map (fun c0 => match wire_link lam_agent lam_arity (add_link N (mk_link (k, 1) (y, p))) a1 a2 r c0 with
                | None => nil | Some l => l :: nil end) (ru_conn r))).
        apply in_flat_map. exists c. split; [exact Hc|].
        rewrite Hframe_add. simpl. left. reflexivity.
      * unfold wire_links in Hin.
        apply In_remove_dup_links in Hin.
        apply in_flat_map in Hin.
        destruct Hin as [c' [Hc' Hin']].
        destruct (classic (c' = c)) as [Hcc|Hcc].
        -- subst c'. rewrite Hframe_N in Hin'. simpl in Hin'. contradiction.
        -- unfold wire_links.
           apply (In_In_remove_dup_links x (flat_map (fun c0 => match wire_link lam_agent lam_arity (add_link N (mk_link (k, 1) (y, p))) a1 a2 r c0 with
                | None => nil | Some l => l :: nil end) (ru_conn r))).
           apply in_flat_map. exists c'. split; [exact Hc'|].
           rewrite (wire_link_add_link_wire_other N k y p a1 a2 r Hwf Hconn Hneq Hk1 Hk2 i i' c Hc Hwp Hi Hi' Hbp f Hfar Hfnb c' Hc' Hcc).
           exact Hin'.
Qed.

(** At a wire boundary port, [splice_links] of the added net is a
    [Permutation] of the frame link prepended to [splice_links] of [N]: the
    frame link is dropped by the wire filter and materialized instead. *)
Lemma splice_links_add_link_wire (N : Net lam_agent) (k : nat) (y p : nat)
    (a1 a2 : nat) (r : Rule lam_agent)
    (Hwf : well_formed lam_agent lam_arity N)
    (Hconn : conn_valid lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r))
    (Hneq : a1 <> a2)
    (Hk1 : k <> a1) (Hk2 : k <> a2)
    (Hfresh : ~ has_agent lam_agent N k) (Hkmax : k <= max_agent_id lam_agent N)
    (i i' : nat) (c : connection lam_agent) (Hc : In c (ru_conn r))
    (Hwp : wire_positions lam_agent c = Some (i, i'))
    (Hi : i < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
    (Hi' : i' < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
    (Hbp : bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 (y, p) = Some i)
    (f : port_ref)
    (Hfar : far_endpoint_in lam_agent (nt_links N)
              (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i') = Some f)
    (Hfnb : bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 f = None)
    (Hfar_yp : far_endpoint_in lam_agent (nt_links N) (y, p) = None) :
  Permutation (splice_links lam_agent lam_arity (add_link N (mk_link (k, 1) (y, p))) a1 a2 r)
              (mk_link (k, 1) f :: splice_links lam_agent lam_arity N a1 a2 r).
Proof.
  assert (Hwb_yp : is_wire_bound_pos lam_agent lam_arity a1 a2 r (y, p) = true).
  { unfold is_wire_bound_pos. rewrite Hbp.
    destruct (conn_of_bound lam_agent (ru_conn r) i) as [c0|] eqn:Hcob.
    - assert (Hc0eq : c0 = c).
      { apply (conn_of_bound_unique lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn i c c0 Hcob Hc).
        destruct c as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2]; simpl in Hwp; try discriminate Hwp.
        simpl. injection Hwp as H1 _. subst i1. apply orb_true_iff. left. apply Nat.eqb_refl. }
      subst c0. unfold is_wire_conn.
      destruct c as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2]; simpl in Hwp; try discriminate Hwp.
      reflexivity.
    - exfalso.
      destruct (conn_of_bound_Some lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn i Hi)
        as [c0 [Hc0 _]]. rewrite Hc0 in Hcob. discriminate Hcob. }
  assert (Hfil : filter (fun l : port_ref * port_ref => negb (is_main_main_link a1 a2 l)
                            && negb (link_incident_wire_bound lam_agent lam_arity a1 a2 r l))
                          (mk_link (k, 1) (y, p) :: nt_links N)
                = filter (fun l : port_ref * port_ref => negb (is_main_main_link a1 a2 l)
                            && negb (link_incident_wire_bound lam_agent lam_arity a1 a2 r l))
                          (nt_links N)).
  { change ((if negb (is_main_main_link a1 a2 (mk_link (k, 1) (y, p)))
                   && negb (link_incident_wire_bound lam_agent lam_arity a1 a2 r (mk_link (k, 1) (y, p)))
             then mk_link (k, 1) (y, p) :: filter (fun l : port_ref * port_ref => negb (is_main_main_link a1 a2 l)
                                  && negb (link_incident_wire_bound lam_agent lam_arity a1 a2 r l)) (nt_links N)
             else filter (fun l : port_ref * port_ref => negb (is_main_main_link a1 a2 l)
                                  && negb (link_incident_wire_bound lam_agent lam_arity a1 a2 r l)) (nt_links N))
             = filter (fun l : port_ref * port_ref => negb (is_main_main_link a1 a2 l)
                       && negb (link_incident_wire_bound lam_agent lam_arity a1 a2 r l)) (nt_links N)).
    unfold link_incident_wire_bound, mk_link.
    destruct (PortRefOrder.leb (k, 1) (y, p)); cbn [fst snd].
    - rewrite Hwb_yp. rewrite (is_wire_bound_pos_false_of_ne lam_agent lam_arity a1 a2 r k 1 Hk1 Hk2).
      rewrite andb_false_r. reflexivity.
    - rewrite Hwb_yp. rewrite (is_wire_bound_pos_false_of_ne lam_agent lam_arity a1 a2 r k 1 Hk1 Hk2).
      rewrite andb_false_r. reflexivity. }
  assert (Hmap1 : map (fun l : port_ref * port_ref =>
      mk_link (fst (rewire_link lam_agent lam_arity (add_link N (mk_link (k, 1) (y, p))) a1 a2 r l))
              (snd (rewire_link lam_agent lam_arity (add_link N (mk_link (k, 1) (y, p))) a1 a2 r l)))
      (filter (fun l : port_ref * port_ref => negb (is_main_main_link a1 a2 l)
               && negb (link_incident_wire_bound lam_agent lam_arity a1 a2 r l)) (nt_links N))
    = map (fun l : port_ref * port_ref =>
      mk_link (fst (rewire_link lam_agent lam_arity N a1 a2 r l))
              (snd (rewire_link lam_agent lam_arity N a1 a2 r l)))
      (filter (fun l : port_ref * port_ref => negb (is_main_main_link a1 a2 l)
               && negb (link_incident_wire_bound lam_agent lam_arity a1 a2 r l)) (nt_links N))).
  { apply map_congr. intros l _.
    rewrite (rewire_link_add_link N (mk_link (k, 1) (y, p)) a1 a2 r l). reflexivity. }
  assert (Hmap2 : map (fun l : port_ref * port_ref =>
      mk_link (freshen_pr lam_agent (add_link N (mk_link (k, 1) (y, p))) (fst l))
              (freshen_pr lam_agent (add_link N (mk_link (k, 1) (y, p))) (snd l)))
      (nt_links (ru_rhs r))
    = map (fun l : port_ref * port_ref =>
      mk_link (freshen_pr lam_agent N (fst l)) (freshen_pr lam_agent N (snd l)))
      (nt_links (ru_rhs r))).
  { apply map_congr. intros l _.
    rewrite (freshen_pr_add_link N (mk_link (k, 1) (y, p)) (fst l)).
    rewrite (freshen_pr_add_link N (mk_link (k, 1) (y, p)) (snd l)). reflexivity. }
  unfold splice_links.
  change (nt_links (add_link N (mk_link (k, 1) (y, p)))) with (mk_link (k, 1) (y, p) :: nt_links N).
  rewrite Hfil, Hmap1, Hmap2.
  rewrite (wire_links_add_link_wire N k y p a1 a2 r Hwf Hconn Hneq Hk1 Hk2 Hfresh Hkmax i i' c Hc Hwp Hi Hi' Hbp f Hfar Hfnb Hfar_yp).
  rewrite !app_assoc.
  apply Permutation_sym.
  apply Permutation_middle.
Qed.

(** At a wire boundary port, [raw_splice] of the added net is isomorphic
    (identity on agent ids) to the spliced net with the materialized frame
    link added. *)
Lemma raw_splice_add_link_iso_wire (N : Net lam_agent) (k : nat) (y p : nat)
    (a1 a2 : nat) (r : Rule lam_agent)
    (Hwf : well_formed lam_agent lam_arity N)
    (Hconn : conn_valid lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r))
    (Hneq : a1 <> a2)
    (Hk1 : k <> a1) (Hk2 : k <> a2)
    (Hfresh : ~ has_agent lam_agent N k) (Hkmax : k <= max_agent_id lam_agent N)
    (i i' : nat) (c : connection lam_agent) (Hc : In c (ru_conn r))
    (Hwp : wire_positions lam_agent c = Some (i, i'))
    (Hi : i < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
    (Hi' : i' < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
    (Hbp : bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 (y, p) = Some i)
    (f : port_ref)
    (Hfar : far_endpoint_in lam_agent (nt_links N)
              (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i') = Some f)
    (Hfnb : bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 f = None)
    (Hfar_yp : far_endpoint_in lam_agent (nt_links N) (y, p) = None) :
  net_iso lam_agent lam_arity
    (raw_splice lam_agent lam_arity (add_link N (mk_link (k, 1) (y, p))) a1 a2 r)
    (add_link (raw_splice lam_agent lam_arity N a1 a2 r) (mk_link (k, 1) f)).
Proof.
  assert (Hperm : Permutation
    (splice_links lam_agent lam_arity (add_link N (mk_link (k, 1) (y, p))) a1 a2 r)
    (mk_link (k, 1) f :: splice_links lam_agent lam_arity N a1 a2 r)).
  { exact (splice_links_add_link_wire N k y p a1 a2 r Hwf Hconn Hneq Hk1 Hk2 Hfresh Hkmax
             i i' c Hc Hwp Hi Hi' Hbp f Hfar Hfnb Hfar_yp). }
  refine (mkNetIso (fun x => x) _ _ _).
  - assert (E : map (fun pp : nat * lam_agent => (fst pp, snd pp))
                    (splice_agents lam_agent (add_link N (mk_link (k, 1) (y, p))) a1 a2 r)
                  = splice_agents lam_agent N a1 a2 r).
    { change (splice_agents lam_agent (add_link N (mk_link (k, 1) (y, p))) a1 a2 r)
        with (splice_agents lam_agent N a1 a2 r).
      induction (splice_agents lam_agent N a1 a2 r) as [|pp pps IHpps]; simpl.
      - reflexivity.
      - destruct pp as [a A]. simpl. rewrite IHpps. reflexivity. }
    change (nt_agents (raw_splice lam_agent lam_arity (add_link N (mk_link (k, 1) (y, p))) a1 a2 r))
      with (splice_agents lam_agent (add_link N (mk_link (k, 1) (y, p))) a1 a2 r).
    change (nt_agents (add_link (raw_splice lam_agent lam_arity N a1 a2 r) (mk_link (k, 1) f)))
      with (splice_agents lam_agent N a1 a2 r).
    rewrite E. apply Permutation_refl.
  - intros a1' a2' _ _ H. exact H.
  - assert (Hmap_eq : forall l : port_ref * port_ref,
        mk_link (fst (fst l), snd (fst l)) (fst (snd l), snd (snd l)) = mk_link (fst l) (snd l)).
    { intros [x y0]. destruct x as [a p0]. destruct y0 as [b q]. reflexivity. }
    cbn [nt_links nt_agents raw_splice add_link].
    rewrite (map_ext _ (fun l : port_ref * port_ref => mk_link (fst l) (snd l)) Hmap_eq _).
    rewrite (splice_links_canonical lam_agent lam_arity (add_link N (mk_link (k, 1) (y, p))) a1 a2 r).
    exact Hperm.
Qed.

(** Reversed form of [wire_partner_of_eq_of_bound]: a wire partner at the
    second position forces the port to be at the first position. *)
Lemma wire_partner_of_eq_of_bound_rev (a1 a2 : nat) (r : Rule lam_agent)
    (Hconn : conn_valid lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r))
    (Hneq : a1 <> a2)
    (i j : nat) (c : connection lam_agent) (Hc : In c (ru_conn r))
    (Hwp : wire_positions lam_agent c = Some (i, j))
    (Hi : i < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
    (Hj : j < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
    (e : port_ref)
    (He : wire_partner_of lam_agent lam_arity a1 a2 r e
          = Some (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 j)) :
  e = bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i.
Proof.
  assert (Hpartner := He).
  assert (Hcob_j : conn_of_bound lam_agent (ru_conn r) j = Some c).
  { destruct (conn_of_bound lam_agent (ru_conn r) j) as [c'|] eqn:Hcob.
    - assert (Hc'eq : c' = c).
      { apply (conn_of_bound_unique lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn j c c' Hcob Hc).
        destruct c as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2]; simpl in Hwp; try discriminate Hwp.
        simpl. injection Hwp as _ H2. subst i2. apply orb_true_iff. right. apply Nat.eqb_refl. }
      subst c'. reflexivity.
    - exfalso.
      destruct (conn_of_bound_Some lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn j Hj)
        as [c0 [Hc0 _]]. rewrite Hc0 in Hcob. discriminate Hcob. }
  unfold wire_partner_of in He.
  destruct (bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 e) as [ie|] eqn:Hbp; [|discriminate He].
  destruct (conn_of_bound lam_agent (ru_conn r) ie) as [ce|] eqn:Hcob_e; [|discriminate He].
  destruct (wire_positions lam_agent ce) as [[je ke]|] eqn:Hwp_e; [|discriminate He].
  assert (Hce_in : In ce (ru_conn r)).
  { exact (proj1 (find_some (fun c0 : connection lam_agent => conn_contains_bound lam_agent c0 ie) (ru_conn r) Hcob_e)). }
  destruct (wire_position_lt r Hconn ce Hce_in je ke Hwp_e) as [Hje Hke].
  simpl in He.
  destruct (port_ref_eqb e (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 je)) eqn:Hje_eq.
  - apply (proj1 (port_ref_eqb_spec e (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 je))) in Hje_eq.
    subst e.
    injection He as Hke_bp.
    assert (Hke_eq : ke = j).
    { assert (E1 := bound_pos_of_bound_port_of_pos _ _ _ _ Hneq ke Hke).
      assert (E2 := bound_pos_of_bound_port_of_pos _ _ _ _ Hneq j Hj).
      rewrite Hke_bp in E1. rewrite E1 in E2. injection E2 as Hke_eq. exact Hke_eq. }
    subst ke.
    assert (Hce_eq : c = ce).
    { apply (conn_of_bound_unique lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn j ce c Hcob_j Hce_in).
      destruct ce as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2]; simpl in Hwp_e; try discriminate Hwp_e.
      simpl. injection Hwp_e as _ H2. subst i2. apply orb_true_iff. right. apply Nat.eqb_refl. }
    subst ce. rewrite Hwp in Hwp_e. injection Hwp_e as Hje_eq2. subst je. reflexivity.
  - injection He as Hje_bp.
    assert (Hje_eq2 : je = j).
    { assert (E1 := bound_pos_of_bound_port_of_pos _ _ _ _ Hneq je Hje).
      assert (E2 := bound_pos_of_bound_port_of_pos _ _ _ _ Hneq j Hj).
      rewrite Hje_bp in E1. rewrite E1 in E2. injection E2 as Hje_eq2. exact Hje_eq2. }
    subst je.
    assert (Hce_eq : c = ce).
    { apply (conn_of_bound_unique lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn j ce c Hcob_j Hce_in).
      destruct ce as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2]; simpl in Hwp_e; try discriminate Hwp_e.
      simpl. injection Hwp_e as H1 _. subst i1. apply orb_true_iff. left. apply Nat.eqb_refl. }
    subst ce.
    assert (Hpair : (j, ke) = (i, j)) by congruence.
    injection Hpair as Hji Hkj. subst ke.
    pose proof (proj2 (find_some (fun c0 : connection lam_agent => conn_contains_bound lam_agent c0 ie) (ru_conn r) Hcob_e)) as Hcb_ie.
    assert (Hie : ie = i \/ ie = j).
    { destruct c as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2]; simpl in Hwp, Hcb_ie; try discriminate Hwp.
      injection Hwp as Hi1 Hj1. subst i1 i2. apply orb_true_iff in Hcb_ie.
      destruct Hcb_ie as [H|H].
      - apply (proj1 (Nat.eqb_eq i ie)) in H. left. symmetry. exact H.
      - apply (proj1 (Nat.eqb_eq j ie)) in H. right. symmetry. exact H. }
    destruct Hie as [Hie|Hie].
    + subst ie. exfalso.
      assert (He_eq : e = bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i).
      { apply (bound_pos_of_Some_inv _ _ _ _ Hneq e i Hi). exact Hbp. }
      rewrite <- Hji in He_eq. rewrite He_eq in Hje_eq.
      assert (Ht : port_ref_eqb (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 j)
                             (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 j) = true).
      { apply (proj2 (port_ref_eqb_spec _ _)). reflexivity. }
      rewrite Ht in Hje_eq. discriminate Hje_eq.
    + subst ie. exfalso.
      assert (He_eq : e = bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 j).
      { apply (bound_pos_of_Some_inv _ _ _ _ Hneq e j Hj). exact Hbp. }
      rewrite He_eq in Hpartner.
      assert (Hdist : bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 j
                      <> bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 j).
      { apply (wire_partner_distinct lam_agent lam_arity a1 a2 r Hneq Hconn). exact Hpartner. }
      apply Hdist. reflexivity.
Qed.

(** A hand-off-aware walk resolving to the far endpoint [f] of a wire
    connection's second side starts only at that side or at the frame
    endpoint [(y, p)]: the walk reaches [f] only through its unique incident
    link, and reaches the boundary side only through a partner jump from the
    other side. *)
Lemma resolve_ho_Some_f_implies (N : Net lam_agent) (a1 a2 : nat) (r : Rule lam_agent)
    (Hwf : well_formed lam_agent lam_arity N)
    (Hconn : conn_valid lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r))
    (Hneq : a1 <> a2)
    (i i' : nat) (c : connection lam_agent) (Hc : In c (ru_conn r))
    (Hwp : wire_positions lam_agent c = Some (i, i'))
    (Hi : i < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
    (Hi' : i' < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
    (y p : nat)
    (Hbp : bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 (y, p) = Some i)
    (Hfree_yp : is_free lam_agent lam_arity N (y, p))
    (f : port_ref)
    (Hfar : far_endpoint_in lam_agent (nt_links N)
              (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i') = Some f)
    (Hfnb : bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 f = None) :
  forall n b i0, bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 b = Some i0
    -> resolve_wire_endpoint_ho lam_agent lam_arity N a1 a2 r n b = Some f
    -> b = bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i'
       \/ b = (y, p).
Proof.
  assert (Hyp_eq : (y, p) = bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i).
  { apply (bound_pos_of_Some_inv _ _ _ _ Hneq (y, p) i Hi). exact Hbp. }
  induction n as [|n' IH]; intros b i0 Hb H.
  - discriminate H.
  - simpl in H.
    destruct (far_endpoint lam_agent N b) as [e0|] eqn:Hfe; [|discriminate H].
    destruct (is_bound_port (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 e0) eqn:Hbpe.
    + destruct (wire_partner_of lam_agent lam_arity a1 a2 r e0) as [e'|] eqn:Hwp_e.
      * assert (Hwb : is_wire_bound_pos lam_agent lam_arity a1 a2 r e' = true).
        { exact (wire_partner_is_wire_bound a1 a2 r Hconn Hneq e0 e' Hwp_e). }
        unfold is_wire_bound_pos in Hwb.
        destruct (bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 e') as [ii|] eqn:Hbie; [|discriminate Hwb].
        destruct (IH e' ii Hbie H) as [He' | He'].
        -- exfalso.
           assert (He0 : e0 = bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i).
           { apply (wire_partner_of_eq_of_bound_rev a1 a2 r Hconn Hneq i i' c Hc Hwp Hi Hi' e0).
             rewrite He' in Hwp_e. exact Hwp_e. }
           assert (Hbyp : far_endpoint lam_agent N b = Some (y, p)).
           { rewrite Hyp_eq. rewrite <- He0. exact Hfe. }
           destruct Hfree_yp as [la0 [Hlab [Hrang Hpu]]].
           apply (far_endpoint_in_Some lam_agent (nt_links N) b (y, p)) in Hbyp.
           destruct Hbyp as [l [Hl Hend]]. apply Hpu. exists l. split; [exact Hl|]. exact (proj2 Hend).
        -- exfalso.
           assert (He0 : e0 = bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i').
           { apply (wire_partner_of_eq_of_bound a1 a2 r Hconn Hneq i i' c Hc Hwp Hi Hi' e0).
             rewrite He' in Hwp_e. rewrite Hyp_eq in Hwp_e. exact Hwp_e. }
           assert (Hsym2 : far_endpoint lam_agent N e0 = Some b).
           { apply (far_endpoint_sym lam_agent lam_arity N Hwf b e0). exact Hfe. }
           rewrite He0 in Hsym2.
           change (far_endpoint_in lam_agent (nt_links N) (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i')) with (far_endpoint lam_agent N (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i')) in Hfar.
           rewrite Hfar in Hsym2. injection Hsym2 as Hb_eq. subst b.
           rewrite Hfnb in Hb. discriminate Hb.
      * destruct (bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 e0) as [ii|] eqn:Hpos; [|discriminate H].
        destruct (conn_of_bound lam_agent (ru_conn r) ii) as [c0|] eqn:Hcob; [|discriminate H].
        destruct (handoff_port lam_agent c0) as [pr|] eqn:Hhp; [|discriminate H].
        injection H as He. subst f.
        assert (Hle : fst (freshen_pr lam_agent N pr) <= max_agent_id lam_agent N).
        { destruct (far_endpoint_in_Some lam_agent (nt_links N) (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i')
                    (freshen_pr lam_agent N pr) Hfar) as [l [Hl [_ Hlf]]].
          destruct l as [[x1 u1] [x2 u2]]. destruct (freshen_pr lam_agent N pr) as [fa fq] eqn:Hfr.
          destruct (wf_link_agents lam_agent lam_arity N Hwf x1 x2 u1 u2 Hl) as [Hx1 Hx2].
          destruct Hlf as [Heq|Heq]; injection Heq as Hf1 _; simpl; rewrite <- Hf1.
          - apply (agent_id_le_max_agent_id lam_agent N x1). exact Hx1.
          - apply (agent_id_le_max_agent_id lam_agent N x2). exact Hx2. }
        unfold freshen_pr in Hle. simpl in Hle.
        pose proof (fresh_id_gt_max lam_agent N (fst pr)). lia.
    + injection H as He. subst e0.
      assert (Hsym1 : far_endpoint lam_agent N f = Some b).
      { apply (far_endpoint_sym lam_agent lam_arity N Hwf b f). exact Hfe. }
      assert (Hsym2 : far_endpoint lam_agent N f = Some (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i')).
      { apply (far_endpoint_sym lam_agent lam_arity N Hwf (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i') f).
        change (far_endpoint_in lam_agent (nt_links N) (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i')) with (far_endpoint lam_agent N (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i')) in Hfar.
        exact Hfar. }
      rewrite Hsym2 in Hsym1. injection Hsym1 as Hb_eq. left. symmetry. exact Hb_eq.
Qed.

(** Positions of a different wire connection are also distinct from the
    second position [i'] of [c] (the [i']-analogue of [wire_pos_ne_frame]). *)
Lemma wire_pos_ne_frame2 (a1 a2 : nat) (r : Rule lam_agent)
    (Hconn : conn_valid lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r))
    (Hneq : a1 <> a2)
    (i i' : nat) (c : connection lam_agent) (Hc : In c (ru_conn r))
    (Hwp : wire_positions lam_agent c = Some (i, i'))
    (Hi : i < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
    (Hi' : i' < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
    (c' : connection lam_agent) (Hc' : In c' (ru_conn r)) (Hne : c' <> c)
    (j k : nat) (Hwp' : wire_positions lam_agent c' = Some (j, k)) :
  j <> i' /\ k <> i'.
Proof.
  assert (Hcob_i' : conn_of_bound lam_agent (ru_conn r) i' = Some c).
  { destruct (conn_of_bound lam_agent (ru_conn r) i') as [c0|] eqn:Hcob.
    - assert (Hc0eq : c0 = c).
      { apply (conn_of_bound_unique lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn i' c c0 Hcob Hc).
        destruct c as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2]; simpl in Hwp; try discriminate Hwp.
        simpl. injection Hwp as _ H2. subst i2. apply orb_true_iff. right. apply Nat.eqb_refl. }
      subst c0. reflexivity.
    - exfalso.
      destruct (conn_of_bound_Some lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn i' Hi')
        as [c0 [Hc0 _]]. rewrite Hc0 in Hcob. discriminate Hcob. }
  destruct (wire_position_lt r Hconn c' Hc' j k Hwp') as [Hj Hk].
  split.
  - intro Hji. subst j.
    destruct (conn_of_bound lam_agent (ru_conn r) i') as [c0|] eqn:Hcob_j; [|discriminate Hcob_i'].
    assert (Hc0_c : c0 = c).
    { apply (conn_of_bound_unique lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn i' c c0 Hcob_j Hc).
      destruct c as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2]; simpl in Hwp; try discriminate Hwp.
      simpl. injection Hwp as _ H2. subst i2. apply orb_true_iff. right. apply Nat.eqb_refl. }
    assert (Hc0_c' : c0 = c').
    { apply (conn_of_bound_unique lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn i' c' c0 Hcob_j Hc').
      destruct c' as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2]; simpl in Hwp'; try discriminate Hwp'.
      simpl. injection Hwp' as H1 _. subst i1. apply orb_true_iff. left. apply Nat.eqb_refl. }
    apply Hne. rewrite <- Hc0_c'. exact Hc0_c.
  - intro Hki. subst k.
    destruct (conn_of_bound lam_agent (ru_conn r) i') as [c0|] eqn:Hcob_k; [|discriminate Hcob_i'].
    assert (Hc0_c : c0 = c).
    { apply (conn_of_bound_unique lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn i' c c0 Hcob_k Hc).
      destruct c as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2]; simpl in Hwp; try discriminate Hwp.
      simpl. injection Hwp as _ H2. subst i2. apply orb_true_iff. right. apply Nat.eqb_refl. }
    assert (Hc0_c' : c0 = c').
    { apply (conn_of_bound_unique lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn i' c' c0 Hcob_k Hc').
      destruct c' as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2]; simpl in Hwp'; try discriminate Hwp'.
      simpl. injection Hwp' as _ H2. subst i2. apply orb_true_iff. right. apply Nat.eqb_refl. }
    apply Hne. rewrite <- Hc0_c'. exact Hc0_c.
Qed.

(** Freeness of the far endpoint [f] of a wire connection's second side is
    preserved by [raw_splice]: [f]'s only incident link in [N] is the
    wire-incident link to the second boundary port, which [splice_links]
    drops, and no other splice part re-creates an incident link at [f] (kept
    links by port uniqueness and the wire filter, freshened links by
    freshness, wire links by [resolve_ho_Some_f_implies]). *)
Lemma raw_splice_pres_free_wire_far (N : Net lam_agent) (a1 a2 : nat) (r : Rule lam_agent)
    (Hwf : well_formed lam_agent lam_arity N)
    (Hconn : conn_valid lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r))
    (Hneq : a1 <> a2)
    (i i' : nat) (c : connection lam_agent) (Hc : In c (ru_conn r))
    (Hwp : wire_positions lam_agent c = Some (i, i'))
    (Hi : i < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
    (Hi' : i' < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
    (y p : nat)
    (Hbp : bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 (y, p) = Some i)
    (Hfree_yp : is_free lam_agent lam_arity N (y, p))
    (f : port_ref)
    (Hfar : far_endpoint_in lam_agent (nt_links N)
              (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i') = Some f)
    (Hfnb : bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 f = None)
    (Hfar_yp : far_endpoint_in lam_agent (nt_links N) (y, p) = None)
    (Hfa1 : fst f <> a1) (Hfa2 : fst f <> a2) :
  is_free lam_agent lam_arity (raw_splice lam_agent lam_arity N a1 a2 r) f.
Proof.
  assert (Hyp_eq : (y, p) = bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i).
  { apply (bound_pos_of_Some_inv _ _ _ _ Hneq (y, p) i Hi). exact Hbp. }
  destruct f as [fx fp]. cbn [fst snd] in Hfa1, Hfa2.
  destruct (far_endpoint_in_Some lam_agent (nt_links N)
              (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i') (fx, fp) Hfar)
    as [l0 [Hl0 [Hl0_other Hlf0]]].
  destruct l0 as [[x1 u1] [x2 u2]].
  unfold link_end in Hl0_other, Hlf0. cbn [fst snd] in Hl0_other, Hlf0.
  destruct (wf_link_agents lam_agent lam_arity N Hwf x1 x2 u1 u2 Hl0) as [Hx1 Hx2].
  assert (Hfx_le : fx <= max_agent_id lam_agent N).
  { destruct Hlf0 as [Heq|Heq]; injection Heq as Hf1 _; rewrite <- Hf1.
    - apply (agent_id_le_max_agent_id lam_agent N x1). exact Hx1.
    - apply (agent_id_le_max_agent_id lam_agent N x2). exact Hx2. }
  assert (Hex : exists la, agent_label lam_agent N fx = Some la /\ fp <= lam_arity la).
  { destruct (agent_label lam_agent N x1) as [la|] eqn:E1; [|exfalso; apply Hx1; exact E1].
    destruct (agent_label lam_agent N x2) as [lb|] eqn:E2; [|exfalso; apply Hx2; exact E2].
    destruct (wf_links Hwf x1 x2 u1 u2 Hl0) as [_ [_ Hrw]].
    destruct (Hrw la lb E1 E2) as [Hr1 Hr2].
    destruct Hlf0 as [Heq|Heq]; injection Heq as Hf1 Hf2.
    - exists la. split; [rewrite <- Hf1; exact E1|]. rewrite <- Hf2. exact Hr1.
    - exists lb. split; [rewrite <- Hf1; exact E2|]. rewrite <- Hf2. exact Hr2. }
  destruct Hex as [la [Hlab Hrange]].
  assert (Hlab_sp : agent_label lam_agent (raw_splice lam_agent lam_arity N a1 a2 r) fx = Some la).
  { exact (raw_splice_agent_label_kept lam_agent lam_arity N a1 a2 r Hwf fx la Hfa1 Hfa2 Hlab). }
  assert (Hwb_other : is_wire_bound_pos lam_agent lam_arity a1 a2 r
                        (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i') = true).
  { assert (Hother_bp : bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2
                          (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i') = Some i').
    { apply (bound_pos_of_bound_port_of_pos _ _ _ _ Hneq i' Hi'). }
    unfold is_wire_bound_pos. rewrite Hother_bp.
    destruct (conn_of_bound lam_agent (ru_conn r) i') as [c0|] eqn:Hcob.
    - assert (Hc0eq : c0 = c).
      { apply (conn_of_bound_unique lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn i' c c0 Hcob Hc).
        destruct c as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2]; simpl in Hwp; try discriminate Hwp.
        simpl. injection Hwp as _ H2. subst i2. apply orb_true_iff. right. apply Nat.eqb_refl. }
      subst c0. unfold is_wire_conn.
      destruct c as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2]; simpl in Hwp; try discriminate Hwp.
      reflexivity.
    - exfalso.
      destruct (conn_of_bound_Some lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn i' Hi')
        as [c0 [Hc0 _]]. rewrite Hc0 in Hcob. discriminate Hcob. }
  exists la. split; [|split].
  - exact Hlab_sp.
  - exact Hrange.
  - intros [l [Hl Hend]].
    unfold raw_splice, splice_links in Hl. simpl in Hl.
    apply in_app_iff in Hl. destruct Hl as [Hl | Hl].
    + apply in_map_iff in Hl.
      destruct Hl as [l0' [Hl0' Hl0'in]].
      apply filter_In in Hl0'in.
      destruct Hl0'in as [Hl0'in Hfilt].
      assert (Hend_fixed : forall e, (fst l0' = e \/ snd l0' = e)
                      -> rewire_endpoint lam_agent lam_arity N a1 a2 r e = (fx, fp) -> False).
      { intros e He_end Hrw.
        destruct (rewire_endpoint_cases lam_agent lam_arity N a1 a2 r Hneq e) as [Hfix | [pr0 Hfresh]].
        - rewrite Hfix in Hrw. subst e.
          assert (Huniq : l0' = ((x1, u1), (x2, u2))).
          { destruct (classic (l0' = ((x1, u1), (x2, u2)))) as [Hcc|Hcc]; [exact Hcc|].
            exfalso. apply (wf_ports Hwf (fx, fp) l0' ((x1, u1), (x2, u2)) Hl0'in Hl0 Hcc).
            split.
            - unfold link_end. exact He_end.
            - unfold link_end. exact Hlf0. }
          subst l0'.
          apply andb_true_iff in Hfilt. destruct Hfilt as [_ Hfilt].
          unfold link_incident_wire_bound in Hfilt. cbn [fst snd] in Hfilt.
          destruct Hl0_other as [Ho|Ho]; rewrite Ho in Hfilt; rewrite Hwb_other in Hfilt;
          apply negb_true_iff in Hfilt; apply orb_false_iff in Hfilt; destruct Hfilt; congruence.
        - rewrite Hfresh in Hrw.
          unfold freshen_pr in Hrw. simpl in Hrw.
          injection Hrw as Hfy _. pose proof (fresh_id_gt_max lam_agent N (fst pr0)). lia. }
      rewrite <- Hl0' in Hend. unfold link_end, mk_link in Hend.
      destruct (PortRefOrder.leb (rewire_endpoint lam_agent lam_arity N a1 a2 r (fst l0'))
                                 (rewire_endpoint lam_agent lam_arity N a1 a2 r (snd l0'))); simpl in Hend.
      * destruct Hend as [Hend | Hend].
        -- apply (Hend_fixed (fst l0')); [left; reflexivity|exact Hend].
        -- apply (Hend_fixed (snd l0')); [right; reflexivity|exact Hend].
      * destruct Hend as [Hend | Hend].
        -- apply (Hend_fixed (snd l0')); [right; reflexivity|exact Hend].
        -- apply (Hend_fixed (fst l0')); [left; reflexivity|exact Hend].
    + apply in_app_iff in Hl. destruct Hl as [Hl | Hl].
      * apply in_map_iff in Hl. destruct Hl as [lr [Hlr Hlr_in]]. subst l.
        assert (Hfresh_ne : forall pr : port_ref, fresh_id lam_agent N (fst pr) <> fx).
        { intros pr Heq. unfold fresh_id in Heq. pose proof (fresh_id_gt_max lam_agent N (fst pr)). lia. }
        unfold link_end, mk_link in Hend.
        destruct (PortRefOrder.leb (freshen_pr lam_agent N (fst lr)) (freshen_pr lam_agent N (snd lr))); simpl in Hend.
        all: destruct Hend as [Hend|Hend]; injection Hend as Hfy _;
             first [exact (Hfresh_ne (fst lr) Hfy) | exact (Hfresh_ne (snd lr) Hfy)].
      * unfold wire_links in Hl.
        apply In_remove_dup_links in Hl.
        apply in_flat_map in Hl.
        destruct Hl as [c' [Hc' Hin']].
        destruct (wire_link lam_agent lam_arity N a1 a2 r c') as [wl|] eqn:Hwl; [|destruct Hin'].
        assert (Hl_eq : l = wl).
        { destruct Hin' as [H|H]; [symmetry; exact H | destruct H]. }
        subst l.
        unfold wire_link in Hwl.
        destruct (wire_positions lam_agent c') as [[j k]|] eqn:Hwp'; [|discriminate Hwl].
        destruct (wire_position_lt r Hconn c' Hc' j k Hwp') as [Hj Hk].
        assert (Hres_i : resolve_wire_endpoint_ho lam_agent lam_arity N a1 a2 r
                           (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
                           (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i) = None).
        { destruct (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r))) as [|n'] eqn:Hn; [reflexivity|].
          simpl. destruct (far_endpoint lam_agent N (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i)) as [e0|] eqn:Hfe; [|reflexivity].
          exfalso. unfold far_endpoint in Hfe. rewrite <- Hyp_eq in Hfe. rewrite Hfar_yp in Hfe. discriminate Hfe. }
        destruct (resolve_wire_endpoint_ho lam_agent lam_arity N a1 a2 r
                    (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
                    (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 j)) as [e1|] eqn:He1; [|discriminate Hwl].
        destruct (resolve_wire_endpoint_ho lam_agent lam_arity N a1 a2 r
                    (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
                    (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 k)) as [e2|] eqn:He2; [|discriminate Hwl].
        injection Hwl as Hwl_eq. subst wl.
        assert (Hpre : forall j0, j0 < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r))
                        -> resolve_wire_endpoint_ho lam_agent lam_arity N a1 a2 r
                             (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
                             (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 j0) = Some (fx, fp)
                        -> j0 = i \/ j0 = i').
        { intros j0 Hj0 Hr.
          assert (Hbp_j0 : bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2
                            (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 j0) = Some j0).
          { apply (bound_pos_of_bound_port_of_pos _ _ _ _ Hneq j0 Hj0). }
          destruct (resolve_ho_Some_f_implies N a1 a2 r Hwf Hconn Hneq i i' c Hc Hwp Hi Hi' y p Hbp Hfree_yp (fx, fp) Hfar Hfnb
                     (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
                     (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 j0) j0 Hbp_j0 Hr) as [Hq|Hq].
          - right. apply (bound_port_of_pos_inj _ _ _ _ Hneq j0 i' Hj0 Hi'). exact Hq.
          - left. rewrite Hyp_eq in Hq. apply (bound_port_of_pos_inj _ _ _ _ Hneq j0 i Hj0 Hi). exact Hq. }
        assert (Hend12 : (fx, fp) = e1 \/ (fx, fp) = e2).
        { unfold link_end, mk_link in Hend.
          destruct (PortRefOrder.leb e1 e2); simpl in Hend.
          - destruct Hend as [Hend|Hend]; [left|right]; symmetry; exact Hend.
          - destruct Hend as [Hend|Hend]; [right|left]; symmetry; exact Hend. }
        destruct (classic (c' = c)) as [Hcc|Hcc].
        -- subst c'. rewrite Hwp in Hwp'. injection Hwp' as Hji Hki. subst j.
           rewrite Hres_i in He1. discriminate He1.
        -- destruct Hend12 as [Hend12|Hend12].
           ++ rewrite <- Hend12 in He1. destruct (Hpre j Hj He1) as [Hji|Hji'].
              ** rewrite Hji in He1. rewrite Hres_i in He1. discriminate He1.
              ** destruct (wire_pos_ne_frame2 a1 a2 r Hconn Hneq i i' c Hc Hwp Hi Hi' c' Hc' Hcc j k Hwp') as [Hnj _].
                 apply Hnj. exact Hji'.
           ++ rewrite <- Hend12 in He2. destruct (Hpre k Hk He2) as [Hki|Hki'].
              ** rewrite Hki in He2. rewrite Hres_i in He2. discriminate He2.
              ** destruct (wire_pos_ne_frame2 a1 a2 r Hconn Hneq i i' c Hc Hwp Hi Hi' c' Hc' Hcc j k Hwp') as [_ Hnk].
                 apply Hnk. exact Hki'.
Qed.

(** The lower-bound invariant [Hbound] on agent ids is preserved by
    [raw_splice]: kept agents are agents of [N], and freshened agents are
    strictly above [max_agent_id N], hence above [S k] via any agent of [N]. *)
Lemma raw_splice_pres_bound (N : Net lam_agent) (a1 a2 : nat) (r : Rule lam_agent) (k : nat)
    (Hbound : forall a, has_agent lam_agent N a -> S k <= a)
    (Ha1 : has_agent lam_agent N a1) :
  forall a, has_agent lam_agent (raw_splice lam_agent lam_arity N a1 a2 r) a -> S k <= a.
Proof.
  intros a Ha.
  apply (proj1 (has_agent_In lam_agent (raw_splice lam_agent lam_arity N a1 a2 r) a)) in Ha.
  unfold raw_splice, splice_agents in Ha. simpl in Ha.
  rewrite map_app in Ha.
  apply in_app_iff in Ha. destruct Ha as [Ha | Ha].
  - apply in_map_iff in Ha. destruct Ha as [p [Hp Hpin]]. apply filter_In in Hpin.
    destruct Hpin as [Hpin _].
    assert (Hhas : has_agent lam_agent N (fst p)).
    { apply (proj2 (has_agent_In lam_agent N (fst p))). apply in_map_iff. exists p.
      split; [reflexivity|exact Hpin]. }
    rewrite <- Hp. exact (Hbound (fst p) Hhas).
  - apply in_map_iff in Ha. destruct Ha as [p [Hp Hpin]].
    apply in_map_iff in Hpin. destruct Hpin as [q [Hq _]].
    rewrite <- Hq in Hp. simpl in Hp.
    assert (Hmax : S k <= max_agent_id lam_agent N).
    { apply Nat.le_trans with a1.
      - exact (Hbound a1 Ha1).
      - apply (agent_id_le_max_agent_id lam_agent N a1). exact Ha1. }
    pose proof (fresh_id_gt_max lam_agent N (fst q)). lia.
Qed.

(** [add_agent] and [add_link] commute definitionally: both only prepend to
    their respective list. *)
Lemma add_agent_add_link_comm (N : Net lam_agent) (k : nat) (l : port_ref * port_ref) :
  add_link (add_agent N k A) l = add_agent (add_link N l) k A.
Proof. reflexivity. Qed.

(** Non-boundary case of the frame commutation, with the frame agent [k]
    outside: [raw_splice] commutes with [add_link] (mixed) and with
    [add_agent]. *)
Lemma raw_splice_add_link_add_agent_comm_mixed (N : Net lam_agent) (l0 : port_ref * port_ref)
    (k a1 a2 : nat) (r : Rule lam_agent)
    (Hag : (fst (fst l0) <> a1 /\ fst (fst l0) <> a2 \/ snd (fst l0) = 0)
           /\ (fst (snd l0) <> a1 /\ fst (snd l0) <> a2 \/ snd (snd l0) = 0))
    (Hmm1 : fst (fst l0) <> a1) (Hmm2 : fst (fst l0) <> a2)
    (Hcan : l0 = mk_link (fst l0) (snd l0))
    (Hkmax : k <= max_agent_id lam_agent N) (Hk1 : k <> a1) (Hk2 : k <> a2) :
  raw_splice lam_agent lam_arity (add_link (add_agent N k A) l0) a1 a2 r
    = add_link (add_agent (raw_splice lam_agent lam_arity N a1 a2 r) k A) l0.
Proof.
  rewrite (add_agent_add_link_comm N k l0).
  rewrite (raw_splice_add_agent_comm (add_link N l0) k a1 a2 Hkmax Hk1 Hk2 r).
  rewrite (raw_splice_add_link_comm_mixed N l0 a1 a2 r Hag Hmm1 Hmm2 Hcan).
  reflexivity.
Qed.

(** Hand-off boundary case of the frame commutation, with the frame agent [k]
    outside: the frame link's second end is rewired to the freshened RHS port. *)
Lemma raw_splice_add_link_add_agent_comm_handoff (N : Net lam_agent) (k : nat) (y p : nat)
    (a1 a2 : nat) (r : Rule lam_agent)
    (Hconn : conn_valid lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r))
    (Hneq : a1 <> a2) (Hk1 : k <> a1) (Hk2 : k <> a2)
    (i : nat) (c0 : connection lam_agent) (pr : port_ref)
    (Hbp : bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 (y, p) = Some i)
    (Hcb : conn_of_bound lam_agent (ru_conn r) i = Some c0)
    (Hhp : handoff_port lam_agent c0 = Some pr)
    (Hkmax : k <= max_agent_id lam_agent N) :
  raw_splice lam_agent lam_arity (add_link (add_agent N k A) (mk_link (k, 1) (y, p))) a1 a2 r
    = add_link (add_agent (raw_splice lam_agent lam_arity N a1 a2 r) k A)
        (mk_link (k, 1) (freshen_pr lam_agent N pr)).
Proof.
  rewrite (add_agent_add_link_comm N k (mk_link (k, 1) (y, p))).
  rewrite (raw_splice_add_agent_comm (add_link N (mk_link (k, 1) (y, p))) k a1 a2 Hkmax Hk1 Hk2 r).
  rewrite (raw_splice_add_link_comm_handoff N k y p a1 a2 r Hconn Hneq Hk1 Hk2 i c0 pr Hbp Hcb Hhp).
  reflexivity.
Qed.

(** Wire boundary case of the frame commutation, with the frame agent [k]
    outside: the frame link is dropped by the wire filter and the wire
    materialization joins [(k, 1)] to the resolved far endpoint [f]. *)
Lemma raw_splice_add_link_add_agent_iso_wire (N : Net lam_agent) (k : nat) (y p : nat)
    (a1 a2 : nat) (r : Rule lam_agent)
    (Hwf : well_formed lam_agent lam_arity N)
    (Hconn : conn_valid lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r))
    (Hneq : a1 <> a2) (Hk1 : k <> a1) (Hk2 : k <> a2)
    (Hfresh : ~ has_agent lam_agent N k) (Hkmax : k <= max_agent_id lam_agent N)
    (i i' : nat) (c : connection lam_agent) (Hc : In c (ru_conn r))
    (Hwp : wire_positions lam_agent c = Some (i, i'))
    (Hi : i < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
    (Hi' : i' < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
    (Hbp : bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 (y, p) = Some i)
    (f : port_ref)
    (Hfar : far_endpoint_in lam_agent (nt_links N)
              (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i') = Some f)
    (Hfnb : bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 f = None)
    (Hfar_yp : far_endpoint_in lam_agent (nt_links N) (y, p) = None) :
  net_iso lam_agent lam_arity
    (raw_splice lam_agent lam_arity (add_link (add_agent N k A) (mk_link (k, 1) (y, p))) a1 a2 r)
    (add_link (add_agent (raw_splice lam_agent lam_arity N a1 a2 r) k A) (mk_link (k, 1) f)).
Proof.
  assert (Hperm : Permutation
    (splice_links lam_agent lam_arity (add_link N (mk_link (k, 1) (y, p))) a1 a2 r)
    (mk_link (k, 1) f :: splice_links lam_agent lam_arity N a1 a2 r)).
  { exact (splice_links_add_link_wire N k y p a1 a2 r Hwf Hconn Hneq Hk1 Hk2 Hfresh Hkmax
             i i' c Hc Hwp Hi Hi' Hbp f Hfar Hfnb Hfar_yp). }
  rewrite (add_agent_add_link_comm N k (mk_link (k, 1) (y, p))).
  rewrite (raw_splice_add_agent_comm (add_link N (mk_link (k, 1) (y, p))) k a1 a2 Hkmax Hk1 Hk2 r).
  rewrite (add_agent_add_link_comm (raw_splice lam_agent lam_arity N a1 a2 r) k (mk_link (k, 1) f)).
  refine (mkNetIso (fun x => x) _ _ _).
  - assert (E : map (fun pp : nat * lam_agent => (fst pp, snd pp))
                    (splice_agents lam_agent (add_link N (mk_link (k, 1) (y, p))) a1 a2 r)
                  = splice_agents lam_agent N a1 a2 r).
    { change (splice_agents lam_agent (add_link N (mk_link (k, 1) (y, p))) a1 a2 r)
        with (splice_agents lam_agent N a1 a2 r).
      induction (splice_agents lam_agent N a1 a2 r) as [|pp pps IHpps]; simpl.
      - reflexivity.
      - destruct pp as [a A]. simpl. rewrite IHpps. reflexivity. }
    unfold add_agent. simpl.
    apply Permutation_cons.
    + reflexivity.
    + change (nt_agents (raw_splice lam_agent lam_arity (add_link N (mk_link (k, 1) (y, p))) a1 a2 r))
        with (splice_agents lam_agent (add_link N (mk_link (k, 1) (y, p))) a1 a2 r).
      change (nt_agents (add_link (raw_splice lam_agent lam_arity N a1 a2 r) (mk_link (k, 1) f)))
        with (splice_agents lam_agent N a1 a2 r).
      rewrite E. apply Permutation_refl.
  - intros a1' a2' _ _ H. exact H.
  - assert (Hmap_eq : forall l : port_ref * port_ref,
        mk_link (fst (fst l), snd (fst l)) (fst (snd l), snd (snd l)) = mk_link (fst l) (snd l)).
    { intros [x y0]. destruct x as [a p0]. destruct y0 as [b q]. reflexivity. }
    cbn [nt_links nt_agents raw_splice add_link add_agent].
    rewrite (map_ext _ (fun l : port_ref * port_ref => mk_link (fst l) (snd l)) Hmap_eq _).
    rewrite (splice_links_canonical lam_agent lam_arity (add_link N (mk_link (k, 1) (y, p))) a1 a2 r).
    exact Hperm.
Qed.

(** Single-step lifting of a step through the frame [add_link (add_agent N k A)
    (mk_link (k, 1) (y, p))] when [(y, p)] is not a boundary port of the fired
    pair: the frame link is unchanged, and the target is in [raw_splice]
    coordinates. The witness's fired agents are all above [k] ([Hbound]), so
    [(y, p)] is not in the fired pair either (a free main port cannot be one of
    the pair's agents). *)
Definition step_frame_nonbound (N : Net lam_agent) (a b : nat) (alpha beta : lam_agent)
    (r : Rule lam_agent) (k y p : nat)
    (Hwf : well_formed lam_agent lam_arity N)
    (Hap : is_active_pair lam_agent lam_arity N a b)
    (Hla : agent_label lam_agent N a = Some alpha)
    (Hlb : agent_label lam_agent N b = Some beta)
    (Hr : sys_rules lam_system alpha beta = Some r)
    (Hlhs : ru_lhs r = (alpha, beta))
    (Hbound : forall a0, has_agent lam_agent N a0 -> S k <= a0)
    (Hkmax : k <= max_agent_id lam_agent N)
    (Hfresh : ~ has_agent lam_agent N k)
    (Hfree_yp : is_free lam_agent lam_arity N (y, p))
    (Hnb : bound_pos_of (lam_arity alpha) (lam_arity beta) a b (y, p) = None) :
  { y' : nat & { p' : nat & is_free lam_agent lam_arity (raw_splice lam_agent lam_arity N a b r) (y', p')
      * step lam_agent lam_system (add_link (add_agent N k A) (mk_link (k, 1) (y, p)))
          (add_link (add_agent (raw_splice lam_agent lam_arity N a b r) k A) (mk_link (k, 1) (y', p'))) } }.
Proof.
  destruct Hap as [Hneq [Ha1 [Ha2 Hl]]].
  assert (Hk1 : k <> a). { intro Heq. subst a. pose proof (Hbound k Ha1). lia. }
  assert (Hk2 : k <> b). { intro Heq. subst b. pose proof (Hbound k Ha2). lia. }
  assert (Hky : y <> k).
  { destruct Hfree_yp as [la [Hla_y [Hrange Hpu]]].
    change (agent_of (y, p)) with y in Hla_y.
    assert (Hy_agent : has_agent lam_agent N y).
    { unfold has_agent. rewrite Hla_y. discriminate. }
    pose proof (Hbound y Hy_agent). lia. }
  assert (Hy1 : y <> a).
  { destruct Hfree_yp as [la [Hla_y [Hrange Hpu]]].
    change (agent_of (y, p)) with y in Hla_y.
    change (port_of (y, p)) with p in Hrange.
    intro Heq. subst y.
    assert (Hla_eq : la = alpha) by congruence.
    unfold bound_pos_of in Hnb. cbn [fst snd] in Hnb. rewrite Nat.eqb_refl in Hnb.
    destruct (Nat.leb 1 p && Nat.leb p (lam_arity alpha)) eqn:Er.
    - discriminate Hnb.
    - apply andb_false_iff in Er. destruct Er as [Er|Er].
      + apply Nat.leb_gt in Er. assert (Hp0 : p = 0) by lia. subst p.
        apply Hpu. destruct Hl as [Hl|Hl].
        * exists ((a, 0), (b, 0)). split; [exact Hl|]. left. reflexivity.
        * exists ((b, 0), (a, 0)). split; [exact Hl|]. right. reflexivity.
      + apply Nat.leb_gt in Er. rewrite Hla_eq in Hrange. lia. }
  assert (Hy2 : y <> b).
  { destruct Hfree_yp as [la [Hla_y [Hrange Hpu]]].
    change (agent_of (y, p)) with y in Hla_y.
    change (port_of (y, p)) with p in Hrange.
    intro Heq. subst y.
    assert (Hlb_eq : la = beta) by congruence.
    unfold bound_pos_of in Hnb. cbn [fst snd] in Hnb.
    destruct (Nat.eqb b a) eqn:Eba.
    - apply Hneq. apply (proj1 (Nat.eqb_eq b a)) in Eba. symmetry. exact Eba.
    - rewrite Nat.eqb_refl in Hnb.
      destruct (Nat.leb 1 p && Nat.leb p (lam_arity beta)) eqn:Er.
      + discriminate Hnb.
      + apply andb_false_iff in Er. destruct Er as [Er|Er].
        * apply Nat.leb_gt in Er. assert (Hp0 : p = 0) by lia. subst p.
          apply Hpu. destruct Hl as [Hl|Hl].
          -- exists ((a, 0), (b, 0)). split; [exact Hl|]. right. reflexivity.
          -- exists ((b, 0), (a, 0)). split; [exact Hl|]. left. reflexivity.
        * apply Nat.leb_gt in Er. rewrite Hlb_eq in Hrange. lia. }
  assert (Hcan : mk_link (k, 1) (y, p)
                 = mk_link (fst (mk_link (k, 1) (y, p))) (snd (mk_link (k, 1) (y, p)))).
  { symmetry. apply mk_link_idempotent. }
  assert (Hends : fst (mk_link (k, 1) (y, p)) <> snd (mk_link (k, 1) (y, p))).
  { unfold mk_link. destruct (PortRefOrder.leb (k, 1) (y, p)); cbn [fst snd];
    intro Heq; injection Heq as Hk Hf; lia. }
  assert (Hag : (fst (fst (mk_link (k, 1) (y, p))) <> a /\ fst (fst (mk_link (k, 1) (y, p))) <> b
                \/ snd (fst (mk_link (k, 1) (y, p))) = 0)
               /\ (fst (snd (mk_link (k, 1) (y, p))) <> a /\ fst (snd (mk_link (k, 1) (y, p))) <> b
                   \/ snd (snd (mk_link (k, 1) (y, p))) = 0)).
  { unfold mk_link. destruct (PortRefOrder.leb (k, 1) (y, p)); cbn [fst snd];
    split; left; split; assumption. }
  assert (Hmm1 : fst (fst (mk_link (k, 1) (y, p))) <> a).
  { unfold mk_link. destruct (PortRefOrder.leb (k, 1) (y, p)); cbn [fst snd]; assumption. }
  assert (Hmm2 : fst (fst (mk_link (k, 1) (y, p))) <> b).
  { unfold mk_link. destruct (PortRefOrder.leb (k, 1) (y, p)); cbn [fst snd]; assumption. }
  assert (Hwf_add : well_formed lam_agent lam_arity (add_agent N k A)).
  { exact (add_agent_pres_wf N k Hwf Hfresh). }
  assert (Hfree_k1 : is_free lam_agent lam_arity (add_agent N k A) (k, 1)).
  { exact (is_free_add_agent_head N k Hfresh Hwf). }
  assert (Hfree_yp_add : is_free lam_agent lam_arity (add_agent N k A) (y, p)).
  { exact (is_free_add_agent N k A (y, p) Hky Hfree_yp). }
  assert (Hfree1_src : is_free lam_agent lam_arity (add_agent N k A) (fst (mk_link (k, 1) (y, p)))).
  { unfold mk_link. destruct (PortRefOrder.leb (k, 1) (y, p)); cbn [fst]; assumption. }
  assert (Hfree2_src : is_free lam_agent lam_arity (add_agent N k A) (snd (mk_link (k, 1) (y, p)))).
  { unfold mk_link. destruct (PortRefOrder.leb (k, 1) (y, p)); cbn [snd]; assumption. }
  assert (Hwf_src : well_formed lam_agent lam_arity
                (add_link (add_agent N k A) (mk_link (k, 1) (y, p)))).
  { exact (add_link_pres_wf (add_agent N k A) (mk_link (k, 1) (y, p))
            Hwf_add Hfree1_src Hfree2_src Hcan Hends). }
  assert (Hap_src : is_active_pair lam_agent lam_arity
                  (add_link (add_agent N k A) (mk_link (k, 1) (y, p))) a b).
  { apply add_link_pres_active_pair.
    exact (add_agent_pres_active_pair N k a b (conj Hneq (conj Ha1 (conj Ha2 Hl))) Hk1 Hk2). }
  assert (Hla_src : agent_label lam_agent (add_link (add_agent N k A) (mk_link (k, 1) (y, p))) a = Some alpha).
  { exact (add_agent_pres_agent_label N k a alpha Hla Hk1). }
  assert (Hlb_src : agent_label lam_agent (add_link (add_agent N k A) (mk_link (k, 1) (y, p))) b = Some beta).
  { exact (add_agent_pres_agent_label N k b beta Hlb Hk2). }
  assert (Hrhs : well_formed lam_agent lam_arity (ru_rhs r)).
  { exact (sys_valid_wf lam_agent lam_system alpha beta r Hr). }
  assert (Hconn : conn_valid lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r)).
  { exact (sys_valid_conn lam_agent lam_system alpha beta r Hr). }
  assert (Hwf_sp : well_formed lam_agent lam_arity (raw_splice lam_agent lam_arity N a b r)).
  { exact (raw_splice_wf lam_agent lam_arity N a b r alpha beta Hla Hlb Hlhs Hwf
            (conj Hneq (conj Ha1 (conj Ha2 Hl))) Hrhs Hconn). }
  assert (Hfree_sp : is_free lam_agent lam_arity (raw_splice lam_agent lam_arity N a b r) (y, p)).
  { exact (raw_splice_pres_free_nonpair N a b r y p Hfree_yp Hy1 Hy2 Hneq Hwf). }
  assert (Hfresh_sp : ~ has_agent lam_agent (raw_splice lam_agent lam_arity N a b r) k).
  { exact (raw_splice_not_has_agent N a b r k Hkmax Hfresh). }
  assert (Hfree_k1_sp : is_free lam_agent lam_arity (add_agent (raw_splice lam_agent lam_arity N a b r) k A) (k, 1)).
  { exact (is_free_add_agent_head (raw_splice lam_agent lam_arity N a b r) k Hfresh_sp Hwf_sp). }
  assert (Hfree_yp_sp : is_free lam_agent lam_arity (add_agent (raw_splice lam_agent lam_arity N a b r) k A) (y, p)).
  { exact (is_free_add_agent (raw_splice lam_agent lam_arity N a b r) k A (y, p) Hky Hfree_sp). }
  assert (Hfree1_sp : is_free lam_agent lam_arity (add_agent (raw_splice lam_agent lam_arity N a b r) k A)
                        (fst (mk_link (k, 1) (y, p)))).
  { unfold mk_link. destruct (PortRefOrder.leb (k, 1) (y, p)); cbn [fst]; assumption. }
  assert (Hfree2_sp : is_free lam_agent lam_arity (add_agent (raw_splice lam_agent lam_arity N a b r) k A)
                        (snd (mk_link (k, 1) (y, p)))).
  { unfold mk_link. destruct (PortRefOrder.leb (k, 1) (y, p)); cbn [snd]; assumption. }
  assert (Hwf_target : well_formed lam_agent lam_arity
                (add_link (add_agent (raw_splice lam_agent lam_arity N a b r) k A) (mk_link (k, 1) (y, p)))).
  { exact (add_link_pres_wf (add_agent (raw_splice lam_agent lam_arity N a b r) k A)
            (mk_link (k, 1) (y, p)) (add_agent_pres_wf _ _ Hwf_sp Hfresh_sp)
            Hfree1_sp Hfree2_sp Hcan Hends). }
  exists y. exists p. split; [exact Hfree_sp|].
  refine (step_intro lam_agent lam_system (add_link (add_agent N k A) (mk_link (k, 1) (y, p)))
          (add_link (add_agent (raw_splice lam_agent lam_arity N a b r) k A) (mk_link (k, 1) (y, p)))
          a b alpha beta r Hwf_src Hap_src Hla_src Hlb_src Hr Hlhs _).
  change (sys_arity lam_system) with lam_arity.
  rewrite (raw_splice_add_link_add_agent_comm_mixed N (mk_link (k, 1) (y, p)) k a b r
             Hag Hmm1 Hmm2 Hcan Hkmax Hk1 Hk2).
  apply net_iso_reflexive. exact Hwf_target.
Qed.

(** Single-step lifting of a step through the frame [add_link (add_agent N k A)
    (mk_link (k, 1) (y, p))] when [(y, p)] is a hand-off boundary port: the
    frame link is rewired to the freshened RHS port, and the target is in
    [raw_splice] coordinates. *)
Definition step_frame_handoff (N : Net lam_agent) (a b : nat) (alpha beta : lam_agent)
    (r : Rule lam_agent) (k y p : nat)
    (Hwf : well_formed lam_agent lam_arity N)
    (Hap : is_active_pair lam_agent lam_arity N a b)
    (Hla : agent_label lam_agent N a = Some alpha)
    (Hlb : agent_label lam_agent N b = Some beta)
    (Hr : sys_rules lam_system alpha beta = Some r)
    (Hlhs : ru_lhs r = (alpha, beta))
    (Hbound : forall a0, has_agent lam_agent N a0 -> S k <= a0)
    (Hkmax : k <= max_agent_id lam_agent N)
    (Hfresh : ~ has_agent lam_agent N k)
    (Hfree_yp : is_free lam_agent lam_arity N (y, p))
    (i : nat) (c0 : connection lam_agent) (pr : port_ref)
    (Hbp : bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a b (y, p) = Some i)
    (Hcb : conn_of_bound lam_agent (ru_conn r) i = Some c0)
    (Hhp : handoff_port lam_agent c0 = Some pr) :
  { y' : nat & { p' : nat & is_free lam_agent lam_arity (raw_splice lam_agent lam_arity N a b r) (y', p')
      * step lam_agent lam_system (add_link (add_agent N k A) (mk_link (k, 1) (y, p)))
          (add_link (add_agent (raw_splice lam_agent lam_arity N a b r) k A) (mk_link (k, 1) (y', p'))) } }.
Proof.
  destruct Hap as [Hneq [Ha1 [Ha2 Hl]]].
  assert (Hk1 : k <> a). { intro Heq. subst a. pose proof (Hbound k Ha1). lia. }
  assert (Hk2 : k <> b). { intro Heq. subst b. pose proof (Hbound k Ha2). lia. }
  assert (Hky : y <> k).
  { destruct Hfree_yp as [la [Hla_y [Hrange Hpu]]].
    change (agent_of (y, p)) with y in Hla_y.
    assert (Hy_agent : has_agent lam_agent N y).
    { unfold has_agent. rewrite Hla_y. discriminate. }
    pose proof (Hbound y Hy_agent). lia. }
  assert (Hcan : mk_link (k, 1) (y, p)
                 = mk_link (fst (mk_link (k, 1) (y, p))) (snd (mk_link (k, 1) (y, p)))).
  { symmetry. apply mk_link_idempotent. }
  assert (Hends : fst (mk_link (k, 1) (y, p)) <> snd (mk_link (k, 1) (y, p))).
  { unfold mk_link. destruct (PortRefOrder.leb (k, 1) (y, p)); cbn [fst snd];
    intro Heq; injection Heq as Hk Hf; lia. }
  assert (Hwf_add : well_formed lam_agent lam_arity (add_agent N k A)).
  { exact (add_agent_pres_wf N k Hwf Hfresh). }
  assert (Hfree_k1 : is_free lam_agent lam_arity (add_agent N k A) (k, 1)).
  { exact (is_free_add_agent_head N k Hfresh Hwf). }
  assert (Hfree_yp_add : is_free lam_agent lam_arity (add_agent N k A) (y, p)).
  { exact (is_free_add_agent N k A (y, p) Hky Hfree_yp). }
  assert (Hfree1_src : is_free lam_agent lam_arity (add_agent N k A) (fst (mk_link (k, 1) (y, p)))).
  { unfold mk_link. destruct (PortRefOrder.leb (k, 1) (y, p)); cbn [fst]; assumption. }
  assert (Hfree2_src : is_free lam_agent lam_arity (add_agent N k A) (snd (mk_link (k, 1) (y, p)))).
  { unfold mk_link. destruct (PortRefOrder.leb (k, 1) (y, p)); cbn [snd]; assumption. }
  assert (Hwf_src : well_formed lam_agent lam_arity
                (add_link (add_agent N k A) (mk_link (k, 1) (y, p)))).
  { exact (add_link_pres_wf (add_agent N k A) (mk_link (k, 1) (y, p))
            Hwf_add Hfree1_src Hfree2_src Hcan Hends). }
  assert (Hap_src : is_active_pair lam_agent lam_arity
                  (add_link (add_agent N k A) (mk_link (k, 1) (y, p))) a b).
  { apply add_link_pres_active_pair.
    exact (add_agent_pres_active_pair N k a b (conj Hneq (conj Ha1 (conj Ha2 Hl))) Hk1 Hk2). }
  assert (Hla_src : agent_label lam_agent (add_link (add_agent N k A) (mk_link (k, 1) (y, p))) a = Some alpha).
  { exact (add_agent_pres_agent_label N k a alpha Hla Hk1). }
  assert (Hlb_src : agent_label lam_agent (add_link (add_agent N k A) (mk_link (k, 1) (y, p))) b = Some beta).
  { exact (add_agent_pres_agent_label N k b beta Hlb Hk2). }
  assert (Hrhs : well_formed lam_agent lam_arity (ru_rhs r)).
  { exact (sys_valid_wf lam_agent lam_system alpha beta r Hr). }
  assert (Hconn : conn_valid lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r)).
  { exact (sys_valid_conn lam_agent lam_system alpha beta r Hr). }
  assert (Hwf_sp : well_formed lam_agent lam_arity (raw_splice lam_agent lam_arity N a b r)).
  { exact (raw_splice_wf lam_agent lam_arity N a b r alpha beta Hla Hlb Hlhs Hwf
            (conj Hneq (conj Ha1 (conj Ha2 Hl))) Hrhs Hconn). }
  assert (Hcin : In c0 (ru_conn r)).
  { exact (proj1 (find_some (fun c : connection lam_agent => conn_contains_bound lam_agent c i) (ru_conn r) Hcb)). }
  assert (Hfree_sp : is_free lam_agent lam_arity (raw_splice lam_agent lam_arity N a b r)
                        (freshen_pr lam_agent N pr)).
  { exact (raw_splice_pres_free_handoff N a b r Hwf Hconn Hrhs Ha1 Ha2 Hneq pr (y, p) i c0
            Hfree_yp Hbp Hcb Hcin Hhp). }
  assert (Hfresh_sp : ~ has_agent lam_agent (raw_splice lam_agent lam_arity N a b r) k).
  { exact (raw_splice_not_has_agent N a b r k Hkmax Hfresh). }
  assert (Hfree_k1_sp : is_free lam_agent lam_arity (add_agent (raw_splice lam_agent lam_arity N a b r) k A) (k, 1)).
  { exact (is_free_add_agent_head (raw_splice lam_agent lam_arity N a b r) k Hfresh_sp Hwf_sp). }
  assert (Hfresh_pr_ne : fst (freshen_pr lam_agent N pr) <> k).
  { unfold freshen_pr. cbn [fst].
    pose proof (fresh_id_gt_max lam_agent N (fst pr)). lia. }
  assert (Hfree_pr_sp : is_free lam_agent lam_arity (add_agent (raw_splice lam_agent lam_arity N a b r) k A)
                        (freshen_pr lam_agent N pr)).
  { exact (is_free_add_agent (raw_splice lam_agent lam_arity N a b r) k A (freshen_pr lam_agent N pr)
            Hfresh_pr_ne Hfree_sp). }
  assert (Hcan' : mk_link (k, 1) (freshen_pr lam_agent N pr)
                 = mk_link (fst (mk_link (k, 1) (freshen_pr lam_agent N pr)))
                      (snd (mk_link (k, 1) (freshen_pr lam_agent N pr)))).
  { symmetry. apply mk_link_idempotent. }
  assert (Hends' : fst (mk_link (k, 1) (freshen_pr lam_agent N pr))
                    <> snd (mk_link (k, 1) (freshen_pr lam_agent N pr))).
  { intro Heq. unfold mk_link in Heq.
    destruct (PortRefOrder.leb (k, 1) (freshen_pr lam_agent N pr)); cbn [fst snd] in Heq;
    unfold freshen_pr in Heq; injection Heq as Hk Hf;
    pose proof (fresh_id_gt_max lam_agent N (fst pr)); lia. }
  assert (Hfree1_sp : is_free lam_agent lam_arity (add_agent (raw_splice lam_agent lam_arity N a b r) k A)
                        (fst (mk_link (k, 1) (freshen_pr lam_agent N pr)))).
  { unfold mk_link. destruct (PortRefOrder.leb (k, 1) (freshen_pr lam_agent N pr)); cbn [fst]; assumption. }
  assert (Hfree2_sp : is_free lam_agent lam_arity (add_agent (raw_splice lam_agent lam_arity N a b r) k A)
                        (snd (mk_link (k, 1) (freshen_pr lam_agent N pr)))).
  { unfold mk_link. destruct (PortRefOrder.leb (k, 1) (freshen_pr lam_agent N pr)); cbn [snd]; assumption. }
  assert (Hwf_target : well_formed lam_agent lam_arity
                (add_link (add_agent (raw_splice lam_agent lam_arity N a b r) k A)
                    (mk_link (k, 1) (freshen_pr lam_agent N pr)))).
  { exact (add_link_pres_wf (add_agent (raw_splice lam_agent lam_arity N a b r) k A)
            (mk_link (k, 1) (freshen_pr lam_agent N pr)) (add_agent_pres_wf _ _ Hwf_sp Hfresh_sp)
            Hfree1_sp Hfree2_sp Hcan' Hends'). }
  assert (Heta : (fst (freshen_pr lam_agent N pr), snd (freshen_pr lam_agent N pr))
                 = freshen_pr lam_agent N pr).
  { destruct (freshen_pr lam_agent N pr); reflexivity. }
  exists (fst (freshen_pr lam_agent N pr)). exists (snd (freshen_pr lam_agent N pr)).
  split; [rewrite Heta; exact Hfree_sp|].
  refine (step_intro lam_agent lam_system (add_link (add_agent N k A) (mk_link (k, 1) (y, p)))
          (add_link (add_agent (raw_splice lam_agent lam_arity N a b r) k A)
             (mk_link (k, 1) (fst (freshen_pr lam_agent N pr), snd (freshen_pr lam_agent N pr))))
          a b alpha beta r Hwf_src Hap_src Hla_src Hlb_src Hr Hlhs _).
  change (sys_arity lam_system) with lam_arity.
  rewrite Heta.
  rewrite (raw_splice_add_link_add_agent_comm_handoff N k y p a b r Hconn Hneq Hk1 Hk2
             i c0 pr Hbp Hcb Hhp Hkmax).
  apply net_iso_reflexive. exact Hwf_target.
Qed.

(** Single-step lifting of a step through the frame [add_link (add_agent N k A)
    (mk_link (k, 1) (y, p))] when [(y, p)] is a wire boundary port: the frame
    link is dropped by the wire filter and the wire materialization joins
    [(k, 1)] to the resolved far endpoint [f], and the target is in
    [raw_splice] coordinates (up to the wire iso). The pointwise premises
    ([Hfar], [Hfnb], [Hfar_yp], [Hfa1], [Hfa2]) are encoding facts, discharged
    at the [abs_red] site. *)
Definition step_frame_wire (N : Net lam_agent) (a b : nat) (alpha beta : lam_agent)
    (r : Rule lam_agent) (k y p : nat)
    (Hwf : well_formed lam_agent lam_arity N)
    (Hap : is_active_pair lam_agent lam_arity N a b)
    (Hla : agent_label lam_agent N a = Some alpha)
    (Hlb : agent_label lam_agent N b = Some beta)
    (Hr : sys_rules lam_system alpha beta = Some r)
    (Hlhs : ru_lhs r = (alpha, beta))
    (Hbound : forall a0, has_agent lam_agent N a0 -> S k <= a0)
    (Hkmax : k <= max_agent_id lam_agent N)
    (Hfresh : ~ has_agent lam_agent N k)
    (Hfree_yp : is_free lam_agent lam_arity N (y, p))
    (i i' : nat) (c : connection lam_agent) (Hc : In c (ru_conn r))
    (Hwp : wire_positions lam_agent c = Some (i, i'))
    (Hi : i < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
    (Hi' : i' < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
    (Hbp : bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a b (y, p) = Some i)
    (f : port_ref)
    (Hfar : far_endpoint_in lam_agent (nt_links N)
              (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a b i') = Some f)
    (Hfnb : bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a b f = None)
    (Hfar_yp : far_endpoint_in lam_agent (nt_links N) (y, p) = None)
    (Hfa1 : fst f <> a) (Hfa2 : fst f <> b) :
  { y' : nat & { p' : nat & is_free lam_agent lam_arity (raw_splice lam_agent lam_arity N a b r) (y', p')
      * step lam_agent lam_system (add_link (add_agent N k A) (mk_link (k, 1) (y, p)))
          (add_link (add_agent (raw_splice lam_agent lam_arity N a b r) k A) (mk_link (k, 1) (y', p'))) } }.
Proof.
  destruct f as [fx fp].
  destruct Hap as [Hneq [Ha1 [Ha2 Hl]]].
  assert (Hk1 : k <> a). { intro Heq. subst a. pose proof (Hbound k Ha1). lia. }
  assert (Hk2 : k <> b). { intro Heq. subst b. pose proof (Hbound k Ha2). lia. }
  assert (Hky : y <> k).
  { destruct Hfree_yp as [la [Hla_y [Hrange Hpu]]].
    change (agent_of (y, p)) with y in Hla_y.
    assert (Hy_agent : has_agent lam_agent N y).
    { unfold has_agent. rewrite Hla_y. discriminate. }
    pose proof (Hbound y Hy_agent). lia. }
  assert (Hcan : mk_link (k, 1) (y, p)
                 = mk_link (fst (mk_link (k, 1) (y, p))) (snd (mk_link (k, 1) (y, p)))).
  { symmetry. apply mk_link_idempotent. }
  assert (Hends : fst (mk_link (k, 1) (y, p)) <> snd (mk_link (k, 1) (y, p))).
  { unfold mk_link. destruct (PortRefOrder.leb (k, 1) (y, p)); cbn [fst snd];
    intro Heq; injection Heq as Hk Hf; lia. }
  assert (Hwf_add : well_formed lam_agent lam_arity (add_agent N k A)).
  { exact (add_agent_pres_wf N k Hwf Hfresh). }
  assert (Hfree_k1 : is_free lam_agent lam_arity (add_agent N k A) (k, 1)).
  { exact (is_free_add_agent_head N k Hfresh Hwf). }
  assert (Hfree_yp_add : is_free lam_agent lam_arity (add_agent N k A) (y, p)).
  { exact (is_free_add_agent N k A (y, p) Hky Hfree_yp). }
  assert (Hfree1_src : is_free lam_agent lam_arity (add_agent N k A) (fst (mk_link (k, 1) (y, p)))).
  { unfold mk_link. destruct (PortRefOrder.leb (k, 1) (y, p)); cbn [fst]; assumption. }
  assert (Hfree2_src : is_free lam_agent lam_arity (add_agent N k A) (snd (mk_link (k, 1) (y, p)))).
  { unfold mk_link. destruct (PortRefOrder.leb (k, 1) (y, p)); cbn [snd]; assumption. }
  assert (Hwf_src : well_formed lam_agent lam_arity
                (add_link (add_agent N k A) (mk_link (k, 1) (y, p)))).
  { exact (add_link_pres_wf (add_agent N k A) (mk_link (k, 1) (y, p))
            Hwf_add Hfree1_src Hfree2_src Hcan Hends). }
  assert (Hap_src : is_active_pair lam_agent lam_arity
                  (add_link (add_agent N k A) (mk_link (k, 1) (y, p))) a b).
  { apply add_link_pres_active_pair.
    exact (add_agent_pres_active_pair N k a b (conj Hneq (conj Ha1 (conj Ha2 Hl))) Hk1 Hk2). }
  assert (Hla_src : agent_label lam_agent (add_link (add_agent N k A) (mk_link (k, 1) (y, p))) a = Some alpha).
  { exact (add_agent_pres_agent_label N k a alpha Hla Hk1). }
  assert (Hlb_src : agent_label lam_agent (add_link (add_agent N k A) (mk_link (k, 1) (y, p))) b = Some beta).
  { exact (add_agent_pres_agent_label N k b beta Hlb Hk2). }
  assert (Hrhs : well_formed lam_agent lam_arity (ru_rhs r)).
  { exact (sys_valid_wf lam_agent lam_system alpha beta r Hr). }
  assert (Hconn : conn_valid lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r)).
  { exact (sys_valid_conn lam_agent lam_system alpha beta r Hr). }
  assert (Hwf_sp : well_formed lam_agent lam_arity (raw_splice lam_agent lam_arity N a b r)).
  { exact (raw_splice_wf lam_agent lam_arity N a b r alpha beta Hla Hlb Hlhs Hwf
            (conj Hneq (conj Ha1 (conj Ha2 Hl))) Hrhs Hconn). }
  assert (Hfresh_sp : ~ has_agent lam_agent (raw_splice lam_agent lam_arity N a b r) k).
  { exact (raw_splice_not_has_agent N a b r k Hkmax Hfresh). }
  assert (Hfree_k1_sp : is_free lam_agent lam_arity (add_agent (raw_splice lam_agent lam_arity N a b r) k A) (k, 1)).
  { exact (is_free_add_agent_head (raw_splice lam_agent lam_arity N a b r) k Hfresh_sp Hwf_sp). }
  assert (Hfree_sp : is_free lam_agent lam_arity (raw_splice lam_agent lam_arity N a b r) (fx, fp)).
  { exact (raw_splice_pres_free_wire_far N a b r Hwf Hconn Hneq i i' c Hc Hwp Hi Hi' y p
            Hbp Hfree_yp (fx, fp) Hfar Hfnb Hfar_yp Hfa1 Hfa2). }
  assert (Hfk : fx <> k).
  { destruct Hfree_sp as [la [Hlab [Hrange Hpu]]].
    change (agent_of (fx, fp)) with fx in Hlab.
    assert (Hhas : has_agent lam_agent (raw_splice lam_agent lam_arity N a b r) fx).
    { unfold has_agent. rewrite Hlab. discriminate. }
    pose proof (raw_splice_pres_bound N a b r k Hbound Ha1 fx Hhas). lia. }
  assert (Hfree_f_sp : is_free lam_agent lam_arity (add_agent (raw_splice lam_agent lam_arity N a b r) k A) (fx, fp)).
  { exact (is_free_add_agent (raw_splice lam_agent lam_arity N a b r) k A (fx, fp) Hfk Hfree_sp). }
  assert (Hcan' : mk_link (k, 1) (fx, fp)
                 = mk_link (fst (mk_link (k, 1) (fx, fp))) (snd (mk_link (k, 1) (fx, fp)))).
  { symmetry. apply mk_link_idempotent. }
  assert (Hends' : fst (mk_link (k, 1) (fx, fp)) <> snd (mk_link (k, 1) (fx, fp))).
  { unfold mk_link. destruct (PortRefOrder.leb (k, 1) (fx, fp)); cbn [fst snd];
    intro Heq; injection Heq as Hk Hf; lia. }
  assert (Hfree1_sp : is_free lam_agent lam_arity (add_agent (raw_splice lam_agent lam_arity N a b r) k A)
                        (fst (mk_link (k, 1) (fx, fp)))).
  { unfold mk_link. destruct (PortRefOrder.leb (k, 1) (fx, fp)); cbn [fst]; assumption. }
  assert (Hfree2_sp : is_free lam_agent lam_arity (add_agent (raw_splice lam_agent lam_arity N a b r) k A)
                        (snd (mk_link (k, 1) (fx, fp)))).
  { unfold mk_link. destruct (PortRefOrder.leb (k, 1) (fx, fp)); cbn [snd]; assumption. }
  assert (Hwf_target : well_formed lam_agent lam_arity
                (add_link (add_agent (raw_splice lam_agent lam_arity N a b r) k A) (mk_link (k, 1) (fx, fp)))).
  { exact (add_link_pres_wf (add_agent (raw_splice lam_agent lam_arity N a b r) k A)
            (mk_link (k, 1) (fx, fp)) (add_agent_pres_wf _ _ Hwf_sp Hfresh_sp)
            Hfree1_sp Hfree2_sp Hcan' Hends'). }
  exists fx. exists fp. split; [exact Hfree_sp|].
  refine (step_intro lam_agent lam_system (add_link (add_agent N k A) (mk_link (k, 1) (y, p)))
          (add_link (add_agent (raw_splice lam_agent lam_arity N a b r) k A) (mk_link (k, 1) (fx, fp)))
          a b alpha beta r Hwf_src Hap_src Hla_src Hlb_src Hr Hlhs _).
  change (sys_arity lam_system) with lam_arity.
  exact (raw_splice_add_link_add_agent_iso_wire N k y p a b r Hwf Hconn Hneq Hk1 Hk2
           Hfresh Hkmax i i' c Hc Hwp Hi Hi' Hbp (fx, fp) Hfar Hfnb Hfar_yp).
Qed.

(** Second-orientation analogue of [resolve_ho_Some_f_implies]: the frame
    port is at the second wire position [i'] and the resolved far endpoint [f]
    hangs off the first position [i]. *)
Lemma resolve_ho_Some_f_implies2 (N : Net lam_agent) (a1 a2 : nat) (r : Rule lam_agent)
    (Hwf : well_formed lam_agent lam_arity N)
    (Hconn : conn_valid lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r))
    (Hneq : a1 <> a2)
    (i i' : nat) (c : connection lam_agent) (Hc : In c (ru_conn r))
    (Hwp : wire_positions lam_agent c = Some (i, i'))
    (Hi : i < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
    (Hi' : i' < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
    (y p : nat)
    (Hbp : bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 (y, p) = Some i')
    (Hfree_yp : is_free lam_agent lam_arity N (y, p))
    (f : port_ref)
    (Hfar : far_endpoint_in lam_agent (nt_links N)
              (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i) = Some f)
    (Hfnb : bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 f = None) :
  forall n b i0, bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 b = Some i0
    -> resolve_wire_endpoint_ho lam_agent lam_arity N a1 a2 r n b = Some f
    -> b = bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i
       \/ b = (y, p).
Proof.
  assert (Hyp_eq : (y, p) = bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i').
  { apply (bound_pos_of_Some_inv _ _ _ _ Hneq (y, p) i' Hi'). exact Hbp. }
  induction n as [|n' IH]; intros b i0 Hb H.
  - discriminate H.
  - simpl in H.
    destruct (far_endpoint lam_agent N b) as [e0|] eqn:Hfe; [|discriminate H].
    destruct (is_bound_port (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 e0) eqn:Hbpe.
    + destruct (wire_partner_of lam_agent lam_arity a1 a2 r e0) as [e'|] eqn:Hwp_e.
      * assert (Hwb : is_wire_bound_pos lam_agent lam_arity a1 a2 r e' = true).
        { exact (wire_partner_is_wire_bound a1 a2 r Hconn Hneq e0 e' Hwp_e). }
        unfold is_wire_bound_pos in Hwb.
        destruct (bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 e') as [ii|] eqn:Hbie; [|discriminate Hwb].
        destruct (IH e' ii Hbie H) as [He' | He'].
        -- exfalso.
           assert (He0 : e0 = bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i').
           { apply (wire_partner_of_eq_of_bound a1 a2 r Hconn Hneq i i' c Hc Hwp Hi Hi' e0).
             rewrite He' in Hwp_e. exact Hwp_e. }
           assert (Hbyp : far_endpoint lam_agent N b = Some (y, p)).
           { rewrite Hyp_eq. rewrite <- He0. exact Hfe. }
           destruct Hfree_yp as [la0 [Hlab [Hrang Hpu]]].
           apply (far_endpoint_in_Some lam_agent (nt_links N) b (y, p)) in Hbyp.
           destruct Hbyp as [l [Hl Hend]]. apply Hpu. exists l. split; [exact Hl|]. exact (proj2 Hend).
        -- exfalso.
           assert (He0 : e0 = bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i).
           { apply (wire_partner_of_eq_of_bound_rev a1 a2 r Hconn Hneq i i' c Hc Hwp Hi Hi' e0).
             rewrite He' in Hwp_e. rewrite Hyp_eq in Hwp_e. exact Hwp_e. }
           assert (Hsym2 : far_endpoint lam_agent N e0 = Some b).
           { apply (far_endpoint_sym lam_agent lam_arity N Hwf b e0). exact Hfe. }
           rewrite He0 in Hsym2.
           change (far_endpoint_in lam_agent (nt_links N) (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i)) with (far_endpoint lam_agent N (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i)) in Hfar.
           rewrite Hfar in Hsym2. injection Hsym2 as Hb_eq. subst b.
           rewrite Hfnb in Hb. discriminate Hb.
      * destruct (bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 e0) as [ii|] eqn:Hpos; [|discriminate H].
        destruct (conn_of_bound lam_agent (ru_conn r) ii) as [c0|] eqn:Hcob; [|discriminate H].
        destruct (handoff_port lam_agent c0) as [pr|] eqn:Hhp; [|discriminate H].
        injection H as He. subst f.
        assert (Hle : fst (freshen_pr lam_agent N pr) <= max_agent_id lam_agent N).
        { destruct (far_endpoint_in_Some lam_agent (nt_links N) (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i)
                    (freshen_pr lam_agent N pr) Hfar) as [l [Hl [_ Hlf]]].
          destruct l as [[x1 u1] [x2 u2]]. destruct (freshen_pr lam_agent N pr) as [fa fq] eqn:Hfr.
          destruct (wf_link_agents lam_agent lam_arity N Hwf x1 x2 u1 u2 Hl) as [Hx1 Hx2].
          destruct Hlf as [Heq|Heq]; injection Heq as Hf1 _; simpl; rewrite <- Hf1.
          - apply (agent_id_le_max_agent_id lam_agent N x1). exact Hx1.
          - apply (agent_id_le_max_agent_id lam_agent N x2). exact Hx2. }
        unfold freshen_pr in Hle. simpl in Hle.
        pose proof (fresh_id_gt_max lam_agent N (fst pr)). lia.
    + injection H as He. subst e0.
      assert (Hsym1 : far_endpoint lam_agent N f = Some b).
      { apply (far_endpoint_sym lam_agent lam_arity N Hwf b f). exact Hfe. }
      assert (Hsym2 : far_endpoint lam_agent N f = Some (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i)).
      { apply (far_endpoint_sym lam_agent lam_arity N Hwf (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i) f).
        change (far_endpoint_in lam_agent (nt_links N) (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i)) with (far_endpoint lam_agent N (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i)) in Hfar.
        exact Hfar. }
      rewrite Hsym2 in Hsym1. injection Hsym1 as Hb_eq. left. symmetry. exact Hb_eq.
Qed.

(** Second-orientation analogue of [resolve_ho_add_link_wire_other]: the
    frame port is at the second wire position [i'] and the resolved far
    endpoint [f] hangs off the first position [i]. *)
Lemma resolve_ho_add_link_wire_other2 (N : Net lam_agent) (k : nat) (y p : nat)
    (a1 a2 : nat) (r : Rule lam_agent)
    (Hwf : well_formed lam_agent lam_arity N)
    (Hconn : conn_valid lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r))
    (Hneq : a1 <> a2)
    (Hk1 : k <> a1) (Hk2 : k <> a2)
    (i i' : nat) (c : connection lam_agent) (Hc : In c (ru_conn r))
    (Hwp : wire_positions lam_agent c = Some (i, i'))
    (Hi : i < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
    (Hi' : i' < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
    (Hbp : bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 (y, p) = Some i')
    (f : port_ref)
    (Hfar : far_endpoint_in lam_agent (nt_links N)
              (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i) = Some f)
    (Hfnb : bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 f = None) :
  forall n b i0, bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 b = Some i0
    -> b <> (y, p) ->
    resolve_wire_endpoint_ho lam_agent lam_arity (add_link N (mk_link (k, 1) (y, p))) a1 a2 r n b
      = resolve_wire_endpoint_ho lam_agent lam_arity N a1 a2 r n b.
Proof.
  assert (Hyp_eq : (y, p) = bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i').
  { apply (bound_pos_of_Some_inv _ _ _ _ Hneq (y, p) i' Hi'). exact Hbp. }
  induction n as [|n' IH]; intros b i0 Hb Hbne.
  { simpl. reflexivity. }
  { simpl.
    assert (Hbk : b <> (k, 1)).
    { destruct b as [x q]. intro Hbk_eq. injection Hbk_eq as Hx _. subst x.
      unfold bound_pos_of in Hb.
      destruct (Nat.eqb k a1) eqn:E1.
      - exfalso. apply Hk1. apply (proj1 (Nat.eqb_eq k a1)). exact E1.
      - destruct (Nat.eqb k a2) eqn:E2.
        + exfalso. apply Hk2. apply (proj1 (Nat.eqb_eq k a2)). exact E2.
        + discriminate Hb. }
    change (far_endpoint lam_agent (add_link N (mk_link (k, 1) (y, p))) b) with (far_endpoint_in lam_agent (mk_link (k, 1) (y, p) :: nt_links N) b).
    rewrite (far_endpoint_in_add_link (nt_links N) (mk_link (k, 1) (y, p)) b
               (link_end_b_mk_link_false_of_ne (k, 1) (y, p) b Hbk Hbne)).
    change (match far_endpoint_in lam_agent (nt_links N) b with
      | None => None
      | Some e =>
          if is_bound_port (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 e then
            match wire_partner_of lam_agent lam_arity a1 a2 r e with
            | None =>
                match bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 e with
                | None => None
                | Some i0 =>
                    match conn_of_bound lam_agent (ru_conn r) i0 with
                    | None => None
                    | Some c0 =>
                        match handoff_port lam_agent c0 with
                        | None => None
                        | Some pr0 => Some (freshen_pr lam_agent (add_link N (mk_link (k, 1) (y, p))) pr0)
                        end
                    end
                end
            | Some e' => resolve_wire_endpoint_ho lam_agent lam_arity (add_link N (mk_link (k, 1) (y, p))) a1 a2 r n' e'
            end
          else Some e
      end =
      match far_endpoint_in lam_agent (nt_links N) b with
      | None => None
      | Some e =>
          if is_bound_port (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 e then
            match wire_partner_of lam_agent lam_arity a1 a2 r e with
            | None =>
                match bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 e with
                | None => None
                | Some i0 =>
                    match conn_of_bound lam_agent (ru_conn r) i0 with
                    | None => None
                    | Some c0 =>
                        match handoff_port lam_agent c0 with
                        | None => None
                        | Some pr0 => Some (freshen_pr lam_agent N pr0)
                        end
                    end
                end
            | Some e' => resolve_wire_endpoint_ho lam_agent lam_arity N a1 a2 r n' e'
            end
          else Some e
      end).
    destruct (far_endpoint_in lam_agent (nt_links N) b) as [e | ] eqn:Hfe.
    { case (is_bound_port (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 e) as [_ | ].
      { destruct (wire_partner_of lam_agent lam_arity a1 a2 r e) as [e' | ] eqn:He'.
        - assert (He'_bd : exists i0', bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 e' = Some i0').
          { assert (Hwb : is_wire_bound_pos lam_agent lam_arity a1 a2 r e' = true).
            { exact (wire_partner_is_wire_bound a1 a2 r Hconn Hneq e e' He'). }
            unfold is_wire_bound_pos in Hwb.
            destruct (bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 e') as [i0'|] eqn:Hb0; [exists i0'; reflexivity | discriminate Hwb]. }
          destruct He'_bd as [i0' He'_bd].
          assert (He'_ne : e' <> (y, p)).
          { intro He'_yp. subst e'.
            assert (Hf'_eq : e = bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i).
            { apply (wire_partner_of_eq_of_bound_rev a1 a2 r Hconn Hneq i i' c Hc Hwp Hi Hi' e).
              rewrite <- Hyp_eq. exact He'. }
            subst e.
            assert (Hsym : far_endpoint lam_agent N (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i) = Some b).
            { apply (far_endpoint_sym lam_agent lam_arity N Hwf b (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i)).
              change (far_endpoint_in lam_agent (nt_links N) b) with (far_endpoint lam_agent N b). exact Hfe. }
            change (far_endpoint_in lam_agent (nt_links N) (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i)) with (far_endpoint lam_agent N (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i)) in Hfar.
            rewrite Hfar in Hsym. injection Hsym as Hbf. subst b.
            rewrite Hfnb in Hb. discriminate Hb. }
          apply (IH e' i0' He'_bd He'_ne).
        - exact (handoff_expr_add_link N (mk_link (k, 1) (y, p))
                 (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r)))
                 a1 a2 r e). }
      { reflexivity. } }
    { reflexivity. } }
Qed.

(** Second-orientation analogue of [wire_link_add_link_wire_other]: the
    frame port is at the second wire position [i'] and the resolved far
    endpoint [f] hangs off the first position [i]. *)
Lemma wire_link_add_link_wire_other2 (N : Net lam_agent) (k : nat) (y p : nat)
    (a1 a2 : nat) (r : Rule lam_agent)
    (Hwf : well_formed lam_agent lam_arity N)
    (Hconn : conn_valid lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r))
    (Hneq : a1 <> a2)
    (Hk1 : k <> a1) (Hk2 : k <> a2)
    (i i' : nat) (c : connection lam_agent) (Hc : In c (ru_conn r))
    (Hwp : wire_positions lam_agent c = Some (i, i'))
    (Hi : i < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
    (Hi' : i' < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
    (Hbp : bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 (y, p) = Some i')
    (f : port_ref)
    (Hfar : far_endpoint_in lam_agent (nt_links N)
              (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i) = Some f)
    (Hfnb : bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 f = None)
    (c' : connection lam_agent) (Hc' : In c' (ru_conn r)) (Hne : c' <> c) :
  wire_link lam_agent lam_arity (add_link N (mk_link (k, 1) (y, p))) a1 a2 r c'
    = wire_link lam_agent lam_arity N a1 a2 r c'.
Proof.
  assert (Hyp_eq : (y, p) = bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i').
  { apply (bound_pos_of_Some_inv _ _ _ _ Hneq (y, p) i' Hi'). exact Hbp. }
  unfold wire_link.
  destruct (wire_positions lam_agent c') as [[j k2]|] eqn:Hwp'; [|reflexivity].
  destruct (wire_position_lt r Hconn c' Hc' j k2 Hwp') as [Hj Hk2r].
  destruct (wire_pos_ne_frame2 a1 a2 r Hconn Hneq i i' c Hc Hwp Hi Hi' c' Hc' Hne j k2 Hwp') as [Hj_ne Hk2_ne].
  assert (Hbj_ne : bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 j <> (y, p)).
  { intro Heq. rewrite Hyp_eq in Heq.
    assert (E1 := bound_pos_of_bound_port_of_pos _ _ _ _ Hneq j Hj).
    assert (E2 := bound_pos_of_bound_port_of_pos _ _ _ _ Hneq i' Hi').
    rewrite Heq in E1. rewrite E1 in E2. injection E2 as Heq_ji. apply Hj_ne. exact Heq_ji. }
  assert (Hbk_ne : bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 k2 <> (y, p)).
  { intro Heq. rewrite Hyp_eq in Heq.
    assert (E1 := bound_pos_of_bound_port_of_pos _ _ _ _ Hneq k2 Hk2r).
    assert (E2 := bound_pos_of_bound_port_of_pos _ _ _ _ Hneq i' Hi').
    rewrite Heq in E1. rewrite E1 in E2. injection E2 as Heq_ki. apply Hk2_ne. exact Heq_ki. }
  rewrite (resolve_ho_add_link_wire_other2 N k y p a1 a2 r Hwf Hconn Hneq Hk1 Hk2 i i' c Hc Hwp Hi Hi' Hbp f Hfar Hfnb
             (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
             (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 j) j
             (bound_pos_of_bound_port_of_pos _ _ _ _ Hneq j Hj) Hbj_ne).
  rewrite (resolve_ho_add_link_wire_other2 N k y p a1 a2 r Hwf Hconn Hneq Hk1 Hk2 i i' c Hc Hwp Hi Hi' Hbp f Hfar Hfnb
             (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
             (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 k2) k2
             (bound_pos_of_bound_port_of_pos _ _ _ _ Hneq k2 Hk2r) Hbk_ne).
  reflexivity.
Qed.

(** Second-orientation analogue of [wire_link_add_link_wire_frame]: the
    frame port is at the second wire position [i'] and the resolved far
    endpoint [f] hangs off the first position [i]. *)
Lemma wire_link_add_link_wire_frame2 (N : Net lam_agent) (k : nat) (y p : nat)
    (a1 a2 : nat) (r : Rule lam_agent)
    (Hwf : well_formed lam_agent lam_arity N)
    (Hconn : conn_valid lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r))
    (Hneq : a1 <> a2)
    (Hk1 : k <> a1) (Hk2 : k <> a2)
    (i i' : nat) (c : connection lam_agent) (Hc : In c (ru_conn r))
    (Hwp : wire_positions lam_agent c = Some (i, i'))
    (Hi : i < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
    (Hi' : i' < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
    (Hbp : bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 (y, p) = Some i')
    (f : port_ref)
    (Hfar : far_endpoint_in lam_agent (nt_links N)
              (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i) = Some f)
    (Hfnb : bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 f = None)
    (Hfar_yp : far_endpoint_in lam_agent (nt_links N) (y, p) = None) :
  wire_link lam_agent lam_arity (add_link N (mk_link (k, 1) (y, p))) a1 a2 r c = Some (mk_link (k, 1) f)
  /\ wire_link lam_agent lam_arity N a1 a2 r c = None.
Proof.
  assert (Hyp_eq : (y, p) = bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i').
  { apply (bound_pos_of_Some_inv _ _ _ _ Hneq (y, p) i' Hi'). exact Hbp. }
  assert (Hcob_i' : conn_of_bound lam_agent (ru_conn r) i' = Some c).
  { destruct (conn_of_bound lam_agent (ru_conn r) i') as [c0|] eqn:Hcob.
    - assert (Hc0eq : c0 = c).
      { apply (conn_of_bound_unique lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn i' c c0 Hcob Hc).
        destruct c as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2]; simpl in Hwp; try discriminate Hwp.
        simpl. injection Hwp as _ H2. subst i2. apply orb_true_iff. right. apply Nat.eqb_refl. }
      subst c0. reflexivity.
    - exfalso.
      destruct (conn_of_bound_Some lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn i' Hi')
        as [c0 [Hc0 _]]. rewrite Hc0 in Hcob. discriminate Hcob. }
  assert (Hii : i <> i').
  { intro Hii. subst i.
    assert (Hwp_i : wire_partner_of lam_agent lam_arity a1 a2 r
                      (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i')
                    = Some (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i')).
    { unfold wire_partner_of.
      rewrite (bound_pos_of_bound_port_of_pos _ _ _ _ Hneq i' Hi').
      rewrite Hcob_i'. rewrite Hwp.
      rewrite (proj2 (port_ref_eqb_spec _ _) eq_refl). reflexivity. }
    apply (wire_partner_distinct lam_agent lam_arity a1 a2 r Hneq Hconn) in Hwp_i.
    apply Hwp_i. reflexivity. }
  assert (Hk1_nb : bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 (k, 1) = None).
  { unfold bound_pos_of.
    destruct (Nat.eqb k a1) eqn:E1.
    - exfalso. apply Hk1. apply (proj1 (Nat.eqb_eq k a1)). exact E1.
    - destruct (Nat.eqb k a2) eqn:E2.
      + exfalso. apply Hk2. apply (proj1 (Nat.eqb_eq k a2)). exact E2.
      + reflexivity. }
  assert (Hbi_k : bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i <> (k, 1)).
  { unfold bound_port_of_pos.
    destruct (Nat.ltb i (lam_arity (fst (ru_lhs r)))).
    - intro Heq. injection Heq as Hx _. apply Hk1. symmetry. exact Hx.
    - intro Heq. injection Heq as Hx _. apply Hk2. symmetry. exact Hx. }
  assert (Hbi_yp : bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i <> (y, p)).
  { intro Heq. rewrite Hyp_eq in Heq.
    assert (E1 := bound_pos_of_bound_port_of_pos _ _ _ _ Hneq i Hi).
    assert (E2 := bound_pos_of_bound_port_of_pos _ _ _ _ Hneq i' Hi').
    rewrite Heq in E1. rewrite E1 in E2. injection E2 as Heq_ii. apply Hii. exact Heq_ii. }
  assert (Hpos : 0 < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r))). { lia. }
  assert (Hres_i : resolve_wire_endpoint_ho lam_agent lam_arity (add_link N (mk_link (k, 1) (y, p))) a1 a2 r
                     (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
                     (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i) = Some f).
  { apply (resolve_ho_one _ _ _ _ (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r))) Hpos _ f).
    - change (far_endpoint lam_agent (add_link N (mk_link (k, 1) (y, p)))
                (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i))
        with (far_endpoint_in lam_agent (mk_link (k, 1) (y, p) :: nt_links N)
                (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i)).
      rewrite (far_endpoint_in_add_link (nt_links N) (mk_link (k, 1) (y, p))
                 (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i)
                 (link_end_b_mk_link_false_of_ne (k, 1) (y, p)
                    (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i) Hbi_k Hbi_yp)).
      exact Hfar.
    - exact Hfnb. }
  assert (Hres_i' : resolve_wire_endpoint_ho lam_agent lam_arity (add_link N (mk_link (k, 1) (y, p))) a1 a2 r
                      (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
                      (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i') = Some (k, 1)).
  { apply (resolve_ho_one _ _ _ _ (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r))) Hpos _ (k, 1)).
    - change (far_endpoint lam_agent (add_link N (mk_link (k, 1) (y, p)))
                (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i'))
        with (far_endpoint_in lam_agent (mk_link (k, 1) (y, p) :: nt_links N)
                (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i')).
      rewrite <- Hyp_eq.
      exact (far_endpoint_in_mk_link_2 (k, 1) (y, p) (nt_links N)).
    - exact Hk1_nb. }
  assert (Hres_i_N : resolve_wire_endpoint_ho lam_agent lam_arity N a1 a2 r
                       (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
                       (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i) = Some f).
  { apply (resolve_ho_one _ _ _ _ (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r))) Hpos _ f).
    - change (far_endpoint lam_agent N
                (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i))
        with (far_endpoint_in lam_agent (nt_links N)
                (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i)).
      exact Hfar.
    - exact Hfnb. }
  assert (Hres_i'_N : resolve_wire_endpoint_ho lam_agent lam_arity N a1 a2 r
                       (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
                       (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i') = None).
  { destruct (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r))) as [|n'] eqn:En; [lia|].
    simpl. change (far_endpoint lam_agent N
                      (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i'))
      with (far_endpoint_in lam_agent (nt_links N)
              (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i')).
    rewrite <- Hyp_eq. rewrite Hfar_yp. reflexivity. }
  split.
  - unfold wire_link. rewrite Hwp. rewrite Hres_i, Hres_i'. f_equal. apply mk_link_comm.
  - unfold wire_link. rewrite Hwp. rewrite Hres_i_N, Hres_i'_N. reflexivity.
Qed.

(** Second-orientation analogue of [wire_links_add_link_wire]: the frame
    port is at the second wire position [i'] and the resolved far endpoint
    [f] hangs off the first position [i]. *)
Lemma wire_links_add_link_wire2 (N : Net lam_agent) (k : nat) (y p : nat)
    (a1 a2 : nat) (r : Rule lam_agent)
    (Hwf : well_formed lam_agent lam_arity N)
    (Hconn : conn_valid lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r))
    (Hneq : a1 <> a2)
    (Hk1 : k <> a1) (Hk2 : k <> a2)
    (Hfresh : ~ has_agent lam_agent N k) (Hkmax : k <= max_agent_id lam_agent N)
    (i i' : nat) (c : connection lam_agent) (Hc : In c (ru_conn r))
    (Hwp : wire_positions lam_agent c = Some (i, i'))
    (Hi : i < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
    (Hi' : i' < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
    (Hbp : bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 (y, p) = Some i')
    (f : port_ref)
    (Hfar : far_endpoint_in lam_agent (nt_links N)
              (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i) = Some f)
    (Hfnb : bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 f = None)
    (Hfar_yp : far_endpoint_in lam_agent (nt_links N) (y, p) = None) :
  Permutation (wire_links lam_agent lam_arity (add_link N (mk_link (k, 1) (y, p))) a1 a2 r)
              (mk_link (k, 1) f :: wire_links lam_agent lam_arity N a1 a2 r).
Proof.
  destruct (wire_link_add_link_wire_frame2 N k y p a1 a2 r Hwf Hconn Hneq Hk1 Hk2 i i' c Hc Hwp Hi Hi' Hbp f Hfar Hfnb Hfar_yp)
    as [Hframe_add Hframe_N].
  assert (Hnot_in : ~ In (mk_link (k, 1) f) (wire_links lam_agent lam_arity N a1 a2 r)).
  { intro Hin. unfold wire_links in Hin.
    apply In_remove_dup_links in Hin.
    apply in_flat_map in Hin.
    destruct Hin as [c' [Hc' Hin']].
    destruct (wire_link lam_agent lam_arity N a1 a2 r c') as [l|] eqn:Hwl; [|simpl in Hin'; contradiction].
    simpl in Hin'. destruct Hin' as [Hin'|Hin']; [|contradiction].
    subst l.
    destruct (wire_link_Some_char lam_agent lam_arity N a1 a2 r c' (mk_link (k, 1) f) Hwl)
      as [i0 [j0 [qi [qj [Hwp' [Hres_i [Hres_j Hl_mk]]]]]]].
    assert (Hfst : fst qi = k \/ fst qj = k).
    { unfold mk_link in Hl_mk.
      destruct (PortRefOrder.leb (k, 1) f); destruct (PortRefOrder.leb qi qj); simpl in Hl_mk;
        injection Hl_mk as H1 H2.
      - left. rewrite <- H1. reflexivity.
      - right. rewrite <- H1. reflexivity.
      - right. rewrite <- H2. reflexivity.
      - left. rewrite <- H2. reflexivity. }
    destruct Hfst as [Hfst|Hfst].
    - apply (resolve_ho_Some_fst_ne N a1 a2 r Hwf k Hfresh Hkmax _ _ _ Hres_i). exact Hfst.
    - apply (resolve_ho_Some_fst_ne N a1 a2 r Hwf k Hfresh Hkmax _ _ _ Hres_j). exact Hfst. }
  apply NoDup_Permutation.
  - exact (NoDup_remove_dup_links _).
  - apply NoDup_cons.
    + exact Hnot_in.
    + exact (NoDup_remove_dup_links _).
  - intro x. split.
    + intro Hin. unfold wire_links in Hin.
      apply In_remove_dup_links in Hin.
      apply in_flat_map in Hin.
      destruct Hin as [c' [Hc' Hin']].
      destruct (classic (c' = c)) as [Hcc|Hcc].
      * subst c'. left.
        rewrite Hframe_add in Hin'. simpl in Hin'.
        destruct Hin' as [Hin'|Hin']; [exact Hin' | contradiction].
      * right. unfold wire_links.
        apply (In_In_remove_dup_links x (flat_map (fun c0 => match wire_link lam_agent lam_arity N a1 a2 r c0 with
                | None => nil | Some l => l :: nil end) (ru_conn r))).
        apply in_flat_map. exists c'. split; [exact Hc'|].
        rewrite <- (wire_link_add_link_wire_other2 N k y p a1 a2 r Hwf Hconn Hneq Hk1 Hk2 i i' c Hc Hwp Hi Hi' Hbp f Hfar Hfnb c' Hc' Hcc).
        exact Hin'.
    + intro Hin. destruct Hin as [Hin|Hin].
      * subst x. unfold wire_links.
        apply (In_In_remove_dup_links (mk_link (k, 1) f)
          (flat_map (fun c0 => match wire_link lam_agent lam_arity (add_link N (mk_link (k, 1) (y, p))) a1 a2 r c0 with
                | None => nil | Some l => l :: nil end) (ru_conn r))).
        apply in_flat_map. exists c. split; [exact Hc|].
        rewrite Hframe_add. simpl. left. reflexivity.
      * unfold wire_links in Hin.
        apply In_remove_dup_links in Hin.
        apply in_flat_map in Hin.
        destruct Hin as [c' [Hc' Hin']].
        destruct (classic (c' = c)) as [Hcc|Hcc].
        -- subst c'. rewrite Hframe_N in Hin'. simpl in Hin'. contradiction.
        -- unfold wire_links.
           apply (In_In_remove_dup_links x (flat_map (fun c0 => match wire_link lam_agent lam_arity (add_link N (mk_link (k, 1) (y, p))) a1 a2 r c0 with
                | None => nil | Some l => l :: nil end) (ru_conn r))).
           apply in_flat_map. exists c'. split; [exact Hc'|].
           rewrite (wire_link_add_link_wire_other2 N k y p a1 a2 r Hwf Hconn Hneq Hk1 Hk2 i i' c Hc Hwp Hi Hi' Hbp f Hfar Hfnb c' Hc' Hcc).
           exact Hin'.
Qed.

(** Second-orientation analogue of [splice_links_add_link_wire]: the frame
    port is at the second wire position [i'] and the resolved far endpoint
    [f] hangs off the first position [i]. *)
Lemma splice_links_add_link_wire2 (N : Net lam_agent) (k : nat) (y p : nat)
    (a1 a2 : nat) (r : Rule lam_agent)
    (Hwf : well_formed lam_agent lam_arity N)
    (Hconn : conn_valid lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r))
    (Hneq : a1 <> a2)
    (Hk1 : k <> a1) (Hk2 : k <> a2)
    (Hfresh : ~ has_agent lam_agent N k) (Hkmax : k <= max_agent_id lam_agent N)
    (i i' : nat) (c : connection lam_agent) (Hc : In c (ru_conn r))
    (Hwp : wire_positions lam_agent c = Some (i, i'))
    (Hi : i < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
    (Hi' : i' < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
    (Hbp : bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 (y, p) = Some i')
    (f : port_ref)
    (Hfar : far_endpoint_in lam_agent (nt_links N)
              (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i) = Some f)
    (Hfnb : bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 f = None)
    (Hfar_yp : far_endpoint_in lam_agent (nt_links N) (y, p) = None) :
  Permutation (splice_links lam_agent lam_arity (add_link N (mk_link (k, 1) (y, p))) a1 a2 r)
              (mk_link (k, 1) f :: splice_links lam_agent lam_arity N a1 a2 r).
Proof.
  assert (Hwb_yp : is_wire_bound_pos lam_agent lam_arity a1 a2 r (y, p) = true).
  { unfold is_wire_bound_pos. rewrite Hbp.
    destruct (conn_of_bound lam_agent (ru_conn r) i') as [c0|] eqn:Hcob.
    - assert (Hc0eq : c0 = c).
      { apply (conn_of_bound_unique lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn i' c c0 Hcob Hc).
        destruct c as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2]; simpl in Hwp; try discriminate Hwp.
        simpl. injection Hwp as _ H2. subst i2. apply orb_true_iff. right. apply Nat.eqb_refl. }
      subst c0. unfold is_wire_conn.
      destruct c as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2]; simpl in Hwp; try discriminate Hwp.
      reflexivity.
    - exfalso.
      destruct (conn_of_bound_Some lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn i' Hi')
        as [c0 [Hc0 _]]. rewrite Hc0 in Hcob. discriminate Hcob. }
  assert (Hfil : filter (fun l : port_ref * port_ref => negb (is_main_main_link a1 a2 l)
                            && negb (link_incident_wire_bound lam_agent lam_arity a1 a2 r l))
                          (mk_link (k, 1) (y, p) :: nt_links N)
                = filter (fun l : port_ref * port_ref => negb (is_main_main_link a1 a2 l)
                            && negb (link_incident_wire_bound lam_agent lam_arity a1 a2 r l))
                          (nt_links N)).
  { change ((if negb (is_main_main_link a1 a2 (mk_link (k, 1) (y, p)))
                   && negb (link_incident_wire_bound lam_agent lam_arity a1 a2 r (mk_link (k, 1) (y, p)))
             then mk_link (k, 1) (y, p) :: filter (fun l : port_ref * port_ref => negb (is_main_main_link a1 a2 l)
                                  && negb (link_incident_wire_bound lam_agent lam_arity a1 a2 r l)) (nt_links N)
             else filter (fun l : port_ref * port_ref => negb (is_main_main_link a1 a2 l)
                                  && negb (link_incident_wire_bound lam_agent lam_arity a1 a2 r l)) (nt_links N))
             = filter (fun l : port_ref * port_ref => negb (is_main_main_link a1 a2 l)
                       && negb (link_incident_wire_bound lam_agent lam_arity a1 a2 r l)) (nt_links N)).
    unfold link_incident_wire_bound, mk_link.
    destruct (PortRefOrder.leb (k, 1) (y, p)); cbn [fst snd].
    - rewrite Hwb_yp. rewrite (is_wire_bound_pos_false_of_ne lam_agent lam_arity a1 a2 r k 1 Hk1 Hk2).
      rewrite andb_false_r. reflexivity.
    - rewrite Hwb_yp. rewrite (is_wire_bound_pos_false_of_ne lam_agent lam_arity a1 a2 r k 1 Hk1 Hk2).
      rewrite andb_false_r. reflexivity. }
  assert (Hmap1 : map (fun l : port_ref * port_ref =>
      mk_link (fst (rewire_link lam_agent lam_arity (add_link N (mk_link (k, 1) (y, p))) a1 a2 r l))
              (snd (rewire_link lam_agent lam_arity (add_link N (mk_link (k, 1) (y, p))) a1 a2 r l)))
      (filter (fun l : port_ref * port_ref => negb (is_main_main_link a1 a2 l)
               && negb (link_incident_wire_bound lam_agent lam_arity a1 a2 r l)) (nt_links N))
    = map (fun l : port_ref * port_ref =>
      mk_link (fst (rewire_link lam_agent lam_arity N a1 a2 r l))
              (snd (rewire_link lam_agent lam_arity N a1 a2 r l)))
      (filter (fun l : port_ref * port_ref => negb (is_main_main_link a1 a2 l)
               && negb (link_incident_wire_bound lam_agent lam_arity a1 a2 r l)) (nt_links N))).
  { apply map_congr. intros l _.
    rewrite (rewire_link_add_link N (mk_link (k, 1) (y, p)) a1 a2 r l). reflexivity. }
  assert (Hmap2 : map (fun l : port_ref * port_ref =>
      mk_link (freshen_pr lam_agent (add_link N (mk_link (k, 1) (y, p))) (fst l))
              (freshen_pr lam_agent (add_link N (mk_link (k, 1) (y, p))) (snd l)))
      (nt_links (ru_rhs r))
    = map (fun l : port_ref * port_ref =>
      mk_link (freshen_pr lam_agent N (fst l)) (freshen_pr lam_agent N (snd l)))
      (nt_links (ru_rhs r))).
  { apply map_congr. intros l _.
    rewrite (freshen_pr_add_link N (mk_link (k, 1) (y, p)) (fst l)).
    rewrite (freshen_pr_add_link N (mk_link (k, 1) (y, p)) (snd l)). reflexivity. }
  unfold splice_links.
  change (nt_links (add_link N (mk_link (k, 1) (y, p)))) with (mk_link (k, 1) (y, p) :: nt_links N).
  rewrite Hfil, Hmap1, Hmap2.
  rewrite (wire_links_add_link_wire2 N k y p a1 a2 r Hwf Hconn Hneq Hk1 Hk2 Hfresh Hkmax i i' c Hc Hwp Hi Hi' Hbp f Hfar Hfnb Hfar_yp).
  rewrite !app_assoc.
  apply Permutation_sym.
  apply Permutation_middle.
Qed.

(** Second-orientation analogue of [raw_splice_add_link_add_agent_iso_wire]:
    the frame port is at the second wire position [i'] and the resolved far
    endpoint [f] hangs off the first position [i]. *)
Lemma raw_splice_add_link_add_agent_iso_wire2 (N : Net lam_agent) (k : nat) (y p : nat)
    (a1 a2 : nat) (r : Rule lam_agent)
    (Hwf : well_formed lam_agent lam_arity N)
    (Hconn : conn_valid lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r))
    (Hneq : a1 <> a2) (Hk1 : k <> a1) (Hk2 : k <> a2)
    (Hfresh : ~ has_agent lam_agent N k) (Hkmax : k <= max_agent_id lam_agent N)
    (i i' : nat) (c : connection lam_agent) (Hc : In c (ru_conn r))
    (Hwp : wire_positions lam_agent c = Some (i, i'))
    (Hi : i < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
    (Hi' : i' < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
    (Hbp : bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 (y, p) = Some i')
    (f : port_ref)
    (Hfar : far_endpoint_in lam_agent (nt_links N)
              (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i) = Some f)
    (Hfnb : bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 f = None)
    (Hfar_yp : far_endpoint_in lam_agent (nt_links N) (y, p) = None) :
  net_iso lam_agent lam_arity
    (raw_splice lam_agent lam_arity (add_link (add_agent N k A) (mk_link (k, 1) (y, p))) a1 a2 r)
    (add_link (add_agent (raw_splice lam_agent lam_arity N a1 a2 r) k A) (mk_link (k, 1) f)).
Proof.
  assert (Hperm : Permutation
    (splice_links lam_agent lam_arity (add_link N (mk_link (k, 1) (y, p))) a1 a2 r)
    (mk_link (k, 1) f :: splice_links lam_agent lam_arity N a1 a2 r)).
  { exact (splice_links_add_link_wire2 N k y p a1 a2 r Hwf Hconn Hneq Hk1 Hk2 Hfresh Hkmax
             i i' c Hc Hwp Hi Hi' Hbp f Hfar Hfnb Hfar_yp). }
  rewrite (add_agent_add_link_comm N k (mk_link (k, 1) (y, p))).
  rewrite (raw_splice_add_agent_comm (add_link N (mk_link (k, 1) (y, p))) k a1 a2 Hkmax Hk1 Hk2 r).
  rewrite (add_agent_add_link_comm (raw_splice lam_agent lam_arity N a1 a2 r) k (mk_link (k, 1) f)).
  refine (mkNetIso (fun x => x) _ _ _).
  - assert (E : map (fun pp : nat * lam_agent => (fst pp, snd pp))
                    (splice_agents lam_agent (add_link N (mk_link (k, 1) (y, p))) a1 a2 r)
                  = splice_agents lam_agent N a1 a2 r).
    { change (splice_agents lam_agent (add_link N (mk_link (k, 1) (y, p))) a1 a2 r)
        with (splice_agents lam_agent N a1 a2 r).
      induction (splice_agents lam_agent N a1 a2 r) as [|pp pps IHpps]; simpl.
      - reflexivity.
      - destruct pp as [a A]. simpl. rewrite IHpps. reflexivity. }
    unfold add_agent. simpl.
    apply Permutation_cons.
    + reflexivity.
    + change (nt_agents (raw_splice lam_agent lam_arity (add_link N (mk_link (k, 1) (y, p))) a1 a2 r))
        with (splice_agents lam_agent (add_link N (mk_link (k, 1) (y, p))) a1 a2 r).
      change (nt_agents (add_link (raw_splice lam_agent lam_arity N a1 a2 r) (mk_link (k, 1) f)))
        with (splice_agents lam_agent N a1 a2 r).
      rewrite E. apply Permutation_refl.
  - intros a1' a2' _ _ H. exact H.
  - assert (Hmap_eq : forall l : port_ref * port_ref,
        mk_link (fst (fst l), snd (fst l)) (fst (snd l), snd (snd l)) = mk_link (fst l) (snd l)).
    { intros [x y0]. destruct x as [a p0]. destruct y0 as [b q]. reflexivity. }
    cbn [nt_links nt_agents raw_splice add_link add_agent].
    rewrite (map_ext _ (fun l : port_ref * port_ref => mk_link (fst l) (snd l)) Hmap_eq _).
    rewrite (splice_links_canonical lam_agent lam_arity (add_link N (mk_link (k, 1) (y, p))) a1 a2 r).
    exact Hperm.
Qed.

(** Second-orientation analogue of [raw_splice_pres_free_wire_far]: the frame
    port is at the second wire position [i'] and the resolved far endpoint
    [f] hangs off the first position [i]. *)
Lemma raw_splice_pres_free_wire_far2 (N : Net lam_agent) (a1 a2 : nat) (r : Rule lam_agent)
    (Hwf : well_formed lam_agent lam_arity N)
    (Hconn : conn_valid lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r))
    (Hneq : a1 <> a2)
    (i i' : nat) (c : connection lam_agent) (Hc : In c (ru_conn r))
    (Hwp : wire_positions lam_agent c = Some (i, i'))
    (Hi : i < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
    (Hi' : i' < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
    (y p : nat)
    (Hbp : bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 (y, p) = Some i')
    (Hfree_yp : is_free lam_agent lam_arity N (y, p))
    (f : port_ref)
    (Hfar : far_endpoint_in lam_agent (nt_links N)
              (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i) = Some f)
    (Hfnb : bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 f = None)
    (Hfar_yp : far_endpoint_in lam_agent (nt_links N) (y, p) = None)
    (Hfa1 : fst f <> a1) (Hfa2 : fst f <> a2) :
  is_free lam_agent lam_arity (raw_splice lam_agent lam_arity N a1 a2 r) f.
Proof.
  assert (Hyp_eq : (y, p) = bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i').
  { apply (bound_pos_of_Some_inv _ _ _ _ Hneq (y, p) i' Hi'). exact Hbp. }
  destruct f as [fx fp]. cbn [fst snd] in Hfa1, Hfa2.
  destruct (far_endpoint_in_Some lam_agent (nt_links N)
              (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i) (fx, fp) Hfar)
    as [l0 [Hl0 [Hl0_other Hlf0]]].
  destruct l0 as [[x1 u1] [x2 u2]].
  unfold link_end in Hl0_other, Hlf0. cbn [fst snd] in Hl0_other, Hlf0.
  destruct (wf_link_agents lam_agent lam_arity N Hwf x1 x2 u1 u2 Hl0) as [Hx1 Hx2].
  assert (Hfx_le : fx <= max_agent_id lam_agent N).
  { destruct Hlf0 as [Heq|Heq]; injection Heq as Hf1 _; rewrite <- Hf1.
    - apply (agent_id_le_max_agent_id lam_agent N x1). exact Hx1.
    - apply (agent_id_le_max_agent_id lam_agent N x2). exact Hx2. }
  assert (Hex : exists la, agent_label lam_agent N fx = Some la /\ fp <= lam_arity la).
  { destruct (agent_label lam_agent N x1) as [la|] eqn:E1; [|exfalso; apply Hx1; exact E1].
    destruct (agent_label lam_agent N x2) as [lb|] eqn:E2; [|exfalso; apply Hx2; exact E2].
    destruct (wf_links Hwf x1 x2 u1 u2 Hl0) as [_ [_ Hrw]].
    destruct (Hrw la lb E1 E2) as [Hr1 Hr2].
    destruct Hlf0 as [Heq|Heq]; injection Heq as Hf1 Hf2.
    - exists la. split; [rewrite <- Hf1; exact E1|]. rewrite <- Hf2. exact Hr1.
    - exists lb. split; [rewrite <- Hf1; exact E2|]. rewrite <- Hf2. exact Hr2. }
  destruct Hex as [la [Hlab Hrange]].
  assert (Hlab_sp : agent_label lam_agent (raw_splice lam_agent lam_arity N a1 a2 r) fx = Some la).
  { exact (raw_splice_agent_label_kept lam_agent lam_arity N a1 a2 r Hwf fx la Hfa1 Hfa2 Hlab). }
  assert (Hwb_other : is_wire_bound_pos lam_agent lam_arity a1 a2 r
                        (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i) = true).
  { assert (Hother_bp : bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2
                            (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i) = Some i).
    { apply (bound_pos_of_bound_port_of_pos _ _ _ _ Hneq i Hi). }
    unfold is_wire_bound_pos. rewrite Hother_bp.
    destruct (conn_of_bound lam_agent (ru_conn r) i) as [c0|] eqn:Hcob.
    - assert (Hc0eq : c0 = c).
      { apply (conn_of_bound_unique lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn i c c0 Hcob Hc).
        destruct c as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2]; simpl in Hwp; try discriminate Hwp.
        simpl. injection Hwp as H1 _. subst i1. apply orb_true_iff. left. apply Nat.eqb_refl. }
      subst c0. unfold is_wire_conn.
      destruct c as [e1 e2]; destruct e1 as [i1|p1]; destruct e2 as [i2|p2]; simpl in Hwp; try discriminate Hwp.
      reflexivity.
    - exfalso.
      destruct (conn_of_bound_Some lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn i Hi)
        as [c0 [Hc0 _]]. rewrite Hc0 in Hcob. discriminate Hcob. }
  exists la. split; [|split].
  - exact Hlab_sp.
  - exact Hrange.
  - intros [l [Hl Hend]].
    unfold raw_splice, splice_links in Hl. simpl in Hl.
    apply in_app_iff in Hl. destruct Hl as [Hl | Hl].
    + apply in_map_iff in Hl.
      destruct Hl as [l0' [Hl0' Hl0'in]].
      apply filter_In in Hl0'in.
      destruct Hl0'in as [Hl0'in Hfilt].
      assert (Hend_fixed : forall e, (fst l0' = e \/ snd l0' = e)
                      -> rewire_endpoint lam_agent lam_arity N a1 a2 r e = (fx, fp) -> False).
      { intros e He_end Hrw.
        destruct (rewire_endpoint_cases lam_agent lam_arity N a1 a2 r Hneq e) as [Hfix | [pr0 Hfresh]].
        - rewrite Hfix in Hrw. subst e.
          assert (Huniq : l0' = ((x1, u1), (x2, u2))).
          { destruct (classic (l0' = ((x1, u1), (x2, u2)))) as [Hcc|Hcc]; [exact Hcc|].
            exfalso. apply (wf_ports Hwf (fx, fp) l0' ((x1, u1), (x2, u2)) Hl0'in Hl0 Hcc).
            split.
            - unfold link_end. exact He_end.
            - unfold link_end. exact Hlf0. }
          subst l0'.
          apply andb_true_iff in Hfilt. destruct Hfilt as [_ Hfilt].
          unfold link_incident_wire_bound in Hfilt. cbn [fst snd] in Hfilt.
          destruct Hl0_other as [Ho|Ho]; rewrite Ho in Hfilt; rewrite Hwb_other in Hfilt;
          apply negb_true_iff in Hfilt; apply orb_false_iff in Hfilt; destruct Hfilt; congruence.
        - rewrite Hfresh in Hrw.
          unfold freshen_pr in Hrw. simpl in Hrw.
          injection Hrw as Hfy _. pose proof (fresh_id_gt_max lam_agent N (fst pr0)). lia. }
      rewrite <- Hl0' in Hend. unfold link_end, mk_link in Hend.
      destruct (PortRefOrder.leb (rewire_endpoint lam_agent lam_arity N a1 a2 r (fst l0'))
                                 (rewire_endpoint lam_agent lam_arity N a1 a2 r (snd l0'))); simpl in Hend.
      * destruct Hend as [Hend | Hend].
        -- apply (Hend_fixed (fst l0')); [left; reflexivity|exact Hend].
        -- apply (Hend_fixed (snd l0')); [right; reflexivity|exact Hend].
      * destruct Hend as [Hend | Hend].
        -- apply (Hend_fixed (snd l0')); [right; reflexivity|exact Hend].
        -- apply (Hend_fixed (fst l0')); [left; reflexivity|exact Hend].
    + apply in_app_iff in Hl. destruct Hl as [Hl | Hl].
      * apply in_map_iff in Hl. destruct Hl as [lr [Hlr Hlr_in]]. subst l.
        assert (Hfresh_ne : forall pr : port_ref, fresh_id lam_agent N (fst pr) <> fx).
        { intros pr Heq. unfold fresh_id in Heq. pose proof (fresh_id_gt_max lam_agent N (fst pr)). lia. }
        unfold link_end, mk_link in Hend.
        destruct (PortRefOrder.leb (freshen_pr lam_agent N (fst lr)) (freshen_pr lam_agent N (snd lr))); simpl in Hend.
        all: destruct Hend as [Hend|Hend]; injection Hend as Hfy _;
             first [exact (Hfresh_ne (fst lr) Hfy) | exact (Hfresh_ne (snd lr) Hfy)].
      * unfold wire_links in Hl.
        apply In_remove_dup_links in Hl.
        apply in_flat_map in Hl.
        destruct Hl as [c' [Hc' Hin']].
        destruct (wire_link lam_agent lam_arity N a1 a2 r c') as [wl|] eqn:Hwl; [|destruct Hin'].
        assert (Hl_eq : l = wl).
        { destruct Hin' as [H|H]; [symmetry; exact H | destruct H]. }
        subst l.
        unfold wire_link in Hwl.
        destruct (wire_positions lam_agent c') as [[j k]|] eqn:Hwp'; [|discriminate Hwl].
        destruct (wire_position_lt r Hconn c' Hc' j k Hwp') as [Hj Hk].
        assert (Hres_i : resolve_wire_endpoint_ho lam_agent lam_arity N a1 a2 r
                           (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
                           (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i') = None).
        { destruct (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r))) as [|n'] eqn:Hn; [reflexivity|].
          simpl. destruct (far_endpoint lam_agent N (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i')) as [e0|] eqn:Hfe; [|reflexivity].
          exfalso. unfold far_endpoint in Hfe. rewrite <- Hyp_eq in Hfe. rewrite Hfar_yp in Hfe. discriminate Hfe. }
        destruct (resolve_wire_endpoint_ho lam_agent lam_arity N a1 a2 r
                    (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
                    (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 j)) as [e1|] eqn:He1; [|discriminate Hwl].
        destruct (resolve_wire_endpoint_ho lam_agent lam_arity N a1 a2 r
                    (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
                    (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 k)) as [e2|] eqn:He2; [|discriminate Hwl].
        injection Hwl as Hwl_eq. subst wl.
        assert (Hpre : forall j0, j0 < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r))
                        -> resolve_wire_endpoint_ho lam_agent lam_arity N a1 a2 r
                             (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
                             (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 j0) = Some (fx, fp)
                        -> j0 = i \/ j0 = i').
        { intros j0 Hj0 Hr.
          assert (Hbp_j0 : bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2
                            (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 j0) = Some j0).
          { apply (bound_pos_of_bound_port_of_pos _ _ _ _ Hneq j0 Hj0). }
          destruct (resolve_ho_Some_f_implies2 N a1 a2 r Hwf Hconn Hneq i i' c Hc Hwp Hi Hi' y p Hbp Hfree_yp (fx, fp) Hfar Hfnb
                     (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
                     (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 j0) j0 Hbp_j0 Hr) as [Hq|Hq].
          - left. apply (bound_port_of_pos_inj _ _ _ _ Hneq j0 i Hj0 Hi). exact Hq.
          - right. rewrite Hyp_eq in Hq. apply (bound_port_of_pos_inj _ _ _ _ Hneq j0 i' Hj0 Hi'). exact Hq. }
        assert (Hend12 : (fx, fp) = e1 \/ (fx, fp) = e2).
        { unfold link_end, mk_link in Hend.
          destruct (PortRefOrder.leb e1 e2); simpl in Hend.
          - destruct Hend as [Hend|Hend]; [left|right]; symmetry; exact Hend.
          - destruct Hend as [Hend|Hend]; [right|left]; symmetry; exact Hend. }
        destruct (classic (c' = c)) as [Hcc|Hcc].
        -- subst c'. rewrite Hwp in Hwp'. injection Hwp' as Hji Hki. subst k.
           rewrite Hres_i in He2. discriminate He2.
        -- destruct Hend12 as [Hend12|Hend12].
           ++ rewrite <- Hend12 in He1. destruct (Hpre j Hj He1) as [Hji|Hji'].
              ** destruct (wire_pos_ne_frame a1 a2 r Hconn Hneq i i' c Hc Hwp Hi Hi' c' Hc' Hcc j k Hwp') as [Hnj _].
                 apply Hnj. exact Hji.
              ** rewrite Hji' in He1. rewrite Hres_i in He1. discriminate He1.
           ++ rewrite <- Hend12 in He2. destruct (Hpre k Hk He2) as [Hki|Hki'].
              ** destruct (wire_pos_ne_frame a1 a2 r Hconn Hneq i i' c Hc Hwp Hi Hi' c' Hc' Hcc j k Hwp') as [_ Hnk].
                 apply Hnk. exact Hki.
              ** rewrite Hki' in He2. rewrite Hres_i in He2. discriminate He2.
Qed.

(** Second-orientation analogue of [step_frame_wire]: the frame port is at
    the second wire position [i'] and the resolved far endpoint [f] hangs
    off the first position [i]. *)
Definition step_frame_wire2 (N : Net lam_agent) (a b : nat) (alpha beta : lam_agent)
    (r : Rule lam_agent) (k y p : nat)
    (Hwf : well_formed lam_agent lam_arity N)
    (Hap : is_active_pair lam_agent lam_arity N a b)
    (Hla : agent_label lam_agent N a = Some alpha)
    (Hlb : agent_label lam_agent N b = Some beta)
    (Hr : sys_rules lam_system alpha beta = Some r)
    (Hlhs : ru_lhs r = (alpha, beta))
    (Hbound : forall a0, has_agent lam_agent N a0 -> S k <= a0)
    (Hkmax : k <= max_agent_id lam_agent N)
    (Hfresh : ~ has_agent lam_agent N k)
    (Hfree_yp : is_free lam_agent lam_arity N (y, p))
    (i i' : nat) (c : connection lam_agent) (Hc : In c (ru_conn r))
    (Hwp : wire_positions lam_agent c = Some (i, i'))
    (Hi : i < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
    (Hi' : i' < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r)))
    (Hbp : bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a b (y, p) = Some i')
    (f : port_ref)
    (Hfar : far_endpoint_in lam_agent (nt_links N)
              (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a b i) = Some f)
    (Hfnb : bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a b f = None)
    (Hfar_yp : far_endpoint_in lam_agent (nt_links N) (y, p) = None)
    (Hfa1 : fst f <> a) (Hfa2 : fst f <> b) :
  { y' : nat & { p' : nat & is_free lam_agent lam_arity (raw_splice lam_agent lam_arity N a b r) (y', p')
      * step lam_agent lam_system (add_link (add_agent N k A) (mk_link (k, 1) (y, p)))
          (add_link (add_agent (raw_splice lam_agent lam_arity N a b r) k A) (mk_link (k, 1) (y', p'))) } }.
Proof.
  destruct f as [fx fp].
  destruct Hap as [Hneq [Ha1 [Ha2 Hl]]].
  assert (Hk1 : k <> a). { intro Heq. subst a. pose proof (Hbound k Ha1). lia. }
  assert (Hk2 : k <> b). { intro Heq. subst b. pose proof (Hbound k Ha2). lia. }
  assert (Hky : y <> k).
  { destruct Hfree_yp as [la [Hla_y [Hrange Hpu]]].
    change (agent_of (y, p)) with y in Hla_y.
    assert (Hy_agent : has_agent lam_agent N y).
    { unfold has_agent. rewrite Hla_y. discriminate. }
    pose proof (Hbound y Hy_agent). lia. }
  assert (Hcan : mk_link (k, 1) (y, p)
                 = mk_link (fst (mk_link (k, 1) (y, p))) (snd (mk_link (k, 1) (y, p)))).
  { symmetry. apply mk_link_idempotent. }
  assert (Hends : fst (mk_link (k, 1) (y, p)) <> snd (mk_link (k, 1) (y, p))).
  { unfold mk_link. destruct (PortRefOrder.leb (k, 1) (y, p)); cbn [fst snd];
    intro Heq; injection Heq as Hk Hf; lia. }
  assert (Hwf_add : well_formed lam_agent lam_arity (add_agent N k A)).
  { exact (add_agent_pres_wf N k Hwf Hfresh). }
  assert (Hfree_k1 : is_free lam_agent lam_arity (add_agent N k A) (k, 1)).
  { exact (is_free_add_agent_head N k Hfresh Hwf). }
  assert (Hfree_yp_add : is_free lam_agent lam_arity (add_agent N k A) (y, p)).
  { exact (is_free_add_agent N k A (y, p) Hky Hfree_yp). }
  assert (Hfree1_src : is_free lam_agent lam_arity (add_agent N k A) (fst (mk_link (k, 1) (y, p)))).
  { unfold mk_link. destruct (PortRefOrder.leb (k, 1) (y, p)); cbn [fst]; assumption. }
  assert (Hfree2_src : is_free lam_agent lam_arity (add_agent N k A) (snd (mk_link (k, 1) (y, p)))).
  { unfold mk_link. destruct (PortRefOrder.leb (k, 1) (y, p)); cbn [snd]; assumption. }
  assert (Hwf_src : well_formed lam_agent lam_arity
                (add_link (add_agent N k A) (mk_link (k, 1) (y, p)))).
  { exact (add_link_pres_wf (add_agent N k A) (mk_link (k, 1) (y, p))
            Hwf_add Hfree1_src Hfree2_src Hcan Hends). }
  assert (Hap_src : is_active_pair lam_agent lam_arity
                  (add_link (add_agent N k A) (mk_link (k, 1) (y, p))) a b).
  { apply add_link_pres_active_pair.
    exact (add_agent_pres_active_pair N k a b (conj Hneq (conj Ha1 (conj Ha2 Hl))) Hk1 Hk2). }
  assert (Hla_src : agent_label lam_agent (add_link (add_agent N k A) (mk_link (k, 1) (y, p))) a = Some alpha).
  { exact (add_agent_pres_agent_label N k a alpha Hla Hk1). }
  assert (Hlb_src : agent_label lam_agent (add_link (add_agent N k A) (mk_link (k, 1) (y, p))) b = Some beta).
  { exact (add_agent_pres_agent_label N k b beta Hlb Hk2). }
  assert (Hrhs : well_formed lam_agent lam_arity (ru_rhs r)).
  { exact (sys_valid_wf lam_agent lam_system alpha beta r Hr). }
  assert (Hconn : conn_valid lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r)).
  { exact (sys_valid_conn lam_agent lam_system alpha beta r Hr). }
  assert (Hwf_sp : well_formed lam_agent lam_arity (raw_splice lam_agent lam_arity N a b r)).
  { exact (raw_splice_wf lam_agent lam_arity N a b r alpha beta Hla Hlb Hlhs Hwf
            (conj Hneq (conj Ha1 (conj Ha2 Hl))) Hrhs Hconn). }
  assert (Hfresh_sp : ~ has_agent lam_agent (raw_splice lam_agent lam_arity N a b r) k).
  { exact (raw_splice_not_has_agent N a b r k Hkmax Hfresh). }
  assert (Hfree_k1_sp : is_free lam_agent lam_arity (add_agent (raw_splice lam_agent lam_arity N a b r) k A) (k, 1)).
  { exact (is_free_add_agent_head (raw_splice lam_agent lam_arity N a b r) k Hfresh_sp Hwf_sp). }
  assert (Hfree_sp : is_free lam_agent lam_arity (raw_splice lam_agent lam_arity N a b r) (fx, fp)).
  { exact (raw_splice_pres_free_wire_far2 N a b r Hwf Hconn Hneq i i' c Hc Hwp Hi Hi' y p
            Hbp Hfree_yp (fx, fp) Hfar Hfnb Hfar_yp Hfa1 Hfa2). }
  assert (Hfk : fx <> k).
  { destruct Hfree_sp as [la [Hlab [Hrange Hpu]]].
    change (agent_of (fx, fp)) with fx in Hlab.
    assert (Hhas : has_agent lam_agent (raw_splice lam_agent lam_arity N a b r) fx).
    { unfold has_agent. rewrite Hlab. discriminate. }
    pose proof (raw_splice_pres_bound N a b r k Hbound Ha1 fx Hhas). lia. }
  assert (Hfree_f_sp : is_free lam_agent lam_arity (add_agent (raw_splice lam_agent lam_arity N a b r) k A) (fx, fp)).
  { exact (is_free_add_agent (raw_splice lam_agent lam_arity N a b r) k A (fx, fp) Hfk Hfree_sp). }
  assert (Hcan' : mk_link (k, 1) (fx, fp)
                 = mk_link (fst (mk_link (k, 1) (fx, fp))) (snd (mk_link (k, 1) (fx, fp)))).
  { symmetry. apply mk_link_idempotent. }
  assert (Hends' : fst (mk_link (k, 1) (fx, fp)) <> snd (mk_link (k, 1) (fx, fp))).
  { unfold mk_link. destruct (PortRefOrder.leb (k, 1) (fx, fp)); cbn [fst snd];
    intro Heq; injection Heq as Hk Hf; lia. }
  assert (Hfree1_sp : is_free lam_agent lam_arity (add_agent (raw_splice lam_agent lam_arity N a b r) k A)
                        (fst (mk_link (k, 1) (fx, fp)))).
  { unfold mk_link. destruct (PortRefOrder.leb (k, 1) (fx, fp)); cbn [fst]; assumption. }
  assert (Hfree2_sp : is_free lam_agent lam_arity (add_agent (raw_splice lam_agent lam_arity N a b r) k A)
                        (snd (mk_link (k, 1) (fx, fp)))).
  { unfold mk_link. destruct (PortRefOrder.leb (k, 1) (fx, fp)); cbn [snd]; assumption. }
  assert (Hwf_target : well_formed lam_agent lam_arity
                (add_link (add_agent (raw_splice lam_agent lam_arity N a b r) k A) (mk_link (k, 1) (fx, fp)))).
  { exact (add_link_pres_wf (add_agent (raw_splice lam_agent lam_arity N a b r) k A)
            (mk_link (k, 1) (fx, fp)) (add_agent_pres_wf _ _ Hwf_sp Hfresh_sp)
            Hfree1_sp Hfree2_sp Hcan' Hends'). }
  exists fx. exists fp. split; [exact Hfree_sp|].
  refine (step_intro lam_agent lam_system (add_link (add_agent N k A) (mk_link (k, 1) (y, p)))
          (add_link (add_agent (raw_splice lam_agent lam_arity N a b r) k A) (mk_link (k, 1) (fx, fp)))
          a b alpha beta r Hwf_src Hap_src Hla_src Hlb_src Hr Hlhs _).
  change (sys_arity lam_system) with lam_arity.
  exact (raw_splice_add_link_add_agent_iso_wire2 N k y p a b r Hwf Hconn Hneq Hk1 Hk2
           Hfresh Hkmax i i' c Hc Hwp Hi Hi' Hbp (fx, fp) Hfar Hfnb Hfar_yp).
Qed.

(** The lower-bound invariant [S k <= a] for every agent [a] of [N] makes
    [k] fresh in [N]. *)
Lemma frame_bound_fresh (N : Net lam_agent) (k : nat)
    (Hbound : forall a, has_agent lam_agent N a -> S k <= a) :
  ~ has_agent lam_agent N k.
Proof. intro Hk. pose proof (Hbound k Hk). lia. Qed.

(** A free port of [N] witnesses an agent of [N] above [k], hence
    [k <= max_agent_id N]. *)
Lemma frame_bound_kmax_free (N : Net lam_agent) (k y p : nat)
    (Hbound : forall a, has_agent lam_agent N a -> S k <= a)
    (Hfree : is_free lam_agent lam_arity N (y, p)) :
  k <= max_agent_id lam_agent N.
Proof.
  destruct Hfree as [la [Hlab _]].
  change (agent_of (y, p)) with y in Hlab.
  assert (Hy : has_agent lam_agent N y). { unfold has_agent. rewrite Hlab. discriminate. }
  pose proof (Hbound y Hy).
  pose proof (agent_id_le_max_agent_id lam_agent N y Hy). lia.
Qed.

(** An active pair of [N] witnesses an agent of [N] above [k], hence
    [k <= max_agent_id N]. *)
Lemma frame_bound_kmax_pair (N : Net lam_agent) (k a b : nat)
    (Hbound : forall a0, has_agent lam_agent N a0 -> S k <= a0)
    (Hap : is_active_pair lam_agent lam_arity N a b) :
  k <= max_agent_id lam_agent N.
Proof.
  destruct Hap as [_ [Ha1 _]].
  pose proof (Hbound a Ha1).
  pose proof (agent_id_le_max_agent_id lam_agent N a Ha1). lia.
Qed.

(** A free port is incident to no link, so its far endpoint is [None]. *)
Lemma is_free_far_endpoint_none (N : Net lam_agent) (y p : nat)
    (Hfree : is_free lam_agent lam_arity N (y, p)) :
  far_endpoint_in lam_agent (nt_links N) (y, p) = None.
Proof.
  destruct (far_endpoint_in lam_agent (nt_links N) (y, p)) as [e|] eqn:He; [|reflexivity].
  exfalso.
  destruct (far_endpoint_in_Some lam_agent (nt_links N) (y, p) e He) as [l [Hl [Hend _]]].
  destruct Hfree as [la [Hlab [Hrange Hpu]]].
  apply Hpu. exists l. split; [exact Hl|exact Hend].
Qed.

(** The framed net [add_link (add_agent N k A) (mk_link (k, 1) (y, p))] is
    well-formed when [k] is fresh in [N] and [(y, p)] is free in [N] with
    [y <> k]. *)
Lemma framed_wf (N : Net lam_agent) (k y p : nat)
    (Hwf : well_formed lam_agent lam_arity N)
    (Hfresh : ~ has_agent lam_agent N k)
    (Hfree_yp : is_free lam_agent lam_arity N (y, p))
    (Hky : y <> k) :
  well_formed lam_agent lam_arity (add_link (add_agent N k A) (mk_link (k, 1) (y, p))).
Proof.
  assert (Hcan : mk_link (k, 1) (y, p)
                 = mk_link (fst (mk_link (k, 1) (y, p))) (snd (mk_link (k, 1) (y, p)))).
  { symmetry. apply mk_link_idempotent. }
  assert (Hends : fst (mk_link (k, 1) (y, p)) <> snd (mk_link (k, 1) (y, p))).
  { unfold mk_link. destruct (PortRefOrder.leb (k, 1) (y, p)); cbn [fst snd];
    intro Heq; injection Heq as Hk Hf; lia. }
  assert (Hwf_add : well_formed lam_agent lam_arity (add_agent N k A)).
  { exact (add_agent_pres_wf N k Hwf Hfresh). }
  assert (Hfree_k1 : is_free lam_agent lam_arity (add_agent N k A) (k, 1)).
  { exact (is_free_add_agent_head N k Hfresh Hwf). }
  assert (Hfree_yp_add : is_free lam_agent lam_arity (add_agent N k A) (y, p)).
  { exact (is_free_add_agent N k A (y, p) Hky Hfree_yp). }
  assert (Hfree1_src : is_free lam_agent lam_arity (add_agent N k A) (fst (mk_link (k, 1) (y, p)))).
  { unfold mk_link. destruct (PortRefOrder.leb (k, 1) (y, p)); cbn [fst]; assumption. }
  assert (Hfree2_src : is_free lam_agent lam_arity (add_agent N k A) (snd (mk_link (k, 1) (y, p)))).
  { unfold mk_link. destruct (PortRefOrder.leb (k, 1) (y, p)); cbn [snd]; assumption. }
  exact (add_link_pres_wf (add_agent N k A) (mk_link (k, 1) (y, p))
          Hwf_add Hfree1_src Hfree2_src Hcan Hends).
Qed.

(** [net_iso_add_link_frame] lifted through the frame [add_agent]: an
    isomorphism of the base nets lifts to the framed nets, with the frame
    agent [k] fixed and the other endpoint transported by [ni_map]. *)
Lemma net_iso_add_agent_add_link_frame (N N' : Net lam_agent) (k x : nat) (p : nat)
    (H : net_iso lam_agent lam_arity N N')
    (HfreshN : ~ has_agent lam_agent N k) (HfreshN' : ~ has_agent lam_agent N' k)
    (Hwf : well_formed lam_agent lam_arity N) (Hx : has_agent lam_agent N x) :
  net_iso lam_agent lam_arity
    (add_link (add_agent N k A) (mk_link (k, 1) (x, p)))
    (add_link (add_agent N' k A) (mk_link (k, 1) (ni_map H x, p))).
Proof.
  set (f := fun v => if Nat.eqb v k then k else ni_map H v).
  assert (Hf_k : f k = k).
  { unfold f. rewrite Nat.eqb_refl. reflexivity. }
  assert (Hf_ne : forall v, v <> k -> f v = ni_map H v).
  { intros v Hv. unfold f. destruct (Nat.eqb v k) eqn:Hb.
    - exfalso. apply Hv. apply (proj1 (Nat.eqb_eq v k)). exact Hb.
    - reflexivity. }
  assert (Hxk : x <> k). { intro Heq. subst x. apply HfreshN. exact Hx. }
  assert (Hnk : forall a, has_agent lam_agent N a -> a <> k).
  { intros a Ha Heq. subst a. apply HfreshN. exact Ha. }
  refine (mkNetIso f _ _ _).
  - unfold add_link, add_agent. simpl.
    rewrite Hf_k.
    apply Permutation_cons.
    + reflexivity.
    + replace (map (fun p0 => (f (fst p0), snd p0)) (nt_agents N))
         with (map (fun p0 => (ni_map H (fst p0), snd p0)) (nt_agents N)).
      { exact (ni_agents H). }
      apply map_congr.
      intros p0 Hp0. simpl.
      f_equal. symmetry. apply Hf_ne. apply Hnk.
      apply (proj2 (has_agent_In lam_agent N (fst p0))).
      apply (In_map fst (nt_agents N) p0). exact Hp0.
  - intros a1 a2 Ha1 Ha2 Heq.
    destruct (Nat.eqb a1 k) eqn:Hb1; destruct (Nat.eqb a2 k) eqn:Hb2.
    + apply (proj1 (Nat.eqb_eq a1 k)) in Hb1.
      apply (proj1 (Nat.eqb_eq a2 k)) in Hb2.
      rewrite Hb1, Hb2. reflexivity.
    + exfalso.
      apply (proj1 (Nat.eqb_eq a1 k)) in Hb1. subst a1.
      apply (proj1 (Nat.eqb_neq a2 k)) in Hb2.
      rewrite Hf_k in Heq.
      rewrite (Hf_ne a2 Hb2) in Heq.
      apply HfreshN'. rewrite Heq.
      apply (net_iso_agent_fwd lam_agent lam_arity N N' H a2).
      exact (add_agent_pres_has_agent_inv N k a2 Ha2 Hb2).
    + exfalso.
      apply (proj1 (Nat.eqb_neq a1 k)) in Hb1.
      apply (proj1 (Nat.eqb_eq a2 k)) in Hb2. subst a2.
      rewrite (Hf_ne a1 Hb1) in Heq.
      rewrite Hf_k in Heq.
      apply HfreshN'. rewrite <- Heq.
      apply (net_iso_agent_fwd lam_agent lam_arity N N' H a1).
      exact (add_agent_pres_has_agent_inv N k a1 Ha1 Hb1).
    + apply (ni_inj H).
      * exact (add_agent_pres_has_agent_inv N k a1 Ha1 (proj1 (Nat.eqb_neq a1 k) Hb1)).
      * exact (add_agent_pres_has_agent_inv N k a2 Ha2 (proj1 (Nat.eqb_neq a2 k) Hb2)).
      * rewrite (Hf_ne a1 (proj1 (Nat.eqb_neq a1 k) Hb1)) in Heq.
        rewrite (Hf_ne a2 (proj1 (Nat.eqb_neq a2 k) Hb2)) in Heq.
        exact Heq.
  - unfold add_link, add_agent. simpl.
    assert (Hmap : map (fun l : nat * nat * (nat * nat) => mk_link (f (fst (fst l)), snd (fst l)) (f (fst (snd l)), snd (snd l))) (nt_links N)
                   = map (fun l : nat * nat * (nat * nat) => mk_link (ni_map H (fst (fst l)), snd (fst l)) (ni_map H (fst (snd l)), snd (snd l))) (nt_links N)).
    { apply map_congr.
      intros l Hl.
      destruct l as [[a q] [b r0]]. simpl.
      assert (Hag : has_agent lam_agent N a /\ has_agent lam_agent N b).
      { apply (wf_link_agents lam_agent lam_arity N Hwf a b q r0 Hl). }
      f_equal.
      + f_equal. assert (E := Hf_ne a (Hnk a (proj1 Hag))). congruence.
      + f_equal. assert (E := Hf_ne b (Hnk b (proj2 Hag))). congruence. }
    rewrite Hmap.
    apply Permutation_cons.
    + { destruct (PortRefOrder.leb (k, 1) (x, p)) eqn:El.
        - unfold mk_link at 2 3 4 5. rewrite El. cbn [fst snd]. rewrite Hf_k, (Hf_ne x Hxk). reflexivity.
        - unfold mk_link at 2 3 4 5. rewrite El. cbn [fst snd]. rewrite Hf_k, (Hf_ne x Hxk). apply mk_link_comm. }
    + exact (ni_links H).
Qed.

(** The wire-case data for [step_star_frame]: the frame endpoint lies at
    wire position [j1] or [j2] of connection [c]; the partner boundary
    port resolves (in [Q]) to a non-boundary far endpoint [f] distinct
    from the fired pair. Type-sorted so it can be destructed into the
    Type-sorted frame goal. *)
Definition wire_case (Q : Net lam_agent) (a b : nat) (r : Rule lam_agent)
    (i j1 j2 : nat) (c : connection lam_agent) : Type :=
  { f : port_ref &
    ((i = j1 /\ far_endpoint_in lam_agent (nt_links Q)
        (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a b j2) = Some f)
     + (i = j2 /\ far_endpoint_in lam_agent (nt_links Q)
        (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a b j1) = Some f))
    * (bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a b f = None)
    * (fst f <> a) * (fst f <> b) }.

(** Frame iteration: a framed net [add_link (add_agent N k A)
    (mk_link (k, 1) (y, p))] simulates [step_star N M] up to [net_iso],
    tracking the frame link's second endpoint. The lower-bound invariant
    [Hbound] keeps [k] fresh and below every reachable agent; [Hwire]
    supplies the wire-boundary far endpoint whenever the frame endpoint
    is at a wire boundary of the fired rule. *)
Definition step_star_frame (N M : Net lam_agent) (k y p : nat)
    (H : step_star lam_agent lam_system N M)
    (Hwf : well_formed lam_agent lam_arity N)
    (Hfree_yp : is_free lam_agent lam_arity N (y, p))
    (Hbound : forall Q, step_star lam_agent lam_system N Q ->
              forall a, has_agent lam_agent Q a -> S k <= a)
    (Hwire : forall (Q : Net lam_agent) (a b : nat) (alpha beta : lam_agent)
               (r : Rule lam_agent),
      step_star lam_agent lam_system N Q ->
      well_formed lam_agent lam_arity Q ->
      is_active_pair lam_agent lam_arity Q a b ->
      agent_label lam_agent Q a = Some alpha ->
      agent_label lam_agent Q b = Some beta ->
      sys_rules lam_system alpha beta = Some r ->
      ru_lhs r = (alpha, beta) ->
      forall (y0 p0 : nat), is_free lam_agent lam_arity Q (y0, p0) ->
      forall (i j1 j2 : nat) (c : connection lam_agent),
        bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a b (y0, p0) = Some i ->
        wire_positions lam_agent c = Some (j1, j2) ->
        conn_of_bound lam_agent (ru_conn r) i = Some c ->
        (i = j1 \/ i = j2) -> wire_case Q a b r i j1 j2 c) :
  { y' : nat & { p' : nat & is_free lam_agent lam_arity M (y', p')
      * step_star_iso lam_agent lam_system
          (add_link (add_agent N k A) (mk_link (k, 1) (y, p)))
          (add_link (add_agent M k A) (mk_link (k, 1) (y', p'))) } }.
Proof.
  revert y p Hwf Hfree_yp Hbound Hwire.
  induction H as [N | N N' M Hstep Hstar IH].
  - intros y p Hwf Hfree_yp Hbound Hwire.
    assert (Hbound_self : forall a0, has_agent lam_agent N a0 -> S k <= a0).
    { intros a0 Ha0. apply (Hbound N). exact (step_star_refl lam_agent lam_system N). exact Ha0. }
    assert (Hky : y <> k).
    { destruct Hfree_yp as [la [Hlab _]]. change (agent_of (y, p)) with y in Hlab.
      assert (Hy : has_agent lam_agent N y). { unfold has_agent. rewrite Hlab. discriminate. }
      pose proof (Hbound_self y Hy). lia. }
    exists y. exists p. split; [exact Hfree_yp|].
    refine (existT _ (add_link (add_agent N k A) (mk_link (k, 1) (y, p))) _).
    split.
    + exact (step_star_refl lam_agent lam_system (add_link (add_agent N k A) (mk_link (k, 1) (y, p)))).
    + exact (net_iso_reflexive lam_agent lam_arity _
               (framed_wf N k y p Hwf (frame_bound_fresh N k Hbound_self) Hfree_yp Hky)).
  - intros y p Hwf Hfree_yp Hbound Hwire.
    assert (Hstar1 : step_star lam_agent lam_system N N').
    { exact (step_star_step lam_agent lam_system N N' Hstep). }
    destruct Hstep as [N0 N1 a b alpha beta r Hwf0 Hap Hla Hlb Hr Hlhs Hiso].
    change (sys_arity lam_system) with lam_arity in Hwf0, Hap.
    assert (Hstep_re : step lam_agent lam_system N0 N1).
    { exact (step_intro lam_agent lam_system N0 N1 a b alpha beta r Hwf0 Hap Hla Hlb Hr Hlhs Hiso). }
    assert (Hbound_N : forall a0, has_agent lam_agent N0 a0 -> S k <= a0).
    { intros a0 Ha0. apply (Hbound N0). exact (step_star_refl lam_agent lam_system N0). exact Ha0. }
    assert (Hfresh_N : ~ has_agent lam_agent N0 k). { exact (frame_bound_fresh N0 k Hbound_N). }
    assert (Hkmax_N : k <= max_agent_id lam_agent N0).
    { exact (frame_bound_kmax_pair N0 k a b Hbound_N Hap). }
    assert (Hky : y <> k).
    { destruct Hfree_yp as [la [Hlab _]]. change (agent_of (y, p)) with y in Hlab.
      assert (Hy : has_agent lam_agent N0 y). { unfold has_agent. rewrite Hlab. discriminate. }
      pose proof (Hbound_N y Hy). lia. }
    assert (Hwf_framed : well_formed lam_agent lam_arity
                  (add_link (add_agent N0 k A) (mk_link (k, 1) (y, p)))).
    { exact (framed_wf N0 k y p Hwf0 Hfresh_N Hfree_yp Hky). }
    assert (Hsingle : { y1 : nat & { p1 : nat & is_free lam_agent lam_arity
        (raw_splice lam_agent lam_arity N0 a b r) (y1, p1)
        * step lam_agent lam_system (add_link (add_agent N0 k A) (mk_link (k, 1) (y, p)))
            (add_link (add_agent (raw_splice lam_agent lam_arity N0 a b r) k A)
              (mk_link (k, 1) (y1, p1))) } }).
    { destruct (bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a b (y, p)) as [i|] eqn:Hbp.
      - assert (Hconn : conn_valid lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r)).
        { exact (sys_valid_conn lam_agent lam_system alpha beta r Hr). }
        assert (Hi : i < lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r))).
        { exact (bound_pos_of_Some_range _ _ _ _ _ _ Hbp). }
        destruct (conn_of_bound lam_agent (ru_conn r) i) as [c|] eqn:Hcb.
        + assert (Hcin : In c (ru_conn r)). { exact (proj1 (find_some _ (ru_conn r) Hcb)). }
          assert (Hcb_true : conn_contains_bound lam_agent c i = true).
          { exact (proj2 (find_some _ (ru_conn r) Hcb)). }
          destruct (handoff_port lam_agent c) as [pr|] eqn:Hhp.
          * exact (step_frame_handoff N0 a b alpha beta r k y p Hwf0 Hap Hla Hlb Hr Hlhs
                     Hbound_N Hkmax_N Hfresh_N Hfree_yp i c pr Hbp Hcb Hhp).
          * assert (Huw : is_wire_conn lam_agent c = true).
            { exact (handoff_port_None_wire lam_agent c i Hcb_true Hhp). }
            destruct (wire_positions lam_agent c) as [[j1 j2]|] eqn:Hwp.
            -- destruct (wire_position_lt r Hconn c Hcin j1 j2 Hwp) as [Hj1 Hj2].
               assert (Hin_or : i = j1 \/ i = j2).
               { destruct c as [[i1 | p1c] [i2 | p2c]]; simpl in Hwp, Hcb_true; try discriminate Hwp.
                 injection Hwp as Hi1 Hi2. subst i1 i2.
                 apply orb_true_iff in Hcb_true. destruct Hcb_true.
                 ++ apply Nat.eqb_eq in H. left. symmetry. exact H.
                 ++ apply Nat.eqb_eq in H. right. symmetry. exact H. }
               destruct (Hwire N0 a b alpha beta r (step_star_refl lam_agent lam_system N0) Hwf0 Hap Hla Hlb Hr Hlhs y p Hfree_yp
                           i j1 j2 c Hbp Hwp Hcb Hin_or) as [f Hrest].
               destruct Hrest as [Hrest2 Hfa2].
               destruct Hrest2 as [Hrest3 Hfa1].
               destruct Hrest3 as [Hcase Hfnb].
               destruct Hcase as [[Heq Hfar] | [Heq Hfar]].
               ++ subst i. exact (step_frame_wire N0 a b alpha beta r k y p Hwf0 Hap Hla Hlb Hr Hlhs
                    Hbound_N Hkmax_N Hfresh_N Hfree_yp j1 j2 c Hcin Hwp Hj1 Hj2 Hbp f Hfar Hfnb
                    (is_free_far_endpoint_none N0 y p Hfree_yp) Hfa1 Hfa2).
               ++ subst i. exact (step_frame_wire2 N0 a b alpha beta r k y p Hwf0 Hap Hla Hlb Hr Hlhs
                    Hbound_N Hkmax_N Hfresh_N Hfree_yp j1 j2 c Hcin Hwp Hj1 Hj2 Hbp f Hfar Hfnb
                    (is_free_far_endpoint_none N0 y p Hfree_yp) Hfa1 Hfa2).
            -- exfalso. pose proof (proj1 (wire_positions_none_iff_is_wire lam_agent c) Hwp).
               rewrite Huw in H. discriminate H.
        + exfalso.
          destruct (conn_of_bound_Some lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r) Hconn i Hi)
            as [c0 [Hc0 _]]. rewrite Hc0 in Hcb. discriminate Hcb.
      - assert (Hbp_a : bound_pos_of (lam_arity alpha) (lam_arity beta) a b (y, p) = None).
        { rewrite Hlhs in Hbp. exact Hbp. }
        exact (step_frame_nonbound N0 a b alpha beta r k y p Hwf0 Hap Hla Hlb Hr Hlhs
                 Hbound_N Hkmax_N Hfresh_N Hfree_yp Hbp_a). }
    destruct Hsingle as [y1 [p1 [Hfree1 Hstep1]]].
    assert (Hrhs : well_formed lam_agent lam_arity (ru_rhs r)).
    { exact (sys_valid_wf lam_agent lam_system alpha beta r Hr). }
    assert (Hconn : conn_valid lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r)).
    { exact (sys_valid_conn lam_agent lam_system alpha beta r Hr). }
    assert (Hwf_sp : well_formed lam_agent lam_arity (raw_splice lam_agent lam_arity N0 a b r)).
    { exact (raw_splice_wf lam_agent lam_arity N0 a b r alpha beta Hla Hlb Hlhs Hwf0 Hap Hrhs Hconn). }
    assert (Hfresh_sp : ~ has_agent lam_agent (raw_splice lam_agent lam_arity N0 a b r) k).
    { exact (raw_splice_not_has_agent N0 a b r k Hkmax_N Hfresh_N). }
    assert (Hbound_N' : forall Q, step_star lam_agent lam_system N1 Q ->
                  forall a0, has_agent lam_agent Q a0 -> S k <= a0).
    { intros Q HQ a0 Ha0. apply (Hbound Q).
      exact (step_star_trans lam_agent lam_system N0 N1 Q Hstar1 HQ). exact Ha0. }
    assert (Hbound_N'_self : forall a0, has_agent lam_agent N1 a0 -> S k <= a0).
    { intros a0 Ha0. apply (Hbound_N' N1). exact (step_star_refl lam_agent lam_system N1). exact Ha0. }
    assert (Hfresh_N' : ~ has_agent lam_agent N1 k). { exact (frame_bound_fresh N1 k Hbound_N'_self). }
    assert (Hwf_N' : well_formed lam_agent lam_arity N1).
    { exact (step_pres_wf lam_agent lam_system N0 N1 Hstep_re). }
    assert (Hhas_y1 : has_agent lam_agent (raw_splice lam_agent lam_arity N0 a b r) y1).
    { destruct Hfree1 as [la [Hlab _]]. change (agent_of (y1, p1)) with y1 in Hlab.
      unfold has_agent. rewrite Hlab. discriminate. }
    assert (Hfree1' : is_free lam_agent lam_arity N1 (ni_map Hiso y1, p1)).
    { exact (proj1 (net_iso_is_free lam_agent lam_arity (raw_splice lam_agent lam_arity N0 a b r) N1 Hiso Hwf_sp y1 Hhas_y1 p1) Hfree1). }
    assert (Hkmax_N' : k <= max_agent_id lam_agent N1).
    { exact (frame_bound_kmax_free N1 k (ni_map Hiso y1) p1 Hbound_N'_self Hfree1'). }
    assert (Ha1 : has_agent lam_agent N0 a). { destruct Hap as [_ [Ha1 _]]. exact Ha1. }
    assert (Hky1 : y1 <> k).
    { pose proof (raw_splice_pres_bound N0 a b r k Hbound_N Ha1 y1 Hhas_y1). lia. }
    assert (Hiso2 : net_iso lam_agent lam_arity
        (add_link (add_agent (raw_splice lam_agent lam_arity N0 a b r) k A) (mk_link (k, 1) (y1, p1)))
        (add_link (add_agent N1 k A) (mk_link (k, 1) (ni_map Hiso y1, p1)))).
    { exact (net_iso_add_agent_add_link_frame (raw_splice lam_agent lam_arity N0 a b r) N1 k y1 p1
               Hiso Hfresh_sp Hfresh_N' Hwf_sp Hhas_y1). }
    assert (H1 : step_star_iso lam_agent lam_system
        (add_link (add_agent N0 k A) (mk_link (k, 1) (y, p)))
        (add_link (add_agent N1 k A) (mk_link (k, 1) (ni_map Hiso y1, p1)))).
    { refine (existT _ (add_link (add_agent (raw_splice lam_agent lam_arity N0 a b r) k A)
                    (mk_link (k, 1) (y1, p1))) _).
      split.
      - exact (step_star_cons lam_agent lam_system (add_link (add_agent N0 k A) (mk_link (k, 1) (y, p)))
                 (add_link (add_agent (raw_splice lam_agent lam_arity N0 a b r) k A) (mk_link (k, 1) (y1, p1)))
                 (add_link (add_agent (raw_splice lam_agent lam_arity N0 a b r) k A) (mk_link (k, 1) (y1, p1)))
                 Hstep1 (step_star_refl lam_agent lam_system _)).
      - exact Hiso2. }
    assert (Hwire_N' : forall (Q : Net lam_agent) (a0 b0 : nat) (alpha0 beta0 : lam_agent)
               (r0 : Rule lam_agent),
      step_star lam_agent lam_system N1 Q ->
      well_formed lam_agent lam_arity Q ->
      is_active_pair lam_agent lam_arity Q a0 b0 ->
      agent_label lam_agent Q a0 = Some alpha0 ->
      agent_label lam_agent Q b0 = Some beta0 ->
      sys_rules lam_system alpha0 beta0 = Some r0 ->
      ru_lhs r0 = (alpha0, beta0) ->
      forall (y0 p0 : nat), is_free lam_agent lam_arity Q (y0, p0) ->
      forall (i0 j1 j2 : nat) (c0 : connection lam_agent),
        bound_pos_of (lam_arity (fst (ru_lhs r0))) (lam_arity (snd (ru_lhs r0))) a0 b0 (y0, p0) = Some i0 ->
        wire_positions lam_agent c0 = Some (j1, j2) ->
        conn_of_bound lam_agent (ru_conn r0) i0 = Some c0 ->
        (i0 = j1 \/ i0 = j2) -> wire_case Q a0 b0 r0 i0 j1 j2 c0).
    { intros Q a0 b0 alpha0 beta0 r0 HQ HwfQ HapQ HlaQ HlbQ HrQ HlhsQ y0 p0 HfreeQ i0 j1 j2 c0 Hbp0 Hwp0 Hcb0 Hin0.
      exact (Hwire Q a0 b0 alpha0 beta0 r0 (step_star_trans lam_agent lam_system N0 N1 Q Hstar1 HQ)
               HwfQ HapQ HlaQ HlbQ HrQ HlhsQ y0 p0 HfreeQ i0 j1 j2 c0 Hbp0 Hwp0 Hcb0 Hin0). }
    destruct (IH (ni_map Hiso y1) p1 Hwf_N' Hfree1' Hbound_N' Hwire_N') as [y2 [p2 [Hfree2 H2]]].
    exists y2. exists p2. split; [exact Hfree2|].
    exact (step_star_iso_trans lam_agent lam_system _ _ _ Hwf_framed H1 H2).
Qed.

(**************************************************************************)
(** ** Join lifting (right regime) *)

Lemma has_agent_join (N1 N2 : Net lam_agent) (x : nat) :
  has_agent lam_agent (join N1 N2) x
  <-> has_agent lam_agent N1 x \/ has_agent lam_agent N2 x.
Proof.
  unfold has_agent, agent_label, join. cbn [nt_agents].
  rewrite agent_label_lookup_app.
  destruct (agent_label_lookup lam_agent x (nt_agents N1)) eqn:El.
  - split.
    + intros _. left. discriminate.
    + intros [H|H]; [exact H | discriminate].
  - split.
    + intro H. right. exact H.
    + intros [H|H]; [exfalso; exact (H eq_refl) | exact H].
Qed.

Lemma agent_label_join_notin (N1 N2 : Net lam_agent) (x : nat)
    (Hx1 : ~ has_agent lam_agent N1 x) :
  agent_label lam_agent (join N1 N2) x = agent_label lam_agent N2 x.
Proof.
  unfold agent_label, join. cbn [nt_agents]. rewrite agent_label_lookup_app.
  destruct (agent_label_lookup lam_agent x (nt_agents N1)) eqn:El; [|reflexivity].
  exfalso. apply Hx1. unfold has_agent, agent_label. congruence.
Qed.

Lemma agent_label_join_in_left (N1 N2 : Net lam_agent) (x : nat)
    (Hx1 : has_agent lam_agent N1 x) :
  agent_label lam_agent (join N1 N2) x = agent_label lam_agent N1 x.
Proof.
  unfold agent_label, join. cbn [nt_agents]. rewrite agent_label_lookup_app.
  destruct (agent_label_lookup lam_agent x (nt_agents N1)) eqn:El; [reflexivity|].
  exfalso. apply Hx1. unfold has_agent, agent_label. congruence.
Qed.

Lemma list_max_app_aux (l1 l2 : list nat) :
  list_max (l1 ++ l2) = Nat.max (list_max l1) (list_max l2).
Proof. induction l1 as [|a l1 IH]; simpl; [lia | rewrite IH; lia]. Qed.

Lemma max_agent_id_join_right (N1 N2 : Net lam_agent)
    (Hmax : max_agent_id lam_agent N1 <= max_agent_id lam_agent N2) :
  max_agent_id lam_agent (join N1 N2) = max_agent_id lam_agent N2.
Proof.
  unfold max_agent_id, join. cbn [nt_agents]. rewrite map_app, list_max_app_aux.
  unfold max_agent_id in Hmax.
  apply Nat.max_r. exact Hmax.
Qed.

Lemma well_formed_join (N1 N2 : Net lam_agent)
    (Hwf1 : well_formed lam_agent lam_arity N1)
    (Hwf2 : well_formed lam_agent lam_arity N2)
    (Hdisj : forall x, has_agent lam_agent N1 x -> ~ has_agent lam_agent N2 x) :
  well_formed lam_agent lam_arity (join N1 N2).
Proof.
  refine (mkWellFormed lam_agent lam_arity (join N1 N2) _ _ _ _ _).
  - unfold join. cbn [nt_agents]. rewrite map_app.
    apply NoDup_app.
    + exact (wf_ids Hwf1).
    + exact (wf_ids Hwf2).
    + intros x Hx1 Hx2.
      apply (proj2 (has_agent_In lam_agent N1 x)) in Hx1.
      apply (proj2 (has_agent_In lam_agent N2 x)) in Hx2.
      exact (Hdisj x Hx1 Hx2).
  - intros a b p q Hl. unfold join in Hl. cbn [nt_links] in Hl.
    apply in_app_iff in Hl. destruct Hl as [Hl|Hl].
    + destruct (wf_links Hwf1 a b p q Hl) as [Ha [Hb Hrng]].
      split; [apply (proj2 (has_agent_join N1 N2 a)); left; exact Ha |].
      split; [apply (proj2 (has_agent_join N1 N2 b)); left; exact Hb |].
      intros la lb Hla Hlb.
      rewrite (agent_label_join_in_left N1 N2 a Ha) in Hla.
      rewrite (agent_label_join_in_left N1 N2 b Hb) in Hlb.
      exact (Hrng la lb Hla Hlb).
    + destruct (wf_links Hwf2 a b p q Hl) as [Ha [Hb Hrng]].
      assert (Hna : ~ has_agent lam_agent N1 a).
      { intro Hx. apply (Hdisj a Hx). exact Ha. }
      assert (Hnb : ~ has_agent lam_agent N1 b).
      { intro Hx. apply (Hdisj b Hx). exact Hb. }
      split; [apply (proj2 (has_agent_join N1 N2 a)); right; exact Ha |].
      split; [apply (proj2 (has_agent_join N1 N2 b)); right; exact Hb |].
      intros la lb Hla Hlb.
      rewrite (agent_label_join_notin N1 N2 a Hna) in Hla.
      rewrite (agent_label_join_notin N1 N2 b Hnb) in Hlb.
      exact (Hrng la lb Hla Hlb).
  - intros pr l1 l2 Hl1 Hl2 Hne. unfold join in Hl1, Hl2. cbn [nt_links] in Hl1, Hl2.
    apply in_app_iff in Hl1. apply in_app_iff in Hl2.
    destruct Hl1 as [Hl1|Hl1]; destruct Hl2 as [Hl2|Hl2].
    + exact (wf_ports Hwf1 pr l1 l2 Hl1 Hl2 Hne).
    + intros [He1 He2]. destruct l1 as [[x1 u1] [y1 v1]]. simpl in He1.
      destruct He1 as [He1|He1]; subst pr.
      * destruct (wf_link_agents lam_agent lam_arity N1 Hwf1 x1 y1 u1 v1 Hl1) as [Hx _].
        destruct l2 as [[x2 u2] [y2 v2]]. simpl in He2.
        destruct He2 as [He2|He2].
        -- injection He2 as Hx2 _. subst x2.
           destruct (wf_link_agents lam_agent lam_arity N2 Hwf2 x1 y2 u2 v2 Hl2) as [Hx2 _].
           exact (Hdisj x1 Hx Hx2).
        -- injection He2 as Hy2 _. subst y2.
           destruct (wf_link_agents lam_agent lam_arity N2 Hwf2 x2 x1 u2 v2 Hl2) as [_ Hx2].
           exact (Hdisj x1 Hx Hx2).
      * destruct (wf_link_agents lam_agent lam_arity N1 Hwf1 x1 y1 u1 v1 Hl1) as [_ Hy].
        destruct l2 as [[x2 u2] [y2 v2]]. simpl in He2.
        destruct He2 as [He2|He2].
        -- injection He2 as Hx2 _. subst x2.
           destruct (wf_link_agents lam_agent lam_arity N2 Hwf2 y1 y2 u2 v2 Hl2) as [Hx2 _].
           exact (Hdisj y1 Hy Hx2).
        -- injection He2 as Hy2 _. subst y2.
           destruct (wf_link_agents lam_agent lam_arity N2 Hwf2 x2 y1 u2 v2 Hl2) as [_ Hx2].
           exact (Hdisj y1 Hy Hx2).
    + intros [He1 He2]. destruct l1 as [[x1 u1] [y1 v1]]. simpl in He1.
      destruct He1 as [He1|He1]; subst pr.
      * destruct (wf_link_agents lam_agent lam_arity N2 Hwf2 x1 y1 u1 v1 Hl1) as [Hx _].
        destruct l2 as [[x2 u2] [y2 v2]]. simpl in He2.
        destruct He2 as [He2|He2].
        -- injection He2 as Hx2 _. subst x2.
           destruct (wf_link_agents lam_agent lam_arity N1 Hwf1 x1 y2 u2 v2 Hl2) as [Hx2 _].
           exact (Hdisj x1 Hx2 Hx).
        -- injection He2 as Hy2 _. subst y2.
           destruct (wf_link_agents lam_agent lam_arity N1 Hwf1 x2 x1 u2 v2 Hl2) as [_ Hx2].
           exact (Hdisj x1 Hx2 Hx).
      * destruct (wf_link_agents lam_agent lam_arity N2 Hwf2 x1 y1 u1 v1 Hl1) as [_ Hy].
        destruct l2 as [[x2 u2] [y2 v2]]. simpl in He2.
        destruct He2 as [He2|He2].
        -- injection He2 as Hx2 _. subst x2.
           destruct (wf_link_agents lam_agent lam_arity N1 Hwf1 y1 y2 u2 v2 Hl2) as [Hx2 _].
           exact (Hdisj y1 Hx2 Hy).
        -- injection He2 as Hy2 _. subst y2.
           destruct (wf_link_agents lam_agent lam_arity N1 Hwf1 x2 y1 u2 v2 Hl2) as [_ Hx2].
           exact (Hdisj y1 Hx2 Hy).
    + exact (wf_ports Hwf2 pr l1 l2 Hl1 Hl2 Hne).
  - intros l Hl. unfold join in Hl. cbn [nt_links] in Hl.
    apply in_app_iff in Hl. destruct Hl as [Hl|Hl];
    [exact (wf_canonical Hwf1 l Hl) | exact (wf_canonical Hwf2 l Hl)].
  - intros l Hl. unfold join in Hl. cbn [nt_links] in Hl.
    apply in_app_iff in Hl. destruct Hl as [Hl|Hl];
    [exact (wf_ends Hwf1 l Hl) | exact (wf_ends Hwf2 l Hl)].
Qed.

Lemma map_fst_snd_id (l : list (nat * lam_agent)) :
  map (fun p => (fst p, snd p)) l = l.
Proof. induction l as [|x l IH]; simpl; [reflexivity|]. destruct x. simpl. rewrite IH. reflexivity. Qed.

Lemma map_mk_link_id (l : list (port_ref * port_ref))
    (Hcan : forall x, In x l -> x = mk_link (fst x) (snd x)) :
  map (fun l0 => mk_link (fst (fst l0), snd (fst l0)) (fst (snd l0), snd (snd l0))) l = l.
Proof.
  induction l as [|x l IH]; simpl; [reflexivity|].
  destruct x as [[a1 p1] [a2 p2]]; simpl.
  rewrite (Hcan _ (or_introl eq_refl)).
  rewrite IH; [reflexivity|]. intros y Hy. apply Hcan. right. exact Hy.
Qed.

Definition in_N1 (N1 : Net lam_agent) (x : nat) : bool :=
  match agent_label_lookup lam_agent x (nt_agents N1) with
  | Some _ => true
  | None => false
  end.

Definition join_left_map (N1 N2 N2' : Net lam_agent)
    (H : net_iso lam_agent lam_arity N2 N2') (x : nat) : nat :=
  if in_N1 N1 x then x else ni_map H x.

Lemma in_N1_true (N1 : Net lam_agent) (x : nat)
    (Hx : has_agent lam_agent N1 x) : in_N1 N1 x = true.
Proof.
  unfold in_N1.
  destruct (agent_label_lookup lam_agent x (nt_agents N1)) eqn:E; [reflexivity|].
  exfalso. unfold has_agent, agent_label in Hx. rewrite E in Hx. exact (Hx eq_refl).
Qed.

Lemma in_N1_false (N1 : Net lam_agent) (x : nat)
    (Hx : ~ has_agent lam_agent N1 x) : in_N1 N1 x = false.
Proof.
  unfold in_N1.
  destruct (agent_label_lookup lam_agent x (nt_agents N1)) eqn:E; [|reflexivity].
  exfalso. apply Hx. unfold has_agent, agent_label. rewrite E. discriminate.
Qed.

Lemma join_left_map_id (N1 N2 N2' : Net lam_agent)
    (H : net_iso lam_agent lam_arity N2 N2') (x : nat)
    (Hx : has_agent lam_agent N1 x) :
  join_left_map N1 N2 N2' H x = x.
Proof. unfold join_left_map. rewrite (in_N1_true N1 x Hx). reflexivity. Qed.

Lemma join_left_map_ni (N1 N2 N2' : Net lam_agent)
    (H : net_iso lam_agent lam_arity N2 N2') (x : nat)
    (Hx : ~ has_agent lam_agent N1 x) :
  join_left_map N1 N2 N2' H x = ni_map H x.
Proof. unfold join_left_map. rewrite (in_N1_false N1 x Hx). reflexivity. Qed.

Lemma net_iso_join_left (N1 N2 N2' : Net lam_agent)
    (Hwf1 : well_formed lam_agent lam_arity N1)
    (Hwf2 : well_formed lam_agent lam_arity N2)
    (Hdisj : forall x, has_agent lam_agent N1 x -> ~ has_agent lam_agent N2 x)
    (Hdisj2 : forall x, has_agent lam_agent N1 x -> ~ has_agent lam_agent N2' x)
    (H : net_iso lam_agent lam_arity N2 N2') :
  net_iso lam_agent lam_arity (join N1 N2) (join N1 N2').
Proof.
  refine (mkNetIso (join_left_map N1 N2 N2' H) _ _ _).
  - unfold join. cbn [nt_agents]. rewrite map_app.
    assert (E1 : map (fun p => (join_left_map N1 N2 N2' H (fst p), snd p)) (nt_agents N1)
                  = nt_agents N1).
    { rewrite <- (map_fst_snd_id (nt_agents N1)) at 2. apply map_ext_in.
      intros [a la] Hp. simpl.
      rewrite (join_left_map_id N1 N2 N2' H a). reflexivity.
      apply (proj2 (has_agent_In lam_agent N1 a)).
      exact (in_map fst _ _ Hp). }
    assert (E2 : map (fun p => (join_left_map N1 N2 N2' H (fst p), snd p)) (nt_agents N2)
                  = map (fun p => (ni_map H (fst p), snd p)) (nt_agents N2)).
    { apply map_ext_in. intros [a la] Hp. simpl.
      rewrite (join_left_map_ni N1 N2 N2' H a). reflexivity.
      intro Hx. apply (Hdisj a Hx).
      apply (proj2 (has_agent_In lam_agent N2 a)). exact (in_map fst _ _ Hp). }
    rewrite E1, E2. apply Permutation_app.
    + apply Permutation_refl.
    + exact (ni_agents H).
  - intros a1 a2 Ha1 Ha2 Heq.
    apply (proj1 (has_agent_join N1 N2 a1)) in Ha1.
    apply (proj1 (has_agent_join N1 N2 a2)) in Ha2.
    destruct Ha1 as [Ha1|Ha1]; destruct Ha2 as [Ha2|Ha2].
    + rewrite (join_left_map_id N1 N2 N2' H a1 Ha1) in Heq.
      rewrite (join_left_map_id N1 N2 N2' H a2 Ha2) in Heq. exact Heq.
    + rewrite (join_left_map_id N1 N2 N2' H a1 Ha1) in Heq.
      rewrite (join_left_map_ni N1 N2 N2' H a2) in Heq; [|].
      { exfalso. apply (Hdisj2 a1 Ha1).
        rewrite Heq. apply (net_iso_agent_fwd lam_agent lam_arity N2 N2' H a2 Ha2). }
      intro Hx. apply (Hdisj a2 Hx). exact Ha2.
    + rewrite (join_left_map_ni N1 N2 N2' H a1) in Heq; [|].
      { rewrite (join_left_map_id N1 N2 N2' H a2 Ha2) in Heq.
        exfalso. apply (Hdisj2 a2 Ha2).
        rewrite <- Heq. apply (net_iso_agent_fwd lam_agent lam_arity N2 N2' H a1 Ha1). }
      intro Hx. apply (Hdisj a1 Hx). exact Ha1.
    + rewrite (join_left_map_ni N1 N2 N2' H a1) in Heq; [|intro Hx; apply (Hdisj a1 Hx); exact Ha1].
      rewrite (join_left_map_ni N1 N2 N2' H a2) in Heq; [|intro Hx; apply (Hdisj a2 Hx); exact Ha2].
      exact (ni_inj H _ _ Ha1 Ha2 Heq).
  - unfold join. cbn [nt_links]. rewrite map_app.
    assert (E1 : map (fun l0 => mk_link (join_left_map N1 N2 N2' H (fst (fst l0)), snd (fst l0))
                            (join_left_map N1 N2 N2' H (fst (snd l0)), snd (snd l0))) (nt_links N1)
                  = nt_links N1).
    { rewrite <- (map_mk_link_id (nt_links N1) (wf_canonical Hwf1)) at 2.
      apply map_ext_in. intros [[a1 p1] [a2 p2]] Hl. simpl.
      destruct (wf_link_agents lam_agent lam_arity N1 Hwf1 a1 a2 p1 p2 Hl) as [Ha1 Ha2].
      rewrite (join_left_map_id N1 N2 N2' H a1 Ha1).
      rewrite (join_left_map_id N1 N2 N2' H a2 Ha2). reflexivity. }
    assert (E2 : map (fun l0 => mk_link (join_left_map N1 N2 N2' H (fst (fst l0)), snd (fst l0))
                            (join_left_map N1 N2 N2' H (fst (snd l0)), snd (snd l0))) (nt_links N2)
                  = map (fun l0 => mk_link (ni_map H (fst (fst l0)), snd (fst l0))
                                   (ni_map H (fst (snd l0)), snd (snd l0))) (nt_links N2)).
    { apply map_ext_in. intros [[a1 p1] [a2 p2]] Hl. simpl.
      destruct (wf_link_agents lam_agent lam_arity N2 Hwf2 a1 a2 p1 p2 Hl) as [Ha1 Ha2].
      rewrite (join_left_map_ni N1 N2 N2' H a1); [|intro Hx; apply (Hdisj a1 Hx); exact Ha1].
      rewrite (join_left_map_ni N1 N2 N2' H a2); [|intro Hx; apply (Hdisj a2 Hx); exact Ha2].
      reflexivity. }
    setoid_rewrite E1. setoid_rewrite E2. apply Permutation_app.
    + apply Permutation_refl.
    + exact (ni_links H).
Qed.

Lemma fresh_id_join_right (N1 N2 : Net lam_agent) (a : nat)
    (Hmax : max_agent_id lam_agent N1 <= max_agent_id lam_agent N2) :
  fresh_id lam_agent (join N1 N2) a = fresh_id lam_agent N2 a.
Proof. unfold fresh_id. rewrite max_agent_id_join_right by exact Hmax. reflexivity. Qed.

Lemma freshen_pr_join_right (N1 N2 : Net lam_agent) (pr : port_ref)
    (Hmax : max_agent_id lam_agent N1 <= max_agent_id lam_agent N2) :
  freshen_pr lam_agent (join N1 N2) pr = freshen_pr lam_agent N2 pr.
Proof. unfold freshen_pr. rewrite fresh_id_join_right by exact Hmax. reflexivity. Qed.

Lemma far_endpoint_in_app (A : Type) (l1 l2 : list (port_ref * port_ref)) (e : port_ref) :
  far_endpoint_in A (l1 ++ l2) e
  = match far_endpoint_in A l1 e with Some v => Some v | None => far_endpoint_in A l2 e end.
Proof.
  induction l1 as [|l l1 IH]; simpl; [reflexivity|].
  destruct (link_end_b l e) eqn:El.
  - destruct l as [f1 f2]. simpl. destruct (port_ref_eqb f1 e); reflexivity.
  - simpl. rewrite IH. destruct (far_endpoint_in A l1 e); reflexivity.
Qed.

Lemma far_endpoint_in_None_of_notin (A : Type) (links : list (port_ref * port_ref))
    (x p : nat)
    (Hnotin : forall l, In l links -> fst (fst l) <> x /\ fst (snd l) <> x) :
  far_endpoint_in A links (x, p) = None.
Proof.
  induction links as [|l links IH]; simpl; [reflexivity|].
  destruct (link_end_b l (x, p)) eqn:El; [|apply IH; intros l' Hl'; apply Hnotin; right; exact Hl'].
  exfalso. destruct l as [[x1 u1] [y1 v1]]. simpl in El.
  apply orb_true_iff in El. destruct El as [El|El];
  apply andb_true_iff in El; destruct El as [El1 _]; apply Nat.eqb_eq in El1; subst x;
  [exact (proj1 (Hnotin _ (or_introl eq_refl)) eq_refl)
  | exact (proj2 (Hnotin _ (or_introl eq_refl)) eq_refl)].
Qed.

Lemma far_endpoint_in_join_right (N1 N2 : Net lam_agent) (x p : nat)
    (Hwf1 : well_formed lam_agent lam_arity N1) (Hx1 : ~ has_agent lam_agent N1 x) :
  far_endpoint_in lam_agent (nt_links N1 ++ nt_links N2) (x, p)
  = far_endpoint_in lam_agent (nt_links N2) (x, p).
Proof.
  rewrite far_endpoint_in_app.
  destruct (far_endpoint_in lam_agent (nt_links N1) (x, p)) eqn:E; [|reflexivity].
  exfalso. rewrite (far_endpoint_in_None_of_notin lam_agent (nt_links N1) x p) in E; [discriminate E|].
  intros l Hl. destruct l as [[x1 u1] [y1 v1]]. simpl.
  destruct (wf_link_agents lam_agent lam_arity N1 Hwf1 x1 y1 u1 v1 Hl) as [Ha1 Ha2].
  split; intro Hc; subst x; [apply Hx1; exact Ha1 | apply Hx1; exact Ha2].
Qed.

Lemma far_endpoint_join_right (N1 N2 : Net lam_agent) (x p : nat)
    (Hwf1 : well_formed lam_agent lam_arity N1) (Hx1 : ~ has_agent lam_agent N1 x) :
  far_endpoint lam_agent (join N1 N2) (x, p) = far_endpoint lam_agent N2 (x, p).
Proof.
  unfold far_endpoint, join. cbn [nt_links].
  exact (far_endpoint_in_join_right N1 N2 x p Hwf1 Hx1).
Qed.

Lemma wire_partner_of_fst (N : Net lam_agent) (a1 a2 : nat) (r : Rule lam_agent)
    (e e' : port_ref)
    (H : wire_partner_of lam_agent lam_arity a1 a2 r e = Some e') :
  fst e' = a1 \/ fst e' = a2.
Proof.
  unfold wire_partner_of in H.
  destruct (bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 e) as [i|]; [|discriminate H].
  destruct (conn_of_bound lam_agent (ru_conn r) i) as [c|]; [|discriminate H].
  destruct (wire_positions lam_agent c) as [[j k]|]; [|discriminate H].
  destruct (port_ref_eqb e (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 j)) eqn:Ep.
  - injection H as H'. subst e'. unfold bound_port_of_pos.
    destruct (Nat.ltb k (lam_arity (fst (ru_lhs r)))); [left; reflexivity | right; reflexivity].
  - injection H as H'. subst e'. unfold bound_port_of_pos.
    destruct (Nat.ltb j (lam_arity (fst (ru_lhs r)))); [left; reflexivity | right; reflexivity].
Qed.

Lemma resolve_wire_endpoint_ho_join (N1 N2 : Net lam_agent) (a1 a2 : nat) (r : Rule lam_agent)
    (Hmax : max_agent_id lam_agent N1 <= max_agent_id lam_agent N2)
    (Hwf1 : well_formed lam_agent lam_arity N1)
    (Ha1 : ~ has_agent lam_agent N1 a1) (Ha2 : ~ has_agent lam_agent N1 a2) :
  forall n (b : port_ref), fst b = a1 \/ fst b = a2 ->
  resolve_wire_endpoint_ho lam_agent lam_arity (join N1 N2) a1 a2 r n b
  = resolve_wire_endpoint_ho lam_agent lam_arity N2 a1 a2 r n b.
Proof.
  intros n. induction n as [|n' IH]; intros b Hb.
  - reflexivity.
  - simpl.
    change (match far_endpoint_in lam_agent (nt_links N1 ++ nt_links N2) b with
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
                        | Some pr => Some (freshen_pr lam_agent (join N1 N2) pr)
                        end
                    end
                end
            | Some e' => resolve_wire_endpoint_ho lam_agent lam_arity (join N1 N2) a1 a2 r n' e'
            end
          else Some e
      end =
      match far_endpoint_in lam_agent (nt_links N2) b with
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
                        | Some pr => Some (freshen_pr lam_agent N2 pr)
                        end
                    end
                end
            | Some e' => resolve_wire_endpoint_ho lam_agent lam_arity N2 a1 a2 r n' e'
            end
          else Some e
      end).
    destruct b as [x p]. simpl in Hb.
    rewrite (far_endpoint_in_join_right N1 N2 x p Hwf1).
    { destruct (far_endpoint_in lam_agent (nt_links N2) (x, p)) as [e|]; [|reflexivity].
      destruct (is_bound_port (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 e) eqn:Eb; [|reflexivity].
      destruct (wire_partner_of lam_agent lam_arity a1 a2 r e) as [e'|] eqn:Ewp.
      - apply IH. exact (wire_partner_of_fst N2 a1 a2 r e e' Ewp).
      - destruct (bound_pos_of (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 e) as [i|]; [|reflexivity].
        destruct (conn_of_bound lam_agent (ru_conn r) i) as [c|]; [|reflexivity].
        destruct (handoff_port lam_agent c) as [pr|]; [|reflexivity].
        rewrite (freshen_pr_join_right N1 N2 pr Hmax). reflexivity. }
    intro Hx. destruct Hb as [Hb|Hb]; subst x; [exact (Ha1 Hx) | exact (Ha2 Hx)].
Qed.

Lemma wire_link_join_right (N1 N2 : Net lam_agent) (a1 a2 : nat) (r : Rule lam_agent)
    (Hmax : max_agent_id lam_agent N1 <= max_agent_id lam_agent N2)
    (Hwf1 : well_formed lam_agent lam_arity N1)
    (Ha1 : ~ has_agent lam_agent N1 a1) (Ha2 : ~ has_agent lam_agent N1 a2)
    (c : connection lam_agent) :
  wire_link lam_agent lam_arity (join N1 N2) a1 a2 r c
  = wire_link lam_agent lam_arity N2 a1 a2 r c.
Proof.
  unfold wire_link. destruct (wire_positions lam_agent c) as [[i j]|]; [|reflexivity].
  simpl.
  rewrite (resolve_wire_endpoint_ho_join N1 N2 a1 a2 r Hmax Hwf1 Ha1 Ha2 (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r))) (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 i)).
  { rewrite (resolve_wire_endpoint_ho_join N1 N2 a1 a2 r Hmax Hwf1 Ha1 Ha2 (lam_arity (fst (ru_lhs r)) + lam_arity (snd (ru_lhs r))) (bound_port_of_pos (lam_arity (fst (ru_lhs r))) (lam_arity (snd (ru_lhs r))) a1 a2 j)).
    { reflexivity. }
    unfold bound_port_of_pos. destruct (Nat.ltb j (lam_arity (fst (ru_lhs r)))); [left; reflexivity | right; reflexivity]. }
  unfold bound_port_of_pos. destruct (Nat.ltb i (lam_arity (fst (ru_lhs r)))); [left; reflexivity | right; reflexivity].
Qed.

Lemma wire_links_flat_map_join (N1 N2 : Net lam_agent) (a1 a2 : nat) (r : Rule lam_agent)
    (Hmax : max_agent_id lam_agent N1 <= max_agent_id lam_agent N2)
    (Hwf1 : well_formed lam_agent lam_arity N1)
    (Ha1 : ~ has_agent lam_agent N1 a1) (Ha2 : ~ has_agent lam_agent N1 a2)
    (l : list (connection lam_agent)) :
  flat_map (fun c => match wire_link lam_agent lam_arity (join N1 N2) a1 a2 r c with | None => nil | Some x => x :: nil end) l
  = flat_map (fun c => match wire_link lam_agent lam_arity N2 a1 a2 r c with | None => nil | Some x => x :: nil end) l.
Proof.
  induction l as [|c l IH]; simpl; [reflexivity|].
  rewrite (wire_link_join_right N1 N2 a1 a2 r Hmax Hwf1 Ha1 Ha2 c). rewrite IH. reflexivity.
Qed.

Lemma wire_links_join_right (N1 N2 : Net lam_agent) (a1 a2 : nat) (r : Rule lam_agent)
    (Hmax : max_agent_id lam_agent N1 <= max_agent_id lam_agent N2)
    (Hwf1 : well_formed lam_agent lam_arity N1)
    (Ha1 : ~ has_agent lam_agent N1 a1) (Ha2 : ~ has_agent lam_agent N1 a2) :
  wire_links lam_agent lam_arity (join N1 N2) a1 a2 r
  = wire_links lam_agent lam_arity N2 a1 a2 r.
Proof. unfold wire_links. rewrite wire_links_flat_map_join by assumption. reflexivity. Qed.

Lemma rewire_at_bound_join_right (N1 N2 : Net lam_agent) (r : Rule lam_agent) (i : nat) (e : port_ref)
    (Hmax : max_agent_id lam_agent N1 <= max_agent_id lam_agent N2) :
  rewire_at_bound lam_agent lam_arity (join N1 N2) r i e = rewire_at_bound lam_agent lam_arity N2 r i e.
Proof.
  unfold rewire_at_bound. destruct (conn_of_bound lam_agent (ru_conn r) i) as [c|]; [|reflexivity].
  destruct (handoff_port lam_agent c) as [pr|]; [|reflexivity].
  rewrite freshen_pr_join_right by exact Hmax. reflexivity.
Qed.

Lemma rewire_endpoint_join_right (N1 N2 : Net lam_agent) (a1 a2 : nat) (r : Rule lam_agent)
    (Hmax : max_agent_id lam_agent N1 <= max_agent_id lam_agent N2) (e : port_ref) :
  rewire_endpoint lam_agent lam_arity (join N1 N2) a1 a2 r e
  = rewire_endpoint lam_agent lam_arity N2 a1 a2 r e.
Proof.
  destruct e as [x p]. unfold rewire_endpoint.
  destruct (Nat.eqb x a1) eqn:Ex1.
  - destruct (Nat.leb 1 p && Nat.leb p (lam_arity (fst (ru_lhs r)))) eqn:Er.
    + apply rewire_at_bound_join_right. exact Hmax.
    + reflexivity.
  - destruct (Nat.eqb x a2) eqn:Ex2.
    + destruct (Nat.leb 1 p && Nat.leb p (lam_arity (snd (ru_lhs r)))) eqn:Er.
      * apply rewire_at_bound_join_right. exact Hmax.
      * reflexivity.
    + reflexivity.
Qed.

Lemma rewire_link_join_right (N1 N2 : Net lam_agent) (a1 a2 : nat) (r : Rule lam_agent)
    (Hmax : max_agent_id lam_agent N1 <= max_agent_id lam_agent N2) (l : port_ref * port_ref) :
  rewire_link lam_agent lam_arity (join N1 N2) a1 a2 r l
  = rewire_link lam_agent lam_arity N2 a1 a2 r l.
Proof.
  unfold rewire_link. rewrite !rewire_endpoint_join_right by exact Hmax. reflexivity.
Qed.

Lemma rewire_endpoint_join_id (N1 N2 : Net lam_agent) (a1 a2 : nat) (r : Rule lam_agent)
    (e : port_ref) (Hx1 : fst e <> a1) (Hx2 : fst e <> a2) :
  rewire_endpoint lam_agent lam_arity (join N1 N2) a1 a2 r e = e.
Proof.
  destruct e as [x p]. simpl in Hx1, Hx2. unfold rewire_endpoint.
  destruct (Nat.eqb x a1) eqn:Ex1; [|].
  - apply Nat.eqb_eq in Ex1. exfalso. apply Hx1. exact Ex1.
  - destruct (Nat.eqb x a2) eqn:Ex2; [|reflexivity].
    apply Nat.eqb_eq in Ex2. exfalso. apply Hx2. exact Ex2.
Qed.

Lemma filter_notin_id (A : Type) (f : A -> bool) (l : list A)
    (H : forall x, In x l -> f x = true) : filter f l = l.
Proof.
  induction l as [|x l IH]; simpl; [reflexivity|].
  rewrite (H x (or_introl eq_refl)). rewrite IH; [reflexivity|]. intros y Hy. apply H. right. exact Hy.
Qed.

Lemma splice_agents_join_right (N1 N2 : Net lam_agent) (a1 a2 : nat) (r : Rule lam_agent)
    (Hmax : max_agent_id lam_agent N1 <= max_agent_id lam_agent N2)
    (Ha1 : ~ has_agent lam_agent N1 a1) (Ha2 : ~ has_agent lam_agent N1 a2) :
  splice_agents lam_agent (join N1 N2) a1 a2 r
  = nt_agents N1 ++ splice_agents lam_agent N2 a1 a2 r.
Proof.
  unfold splice_agents, join. cbn [nt_agents]. rewrite filter_app.
  rewrite (filter_notin_id _ _ (nt_agents N1)).
  { fold (join N1 N2).
    assert (E : map (fun p => (fresh_id lam_agent (join N1 N2) (fst p), snd p)) (nt_agents (ru_rhs r))
                  = map (fun p => (fresh_id lam_agent N2 (fst p), snd p)) (nt_agents (ru_rhs r))).
    { apply map_ext. intro p. rewrite fresh_id_join_right by exact Hmax. reflexivity. }
    rewrite E. rewrite app_assoc. reflexivity. }
  intros p Hp. destruct p as [x la]. simpl.
  destruct (Nat.eqb x a1) eqn:Ex1; [|].
  - apply Nat.eqb_eq in Ex1. subst x. exfalso. apply Ha1.
    apply (proj2 (has_agent_In lam_agent N1 a1)). apply (in_map fst (nt_agents N1) (a1, la)). exact Hp.
  - destruct (Nat.eqb x a2) eqn:Ex2; [|reflexivity].
    apply Nat.eqb_eq in Ex2. subst x. exfalso. apply Ha2.
    apply (proj2 (has_agent_In lam_agent N1 a2)). apply (in_map fst (nt_agents N1) (a2, la)). exact Hp.
Qed.

Lemma splice_links_join_right (N1 N2 : Net lam_agent) (a1 a2 : nat) (r : Rule lam_agent)
    (Hmax : max_agent_id lam_agent N1 <= max_agent_id lam_agent N2)
    (Hwf1 : well_formed lam_agent lam_arity N1)
    (Ha1 : ~ has_agent lam_agent N1 a1) (Ha2 : ~ has_agent lam_agent N1 a2) :
  splice_links lam_agent lam_arity (join N1 N2) a1 a2 r
  = nt_links N1 ++ splice_links lam_agent lam_arity N2 a1 a2 r.
Proof.
  unfold splice_links, join. cbn [nt_links]. rewrite filter_app. rewrite map_app. fold (join N1 N2).
  assert (E1 : filter (fun l => negb (is_main_main_link a1 a2 l)
                          && negb (link_incident_wire_bound lam_agent lam_arity a1 a2 r l)) (nt_links N1)
                  = nt_links N1).
  { apply filter_notin_id. intros [[x u] [y v]] Hl. cbn [fst snd].
    destruct (wf_link_agents lam_agent lam_arity N1 Hwf1 x y u v Hl) as [Hx Hy].
    assert (Hx1 : x <> a1). { intro Hc. subst x. apply Ha1. exact Hx. }
    assert (Hx2 : x <> a2). { intro Hc. subst x. apply Ha2. exact Hx. }
    assert (Hy1 : y <> a1). { intro Hc. subst y. apply Ha1. exact Hy. }
    assert (Hy2 : y <> a2). { intro Hc. subst y. apply Ha2. exact Hy. }
    unfold is_main_main_link, link_incident_wire_bound, is_wire_bound_pos, bound_pos_of. cbn [fst snd].
    destruct (Nat.eqb x a1) eqn:Ex1; [apply Nat.eqb_eq in Ex1; subst x; exfalso; apply Ha1; exact Hx |].
    destruct (Nat.eqb x a2) eqn:Ex2; [apply Nat.eqb_eq in Ex2; subst x; exfalso; apply Ha2; exact Hx |].
    destruct (Nat.eqb y a1) eqn:Ey1; [apply Nat.eqb_eq in Ey1; subst y; exfalso; apply Ha1; exact Hy |].
    destruct (Nat.eqb y a2) eqn:Ey2; [apply Nat.eqb_eq in Ey2; subst y; exfalso; apply Ha2; exact Hy |].
    reflexivity. }
  assert (E2 : map (fun l => mk_link (fst (rewire_link lam_agent lam_arity (join N1 N2) a1 a2 r l))
                          (snd (rewire_link lam_agent lam_arity (join N1 N2) a1 a2 r l))) (nt_links N1)
                  = nt_links N1).
  { rewrite <- (map_mk_link_id (nt_links N1) (wf_canonical Hwf1)) at 2.
    apply map_ext_in. intros [[x1 u1] [y1 v1]] Hl. cbn [fst snd].
    destruct (wf_link_agents lam_agent lam_arity N1 Hwf1 x1 y1 u1 v1 Hl) as [Hx1 Hy1].
    unfold rewire_link. cbn [fst snd].
    rewrite (rewire_endpoint_join_id N1 N2 a1 a2 r (x1, u1)); [|intro Hc; cbn [fst] in Hc; subst x1; exact (Ha1 Hx1) | intro Hc; cbn [fst] in Hc; subst x1; exact (Ha2 Hx1)].
    rewrite (rewire_endpoint_join_id N1 N2 a1 a2 r (y1, v1)); [|intro Hc; cbn [fst] in Hc; subst y1; exact (Ha1 Hy1) | intro Hc; cbn [fst] in Hc; subst y1; exact (Ha2 Hy1)].
    reflexivity. }
  assert (E3 : map (fun l => mk_link (fst (rewire_link lam_agent lam_arity (join N1 N2) a1 a2 r l))
                          (snd (rewire_link lam_agent lam_arity (join N1 N2) a1 a2 r l)))
                  (filter (fun l => negb (is_main_main_link a1 a2 l)
                             && negb (link_incident_wire_bound lam_agent lam_arity a1 a2 r l)) (nt_links N2))
                  = map (fun l => mk_link (fst (rewire_link lam_agent lam_arity N2 a1 a2 r l))
                                   (snd (rewire_link lam_agent lam_arity N2 a1 a2 r l)))
                  (filter (fun l => negb (is_main_main_link a1 a2 l)
                             && negb (link_incident_wire_bound lam_agent lam_arity a1 a2 r l)) (nt_links N2))).
  { apply map_ext_in. intros l _. cbn beta. rewrite rewire_link_join_right by exact Hmax. reflexivity. }
  assert (E4 : map (fun l => mk_link (freshen_pr lam_agent (join N1 N2) (fst l))
                          (freshen_pr lam_agent (join N1 N2) (snd l))) (nt_links (ru_rhs r))
                  = map (fun l => mk_link (freshen_pr lam_agent N2 (fst l))
                                   (freshen_pr lam_agent N2 (snd l))) (nt_links (ru_rhs r))).
  { apply map_ext. intro l. rewrite !freshen_pr_join_right by exact Hmax. reflexivity. }
  assert (E5 : wire_links lam_agent lam_arity (join N1 N2) a1 a2 r
                  = wire_links lam_agent lam_arity N2 a1 a2 r).
  { exact (wire_links_join_right N1 N2 a1 a2 r Hmax Hwf1 Ha1 Ha2). }
  rewrite E1. rewrite E2. rewrite E3. rewrite E4. rewrite E5.
  rewrite !app_assoc. reflexivity.
Qed.

Lemma raw_splice_join_right (N1 N2 : Net lam_agent) (a1 a2 : nat) (r : Rule lam_agent)
    (Hmax : max_agent_id lam_agent N1 <= max_agent_id lam_agent N2)
    (Hwf1 : well_formed lam_agent lam_arity N1)
    (Ha1 : ~ has_agent lam_agent N1 a1) (Ha2 : ~ has_agent lam_agent N1 a2) :
  raw_splice lam_agent lam_arity (join N1 N2) a1 a2 r
  = join N1 (raw_splice lam_agent lam_arity N2 a1 a2 r).
Proof.
  unfold raw_splice, join. cbn [nt_agents nt_links]. f_equal.
  - exact (splice_agents_join_right N1 N2 a1 a2 r Hmax Ha1 Ha2).
  - exact (splice_links_join_right N1 N2 a1 a2 r Hmax Hwf1 Ha1 Ha2).
Qed.

Lemma is_active_pair_join_right (N1 N2 : Net lam_agent) (a b : nat)
    (Hap : is_active_pair lam_agent lam_arity N2 a b)
    (Ha1 : ~ has_agent lam_agent N1 a) (Hb1 : ~ has_agent lam_agent N1 b) :
  is_active_pair lam_agent lam_arity (join N1 N2) a b.
Proof.
  unfold is_active_pair, has_link, join, has_agent in *. cbn [nt_links] in *. fold (join N1 N2) in *.
  destruct Hap as [Hne [Ha [Hb Hl]]]. split; [exact Hne|].
  split; [rewrite (agent_label_join_notin N1 N2 a Ha1); exact Ha|].
  split; [rewrite (agent_label_join_notin N1 N2 b Hb1); exact Hb|].
  destruct Hl as [Hl|Hl]; [left|right]; apply in_app_iff; right; exact Hl.
Qed.

Lemma has_agent_raw_splice_notin (N1 N2 : Net lam_agent) (a1 a2 : nat) (r : Rule lam_agent)
    (Hdisj : forall x, has_agent lam_agent N1 x -> ~ has_agent lam_agent N2 x)
    (Hmax : max_agent_id lam_agent N1 <= max_agent_id lam_agent N2)
    (x : nat) (Hx1 : has_agent lam_agent N1 x)
    (Hx : has_agent lam_agent (raw_splice lam_agent lam_arity N2 a1 a2 r) x) : False.
Proof.
  apply (proj1 (has_agent_In lam_agent (raw_splice lam_agent lam_arity N2 a1 a2 r) x)) in Hx.
  unfold raw_splice, splice_agents in Hx. cbn [nt_agents] in Hx.
  rewrite map_app in Hx. apply in_app_iff in Hx. destruct Hx as [Hx|Hx].
  - apply In_map_inv in Hx as [p [Hp Hpx]]. apply filter_In in Hp as [Hp _].
    exfalso. apply (Hdisj x Hx1).
    apply (proj2 (has_agent_In lam_agent N2 x)).
    rewrite <- Hpx. apply in_map. exact Hp.
  - apply In_map_inv in Hx as [p [Hp Hpx]]. apply In_map_inv in Hp as [q [Hpq Heq]].
    simpl in Heq. subst p. simpl in Hpx.
    pose proof (agent_id_le_max_agent_id lam_agent N1 x Hx1) as Hle.
    unfold fresh_id in Hpx. lia.
Qed.

Lemma step_join_right (N1 N2 N2' : Net lam_agent)
    (Hwf1 : well_formed lam_agent lam_arity N1)
    (Hwf2 : well_formed lam_agent lam_arity N2)
    (Hdisj : forall x, has_agent lam_agent N1 x -> ~ has_agent lam_agent N2 x)
    (Hdisj2 : forall x, has_agent lam_agent N1 x -> ~ has_agent lam_agent N2' x)
    (Hmax : max_agent_id lam_agent N1 <= max_agent_id lam_agent N2)
    (H : step lam_agent lam_system N2 N2') :
  step lam_agent lam_system (join N1 N2) (join N1 N2').
Proof.
  destruct H as [N2 N2' a b alpha beta r Hwf2' Hap Hla Hlb Hr Hlhs Hiso].
  assert (Ha1 : ~ has_agent lam_agent N1 a).
  { intro Hx. destruct Hap as [_ [Ha _]]. apply (Hdisj a Hx). exact Ha. }
  assert (Hb1 : ~ has_agent lam_agent N1 b).
  { intro Hx. destruct Hap as [_ [_ [Hb _]]]. apply (Hdisj b Hx). exact Hb. }
  assert (Hsp : well_formed lam_agent lam_arity (raw_splice lam_agent lam_arity N2 a b r)).
  { assert (Hrhs : well_formed lam_agent lam_arity (ru_rhs r)).
    { exact (sys_valid_wf lam_agent lam_system alpha beta r Hr). }
    assert (Hconn : conn_valid lam_agent lam_arity (ru_lhs r) (ru_rhs r) (ru_conn r)).
    { exact (sys_valid_conn lam_agent lam_system alpha beta r Hr). }
    exact (raw_splice_wf lam_agent lam_arity N2 a b r alpha beta Hla Hlb Hlhs Hwf2' Hap Hrhs Hconn). }
  assert (Hdisj_sp : forall x, has_agent lam_agent N1 x -> ~ has_agent lam_agent (raw_splice lam_agent lam_arity N2 a b r) x).
  { intros x Hx1 Hx. exfalso. exact (has_agent_raw_splice_notin N1 N2 a b r Hdisj Hmax x Hx1 Hx). }
  refine (step_intro lam_agent lam_system (join N1 N2) (join N1 N2') a b alpha beta r _ _ _ _ Hr Hlhs _).
  - exact (well_formed_join N1 N2 Hwf1 Hwf2' Hdisj).
  - exact (is_active_pair_join_right N1 N2 a b Hap Ha1 Hb1).
  - rewrite (agent_label_join_notin N1 N2 a Ha1). exact Hla.
  - rewrite (agent_label_join_notin N1 N2 b Hb1). exact Hlb.
  - change (sys_arity lam_system) with lam_arity.
    rewrite (raw_splice_join_right N1 N2 a b r Hmax Hwf1 Ha1 Hb1).
    exact (net_iso_join_left N1 (raw_splice lam_agent lam_arity N2 a b r) N2' Hwf1 Hsp Hdisj_sp Hdisj2 Hiso).
Qed.

Lemma step_star_join_right (N1 N2 M : Net lam_agent)
    (Hwf1 : well_formed lam_agent lam_arity N1)
    (Hdisj : forall x, has_agent lam_agent N1 x -> ~ has_agent lam_agent N2 x)
    (Hdisj_star : forall Q, step_star lam_agent lam_system N2 Q -> forall x, has_agent lam_agent N1 x -> ~ has_agent lam_agent Q x)
    (Hmax_star : forall Q, step_star lam_agent lam_system N2 Q -> max_agent_id lam_agent N1 <= max_agent_id lam_agent Q) :
  forall H : step_star lam_agent lam_system N2 M,
  step_star lam_agent lam_system (join N1 N2) (join N1 M).
Proof.
  intros H. revert Hdisj_star Hmax_star. induction H as [N|N N' M Hstep IHstar IH]; intros Hds Hms.
  - apply step_star_refl.
  - apply (step_star_cons lam_agent lam_system (join N1 N) (join N1 N') (join N1 M)).
    + exact (step_join_right N1 N N' Hwf1 (step_pres_wf_source lam_agent lam_system N N' Hstep) Hdisj
             (Hds N' (step_star_step lam_agent lam_system N N' Hstep))
             (Hms N (step_star_refl lam_agent lam_system N)) Hstep).
    + apply IH.
      * intros x Hx. exact (Hds N' (step_star_step lam_agent lam_system N N' Hstep) x Hx).
      * intros Q HQ x Hx. exact (Hds Q (step_star_trans lam_agent lam_system N N' Q (step_star_step lam_agent lam_system N N' Hstep) HQ) x Hx).
      * intros Q HQ. exact (Hms Q (step_star_trans lam_agent lam_system N N' Q (step_star_step lam_agent lam_system N N' Hstep) HQ)).
Qed.
