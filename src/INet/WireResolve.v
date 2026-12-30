(**
 * WireResolve — wire-endpoint resolution and link canonicalization.
 *
 * The second stage of the splice pipeline: resolving a boundary port to its
 * ultimate external endpoint by following the identification chain
 * ([resolve_wire_endpoint], and the hand-off-aware
 * [resolve_wire_endpoint_ho] that continues through hand-off terminals to
 * the freshened port), materializing the link of a wire connection
 * ([wire_link]), and the link-deduplication machinery ([link_eqb],
 * [remove_dup_links], [In_remove_dup_links], [wire_links]) with the
 * canonical-orientation fact [wire_link_canonical].
 *
 * The #59 hand-off-terminal wire defect is carried here: its root cause is
 * in [resolve_wire_endpoint] (a hand-off-bound far endpoint stops the wire
 * resolution instead of continuing to the freshened port). See the Design
 * Notes in {@ tasks/detailed_plan.md}.
 *
 * This module sits at the [Splice] level in the {@ docs/design.md} layout: it
 * depends on [Boundary], [Net], [Agent] and [Freshen] and is depended on by
 * [RawSplice] (and, through it, by the rest of the splice machinery).
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Lists.List.
Require Import Net.
Require Import Freshen.
Require Import LamaGraph.INet.Agent.
Require Import Boundary.

(* [Net] opens [type_scope] globally, and that opens transitively here. An
   open [type_scope] makes the infix [+] resolve to a type-level operator
   rather than [Nat.add], which would break the resolution arithmetic below.
   Opening [nat_scope] afterwards restores [+] to [Nat.add] (later-opened
   scopes win). *)
Open Scope nat_scope.

(**************************************************************************)
(** ** Wire-endpoint resolution *)

(** [resolve_wire_endpoint A Ar N a1 a2 r n b] resolves boundary port [b] to its
    **ultimate external endpoint** by following the identification chain: if the
    far endpoint of [b] is itself a boundary port, follow its wire partner and
    repeat. [n] bounds the number of steps (termination); under [conn_valid] the
    chain length is at most the number of boundary ports. Returns [None] when
    the chain is dangling (a far endpoint is absent) or exceeds [n] steps. *)
Fixpoint resolve_wire_endpoint (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A) (n : nat) (b : port_ref) : option port_ref :=
  match n with
  | 0 => None
  | S n' =>
      let aa := Ar (fst (ru_lhs r)) in
      let ab := Ar (snd (ru_lhs r)) in
      match far_endpoint A N b with
      | None => None
      | Some e =>
          if is_bound_port aa ab a1 a2 e then
            match wire_partner_of A Ar a1 a2 r e with
            | None => None
            | Some e' => resolve_wire_endpoint A Ar N a1 a2 r n' e'
            end
          else Some e
      end
  end.

 (** Hand-off-aware variant of [resolve_wire_endpoint]: at a hand-off terminal
     (a bound port whose wire partner is absent), instead of returning [None]
     it follows the bound position to the hand-off connection and returns the
     **freshened** hand-off port. This is the resolver used by [wire_link] to
     materialize wires that terminate at hand-off ports. *)
 Fixpoint resolve_wire_endpoint_ho (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A) (n : nat) (b : port_ref) : option port_ref :=
   match n with
   | 0 => None
   | S n' =>
       let aa := Ar (fst (ru_lhs r)) in
       let ab := Ar (snd (ru_lhs r)) in
       match far_endpoint A N b with
       | None => None
       | Some e =>
           if is_bound_port aa ab a1 a2 e then
             match wire_partner_of A Ar a1 a2 r e with
             | None =>
                 match bound_pos_of aa ab a1 a2 e with
                 | None => None
                 | Some i =>
                     match conn_of_bound A (ru_conn r) i with
                     | None => None
                     | Some c =>
                         match handoff_port A c with
                         | None => None
                         | Some pr => Some (freshen_pr A N pr)
                         end
                     end
                 end
             | Some e' => resolve_wire_endpoint_ho A Ar N a1 a2 r n' e'
             end
           else Some e
       end
   end.

(** [wire_link A Ar N a1 a2 r c] is the link **materialized** by the wire
    connection [c] = [(EpBound i, EpBound j)]: it joins the **resolved external
    endpoints** of the two boundary positions [i] and [j] (each resolved through
    the identification graph). It is [None] when either side is dangling (the
    resolution chain hits a missing far endpoint or exceeds the step bound). *)
Definition wire_link (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A) (c : connection A) : option (port_ref * port_ref) :=
  match wire_positions A c with
  | None => None
  | Some (i, j) =>
      let aa := Ar (fst (ru_lhs r)) in
      let ab := Ar (snd (ru_lhs r)) in
      let bi := bound_port_of_pos aa ab a1 a2 i in
      let bj := bound_port_of_pos aa ab a1 a2 j in
      let max_steps := aa + ab in
      match resolve_wire_endpoint_ho A Ar N a1 a2 r max_steps bi,
            resolve_wire_endpoint_ho A Ar N a1 a2 r max_steps bj with
      | Some qi, Some qj => Some (mk_link qi qj)
      | _, _ => None
      end
  end.

(** Boolean equality on pairs of port references (componentwise). *)
Definition link_eqb (l1 l2 : port_ref * port_ref) : bool :=
  andb (port_ref_eqb (fst l1) (fst l2)) (port_ref_eqb (snd l1) (snd l2)).

(** [remove_dup_links ls] removes duplicate links from [ls] (keeping the first
    occurrence), using [link_eqb] for equality. *)
Fixpoint remove_dup_links (ls : list (port_ref * port_ref)) : list (port_ref * port_ref) :=
  match ls with
  | nil => nil
  | x :: xs =>
      let rest := remove_dup_links xs in
      if existsb (fun y => link_eqb x y) rest then rest else x :: rest
  end.

(** Deduplication only removes elements, never adds them: anything present in
    the result was already present in the input. *)
Lemma In_remove_dup_links (x : port_ref * port_ref) (ls : list (port_ref * port_ref)) :
  In x (remove_dup_links ls) -> In x ls.
Proof.
  induction ls as [|h t IH]; intro H.
  - inversion H.
  - set (E := existsb (fun y : port_ref * port_ref => link_eqb h y) (remove_dup_links t)).
    change (In x (if E then remove_dup_links t else h :: remove_dup_links t)) in H.
    destruct E eqn:HEx.
    + (* h dropped as a duplicate: H : In x (remove_dup_links t) *)
      apply IH in H.
      exact (or_intror H).
    + (* h kept: H : In x (h :: remove_dup_links t) *)
      inversion H.
      * subst x.
        exact (or_introl eq_refl).
      * apply IH in H0.
        exact (or_intror H0).
Qed.

(** The list of links materialized by the wires of [r]: one link per
    [(EpBound, EpBound)] connection that is not degenerate, deduplicated (several
    wire connections in the same identification path resolve to the same link). *)
Definition wire_links (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A) : list (port_ref * port_ref) :=
  remove_dup_links (flat_map (fun c =>
    match wire_link A Ar N a1 a2 r c with
    | None => nil
    | Some l => l :: nil
    end) (ru_conn r)).

(** A materialized wire link is always in canonical ([mk_link]) orientation:
    the only [Some] branch of [wire_link] returns [mk_link qi qj], so any link
    it produces satisfies [l = mk_link (fst l) (snd l)]. This is what lets the
    wire part of [splice_links] satisfy [well_formed.wf_canonical]. *)
Lemma wire_link_canonical (A : Type) (Ar : A -> nat) (N : Net A) (a1 a2 : nat) (r : Rule A)
      (c : connection A) (l : port_ref * port_ref)
      (Hwl : wire_link A Ar N a1 a2 r c = Some l) :
  l = mk_link (fst l) (snd l).
Proof.
  set (wp := wire_positions A c).
  change (match wp with
          | None => None
          | Some (i, j) =>
              let aa := Ar (fst (ru_lhs r)) in
              let ab := Ar (snd (ru_lhs r)) in
              let bi := bound_port_of_pos aa ab a1 a2 i in
              let bj := bound_port_of_pos aa ab a1 a2 j in
              let max_steps := aa + ab in
              match resolve_wire_endpoint_ho A Ar N a1 a2 r max_steps bi,
                    resolve_wire_endpoint_ho A Ar N a1 a2 r max_steps bj with
              | Some qi, Some qj => Some (mk_link qi qj)
              | _, _ => None
              end
          end = Some l) in Hwl.
  destruct wp as [ij|].
  - (* wire_positions = Some (i, j) *)
    destruct ij as [i j].
    set (ms := Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))).
    set (bi := bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 i).
    set (bj := bound_port_of_pos (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 j).
    change (match resolve_wire_endpoint_ho A Ar N a1 a2 r ms bi,
            resolve_wire_endpoint_ho A Ar N a1 a2 r ms bj with
           | Some qi, Some qj => Some (mk_link qi qj)
           | _, _ => None end = Some l) in Hwl.
    set (ri := resolve_wire_endpoint_ho A Ar N a1 a2 r ms bi).
    set (rj := resolve_wire_endpoint_ho A Ar N a1 a2 r ms bj).
    change (match ri, rj with
           | Some qi, Some qj => Some (mk_link qi qj)
           | _, _ => None end = Some l) in Hwl.
    destruct ri as [qi|].
    + destruct rj as [qj|].
      * (* Some qi, Some qj: wire_link = Some (mk_link qi qj) *)
        simpl in Hwl.
        injection Hwl as Hl. subst l.
        symmetry.
        exact (mk_link_idempotent qi qj).
      * (* Some qi, None: wire_link = None *)
        simpl in Hwl.
        discriminate Hwl.
    + (* None, _: wire_link = None *)
      simpl in Hwl.
      discriminate Hwl.
  - (* wire_positions = None: wire_link = None *)
    simpl in Hwl.
    discriminate Hwl.
Qed.
