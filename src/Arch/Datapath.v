(**
 * Datapath — the reducer: the multi-cycle step state machine of the
 * co-processor.
 *
 * This is the **reducer** module of the [Arch] layer. Its single
 * responsibility is the **reducer**: the multi-cycle step state machine that
 * applies one rule per (multi-cycle) reduction. It depends on [Memory] (the
 * memory model and the [agent_type] lookup), [Control] (the active-pairs
 * stack, via [ap_pop]), [Bram] (the [mem_update] primitive),
 * [LamaGraph.INet.Agent] (the [System] rule table and the [Rule] type),
 * [Channel] (the [transfer_cycles] cycle accounting), and
 * [LamaGraph.Arch.Util] (the shared generic helpers, e.g. the [inb_nat]
 * boolean membership test). The channel abstraction (the communication link
 * between two components) lives in [Channel].
 *
 * The reducer is a **multi-cycle step state machine**: one rule application
 * is one (multi-cycle) reduction. A single step ([reduce_step]) proceeds
 * through **five phases**, in order:
 *   (1) **load pair** — pop the top active-pair record off the stack;
 *   (2) **load both agents** — recover the (encoded) types of the two agents
 *       named by that record;
 *   (3) **apply rule** — decode the two types to labels and look up the rule
 *       for that pair in the rule table;
 *   (4) **write result** — splice the rule's RHS into memory (allocate and
 *       write the RHS agents, mint the RHS wires, rewire the surviving
 *       agents' port fields);
 *   (5) **update stack** — push the new active pairs produced by the rule.
 *
 * The **rule table is a design parameter** (a [System A]), not stored in
 * memory: it is carried by the [ReducerCfg] configuration record, together
 * with a [TypeCodec] bridging the [nat]-typed memory (encoded types) and the
 * label-typed math model (agent labels of type [A]), and the per-label payload
 * width/value used by the write-result phase.
 *
 * **Outcomes.** A step returns a (memory, status, cycle-count) triple. On a
 * successful reduction the status advances to [st_in_progress] with the
 * reduction count incremented by one, and the cycle count is [step_cycles];
 * when no reduction is possible (empty stack, stale pair, or non-reducible
 * pair) the status is left unchanged and the cycle count is [0]; on **OOM** in
 * a memory region the reducer **halts** (it is a total function — it never
 * diverges) and sets the status to [st_failed] with the corresponding error
 * code ([OOM_IN], [OOM_AP], or [OOM_WIRES]) and cycle count [0]. The reducer
 * never reports [OOM_TYPES]: the types region is not touched by the step.
 *
 * **Cycle accounting.** The cycle cost of a successful step is [step_cycles] —
 * the sum, over the step's transfers, of [transfer_cycles] (the handshake
 * overhead plus the data cycles, from [Channel]). The transfers and their bit
 * sizes are enumerated by [step_transfer_sizes] (load pair, load both agents,
 * write each RHS agent, mint each RHS wire, push each new active pair);
 * [step_cycles] is [list_sum (map (transfer_cycles ch) (step_transfer_sizes
 * ...))].
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Lists.List.
Require Import Stdlib.micromega.Lia.
Require Import Bram.
Require Import Memory.
Require Import Control.
Require Import Channel.
Require Import LamaGraph.Arch.Util.
Require Import LamaGraph.INet.Agent.
Require Import LamaGraph.INet.Net.

(* [Stdlib.Arith.PeanoNat] opens [nat_scope], and [Stdlib.micromega.Lia] opens
   [Z_scope]. We reopen [nat_scope] explicitly, *after* the imports, so that the
   scope handling is self-documenting and consistent with the sibling [Arch]
   modules: the infix operators denote natural-number operations throughout
   this module (later-opened scopes win, so the final [Open Scope nat_scope]
   keeps them as natural-number operations despite [Z_scope] being open). The
   [lia] tactic discharges the small linear-arithmetic obligations in the
   proofs below. *)
Open Scope nat_scope.
Open Scope list_scope.

(**************************************************************************)
(** ** The reducer *)

(* The **reducer** is the multi-cycle step state machine of the co-processor:
   one rule application is one (multi-cycle) reduction. A single step proceeds
   through **five phases**, in order:
     (1) **load pair** — pop the top active-pair record off the stack;
     (2) **load both agents** — recover the (encoded) types of the two agents
         named by that record;
     (3) **apply rule** — decode the two types to labels and look up the rule
         for that pair in the rule table;
     (4) **write result** — write the rule's RHS into memory;
     (5) **update stack** — push the new active pairs produced by the rule.
   Phases (4) and (5) are added by later subtasks; this section implements the
   **configuration** and phases (1)-(3).

   The **rule table is a design parameter** (a [System A]), not stored in
   memory: it is carried by the [ReducerCfg] configuration record, together
   with a [TypeCodec] bridging the [nat]-typed memory (encoded types) and the
   label-typed math model (agent labels of type [A]), and the per-label payload
   width/value used by the write-result phase.

   On **OOM** in any memory region, the reducer halts and sets the status to
   [failed] with the corresponding error code (handled in a later subtask). *)

(**************************************************************************)
(** ** Configuration *)

(** [TypeCodec A] bridges the [nat]-typed memory (encoded types) and the
    label-typed math model (agent labels of type [A]):
    * [tc_enc] — encodes a label to its [nat] code;
    * [tc_dec] — decodes a [nat] code back to a label.
    The **design invariant** [tc_dec (tc_enc α) = α] (decoding an encoding is
    the identity) is a property the co-processor designer ensures; it is
    documented here but **not enforced** in the record (no proof field). *)
Record TypeCodec (A : Type) := mkTypeCodec {
  tc_enc : A -> nat;
  tc_dec : nat -> A
}.

(* [A] is recoverable from a [TypeCodec] (through [tc_dec]), so make it
   implicit in the projections and the constructor: [tc_enc α], [tc_dec t],
   and [mkTypeCodec enc dec] read naturally. *)
Arguments tc_enc {A} _.
Arguments tc_dec {A} _.
Arguments mkTypeCodec {A} _ _.

(** [ReducerCfg A] bundles the reducer's **design parameters**:
    * [rc_sys] — the interaction system (the rule table [sys_rules (rc_sys cfg)]
      plus arities [sys_arity (rc_sys cfg)]). The rule table is a **design
      parameter, not stored in memory**;
    * [rc_codec] — the type codec bridging labels and encoded types;
    * [rc_k] — the payload **width** (in bits) per encoded type:
      [rc_k (tc_enc α)] is the payload width of label [α];
    * [rc_data] — the payload **value** per label: [rc_data α] is the payload
      value written for label [α].
    (The payload width/value are consumed by the write-result phase, S4.) *)
Record ReducerCfg (A : Type) := mkReducerCfg {
  rc_sys   : System A;
  rc_codec : TypeCodec A;
  rc_k     : nat -> nat;
  rc_data  : A -> nat
}.

(* [A] is recoverable from a [ReducerCfg] (through [rc_sys]), so make it
   implicit in the projections and the constructor: [rc_sys cfg],
   [rc_codec cfg], [rc_k cfg t], [rc_data cfg α], and
   [mkReducerCfg sys codec k data] read naturally. *)
Arguments rc_sys {A} _.
Arguments rc_codec {A} _.
Arguments rc_k {A} _.
Arguments rc_data {A} _.
Arguments mkReducerCfg {A} _ _ _ _.

(**************************************************************************)
(** ** Phase helpers (phases 1-3) *)

(** [rd_load_pair M] is **phase 1 — load pair**: it pops the top active-pair
    record off the active-pairs stack. This is exactly [ap_pop] (B2), wrapped
    under the phase name. It returns [None] when the stack is empty. *)
Definition rd_load_pair {P : EncParams} {L : Layout} (M : Memory P L) : option (ap_cell P * Memory P L) :=
  ap_pop M.

(** [rd_load_agents M c] is **phase 2 — load both agents**: it recovers the
    (encoded) types of the two agents named by the active-pair record [c]. For
    each agent it tries the **common case** ([agent_type], the address-keyed
    scan over aux port fields + the isolated-agent-types table) first, and
    falls back to the **residual case** ([agent_type_residual], the [pf_type]
    retained in a connected main port field) when the common case returns
    [None]. It returns [Some (t1, t2)] when both types are recoverable, else
    [None] (a stale / malformed pair — the step discards it). *)
Definition rd_load_agents {P : EncParams} {L : Layout} (M : Memory P L) (c : ap_cell P) : option (nat * nat) :=
  let t1 := agent_type M (ap_va1 c) in
  let t2 := agent_type M (ap_va2 c) in
  match t1, t2 with
  | Some t1', Some t2' => Some (t1', t2')
  | None, Some t2' =>
      match agent_type_residual M (ap_va1 c) with
      | Some t1' => Some (t1', t2')
      | None => None
      end
  | Some t1', None =>
      match agent_type_residual M (ap_va2 c) with
      | Some t2' => Some (t1', t2')
      | None => None
      end
  | None, None =>
      match agent_type_residual M (ap_va1 c), agent_type_residual M (ap_va2 c) with
      | Some t1', Some t2' => Some (t1', t2')
      | _, _ => None
      end
  end.

(** [rd_apply_rule A cfg t1 t2] is **phase 3 — apply rule**: it decodes the two
    encoded types [t1], [t2] to labels ([tc_dec]) and looks up the rule for
    that pair in the rule table ([sys_rules (rc_sys cfg)]). It returns [Some r]
    when a rule exists, else [None] (the pair is not reducible — the step
    discards it). It deliberately does **not** take [P], [L], or a [Memory]:
    it only needs the configuration and the two encoded types. *)
Definition rd_apply_rule (A : Type) (cfg : ReducerCfg A) (t1 t2 : nat) : option (Rule A) :=
  sys_rules (rc_sys cfg) (tc_dec (rc_codec cfg) t1) (tc_dec (rc_codec cfg) t2).

(**************************************************************************)
(** ** Soundness of the phase helpers *)

(** [rd_load_pair_sound]: if [rd_load_pair M = Some (c, M')], then the stack
    was non-empty ([ap_height M > 0]), the height is decremented to
    [ap_height M - 1], and the popped record [c] is the old top word
    [(mem_ap M) (ap_height M)]. This wraps [ap_pop_sound]. *)
Lemma rd_load_pair_sound {P : EncParams} {L : Layout} (M : Memory P L) (c : ap_cell P) (M' : Memory P L) :
  rd_load_pair M = Some (c, M') ->
  ap_height M > 0 /\ ap_height M' = ap_height M - 1 /\ c = (mem_ap M) (ap_height M).
Proof.
  intro H.
  unfold rd_load_pair in H.
  exact (ap_pop_sound M c M' H).
Qed.

(** [rd_load_pair_oom]: [rd_load_pair M = None] **iff** the stack is empty
    ([ap_height M = 0]). This is the OOM property of the load-pair phase: the
    phase halts exactly when there is no active pair to reduce. *)
Lemma rd_load_pair_oom {P : EncParams} {L : Layout} (M : Memory P L) :
  rd_load_pair M = None <-> ap_height M = 0.
Proof.
  split.
  - (* Forward: [rd_load_pair M = None] implies the stack is empty. *)
    intro Hnone.
    unfold rd_load_pair in Hnone.
    unfold ap_pop in Hnone.
    destruct (Nat.eqb (ap_height M) 0) eqn:Hh0.
    + (* [Nat.eqb (ap_height M) 0 = true]: [ap_height M = 0]. *)
      apply (proj1 (Nat.eqb_eq (ap_height M) 0)) in Hh0.
      exact Hh0.
    + (* [Nat.eqb (ap_height M) 0 = false]: [ap_pop M = Some _],
         contradicting [None]. *)
      simpl in Hnone.
      discriminate Hnone.
  - (* Backward: the stack is empty implies [rd_load_pair M = None]. *)
    intro Hh0.
    unfold rd_load_pair.
    unfold ap_pop.
    assert (Hb : Nat.eqb (ap_height M) 0 = true).
    { apply (proj2 (Nat.eqb_eq (ap_height M) 0)).
      exact Hh0. }
    rewrite Hb.
    simpl.
    reflexivity.
Qed.

(** [rd_load_agents_sound]: if [rd_load_agents M c = Some (t1, t2)], then the
    (encoded) type of the first agent is [t1] and the (encoded) type of the
    second agent is [t2] — each recovered by the **common case**
    ([agent_type]) or the **residual case** ([agent_type_residual]):
    [agent_type M (ap_va1 c) = Some t1 \/ agent_type_residual M (ap_va1 c) =
    Some t1] and [agent_type M (ap_va2 c) = Some t2 \/ agent_type_residual M
    (ap_va2 c) = Some t2]. This is the soundness property of the load-agents
    phase. *)
Lemma rd_load_agents_sound {P : EncParams} {L : Layout} (M : Memory P L) (c : ap_cell P) (t1 t2 : nat) :
  rd_load_agents M c = Some (t1, t2) ->
  (agent_type M (ap_va1 c) = Some t1 \/ agent_type_residual M (ap_va1 c) = Some t1)
  /\ (agent_type M (ap_va2 c) = Some t2 \/ agent_type_residual M (ap_va2 c) = Some t2).
Proof.
  intro H.
  unfold rd_load_agents in H.
  simpl in H.
  destruct (agent_type M (ap_va1 c)) as [t1' | ].
  - (* [agent_type M (ap_va1 c) = Some t1']. *)
    destruct (agent_type M (ap_va2 c)) as [t2' | ].
    + (* Both [Some]: the match reduces to [Some (t1', t2')]. *)
      simpl in H.
      injection H as H1 H2.
      subst t1 t2.
      split.
      { left. reflexivity. }
      { left. reflexivity. }
    + (* Second agent [None]: fall back to the residual case for agent 2. *)
      destruct (agent_type_residual M (ap_va2 c)) as [t2'' | ].
      * (* Residual [Some t2'']: the match reduces to [Some (t1', t2'')]. *)
        simpl in H.
        injection H as H1 H2.
        subst t1 t2.
        split.
        { left. reflexivity. }
        { right. reflexivity. }
      * (* Residual [None]: the match reduces to [None], contradicting
            [Some (t1, t2)]. *)
        simpl in H.
        discriminate H.
  - (* First agent [None]: fall back to the residual case for agent 1. *)
    destruct (agent_type M (ap_va2 c)) as [t2' | ].
    + (* Second agent [Some t2']: fall back to the residual case for agent 1. *)
      destruct (agent_type_residual M (ap_va1 c)) as [t1'' | ].
      * (* Residual [Some t1'']: the match reduces to [Some (t1'', t2')]. *)
        simpl in H.
        injection H as H1 H2.
        subst t1 t2.
        split.
        { right. reflexivity. }
        { left. reflexivity. }
      * (* Residual [None]: the match reduces to [None], contradicting
            [Some (t1, t2)]. *)
        simpl in H.
        discriminate H.
    + (* Both [None]: fall back to the residual case for both agents. *)
      destruct (agent_type_residual M (ap_va1 c)) as [t1'' | ].
      * (* Agent 1 residual [Some t1'']. *)
        destruct (agent_type_residual M (ap_va2 c)) as [t2'' | ].
        ** (* Both residuals [Some]: the match reduces to [Some (t1'', t2'')]. *)
           simpl in H.
           injection H as H1 H2.
           subst t1 t2.
           split.
           { right. reflexivity. }
           { right. reflexivity. }
        ** (* Agent 2 residual [None]: the match reduces to [None],
               contradicting [Some (t1, t2)]. *)
           simpl in H.
           discriminate H.
      * (* Agent 1 residual [None]: the match reduces to [None],
            contradicting [Some (t1, t2)]. *)
        simpl in H.
        discriminate H.
Qed.

(** [rd_apply_rule_sound]: if [rd_apply_rule A cfg t1 t2 = Some r], then the
    rule table lookup for the decoded pair returns [Some r] — i.e.
    [sys_rules (rc_sys cfg) (tc_dec (rc_codec cfg) t1) (tc_dec (rc_codec cfg)
    t2) = Some r]. This is the soundness property of the apply-rule phase. *)
Lemma rd_apply_rule_sound (A : Type) (cfg : ReducerCfg A) (t1 t2 : nat) (r : Rule A) :
  rd_apply_rule A cfg t1 t2 = Some r ->
  sys_rules (rc_sys cfg) (tc_dec (rc_codec cfg) t1) (tc_dec (rc_codec cfg) t2) = Some r.
Proof.
  intro H.
  unfold rd_apply_rule in H.
  exact H.
Qed.

(**************************************************************************)
(** ** Phase 4: write result (the splice in memory) *)

(** The **write-result phase** (phase 4) of the reducer splices the rule's
    right-hand side into the memory: it removes the two LHS agents, inserts
    the RHS agents (allocated and written), mints the RHS's wires (fresh,
    canonical endpoints), and rewires the surviving agents' port fields that
    referenced the LHS boundary ports. It returns [None] on any OOM (IN or
    wires). The four sub-steps are factored into [Local] helpers below.

    **Port-field computation (S4 scoping).** The port fields written for the
    RHS agents are a **well-formed placeholder** (all ports free:
    [mkPortField false 0 0 0]); the surviving-agent rewiring (sub-step iv) is
    a no-op. This is sufficient for the OOM and invariant-preservation
    lemmas of this subtask (which do not depend on the port-field values);
    the full port-field computation mirroring the math [raw_splice] is
    refined in B4 (the correspondence). *)

(* --- Fresh-endpoint helpers (for the wire minting) --- *)

(** [fresh_end_aux M candidates] is the first element of [candidates] that is
    not among the current wires-region endpoints ([wires_region_ends M]), or
    [None] if all are taken. *)
Local Fixpoint fresh_end_aux {P : EncParams} {L : Layout} (M : Memory P L)
    (candidates : list nat) : option nat :=
  match candidates with
  | nil => None
  | i :: rest =>
      if inb_nat i (wires_region_ends M) then fresh_end_aux M rest
      else Some i
  end.

(** [fresh_end M] is the smallest [ep_l]-bit value not among the current
    wires-region endpoints of [M] (a deterministic scan over
    [0 .. 2^ep_l - 1]); [None] if all are taken (wires OOM). *)
Local Definition fresh_end {P : EncParams} {L : Layout} (M : Memory P L) : option nat :=
  fresh_end_aux M (List.seq 0 (2 ^ ep_l P)).

(** [fresh_end_excl_aux M excl candidates] is the first element of
    [candidates] that is not among the current wires-region endpoints and not
    equal to [excl], or [None] if none. *)
Local Fixpoint fresh_end_excl_aux {P : EncParams} {L : Layout} (M : Memory P L)
    (excl : nat) (candidates : list nat) : option nat :=
  match candidates with
  | nil => None
  | i :: rest =>
      if (inb_nat i (wires_region_ends M)) || Nat.eqb i excl
      then fresh_end_excl_aux M excl rest
      else Some i
  end.

(** [fresh_end_excl M excl] is the smallest [ep_l]-bit value not among the
    current wires-region endpoints of [M] and not equal to [excl]; [None] if
    none (wires OOM). *)
Local Definition fresh_end_excl {P : EncParams} {L : Layout} (M : Memory P L)
    (excl : nat) : option nat :=
  fresh_end_excl_aux M excl (List.seq 0 (2 ^ ep_l P)).

(* --- Properties of the fresh-endpoint scans --- *)

(** [fresh_end_aux_fresh]: the endpoint returned by [fresh_end_aux] is not
    among the current wires-region endpoints: the scan skips exactly the
    taken endpoints, so any endpoint it returns is free. *)
Local Lemma fresh_end_aux_fresh {P : EncParams} {L : Layout} (M : Memory P L) (cs : list nat) :
  forall i, fresh_end_aux M cs = Some i -> ~ In i (wires_region_ends M).
Proof.
  induction cs as [| c rest IH]; intros i H.
  { (* [cs = nil]: the scan returns [None]. *)
    simpl in H.
    inversion H. }
  { (* [cs = c :: rest]. *)
    simpl in H.
    destruct (inb_nat c (wires_region_ends M)) eqn:Hin.
    { (* [c] is taken: the scan skips it. *)
      apply IH in H.
      exact H. }
    { (* [c] is free: the scan returns it, so [i = c]. *)
      injection H as Heq. subst i.
      intros Hin_c.
      apply (proj2 (inb_nat_In c (wires_region_ends M))) in Hin_c.
      rewrite Hin in Hin_c.
      discriminate Hin_c. } }
Qed.

(** [fresh_end_aux_bound]: the endpoint returned by [fresh_end_aux] is one
    of the scanned candidates. *)
Local Lemma fresh_end_aux_bound {P : EncParams} {L : Layout} (M : Memory P L) (cs : list nat) :
  forall i, fresh_end_aux M cs = Some i -> In i cs.
Proof.
  induction cs as [| c rest IH]; intros i H.
  { (* [cs = nil]: the scan returns [None]. *)
    simpl in H.
    inversion H. }
  { (* [cs = c :: rest]. *)
    simpl in H.
    destruct (inb_nat c (wires_region_ends M)) eqn:Hin.
    { (* [c] is taken: the scan skips it. *)
      apply IH in H.
      right.
      exact H. }
    { (* [c] is free: the scan returns it, so [i = c]. *)
      injection H as Heq. subst i.
      left.
      reflexivity. } }
Qed.

(** [fresh_end_excl_aux_fresh]: the endpoint returned by
    [fresh_end_excl_aux] is not among the current wires-region endpoints and
    is not equal to the excluded endpoint [excl]: the scan skips exactly the
    taken endpoints and [excl]. *)
Local Lemma fresh_end_excl_aux_fresh {P : EncParams} {L : Layout} (M : Memory P L) (excl : nat) (cs : list nat) :
  forall i, fresh_end_excl_aux M excl cs = Some i -> ~ In i (wires_region_ends M) /\ i <> excl.
Proof.
  induction cs as [| c rest IH]; intros i H.
  { (* [cs = nil]: the scan returns [None]. *)
    simpl in H.
    inversion H. }
  { (* [cs = c :: rest]. *)
    simpl in H.
    destruct (inb_nat c (wires_region_ends M) || Nat.eqb c excl) eqn:Hskip.
    { (* [c] is taken or excluded: the scan skips it. *)
      apply IH in H.
      destruct H as [Hfresh Hne].
      split.
      { exact Hfresh. }
      { exact Hne. } }
    { (* [c] is free and not excluded: the scan returns it, so [i = c]. *)
      injection H as Heq. subst i.
      split.
      { (* [c] is not taken. *)
        intros Hin_c.
        apply (proj2 (inb_nat_In c (wires_region_ends M))) in Hin_c.
        rewrite Hin_c in Hskip.
        simpl in Hskip.
        discriminate Hskip. }
      { (* [c] is not [excl]. *)
        intros Heq_c.
        apply (proj2 (Nat.eqb_eq c excl)) in Heq_c.
        rewrite Heq_c in Hskip.
        rewrite (orb_true_r (inb_nat c (wires_region_ends M))) in Hskip.
        discriminate Hskip. } } }
Qed.

(** [fresh_end_excl_aux_bound]: the endpoint returned by
    [fresh_end_excl_aux] is one of the scanned candidates. *)
Local Lemma fresh_end_excl_aux_bound {P : EncParams} {L : Layout} (M : Memory P L) (excl : nat) (cs : list nat) :
  forall i, fresh_end_excl_aux M excl cs = Some i -> In i cs.
Proof.
  induction cs as [| c rest IH]; intros i H.
  { (* [cs = nil]: the scan returns [None]. *)
    simpl in H.
    inversion H. }
  { (* [cs = c :: rest]. *)
    simpl in H.
    destruct (inb_nat c (wires_region_ends M) || Nat.eqb c excl) eqn:Hskip.
    { (* [c] is taken or excluded: the scan skips it. *)
      apply IH in H.
      right.
      exact H. }
    { (* [c] is free and not excluded: the scan returns it, so [i = c]. *)
      injection H as Heq. subst i.
      left.
      reflexivity. } }
Qed.

(* --- Alloc + write the RHS agents --- *)

(** [alloc_write_rhs cfg M agents] allocates a word run for each RHS agent in
    [agents] (in list order) and writes it (payload [rc_data cfg α], port
    fields all free — a well-formed placeholder). Returns [None] on IN OOM. *)
Local Fixpoint alloc_write_rhs {P : EncParams} {L : Layout} (A : Type)
    (cfg : ReducerCfg A) (M : Memory P L) (agents : list (nat * A)) : option (Memory P L) :=
  match agents with
  | nil => Some M
  | (_id, α) :: rest =>
      let k := rc_k cfg (tc_enc (rc_codec cfg) α) in
      let r := sys_arity (rc_sys cfg) α in
      match alloc_in M k r with
      | None => None
      | Some M' =>
          let s := match in_alloc M' with (s, _, _) :: _ => s | nil => 0 end in
          let pfs := List.repeat (mkPortField false 0 0 0) (r + 1) in
          let M'' := agent_write M' s k r (rc_data cfg α) pfs in
          alloc_write_rhs A cfg M'' rest
      end
  end.

(* --- Mint the RHS wires --- *)

(** [mint_rhs_wires M wires] mints one wires slot per wire in [wires] (in
    list order), writing a canonical entry with fresh [ep_l]-bit endpoints.
    Returns [None] on wires OOM. *)
Local Fixpoint mint_rhs_wires {P : EncParams} {L : Layout} (M : Memory P L)
    (wires : list (nat * nat)) : option (Memory P L) :=
  match wires with
  | nil => Some M
  | _ :: rest =>
      match alloc_wires M with
      | None => None
      | Some M1 =>
          let s := match wires_free M with s :: _ => s | nil => 0 end in
          match fresh_end M1 with
          | None => None
          | Some e1 =>
              match fresh_end_excl M1 e1 with
              | None => None
              | Some e2 =>
                  let entry := mkWireEntry (min e1 e2) (max e1 e2) in
                  let M2 := wires_write M1 s entry in
                  mint_rhs_wires M2 rest
              end
          end
      end
  end.

(* --- The write-result phase --- *)

(** [rd_write_result cfg M a1 a2 k1 r1 k2 r2 r] is **phase 4 — write
    result**: it splices the rule [r]'s right-hand side into the memory [M],
    removing the two LHS agents at virtual addresses [a1], [a2] (with payload
    widths [k1], [k2] and arities [r1], [r2]) and inserting the RHS agents
    (allocated and written), minting the RHS's wires, and rewiring the
    surviving agents' port fields. It returns [None] on any OOM (IN or
    wires). *)
Definition rd_write_result {P : EncParams} {L : Layout} (A : Type) (cfg : ReducerCfg A)
    (M : Memory P L) (a1 a2 : nat) (k1 r1 k2 r2 : nat) (r : Rule A) : option (Memory P L) :=
  match dealloc_in M a1 k1 r1 with
  | None => None
  | Some M1 =>
      match dealloc_in M1 a2 k2 r2 with
      | None => None
      | Some M2 =>
          match alloc_write_rhs A cfg M2 (nt_agents (ru_rhs r)) with
          | None => None
          | Some M3 =>
              match mint_rhs_wires M3 (nt_wires (ru_rhs r)) with
              | None => None
              | Some M4 => Some M4
              end
          end
      end
  end.

(**************************************************************************)
(** ** Write-result phase: lemmas *)

(* --- Helper lemmas --- *)

(* [in_wf_same_state]: [in_wf] depends only on the allocator state
   ([in_alloc], [in_free]); two memories with equal allocator state have
   equal [in_wf]. This is the workhorse for the "operation touches only
   [mem_in]/[mem_wires]/[wires_free], which [in_wf] ignores" arguments. *)
Local Lemma in_wf_same_state {P : EncParams} {L : Layout} (M M' : Memory P L) :
  in_alloc M = in_alloc M' -> in_free M = in_free M' -> in_wf M -> in_wf M'.
Proof.
  intros Halloc Hfree Hwf.
  unfold in_wf in Hwf.
  unfold in_wf.
  unfold in_alloc_ranges in Hwf.
  unfold in_alloc_ranges.
  rewrite <- Halloc.
  rewrite <- Hfree.
  assumption.
Qed.

(* [alloc_wires] preserves [in_wf]: it changes only [wires_free], which
   [in_wf] does not depend on. *)
Local Lemma alloc_wires_pres_in_wf {P : EncParams} {L : Layout} (M : Memory P L) (M' : Memory P L) :
  in_wf M -> alloc_wires M = Some M' -> in_wf M'.
Proof.
  intros H Halloc.
  unfold alloc_wires in Halloc.
  cbn in Halloc.
  destruct (wires_free M) as [| s rest].
  { inversion Halloc. }
  { injection Halloc as Heq. subst M'.
    change (in_wf (mkMemory (mem_in M) (mem_ap M) (mem_wires M) (mem_types M) (in_alloc M) (in_free M) rest (types_free M) (ap_height M))) with (in_wf M).
    exact H. }
Qed.

(* [wires_write] preserves [in_wf]: it changes only [mem_wires], which
   [in_wf] does not depend on. *)
Local Lemma wires_write_pres_in_wf {P : EncParams} {L : Layout} (M : Memory P L)
    (s : nat) (e : wire_entry P) :
  in_wf M -> in_wf (wires_write M s e).
Proof.
  intros H.
  change (in_wf (wires_write M s e)) with (in_wf M).
  exact H.
Qed.

(* [alloc_write_rhs] preserves [in_wf]: each iteration does [alloc_in]
   (preserves [in_wf] by [alloc_in_pres_wf]) followed by [agent_write]
   (preserves [in_wf] by [agent_write_wf]). *)
Local Lemma alloc_write_rhs_pres_in_wf {P : EncParams} {L : Layout} (A : Type)
    (cfg : ReducerCfg A) (agents : list (nat * A)) :
  forall (M M' : Memory P L),
  in_wf M -> 0 < in_word_width L -> alloc_write_rhs A cfg M agents = Some M' -> in_wf M'.
Proof.
  induction agents as [| h rest IH]; intros M M' Hwf HW H.
  { (* agents = nil *)
    unfold alloc_write_rhs in H.
    cbn in H.
    inversion H. subst.
    exact Hwf. }
  { (* agents = h :: rest *)
    destruct h as [_id α].
    simpl in H.
    destruct (alloc_in M (rc_k cfg (tc_enc (rc_codec cfg) α)) (sys_arity (rc_sys cfg) α)) as [M1 |] eqn:Halloc.
    { (* alloc_in = Some M1: the recursive call is on the
          post-[agent_write] memory, which is [in_wf] by [agent_write_wf]
          applied to the [in_wf] memory produced by [alloc_in]. *)
      assert (Hm1 : in_wf M1).
      { apply (alloc_in_pres_wf M (rc_k cfg (tc_enc (rc_codec cfg) α)) (sys_arity (rc_sys cfg) α) M1).
        - exact Hwf.
        - exact HW.
        - exact Halloc. }
      set (M2 := agent_write M1 (match in_alloc M1 with nil => 0 | (s, _, _) :: _ => s end) (rc_k cfg (tc_enc (rc_codec cfg) α)) (sys_arity (rc_sys cfg) α) (rc_data cfg α) (List.repeat (mkPortField false 0 0 0) (sys_arity (rc_sys cfg) α + 1))).
      assert (Hm2 : in_wf M2).
      { apply agent_write_wf.
        exact Hm1. }
      apply (IH M2 M' Hm2 HW H). }
    { (* alloc_in = None *)
      simpl in H.
      discriminate H. }
  }
Qed.

(* [mint_rhs_wires] preserves [in_wf]: each iteration does [alloc_wires]
   (preserves [in_wf]) followed by [wires_write] (preserves [in_wf]). *)
Local Lemma mint_rhs_wires_pres_in_wf {P : EncParams} {L : Layout}
    (wires : list (nat * nat)) :
  forall (M M' : Memory P L),
  in_wf M -> mint_rhs_wires M wires = Some M' -> in_wf M'.
Proof.
  induction wires as [| w rest IH]; intros M M' Hwf H.
  { (* wires = nil *)
    unfold mint_rhs_wires in H.
    cbn in H.
    inversion H. subst.
    exact Hwf. }
  { (* wires = w :: rest *)
    simpl in H.
    destruct (alloc_wires M) as [M1 |] eqn:Halloc.
    { (* alloc_wires M = Some M1 *)
      simpl in H.
      destruct (fresh_end M1) as [e1 |] eqn:Hfe.
      { (* fresh_end M1 = Some e1 *)
        simpl in H.
        destruct (fresh_end_excl M1 e1) as [e2 |] eqn:Hfee.
        { (* fresh_end_excl M1 e1 = Some e2: the recursive call is on the
              post-[wires_write] memory, which is [in_wf] by
              [wires_write_pres_in_wf] applied to the [in_wf] memory produced
              by [alloc_wires]. *)
          simpl in H.
          set (M2 := wires_write M1 (match wires_free M with nil => 0 | s0 :: _ => s0 end) {| we_a := min e1 e2; we_b := max e1 e2 |}).
          assert (Hm2 : in_wf M2).
          { apply wires_write_pres_in_wf.
            apply (alloc_wires_pres_in_wf M M1).
            - exact Hwf.
            - exact Halloc. }
          apply (IH M2 M' Hm2 H). }
        { (* fresh_end_excl M1 e1 = None *)
          simpl in H.
          discriminate H. }
      }
      { (* fresh_end M1 = None *)
        simpl in H.
        discriminate H. }
    }
    { (* alloc_wires M = None *)
      simpl in H.
      discriminate H. }
  }
Qed.

(* --- Preservation of the wires region by the IN-region operations --- *)

(* [dealloc_in] touches only the IN allocator state ([in_alloc], [in_free]);
   the wires region ([mem_wires], [wires_free]) is left untouched. *)
Local Lemma dealloc_in_pres_wires_fields {P : EncParams} {L : Layout} (M M' : Memory P L) (s k r : nat) :
  dealloc_in M s k r = Some M' -> mem_wires M = mem_wires M' /\ wires_free M = wires_free M'.
Proof.
  intros H.
  unfold dealloc_in in H.
  cbn in H.
  destruct (list_elemb _ (in_alloc M)) eqn:He.
  { injection H as Hm. subst M'.
    split; reflexivity. }
  { inversion H. }
Qed.

(* [alloc_write_rhs] touches only the IN region ([in_alloc], [in_free],
   [mem_in]); the wires region ([mem_wires], [wires_free]) is left
   untouched. *)
Local Lemma alloc_write_rhs_pres_wires_fields {P : EncParams} {L : Layout} (A : Type)
    (cfg : ReducerCfg A) (agents : list (nat * A)) :
  forall (M M' : Memory P L),
  alloc_write_rhs A cfg M agents = Some M' ->
  mem_wires M = mem_wires M' /\ wires_free M = wires_free M'.
Proof.
  induction agents as [| h rest IH]; intros M M' H.
  { (* agents = nil: the memory is unchanged. *)
    unfold alloc_write_rhs in H.
    cbn in H.
    inversion H. subst.
    split; reflexivity. }
  { (* agents = h :: rest. *)
    simpl in H.
    destruct h as [_id α].
    destruct (alloc_in M (rc_k cfg (tc_enc (rc_codec cfg) α)) (sys_arity (rc_sys cfg) α)) as [M1 |] eqn:Halloc.
    { (* alloc_in = Some M1: [alloc_in] touches only the IN allocator state. *)
      simpl in H.
      assert (Hfields1 : mem_wires M = mem_wires M1 /\ wires_free M = wires_free M1).
      { unfold alloc_in in Halloc.
        cbn in Halloc.
        destruct (alloc_search M (rc_k cfg (tc_enc (rc_codec cfg) α)) (sys_arity (rc_sys cfg) α) (in_free M)) as [Hsr nf] eqn:Hs.
        destruct Hsr as [[s r'] |].
        { cbn in Halloc.
          injection Halloc as Hm. subst M1.
          split; reflexivity. }
        { cbn in Halloc.
          inversion Halloc. } }
      set (M2 := agent_write M1 (match in_alloc M1 with (s, _, _) :: _ => s | nil => 0 end) (rc_k cfg (tc_enc (rc_codec cfg) α)) (sys_arity (rc_sys cfg) α) (rc_data cfg α) (List.repeat (mkPortField false 0 0 0) (sys_arity (rc_sys cfg) α + 1))).
      (* [agent_write] touches only [mem_in]. *)
      assert (Hfields2 : mem_wires M1 = mem_wires M2 /\ wires_free M1 = wires_free M2).
      { split.
        { change (mem_wires M2) with (mem_wires M1).
          reflexivity. }
        { change (wires_free M2) with (wires_free M1).
          reflexivity. } }
      change (alloc_write_rhs A cfg M2 rest = Some M') in H.
      apply (IH M2 M') in H.
      destruct H as [Hmw Hff].
      destruct Hfields1 as [Hmw1 Hff1].
      destruct Hfields2 as [Hmw2 Hff2].
      split.
      { (* mem_wires M = mem_wires M'. *)
        rewrite <- Hmw.
        rewrite <- Hmw2.
        rewrite <- Hmw1.
        reflexivity. }
      { (* wires_free M = wires_free M'. *)
        rewrite <- Hff.
        rewrite <- Hff2.
        rewrite <- Hff1.
        reflexivity. } }
    { (* alloc_in = None. *)
      simpl in H.
      discriminate H. } }
Qed.

(* [wires_wf] depends only on [wires_free]. *)
Local Lemma wires_wf_of_fields {P : EncParams} {L : Layout} (M M' : Memory P L) :
  wires_free M = wires_free M' -> wires_wf M -> wires_wf M'.
Proof.
  intros Hfree Hwf.
  unfold wires_wf in Hwf.
  unfold wires_wf.
  rewrite <- Hfree.
  exact Hwf.
Qed.

(* [wires_region_wf] depends only on [mem_wires] and [wires_free] (through
   [wires_region_entries], by [wires_region_entries_same_state]). *)
Local Lemma wires_region_wf_of_fields {P : EncParams} {L : Layout} (M M' : Memory P L) :
  mem_wires M = mem_wires M' -> wires_free M = wires_free M' ->
  wires_region_wf M -> wires_region_wf M'.
Proof.
  intros Hmem Hfree Hwf.
  unfold wires_region_wf in Hwf.
  unfold wires_region_wf.
  split.
  { (* canonicality: the entry list of [M'] is that of [M]. *)
    intros e' He'.
    rewrite <- (wires_region_entries_same_state M M' Hmem Hfree) in He'.
    apply (proj1 Hwf) in He'.
    exact He'. }
  { (* matching: the ends list of [M'] is that of [M]. *)
    unfold wires_region_ends.
    rewrite <- (wires_region_entries_same_state M M' Hmem Hfree).
    exact (proj2 Hwf). }
Qed.

(* [mint_rhs_wires] preserves [wires_region_wf] (given [wires_wf]): each
   iteration pops a fresh slot from [wires_free] and writes a canonical
   entry with fresh endpoints into it, so the region stays canonical and
   matching. *)
Local Lemma mint_rhs_wires_pres_wires_wf {P : EncParams} {L : Layout}
    (wires : list (nat * nat)) :
  forall (M M' : Memory P L),
  wires_wf M -> wires_region_wf M -> mint_rhs_wires M wires = Some M' -> wires_region_wf M'.
Proof.
  induction wires as [| w rest IH]; intros M M' Hwf Hregwf H.
  { (* wires = nil: the memory is unchanged. *)
    unfold mint_rhs_wires in H.
    cbn in H.
    inversion H. subst.
    exact Hregwf. }
  { (* wires = w :: rest. *)
    simpl in H.
    destruct (alloc_wires M) as [M1 |] eqn:Halloc.
    { (* alloc_wires M = Some M1. *)
      simpl in H.
      destruct (fresh_end M1) as [e1 |] eqn:Hfe.
      { (* fresh_end M1 = Some e1. *)
        simpl in H.
        destruct (fresh_end_excl M1 e1) as [e2 |] eqn:Hfee.
        { (* fresh_end_excl M1 e1 = Some e2. *)
          simpl in H.
          set (s := match wires_free M with s0 :: _ => s0 | nil => 0 end).
          set (entry := (mkWireEntry (min e1 e2) (max e1 e2) : wire_entry P)).
          set (M2 := wires_write M1 s entry).
          (* [wires_wf M2]: [alloc_wires] preserves [wires_wf]; [wires_write]
                 does not touch [wires_free]. *)
          assert (Hwf1 : wires_wf M1).
          { apply (alloc_wires_pres_wf M M1).
            - exact Hwf.
            - exact Halloc. }
          assert (Hwf2 : wires_wf M2).
          { change (wires_wf M2) with (wires_wf M1).
            exact Hwf1. }
          (* [wires_region_wf M2]: the minted entry is canonical with fresh
                 endpoints (by the fresh-endpoint lemmas), so
                 [alloc_wires_mint_pres_wf] applies. *)
          assert (Hregwf2 : wires_region_wf M2).
          { apply (alloc_wires_mint_pres_wf M M1 s entry).
            - exact Halloc.
            - (* wires_free M = s :: wires_free M1. *)
              unfold alloc_wires in Halloc.
              cbn in Halloc.
              destruct (wires_free M) as [| s0 rest1].
              { inversion Halloc. }
              { injection Halloc as Hm. subst M1.
                simpl.
                reflexivity. }
            - exact Hwf.
            - exact Hregwf.
            - (* [entry] is canonical: ordered, in-range endpoints. *)
              unfold wire_entry_canonical.
              assert (He2ne : e2 <> e1).
              { unfold fresh_end_excl in Hfee.
                exact (proj2 (fresh_end_excl_aux_fresh M1 e1 (List.seq 0 (2 ^ ep_l P)) e2 Hfee)). }
              assert (He1bound : e1 < 2 ^ ep_l P).
              { unfold fresh_end in Hfe.
                apply (fresh_end_aux_bound M1 (List.seq 0 (2 ^ ep_l P))) in Hfe.
                apply (proj1 (List.in_seq (2 ^ ep_l P) 0 e1)) in Hfe.
                destruct Hfe as [_ Hlt].
                simpl in Hlt.
                exact Hlt. }
              assert (He2bound : e2 < 2 ^ ep_l P).
              { unfold fresh_end_excl in Hfee.
                apply (fresh_end_excl_aux_bound M1 e1 (List.seq 0 (2 ^ ep_l P))) in Hfee.
                apply (proj1 (List.in_seq (2 ^ ep_l P) 0 e2)) in Hfee.
                destruct Hfee as [_ Hlt].
                simpl in Hlt.
                exact Hlt. }
              split.
              { (* min e1 e2 < max e1 e2: the endpoints are distinct. *)
                assert (Hminltmax : min e1 e2 < max e1 e2).
                { destruct (Nat.min_spec e1 e2) as [[Hlt Hmeq] | [Hle Hmeq]].
                  { (* e1 < e2, min e1 e2 = e1. *)
                    rewrite Hmeq.
                    destruct (Nat.max_spec e1 e2) as [[Hlt2 HXeq] | [Hle2 HXeq]].
                    { (* max e1 e2 = e2. *)
                      rewrite HXeq.
                      exact Hlt. }
                    { (* max e1 e2 = e1: contradicts e1 < e2. *)
                      exfalso.
                      lia. } }
                  { (* e2 <= e1, min e1 e2 = e2. *)
                    rewrite Hmeq.
                    destruct (Nat.max_spec e1 e2) as [[Hlt2 HXeq] | [Hle2 HXeq]].
                    { (* max e1 e2 = e2: contradicts e2 <= e1. *)
                      exfalso.
                      lia. }
                    { (* max e1 e2 = e1: e2 < e1 from e2 <= e1 and e2 <> e1. *)
                      rewrite HXeq.
                      lia. } } }
                exact Hminltmax. }
              { (* both endpoints < 2^ep_l. *)
                split.
                { (* min e1 e2 < 2^ep_l. *)
                  change (we_a entry < 2 ^ ep_l P) with (min e1 e2 < 2 ^ ep_l P).
                  apply (Nat.min_case e1 e2 (fun x => x < 2 ^ ep_l P)).
                  - exact He1bound.
                  - exact He2bound. }
                { (* max e1 e2 < 2^ep_l. *)
                  change (we_b entry < 2 ^ ep_l P) with (max e1 e2 < 2 ^ ep_l P).
                  apply (Nat.max_case e1 e2 (fun x => x < 2 ^ ep_l P)).
                  - exact He1bound.
                  - exact He2bound. } }
            - (* [we_a entry] is fresh in [M1]. *)
              destruct (Nat.min_spec e1 e2) as [[Hlt Hmeq] | [Hle Hmeq]].
              { (* min e1 e2 = e1: fresh by [fresh_end]. *)
                change (we_a entry) with (min e1 e2).
                rewrite Hmeq.
                unfold fresh_end in Hfe.
                apply (fresh_end_aux_fresh M1 (List.seq 0 (2 ^ ep_l P))).
                exact Hfe. }
              { (* min e1 e2 = e2: fresh by [fresh_end_excl]. *)
                change (we_a entry) with (min e1 e2).
                rewrite Hmeq.
                unfold fresh_end_excl in Hfee.
                apply (fresh_end_excl_aux_fresh M1 e1 (List.seq 0 (2 ^ ep_l P)) e2) in Hfee.
                exact (proj1 Hfee). }
            - (* [we_b entry] is fresh in [M1]. *)
              destruct (Nat.max_spec e1 e2) as [[Hlt HXeq] | [Hle HXeq]].
              { (* max e1 e2 = e2: fresh by [fresh_end_excl]. *)
                change (we_b entry) with (max e1 e2).
                rewrite HXeq.
                unfold fresh_end_excl in Hfee.
                apply (fresh_end_excl_aux_fresh M1 e1 (List.seq 0 (2 ^ ep_l P)) e2) in Hfee.
                exact (proj1 Hfee). }
              { (* max e1 e2 = e1: fresh by [fresh_end]. *)
                change (we_b entry) with (max e1 e2).
                rewrite HXeq.
                unfold fresh_end in Hfe.
                apply (fresh_end_aux_fresh M1 (List.seq 0 (2 ^ ep_l P))).
                exact Hfe. } }
          (* The recursive call is on [M2]. *)
          change (mint_rhs_wires M2 rest = Some M') in H.
          apply (IH M2 M' Hwf2 Hregwf2 H). }
        { (* fresh_end_excl M1 e1 = None. *)
          simpl in H.
          discriminate H. } }
      { (* fresh_end M1 = None. *)
        simpl in H.
        discriminate H. } }
    { (* alloc_wires M = None. *)
      simpl in H.
      discriminate H. } }
Qed.

(** [mint_rhs_wires_pres_mem_wires_at]: [mint_rhs_wires] only writes the
    slots it pops from [wires_free]; a slot [s] that is not free in the
    initial memory keeps its cell throughout the minting. This is the
    "the mint is invisible at [s]" fact the [rd_write_result] lemmas build
    on. *)
Local Lemma mint_rhs_wires_pres_mem_wires_at {P : EncParams} {L : Layout}
    (wires : list (nat * nat)) (s : nat) :
  forall (M M' : Memory P L),
  mint_rhs_wires M wires = Some M' -> ~ In s (wires_free M) ->
  mem_wires M' s = mem_wires M s.
Proof.
  induction wires as [| w rest IH]; intros M M' H Hsalloc.
  { (* wires = nil: the memory is unchanged. *)
    unfold mint_rhs_wires in H.
    cbn in H.
    inversion H. subst.
    reflexivity. }
  { (* wires = w :: rest. *)
    simpl in H.
    destruct (alloc_wires M) as [M1 |] eqn:Halloc.
    { (* alloc_wires M = Some M1. *)
      simpl in H.
      destruct (fresh_end M1) as [e1 |] eqn:Hfe.
      { (* fresh_end M1 = Some e1. *)
        simpl in H.
        destruct (fresh_end_excl M1 e1) as [e2 |] eqn:Hfee.
        { (* fresh_end_excl M1 e1 = Some e2. *)
          simpl in H.
          unfold alloc_wires in Halloc.
          cbn in Halloc.
          destruct (wires_free M) as [| s0 rest1].
          { (* wires_free M = nil: alloc_wires fails. *)
            inversion Halloc. }
          { (* wires_free M = s0 :: rest1: the minted slot is [s0]. *)
            injection Halloc as Hm.
            set (entry := (mkWireEntry (min e1 e2) (max e1 e2) : wire_entry P)).
            set (M2 := wires_write M1 s0 entry).
            subst M1.
            change (mint_rhs_wires M2 rest = Some M') in H.
            (* [s <> s0]: [s] is not free in [M]; [s0] is the head of the
                   free list. *)
            assert (Hsne : s <> s0).
            { intros Heq.
              rewrite Heq in Hsalloc.
              apply Hsalloc.
              left.
              reflexivity. }
            (* [s] is not in the tail of the free list either. *)
            assert (Hsrest : ~ In s rest1).
            { intros Hin.
              apply Hsalloc.
              right.
              exact Hin. }
            (* [s] is not free in [M2]: the free list of [M2] is [rest1]. *)
            assert (Hsalloc2 : ~ In s (wires_free M2)).
            { change (wires_free M2) with rest1.
              intros Hin.
              apply Hsrest.
              exact Hin. }
            (* The write at [s0] leaves the cell at [s] unchanged. *)
            assert (Hmem2 : mem_wires M2 s = mem_wires M s).
            { change (mem_wires M2 s) with (mem_update (wire_entry P) (mem_wires M) s0 entry s).
              unfold mem_update.
              simpl.
              destruct (Nat.eqb s s0) eqn:Heq.
              { (* s = s0: contradicts [s <> s0]. *)
                apply (proj1 (Nat.eqb_eq s s0)) in Heq.
                exfalso.
                apply Hsne.
                exact Heq. }
              { (* s <> s0: the cell at [s] is unchanged. *)
                reflexivity. } }
            pose proof (IH M2 M' H Hsalloc2) as Him.
            rewrite Him.
            exact Hmem2. } }
        { (* fresh_end_excl M1 e1 = None. *)
          simpl in H.
          discriminate H. } }
      { (* fresh_end M1 = None. *)
        simpl in H.
        discriminate H. } }
    { (* alloc_wires M = None. *)
      simpl in H.
      discriminate H. } }
Qed.

(** [mint_rhs_wires_length]: [mint_rhs_wires] adds exactly one wires-region
    entry per minted wire: the entry list of the result is the entry list of
    the initial memory extended by one entry per wire. *)
Local Lemma mint_rhs_wires_length {P : EncParams} {L : Layout}
    (wires : list (nat * nat)) :
  forall (M M' : Memory P L),
  wires_wf M -> mint_rhs_wires M wires = Some M' ->
  length (wires_region_entries M') = length (wires_region_entries M) + length wires.
Proof.
  induction wires as [| w rest IH]; intros M M' Hwf H.
  { (* wires = nil: the memory is unchanged. *)
    unfold mint_rhs_wires in H.
    cbn in H.
    inversion H. subst.
    simpl.
    rewrite Nat.add_0_r.
    reflexivity. }
  { (* wires = w :: rest. *)
    simpl in H.
    destruct (alloc_wires M) as [M1 |] eqn:Halloc.
    { (* alloc_wires M = Some M1. *)
      simpl in H.
      destruct (fresh_end M1) as [e1 |] eqn:Hfe.
      { (* fresh_end M1 = Some e1. *)
        simpl in H.
        destruct (fresh_end_excl M1 e1) as [e2 |] eqn:Hfee.
        { (* fresh_end_excl M1 e1 = Some e2. *)
          simpl in H.
          set (entry := (mkWireEntry (min e1 e2) (max e1 e2) : wire_entry P)).
          unfold alloc_wires in Halloc.
          cbn in Halloc.
          destruct (wires_free M) as [| s0 rest1] eqn:Hdestr.
          { (* wires_free M = nil: alloc_wires fails. *)
            inversion Halloc. }
          { (* wires_free M = s0 :: rest1: the minted slot is [s0]. *)
            injection Halloc as Hm.
            set (M2 := wires_write M1 s0 entry).
            change (mint_rhs_wires M2 rest = Some M') in H.
            (* [wires_wf M2]: [alloc_wires] preserves [wires_wf];
                   [wires_write] does not touch [wires_free]. *)
            assert (Halloc2 : alloc_wires M = Some M1).
            { unfold alloc_wires.
              rewrite Hdestr.
              simpl.
              rewrite Hm.
              reflexivity. }
            assert (Hwf1 : wires_wf M1).
            { apply (alloc_wires_pres_wf M M1).
              - exact Hwf.
              - exact Halloc2. }
            assert (Hwf2 : wires_wf M2).
            { change (wires_wf M2) with (wires_wf M1).
              exact Hwf1. }
            (* One entry is added: the structural fact
                   [wires_region_entries_alloc_write]. *)
            assert (Hlen1 : length (wires_region_entries M2) = length (wires_region_entries M) + 1).
            { (* [wires_free M1 = rest1]: [M1] is the result of popping [s0]. *)
              assert (Hff1 : rest1 = wires_free M1).
              { pose proof (f_equal wires_free Hm) as Hm'.
                simpl in Hm'.
                exact Hm'. }
              (* [wires_free M = s0 :: wires_free M1]. *)
              assert (Hfree_eq : wires_free M = s0 :: wires_free M1).
              { rewrite Hdestr.
                rewrite Hff1.
                reflexivity. }
              (* [s0] is not in the tail: the free list has no duplicates. *)
              assert (Hsalloc : ~ In s0 (wires_free M1)).
              { unfold wires_wf in Hwf.
                destruct Hwf as [Hnd _].
                rewrite Hfree_eq in Hnd.
                inversion Hnd.
                assumption. }
              (* [s0] is in range. *)
              assert (Hsdepth : s0 < wires_depth L).
              { unfold wires_wf in Hwf.
                destruct Hwf as [_ Hir].
                apply (Hir s0).
                rewrite Hfree_eq.
                left.
                reflexivity. }
              (* [mem_wires] is unchanged by [alloc_wires]. *)
              assert (Hmem : mem_wires M = mem_wires M1).
              { pose proof (f_equal mem_wires Hm) as Hm'.
                simpl in Hm'.
                exact Hm'. }
              pose proof (wires_region_entries_alloc_write M s0 entry M1 Hfree_eq Hsalloc Hsdepth Hmem) as Hstruct.
              destruct Hstruct as [l1 [l2 [Heq1 Heq2]]].
              change (wires_region_entries M2) with (wires_region_entries (wires_write M1 s0 entry)).
              rewrite Heq2.
              rewrite Heq1.
              rewrite length_app.
              simpl.
              rewrite length_app.
              simpl.
              lia. }
            apply (IH M2 M' Hwf2) in H.
            rewrite H.
            rewrite Hlen1.
            simpl.
            lia. } }
        { (* fresh_end_excl M1 e1 = None. *)
          simpl in H.
          discriminate H. } }
      { (* fresh_end M1 = None. *)
        simpl in H.
        discriminate H. } }
    { (* alloc_wires M = None. *)
      simpl in H.
      discriminate H. } }
Qed.

(* --- The six lemmas --- *)

(** [rd_write_result_oom_in]: if the deallocs succeed but the RHS agent
    allocation fails ([alloc_write_rhs] returns [None]), then
    [rd_write_result] returns [None]. This captures that an IN OOM
    propagates to the top level. *)
Lemma rd_write_result_oom_in {P : EncParams} {L : Layout} (A : Type) (cfg : ReducerCfg A)
    (M : Memory P L) (a1 a2 : nat) (k1 r1 k2 r2 : nat) (r : Rule A)
    (M1 M2 : Memory P L) :
  dealloc_in M a1 k1 r1 = Some M1 ->
  dealloc_in M1 a2 k2 r2 = Some M2 ->
  alloc_write_rhs A cfg M2 (nt_agents (ru_rhs r)) = None ->
  rd_write_result A cfg M a1 a2 k1 r1 k2 r2 r = None.
Proof.
  intros H1 H2 H3.
  unfold rd_write_result.
  rewrite H1.
  simpl.
  rewrite H2.
  simpl.
  rewrite H3.
  simpl.
  reflexivity.
Qed.

(** [rd_write_result_oom_wires]: if the deallocs and RHS agent allocation
    succeed but the wire minting fails ([mint_rhs_wires] returns [None]),
    then [rd_write_result] returns [None]. This captures that a wires OOM
    propagates to the top level. *)
Lemma rd_write_result_oom_wires {P : EncParams} {L : Layout} (A : Type) (cfg : ReducerCfg A)
    (M : Memory P L) (a1 a2 : nat) (k1 r1 k2 r2 : nat) (r : Rule A)
    (M1 M2 M3 : Memory P L) :
  dealloc_in M a1 k1 r1 = Some M1 ->
  dealloc_in M1 a2 k2 r2 = Some M2 ->
  alloc_write_rhs A cfg M2 (nt_agents (ru_rhs r)) = Some M3 ->
  mint_rhs_wires M3 (nt_wires (ru_rhs r)) = None ->
  rd_write_result A cfg M a1 a2 k1 r1 k2 r2 r = None.
Proof.
  intros H1 H2 H3 H4.
  unfold rd_write_result.
  rewrite H1.
  simpl.
  rewrite H2.
  simpl.
  rewrite H3.
  simpl.
  rewrite H4.
  simpl.
  reflexivity.
Qed.

(** [rd_write_result_pres_in_wf]: on success, the write-result phase
    preserves the IN-region well-formedness invariant [in_wf]. The
    deallocs and allocs conserve the tiling (by the B1 allocator
    preservation lemmas); the [agent_write] and [wires_write] operations
    change only [mem_in] and [mem_wires] respectively, which [in_wf] does
    not depend on. *)
Lemma rd_write_result_pres_in_wf {P : EncParams} {L : Layout} (A : Type) (cfg : ReducerCfg A)
    (M : Memory P L) (a1 a2 : nat) (k1 r1 k2 r2 : nat) (r : Rule A) (M' : Memory P L) :
  in_wf M -> 0 < in_word_width L ->
  rd_write_result A cfg M a1 a2 k1 r1 k2 r2 r = Some M' -> in_wf M'.
Proof.
  intros Hwf HW H.
  unfold rd_write_result in H.
  cbn in H.
  destruct (dealloc_in M a1 k1 r1) as [M1 |] eqn:Hd1.
  { (* dealloc_in M a1 k1 r1 = Some M1 *)
    simpl in H.
    destruct (dealloc_in M1 a2 k2 r2) as [M2 |] eqn:Hd2.
    { (* = Some M2 *)
      simpl in H.
      destruct (alloc_write_rhs A cfg M2 (nt_agents (ru_rhs r))) as [M3 |] eqn:Haw.
      { (* = Some M3 *)
        simpl in H.
        destruct (mint_rhs_wires M3 (nt_wires (ru_rhs r))) as [M4 |] eqn:Hmw.
        { (* = Some M4 *)
          simpl in H.
          injection H as Heq. subst M4.
          exact (mint_rhs_wires_pres_in_wf (nt_wires (ru_rhs r)) M3 M'
            (alloc_write_rhs_pres_in_wf A cfg (nt_agents (ru_rhs r)) M2 M3
              (dealloc_in_pres_wf _ _ _ _ _
                (dealloc_in_pres_wf _ _ _ _ _ Hwf HW Hd1) HW Hd2) HW Haw)
            Hmw). }
        { (* mint_rhs_wires = None *)
          simpl in H.
          inversion H. }
      }
      { (* alloc_write_rhs = None *)
        simpl in H.
        inversion H. }
    }
    { (* dealloc_in M1 a2 k2 r2 = None *)
      simpl in H.
      inversion H. }
  }
  { (* dealloc_in M a1 k1 r1 = None *)
    simpl in H.
    inversion H. }
Qed.

(** [rd_write_result_pres_wires_wf]: on success, the write-result phase
    preserves the wires-region normalization invariant [wires_region_wf].
    The deallocs and the RHS agent allocation touch only the IN region,
    which [wires_region_wf] does not depend on; the minted wires have
    canonical entries with fresh endpoints (by construction of
    [fresh_end] / [fresh_end_excl]). *)
Lemma rd_write_result_pres_wires_wf {P : EncParams} {L : Layout} (A : Type) (cfg : ReducerCfg A)
    (M : Memory P L) (a1 a2 : nat) (k1 r1 k2 r2 : nat) (r : Rule A) (M' : Memory P L) :
  wires_wf M -> wires_region_wf M ->
  rd_write_result A cfg M a1 a2 k1 r1 k2 r2 r = Some M' -> wires_region_wf M'.
Proof.
  intros Hwf Hregwf H.
  unfold rd_write_result in H.
  cbn in H.
  destruct (dealloc_in M a1 k1 r1) as [M1 |] eqn:Hd1.
  { (* dealloc_in M a1 k1 r1 = Some M1 *)
    simpl in H.
    (* [wires_region_wf M1] and [wires_wf M1]: the dealloc touches only the
           IN region. *)
    assert (Hregwf1 : wires_region_wf M1).
    { apply (wires_region_wf_of_fields M M1).
      - exact (proj1 (dealloc_in_pres_wires_fields M M1 a1 k1 r1 Hd1)).
      - exact (proj2 (dealloc_in_pres_wires_fields M M1 a1 k1 r1 Hd1)).
      - exact Hregwf. }
    assert (Hwf1 : wires_wf M1).
    { apply (wires_wf_of_fields M M1).
      - exact (proj2 (dealloc_in_pres_wires_fields M M1 a1 k1 r1 Hd1)).
      - exact Hwf. }
    destruct (dealloc_in M1 a2 k2 r2) as [M2 |] eqn:Hd2.
    { (* = Some M2 *)
      simpl in H.
      assert (Hregwf2 : wires_region_wf M2).
      { apply (wires_region_wf_of_fields M1 M2).
        - exact (proj1 (dealloc_in_pres_wires_fields M1 M2 a2 k2 r2 Hd2)).
        - exact (proj2 (dealloc_in_pres_wires_fields M1 M2 a2 k2 r2 Hd2)).
        - exact Hregwf1. }
      assert (Hwf2 : wires_wf M2).
      { apply (wires_wf_of_fields M1 M2).
        - exact (proj2 (dealloc_in_pres_wires_fields M1 M2 a2 k2 r2 Hd2)).
        - exact Hwf1. }
      destruct (alloc_write_rhs A cfg M2 (nt_agents (ru_rhs r))) as [M3 |] eqn:Haw.
      { (* = Some M3 *)
        simpl in H.
        assert (Hregwf3 : wires_region_wf M3).
        { apply (wires_region_wf_of_fields M2 M3).
          - exact (proj1 (alloc_write_rhs_pres_wires_fields A cfg (nt_agents (ru_rhs r)) M2 M3 Haw)).
          - exact (proj2 (alloc_write_rhs_pres_wires_fields A cfg (nt_agents (ru_rhs r)) M2 M3 Haw)).
          - exact Hregwf2. }
        assert (Hwf3 : wires_wf M3).
        { apply (wires_wf_of_fields M2 M3).
          - exact (proj2 (alloc_write_rhs_pres_wires_fields A cfg (nt_agents (ru_rhs r)) M2 M3 Haw)).
          - exact Hwf2. }
        destruct (mint_rhs_wires M3 (nt_wires (ru_rhs r))) as [M4 |] eqn:Hmw.
        { (* = Some M4 *)
          simpl in H.
          injection H as Heq. subst M4.
          exact (mint_rhs_wires_pres_wires_wf (nt_wires (ru_rhs r)) M3 M' Hwf3 Hregwf3 Hmw). }
        { (* mint_rhs_wires = None *)
          simpl in H.
          inversion H. }
      }
      { (* alloc_write_rhs = None *)
        simpl in H.
        inversion H. }
    }
    { (* dealloc_in M1 a2 k2 r2 = None *)
      simpl in H.
      inversion H. }
  }
  { (* dealloc_in M a1 k1 r1 = None *)
    simpl in H.
    inversion H. }
Qed.

(** [rd_write_result_carries_wires]: on success, every wire slot that was
    allocated in the input memory retains its value in the output memory.
    The minting only writes to freshly-allocated slots (popped from
    [wires_free]), never to already-allocated slots. *)
Lemma rd_write_result_carries_wires {P : EncParams} {L : Layout} (A : Type) (cfg : ReducerCfg A)
    (M : Memory P L) (a1 a2 : nat) (k1 r1 k2 r2 : nat) (r : Rule A) (M' : Memory P L)
    (s : nat) :
  rd_write_result A cfg M a1 a2 k1 r1 k2 r2 r = Some M' ->
  ~ In s (wires_free M) -> s < wires_depth L ->
  mem_wires M' s = mem_wires M s.
Proof.
  intros H Hsalloc Hsdepth.
  unfold rd_write_result in H.
  cbn in H.
  destruct (dealloc_in M a1 k1 r1) as [M1 |] eqn:Hd1.
  { (* dealloc_in M a1 k1 r1 = Some M1 *)
    simpl in H.
    pose proof (proj1 (dealloc_in_pres_wires_fields M M1 a1 k1 r1 Hd1)) as Hmw1.
    pose proof (proj2 (dealloc_in_pres_wires_fields M M1 a1 k1 r1 Hd1)) as Hff1.
    destruct (dealloc_in M1 a2 k2 r2) as [M2 |] eqn:Hd2.
    { (* = Some M2 *)
      simpl in H.
      pose proof (proj1 (dealloc_in_pres_wires_fields M1 M2 a2 k2 r2 Hd2)) as Hmw2.
      pose proof (proj2 (dealloc_in_pres_wires_fields M1 M2 a2 k2 r2 Hd2)) as Hff2.
      destruct (alloc_write_rhs A cfg M2 (nt_agents (ru_rhs r))) as [M3 |] eqn:Haw.
      { (* = Some M3 *)
        simpl in H.
        pose proof (proj1 (alloc_write_rhs_pres_wires_fields A cfg (nt_agents (ru_rhs r)) M2 M3 Haw)) as Hmw3.
        pose proof (proj2 (alloc_write_rhs_pres_wires_fields A cfg (nt_agents (ru_rhs r)) M2 M3 Haw)) as Hff3.
        destruct (mint_rhs_wires M3 (nt_wires (ru_rhs r))) as [M4 |] eqn:Hmw.
        { (* = Some M4 *)
          simpl in H.
          injection H as Heq. subst M4.
          (* [mem_wires M3 = mem_wires M]: the IN-region operations conserve
                 the wires cells. *)
          assert (HmwM : mem_wires M3 = mem_wires M).
          { rewrite <- Hmw3.
            rewrite <- Hmw2.
            rewrite <- Hmw1.
            reflexivity. }
          (* [s] is not free in [M3] either. *)
          assert (Hsalloc3 : ~ In s (wires_free M3)).
          { intros Hin.
            rewrite <- Hff3 in Hin.
            rewrite <- Hff2 in Hin.
            rewrite <- Hff1 in Hin.
            apply Hsalloc.
            exact Hin. }
          pose proof (mint_rhs_wires_pres_mem_wires_at (nt_wires (ru_rhs r)) s M3 M' Hmw Hsalloc3) as Hfinal.
          rewrite Hfinal.
          rewrite <- HmwM.
          reflexivity. }
        { (* mint_rhs_wires = None *)
          simpl in H.
          inversion H. }
      }
      { (* alloc_write_rhs = None *)
        simpl in H.
        inversion H. }
    }
    { (* dealloc_in M1 a2 k2 r2 = None *)
      simpl in H.
      inversion H. }
  }
  { (* dealloc_in M a1 k1 r1 = None *)
    simpl in H.
    inversion H. }
Qed.

(** [rd_write_result_mints_rhs_wires]: on success, the number of wires
    in the output memory equals the number in the input memory plus the
    number of RHS wires (one minted wire per RHS wire). The premise
    [wires_wf M] is required for the minting length count: it guarantees
    the free list is duplicate-free and in range, so each minted slot is
    distinct and contributes exactly one new entry. *)
Lemma rd_write_result_mints_rhs_wires {P : EncParams} {L : Layout} (A : Type) (cfg : ReducerCfg A)
    (M : Memory P L) (a1 a2 : nat) (k1 r1 k2 r2 : nat) (r : Rule A) (M' : Memory P L) :
  wires_wf M ->
  rd_write_result A cfg M a1 a2 k1 r1 k2 r2 r = Some M' ->
  length (wires_region_entries M') =
    length (wires_region_entries M) + length (nt_wires (ru_rhs r)).
Proof.
  intros Hwf H.
  unfold rd_write_result in H.
  cbn in H.
  destruct (dealloc_in M a1 k1 r1) as [M1 |] eqn:Hd1.
  { (* dealloc_in M a1 k1 r1 = Some M1 *)
    simpl in H.
    pose proof (proj1 (dealloc_in_pres_wires_fields M M1 a1 k1 r1 Hd1)) as Hmw1.
    pose proof (proj2 (dealloc_in_pres_wires_fields M M1 a1 k1 r1 Hd1)) as Hff1.
    destruct (dealloc_in M1 a2 k2 r2) as [M2 |] eqn:Hd2.
    { (* = Some M2 *)
      simpl in H.
      pose proof (proj1 (dealloc_in_pres_wires_fields M1 M2 a2 k2 r2 Hd2)) as Hmw2.
      pose proof (proj2 (dealloc_in_pres_wires_fields M1 M2 a2 k2 r2 Hd2)) as Hff2.
      destruct (alloc_write_rhs A cfg M2 (nt_agents (ru_rhs r))) as [M3 |] eqn:Haw.
      { (* = Some M3 *)
        simpl in H.
        pose proof (proj1 (alloc_write_rhs_pres_wires_fields A cfg (nt_agents (ru_rhs r)) M2 M3 Haw)) as Hmw3.
        pose proof (proj2 (alloc_write_rhs_pres_wires_fields A cfg (nt_agents (ru_rhs r)) M2 M3 Haw)) as Hff3.
        (* [mem_wires M = mem_wires M3] and [wires_free M = wires_free M3]:
               the IN-region operations conserve the wires region. *)
        assert (HmwM : mem_wires M = mem_wires M3).
        { rewrite Hmw1.
          rewrite Hmw2.
          rewrite Hmw3.
          reflexivity. }
        assert (HffM : wires_free M = wires_free M3).
        { rewrite Hff1.
          rewrite Hff2.
          rewrite Hff3.
          reflexivity. }
        (* [wires_wf M3]. *)
        assert (Hwf3 : wires_wf M3).
        { apply (wires_wf_of_fields M M3).
          - exact HffM.
          - exact Hwf. }
        (* The entry list of [M3] is that of [M]. *)
        assert (Hlen3 : length (wires_region_entries M3) = length (wires_region_entries M)).
        { rewrite (wires_region_entries_same_state M M3 HmwM HffM).
          reflexivity. }
        destruct (mint_rhs_wires M3 (nt_wires (ru_rhs r))) as [M4 |] eqn:Hmw.
        { (* = Some M4 *)
          simpl in H.
          injection H as Heq. subst M4.
          pose proof (mint_rhs_wires_length (nt_wires (ru_rhs r)) M3 M' Hwf3 Hmw) as Hlen.
          rewrite Hlen.
          rewrite Hlen3.
          reflexivity. }
        { (* mint_rhs_wires = None *)
          simpl in H.
          inversion H. }
      }
      { (* alloc_write_rhs = None *)
        simpl in H.
        inversion H. }
    }
    { (* dealloc_in M1 a2 k2 r2 = None *)
      simpl in H.
      inversion H. }
  }
  { (* dealloc_in M a1 k1 r1 = None *)
    simpl in H.
    inversion H. }
Qed.


(**************************************************************************)
(** ** Phase 5: update stack *)

(** [rd_update_stack A cfg M new_pairs] is **phase 5 — update stack**: it
    pushes the new active pairs [new_pairs] onto the active-pairs stack, one
    by one (in list order), via repeated [ap_push] (B2). It returns [None]
    (the OOM_AP signal) when a push overflows the stack (the stack is full).
    On success it returns [Some M'] where [M'] is [M] with all of
    [new_pairs] pushed onto the stack (the height incremented by
    [length new_pairs]).

    The parameters [A] and [cfg] are carried for uniformity with the other
    phase helpers; they are not used by this phase (the pairs are already
    computed by [new_active_pairs]). *)
Fixpoint rd_update_stack {P : EncParams} {L : Layout} (A : Type) (cfg : ReducerCfg A)
    (M : Memory P L) (new_pairs : list (ap_cell P)) : option (Memory P L) :=
  match new_pairs with
  | nil => Some M
  | c :: rest =>
      match ap_push M c with
      | None => None
      | Some M' => rd_update_stack A cfg M' rest
      end
  end.

(**************************************************************************)
(** ** New active pairs (the main–main links) *)

(** After the splice (phase 4), the **new active pairs** are the
    **main–main links** present in the memory: an agent [a] whose main port
    (port 0) is connected to another agent [b]'s main port (port 0), and
    [b]'s main port references back to [a] on port 0. Each unordered pair is
    emitted once (deduplicated by the [a < b] guard). The type hint
    ([ap_hint]) is the encoded type of one of the agents (the type of [b] as
    recorded in [a]'s main port field).

    The helpers below are [Local] definition scaffolding for
    [new_active_pairs]. *)

(* [agent_dims_aux a alloc] scans the allocator-state list [alloc] for the
   entry whose start word is [a], returning its (payload width, arity), or
   [None] if absent. *)
Local Fixpoint agent_dims_aux (a : nat) (alloc : list (nat * nat * nat)) : option (nat * nat) :=
  match alloc with
  | nil => None
  | p :: rest =>
      match p with
      | (a', k, r) =>
          if Nat.eqb a' a then Some (k, r)
          else agent_dims_aux a rest
      end
  end.

(** [agent_dims M a] is the (payload width, arity) of the agent whose start
    word is [a], looked up in the IN allocator state ([in_alloc M]); it is
    [None] when [a] is not the start word of an allocated agent. This is the
    inverse of the allocation: given a start word, recover the (payload
    width, arity) that was allocated there. *)
Definition agent_dims {P : EncParams} {L : Layout} (M : Memory P L) (a : nat) : option (nat * nat) :=
  agent_dims_aux a (in_alloc M).

(** [main_port_of M a] is the **main port field** (port 0) of the agent whose
    start word is [a], or [None] when [a] is not an allocated agent. The main
    port is port 0 of the agent (the port that carries the agent's principal
    connection). *)
Definition main_port_of {P : EncParams} {L : Layout} (M : Memory P L) (a : nat) : option (port_field P) :=
  match agent_dims M a with
  | Some (k, r) => Some (agent_pf (mem_in M) (in_word_width L) P k a 0)
  | None => None
  end.

(** [main_main_link M a b] is [true] when the main port (port 0) of agent [a]
    is connected to the main port (port 0) of agent [b] **and vice versa**:
    both main ports are connected ([pf_flag = true]), each references the
    other ([pf_addr]), and both are on port 0 ([pf_port = 0]). This is the
    **main–main link** predicate: it characterizes exactly the pairs that
    [new_active_pairs] emits. *)
Definition main_main_link {P : EncParams} {L : Layout} (M : Memory P L) (a b : nat) : bool :=
  match main_port_of M a, main_port_of M b with
  | Some pa, Some pb =>
      (pf_flag pa && Nat.eqb (pf_addr pa) b && Nat.eqb (pf_port pa) 0)
      && (pf_flag pb && Nat.eqb (pf_addr pb) a && Nat.eqb (pf_port pb) 0)
  | _, _ => false
  end.

(* [agent_words M] is the list of start words of the allocated agents. *)
Local Definition agent_words {P : EncParams} {L : Layout} (M : Memory P L) : list nat :=
  map (fun (p : nat * nat * nat) => fst (fst p)) (in_alloc M).

(* [hint_of M a b] is the encoded type of one of the agents [a], [b] (the
   type of [b] as recorded in [a]'s main port field); [0] if [a]'s main port
   is not available. *)
Local Definition hint_of {P : EncParams} {L : Layout} (M : Memory P L) (a b : nat) : nat :=
  match main_port_of M a with
  | Some pa => pf_type pa
  | None => 0
  end.

(* [links_from M a ws] is the list of active-pair records for the main-main
   links from agent [a] to agents [b] in [ws] with [a < b]. *)
Local Fixpoint links_from {P : EncParams} {L : Layout} (M : Memory P L) (a : nat) (ws : list nat) : list (ap_cell P) :=
  match ws with
  | nil => nil
  | b :: rest =>
      if Nat.ltb a b && main_main_link M a b then
        (mkApCell a b (hint_of M a b)) :: links_from M a rest
      else
        links_from M a rest
  end.

(* [new_active_pairs_rec M ws] is the list of active-pair records for all
   main-main links among the agents in [ws] (each unordered pair emitted
   once, by the [a < b] guard). *)
Local Fixpoint new_active_pairs_rec {P : EncParams} {L : Layout} (M : Memory P L) (ws : list nat) : list (ap_cell P) :=
  match ws with
  | nil => nil
  | a :: rest => links_from M a ws ++ new_active_pairs_rec M rest
  end.

(** [new_active_pairs A cfg M] is the list of **new active pairs** present
    in the memory [M] (after the splice): the main–main links (an agent [a]
    whose main port (port 0) is connected to another agent [b]'s main port
    (port 0), and [b]'s main port references back to [a] on port 0). Each
    unordered pair is emitted once (deduplicated by the [a < b] guard). The
    type hint ([ap_hint]) is the encoded type of one of the agents (the type
    of [b] as recorded in [a]'s main port field).

    The parameters [A] and [cfg] are carried for uniformity with the other
    phase helpers; they are not used by this function. *)
Definition new_active_pairs {P : EncParams} {L : Layout} (A : Type) (cfg : ReducerCfg A) (M : Memory P L) : list (ap_cell P) :=
  new_active_pairs_rec M (agent_words M).

(**************************************************************************)
(** ** Cycle accounting *)

(* The **cycle accounting** assigns a cycle cost to every transfer the step
   performs and sums them to the step's total cycle count. The transfer
   **sizes** are expressed in bits, in terms of the record bit-widths
   ([ap_cell_bits], [wire_entry_bits]) and the agent bit-widths ([agent_bits],
   B1); the **cycle cost** of a transfer reuses [transfer_cycles] /
   [data_cycles] (B2) — they are not redefined here.

   The bit-widths of the [ap_cell] and [wire_entry] records are derived from
   the field bounds of [P]: an [ap_cell] carries two [ep_l]-bit virtual
   addresses and one [ep_n]-bit type hint, and a [wire_entry] carries two
   [ep_l]-bit endpoints. *)

(** [ap_cell_bits P] is the bit-width of an [ap_cell P] record: the two
    [ep_l]-bit virtual addresses ([ap_va1], [ap_va2]) plus the [ep_n]-bit type
    hint ([ap_hint]), i.e. [2 * ep_l P + ep_n P]. *)
Definition ap_cell_bits (P : EncParams) : nat := 2 * ep_l P + ep_n P.

(** [wire_entry_bits P] is the bit-width of a [wire_entry P] record: the two
    [ep_l]-bit endpoints ([we_a], [we_b]), i.e. [2 * ep_l P]. *)
Definition wire_entry_bits (P : EncParams) : nat := 2 * ep_l P.

(** [agent_dims_default M a] is the (payload width, arity) of the agent whose
    start word is [a], or [(0, 0)] when [a] is not an allocated agent (i.e.
    [agent_dims M a = None]). This is the total-function version of
    [agent_dims] used by the cycle accounting: a missing agent contributes the
    zero size rather than aborting the size computation. *)
Definition agent_dims_default {P : EncParams} {L : Layout} (M : Memory P L) (a : nat) : nat * nat :=
  match agent_dims M a with
  | Some d => d
  | None => (0, 0)
  end.

(** [rhs_agent_sizes P cfg r] is the list of the bit-sizes of the rule [r]'s
    RHS agents: for each RHS agent label [α], the size is
    [agent_bits P (rc_k cfg (tc_enc (rc_codec cfg) α)) (sys_arity (rc_sys cfg)
    α)] — the payload width [rc_k] of [α]'s encoded type and its arity
    [sys_arity]. This is the subexpression the write-result phase's transfer
    sizes use. *)
Definition rhs_agent_sizes (P : EncParams) {A : Type} (cfg : ReducerCfg A) (r : Rule A) : list nat :=
  map (fun p => agent_bits P (rc_k cfg (tc_enc (rc_codec cfg) (snd p))) (sys_arity (rc_sys cfg) (snd p)))
      (nt_agents (ru_rhs r)).

(** [step_transfer_sizes cfg M c t1 t2 r] is the list of the **sizes** (in
    bits) of every transfer the step performs, in transfer order:
    (1) load the active-pair record [c] (size [ap_cell_bits P]);
    (2) load agent 1 (size [agent_bits P k1 r1], where [(k1, r1)] is
        [agent_dims_default M (ap_va1 c)]);
    (3) load agent 2 (size [agent_bits P k2 r2], where [(k2, r2)] is
        [agent_dims_default M (ap_va2 c)]);
    (4) write each RHS agent (sizes [rhs_agent_sizes P cfg r]);
    (5) mint each RHS wire (size [wire_entry_bits P] per wire);
    (6) push each new active pair (size [ap_cell_bits P] per new pair).

    The sizes are read from the **input** memory [M]: the agent dimensions are
    looked up in [M] (the pop of phase 1 leaves the IN allocator state
    untouched, so [M] and the post-pop memory agree on [agent_dims]), and the
    new-pair count is [length (new_active_pairs A cfg M)]. The list is always
    non-empty (it begins with the load-pair transfer). *)
Definition step_transfer_sizes {P : EncParams} {L : Layout} (A : Type) (cfg : ReducerCfg A)
    (M : Memory P L) (c : ap_cell P) (t1 t2 : nat) (r : Rule A) : list nat :=
  let d1 := agent_dims_default M (ap_va1 c) in
  let d2 := agent_dims_default M (ap_va2 c) in
  ap_cell_bits P
  :: agent_bits P (fst d1) (snd d1)
  :: agent_bits P (fst d2) (snd d2)
  :: (rhs_agent_sizes P cfg r
      ++ repeat (wire_entry_bits P) (length (nt_wires (ru_rhs r)))
      ++ repeat (ap_cell_bits P) (length (new_active_pairs A cfg M))).

(** [step_transfer_cycle_list cfg ch M c t1 t2 r] is the list of the **cycle
    costs** of the step's transfers: [map (transfer_cycles ch)] over
    [step_transfer_sizes]. Each entry is [2 + data_cycles size (ch_width ch)]
    (the handshake overhead plus the data cycles, B2). *)
Definition step_transfer_cycle_list {P : EncParams} {L : Layout} (A : Type) (cfg : ReducerCfg A)
    (ch : Channel) (M : Memory P L) (c : ap_cell P) (t1 t2 : nat) (r : Rule A) : list nat :=
  map (transfer_cycles ch) (step_transfer_sizes A cfg M c t1 t2 r).

(** [step_cycles cfg ch M c t1 t2 r] is the **total number of cycles** the step
    performs: the sum of the cycle costs of its transfers, i.e.
    [list_sum (step_transfer_cycle_list ...)]. This refines [reduce_step]'s
    cycle count (the success case returns [step_cycles] instead of the
    placeholder [0]). *)
Definition step_cycles {P : EncParams} {L : Layout} (A : Type) (cfg : ReducerCfg A)
    (ch : Channel) (M : Memory P L) (c : ap_cell P) (t1 t2 : nat) (r : Rule A) : nat :=
  list_sum (step_transfer_cycle_list A cfg ch M c t1 t2 r).

(** [step_cycles_sum]: [step_cycles] is the sum of the [transfer_cycles] of the
    transfer sizes — by construction ([step_cycles] is defined as
    [list_sum (map (transfer_cycles ch) (step_transfer_sizes ...))]). *)
Lemma step_cycles_sum {P : EncParams} {L : Layout} (A : Type) (cfg : ReducerCfg A) (ch : Channel)
    (M : Memory P L) (c : ap_cell P) (t1 t2 : nat) (r : Rule A) :
  step_cycles A cfg ch M c t1 t2 r =
    list_sum (map (transfer_cycles ch) (step_transfer_sizes A cfg M c t1 t2 r)).
Proof.
  unfold step_cycles, step_transfer_cycle_list.
  reflexivity.
Qed.

(* [list_sum_pos_head]: the sum of a list whose head is positive is positive
   (the tail is a [nat], hence non-negative). *)
Local Lemma list_sum_pos_head (a : nat) (l : list nat) : a > 0 -> list_sum (a :: l) > 0.
Proof.
  intros Ha.
  cbn.
  lia.
Qed.

(* [list_sum_map_pos_head]: the sum of [map f (x :: l)] is positive when every
   [f _] is positive (the head [f x] is positive and the tail is a [nat]). *)
Local Lemma list_sum_map_pos_head {A} (f : A -> nat) (Hf : forall x, f x > 0) (x : A) (l : list A) :
  list_sum (map f (x :: l)) > 0.
Proof.
  assert (H : map f (x :: l) = f x :: map f l).
  { cbn. reflexivity. }
  rewrite H.
  apply list_sum_pos_head.
  apply Hf.
Qed.

(* [list_sum_map_pos]: the sum of [map f l] is positive when [l] is non-empty
   and every [f _] is positive. *)
Local Lemma list_sum_map_pos {A} (f : A -> nat) (Hf : forall x, f x > 0) (l : list A) (Hne : l <> nil) :
  list_sum (map f l) > 0.
Proof.
  destruct l as [|x l].
  - exfalso. apply Hne. reflexivity.
  - apply list_sum_map_pos_head. apply Hf.
Qed.

(** [step_cycles_pos]: when the channel width is positive, [step_cycles] is
    positive. The transfer-size list is always non-empty (it begins with the
    load-pair transfer), and every transfer takes [2 + data_cycles ... >= 2]
    cycles, so the sum of the cycle costs is positive. *)
Lemma step_cycles_pos {P : EncParams} {L : Layout} (A : Type) (cfg : ReducerCfg A) (ch : Channel)
    (M : Memory P L) (c : ap_cell P) (t1 t2 : nat) (r : Rule A) :
  ch_width ch > 0 -> step_cycles A cfg ch M c t1 t2 r > 0.
Proof.
  intro Hw.
  unfold step_cycles, step_transfer_cycle_list.
  apply list_sum_map_pos.
  - (* Every transfer takes [2 + data_cycles ... >= 2] cycles. *)
    intros. unfold transfer_cycles, data_cycles. lia.
  - (* The size list is non-empty (it begins with the load-pair transfer). *)
    unfold step_transfer_sizes.
    cbn.
    intros Hnil.
    discriminate Hnil.
Qed.

(**************************************************************************)
(** ** The main reducer: reduce_step *)

(** [reduce_step A cfg ch M st] is the **main reducer**: it composes the five
    phases of the multi-cycle step state machine:
    (1) **load pair** — pop the top active-pair record ([rd_load_pair]);
    (2) **load both agents** — recover the (encoded) types of the two agents
        named by that record ([rd_load_agents]);
    (3) **apply rule** — decode the two types to labels and look up the rule
        for that pair in the rule table ([rd_apply_rule]);
    (4) **write result** — splice the rule's RHS into memory
        ([rd_write_result]);
    (5) **update stack** — push the new active pairs (the main–main links
        created by the splice, [new_active_pairs]) onto the active-pairs
        stack ([rd_update_stack]).

    **Outcomes.** The step is a **total function** (it always returns a
    memory + status + cycle count); OOM is signalled through the status, not
    through an exception:
    * **No reduction** (empty stack, stale pair, or non-reducible pair): the
      memory is unchanged apart from the pop (the popped record is discarded),
      the status is unchanged, and the cycle count is [0] (no successful
      reduction, so no full step is counted). A **stale pair** is one whose
      agents' types are not both recoverable ([rd_load_agents] returns [None])
      or whose agents are not both allocated (their (payload width, arity) are
      not found in the IN allocator state); a **non-reducible pair** is one
      for which the rule table has no rule ([rd_apply_rule] returns [None]).
    * **OOM** (IN, wires, or AP region full): the memory is the post-pop,
      pre-splice memory (the splice is treated as **atomic** on failure — no
      partial changes are retained), the status is [st_failed] with the
      corresponding error code ([OOM_IN] / [OOM_WIRES] / [OOM_AP]), and the
      cycle count is [0] (the step did not complete, so no full step is
      counted). The IN-vs-wires code is determined by re-running the splice's
      allocation steps and reporting the first that fails.
    * **Success**: the memory is the post-splice, post-push memory, the
      status is [st_in_progress (n + 1)] (the reduction count incremented),
      and the cycle count is [step_cycles cfg ch M c t1 t2 r] — the total
      cycles of the step's transfers (the cycle-accounting section above).

    **Precondition.** [reduce_step] is only called when the status is
    [st_in_progress n] (the reduction is in progress); the reduction count
    [n] is extracted from the input status (a non-[st_in_progress] status
    yields the fallback count [0], but such a call is outside the
    precondition). *)
Definition reduce_step {P : EncParams} {L : Layout} (A : Type) (cfg : ReducerCfg A) (ch : Channel) (M : Memory P L) (st : status P) : Memory P L * status P * nat :=
  let n := match st with
           | st_in_progress _ n0 => n0
           | _ => 0
           end in
  match rd_load_pair M with
  | None => (M, st, 0)
  | Some (c, M1) =>
      match rd_load_agents M1 c with
      | None => (M1, st, 0)
      | Some (t1, t2) =>
          match rd_apply_rule A cfg t1 t2 with
          | None => (M1, st, 0)
          | Some r =>
              let a1 := ap_va1 c in
              let a2 := ap_va2 c in
              match agent_dims M1 a1, agent_dims M1 a2 with
              | None, _ => (M1, st, 0)
              | _, None => (M1, st, 0)
              | Some (k1, r1), Some (k2, r2) =>
                  match rd_write_result A cfg M1 a1 a2 k1 r1 k2 r2 r with
                  | None =>
                      let code :=
                        match dealloc_in M1 a1 k1 r1 with
                        | None => OOM_IN
                        | Some M1' =>
                            match dealloc_in M1' a2 k2 r2 with
                            | None => OOM_IN
                            | Some M2' =>
                                match alloc_write_rhs A cfg M2' (nt_agents (ru_rhs r)) with
                                | None => OOM_IN
                                | Some _ => OOM_WIRES
                                end
                            end
                        end in
                      (M1, st_failed P code n, 0)
                  | Some M2 =>
                      let new_pairs := new_active_pairs A cfg M2 in
                      match rd_update_stack A cfg M2 new_pairs with
                      | None => (M2, st_failed P OOM_AP n, 0)
                      | Some M3 => (M3, st_in_progress P (n + 1), step_cycles A cfg ch M c t1 t2 r)
                      end
                  end
              end
          end
      end
  end.

(**************************************************************************)
(** ** Phase 5: lemmas *)

(* [rd_update_stack_pres_below]: a successful [rd_update_stack] leaves every
   word at or below the initial height unchanged (the pushes only write to
   words strictly above the initial height). This is the "the pushes are
   invisible below the old top" fact the soundness lemma builds on. *)
Local Lemma rd_update_stack_pres_below {P : EncParams} {L : Layout} (A : Type) (cfg : ReducerCfg A)
    (M : Memory P L) (new_pairs : list (ap_cell P)) (M' : Memory P L) :
  rd_update_stack A cfg M new_pairs = Some M' ->
  forall w, w <= ap_height M -> (mem_ap M') w = (mem_ap M) w.
Proof.
  revert M M'.
  induction new_pairs as [| c rest IH]; intros M M' H w Hw.
  { (* new_pairs = nil: M' = M. *)
    simpl in H.
    injection H as Heq. subst M'.
    reflexivity. }
  { (* new_pairs = c :: rest. *)
    simpl in H.
    destruct (ap_push M c) as [M1 |] eqn:Hpush.
    { (* ap_push M c = Some M1. *)
      simpl in H.
      pose proof (ap_push_sound M c M1 Hpush) as Hps.
      destruct Hps as [Hh1 Hbc].
      destruct Hbc as [_ Hrest].
      (* w <= ap_height M < ap_height M + 1, so w <> ap_height M + 1. *)
      assert (Hwne : w <> ap_height M + 1).
      { intros Heq.
        rewrite Heq in Hw.
        lia. }
      (* (mem_ap M1) w = (mem_ap M) w (the push only writes to ap_height M + 1). *)
      pose proof (Hrest w Hwne) as Hm1.
      (* w <= ap_height M1 (since ap_height M1 = ap_height M + 1). *)
      assert (Hw1 : w <= ap_height M1).
      { rewrite Hh1.
        lia. }
      (* (mem_ap M') w = (mem_ap M1) w (by IH). *)
      pose proof (IH M1 M' H w Hw1) as Hm.
      rewrite Hm.
      exact Hm1. }
    { (* ap_push M c = None. *)
      simpl in H.
      discriminate H. } }
Qed.

(** [rd_update_stack_oom]: [rd_update_stack A cfg M new_pairs = None]
    **iff** (given the stack is sane) pushing all of [new_pairs] would
    overflow the stack, i.e. [ap_height M + length new_pairs > ap_capacity
    L]. This reuses B2's [ap_push_oom] (a push fails exactly when the stack
    is full). *)
Lemma rd_update_stack_oom {P : EncParams} {L : Layout} (A : Type) (cfg : ReducerCfg A) (M : Memory P L) (new_pairs : list (ap_cell P)) :
  ap_height_sane M ->
  rd_update_stack A cfg M new_pairs = None <-> ap_height M + length new_pairs > ap_capacity L.
Proof.
  revert M.
  induction new_pairs as [| c rest IH]; intros M Hsane.
  { (* new_pairs = nil: rd_update_stack = Some M (never None); and
        ap_height M + 0 > ap_capacity L is false (sane). *)
    split.
    - intro Hnone.
      simpl in Hnone.
      inversion Hnone.
    - intro Hgt.
      unfold ap_height_sane in Hsane.
      simpl in Hgt.
      lia. }
  { (* new_pairs = c :: rest. *)
    split.
    - (* Forward: rd_update_stack A cfg M (c :: rest) = None. *)
      intro Hnone.
      simpl in Hnone.
      destruct (ap_push M c) as [M1 |] eqn:Hpush.
      { (* ap_push M c = Some M1: the recursion on [rest] fails. *)
        assert (Hsane1 : ap_height_sane M1).
        { apply (ap_push_pres_sane M c M1).
          - exact Hsane.
          - exact Hpush. }
        apply (proj1 (IH M1 Hsane1)) in Hnone.
        pose proof (ap_push_sound M c M1 Hpush) as Hps.
        destruct Hps as [Hh _].
        assert (Heq : ap_height M1 + length rest = ap_height M + S (length rest)).
        { rewrite Hh.
          lia. }
        rewrite Heq in Hnone.
        exact Hnone. }
      { (* ap_push M c = None: the stack is full. *)
        apply (proj1 (ap_push_oom M c)) in Hpush.
        unfold ap_full in Hpush.
        rewrite Hpush.
        (* Goal: ap_capacity L + S (length rest) > ap_capacity L. *)
        simpl.
        apply (Nat.le_lt_trans _ (ap_capacity L + length rest) _).
        { apply Nat.le_add_r. }
        { lia. } }
    - (* Backward: ap_height M + S (length rest) > ap_capacity L. *)
      intro Hgt.
      simpl.
      destruct (ap_push M c) as [M1 |] eqn:Hpush.
      { (* ap_push M c = Some M1. *)
        pose proof (ap_push_sound M c M1 Hpush) as Hps.
        destruct Hps as [Hh _].
        assert (Hsane1 : ap_height_sane M1).
        { apply (ap_push_pres_sane M c M1).
          - exact Hsane.
          - exact Hpush. }
        assert (Hgt1 : ap_height M1 + length rest > ap_capacity L).
        { assert (Heq : ap_height M1 + length rest = ap_height M + S (length rest)).
          { rewrite Hh.
            lia. }
          rewrite Heq.
          exact Hgt. }
        apply (proj2 (IH M1 Hsane1)) in Hgt1.
        exact Hgt1. }
      { (* ap_push M c = None: rd_update_stack = None. *)
        reflexivity. }
  }
Qed.

(** [rd_update_stack_sound]: on success, the height is incremented by
    [length new_pairs], and the [i]-th pushed pair (0-indexed) is at word
    [ap_height M + 1 + i] (the pushed pairs sit on top of the stack, in list
    order). This reuses B2's [ap_push_sound]. *)
Lemma rd_update_stack_sound {P : EncParams} {L : Layout} (A : Type) (cfg : ReducerCfg A) (M : Memory P L) (new_pairs : list (ap_cell P)) (M' : Memory P L) :
  rd_update_stack A cfg M new_pairs = Some M' ->
  ap_height M' = ap_height M + length new_pairs
  /\ forall i, i < length new_pairs -> (mem_ap M') (ap_height M + 1 + i) = nth i new_pairs (mkApCell 0 0 0).
Proof.
  revert M M'.
  induction new_pairs as [| c rest IH]; intros M M' H.
  { (* new_pairs = nil: rd_update_stack = Some M, so M' = M. *)
    simpl in H.
    injection H as Heq. subst M'.
    split.
    - simpl.
      rewrite Nat.add_0_r.
      reflexivity.
    - intros i Hi.
      exfalso.
      simpl in Hi.
      lia. }
  { (* new_pairs = c :: rest. *)
    simpl in H.
    destruct (ap_push M c) as [M1 |] eqn:Hpush.
    { (* ap_push M c = Some M1: the recursion on [rest] succeeds. *)
      simpl in H.
      (* H : rd_update_stack A cfg M1 rest = Some M'. *)
      pose proof (ap_push_sound M c M1 Hpush) as Hps.
      destruct Hps as [Hh1 Hbc].
      destruct Hbc as [Hcell _].
      assert (Hw1 : ap_height M + 1 <= ap_height M1).
      { rewrite Hh1.
        lia. }
      pose proof (rd_update_stack_pres_below A cfg M1 rest M' H (ap_height M + 1) Hw1) as Hm0.
      apply (IH M1) in H.
      destruct H as [Hh Htop].
      split.
      { (* ap_height M' = ap_height M + S (length rest). *)
        rewrite Hh.
        assert (Heq : ap_height M1 + length rest = ap_height M + S (length rest)).
        { rewrite Hh1.
          clear Hh Htop Hcell Hw1 Hm0 Hpush.
          lia. }
        rewrite Heq.
        reflexivity. }
      { (* forall i, i < S (length rest) -> (mem_ap M') (ap_height M + 1 + i)
              = nth i (c :: rest) _. *)
        intros i Hi.
        destruct i as [| i0].
        { (* i = 0: the word is ap_height M + 1, which holds c and is
              untouched by the subsequent pushes. *)
          simpl.
          rewrite Nat.add_0_r.
          rewrite Hm0.
          exact Hcell. }
        { (* i = S i0: the word is ap_height M + 1 + S i0 = ap_height M1 + 1 + i0. *)
          simpl.
          assert (Hi0 : i0 < length rest).
          { simpl in Hi.
            clear Hh Htop Hcell Hw1 Hm0 Hpush Hh1 M M' M1 c.
            lia. }
          assert (Heqidx : ap_height M + 1 + S i0 = ap_height M1 + 1 + i0).
          { rewrite Hh1.
            simpl.
            lia. }
          rewrite Heqidx.
          rewrite (Htop i0 Hi0).
          simpl.
          reflexivity. } } }
    { (* ap_push M c = None: contradicts Some M'. *)
      simpl in H.
      discriminate H. }
  }
Qed.

(**************************************************************************)
(** ** Soundness of new_active_pairs *)

(** [links_from_sound]: every cell emitted by [links_from M a ws] is
    [mkApCell a b (hint_of M a b)] for some [b] such that [a] and [b] are
    main–main linked. This is the building block for
    [new_active_pairs_sound]. *)
Local Lemma links_from_sound {P : EncParams} {L : Layout} (M : Memory P L) (a : nat) (ws : list nat) (c : ap_cell P) :
  In c (links_from M a ws) ->
  exists b : nat, c = mkApCell a b (hint_of M a b) /\ main_main_link M a b = true.
Proof.
  induction ws as [| w rest IH]; intros H.
  { (* ws = nil: links_from M a nil = nil. *)
    simpl in H.
    inversion H. }
  { (* ws = w :: rest. *)
    simpl in H.
    assert (Hlt : Nat.ltb a w = true \/ Nat.ltb a w = false).
    { destruct (Nat.ltb a w); [left | right]; reflexivity. }
    destruct Hlt as [Hlt | Hlt].
    { (* a < w = true. *)
      rewrite Hlt in H.
      simpl in H.
      assert (Hlink : main_main_link M a w = true \/ main_main_link M a w = false).
      { destruct (main_main_link M a w); [left | right]; reflexivity. }
      destruct Hlink as [Hlink | Hlink].
      { (* main_main_link = true: the head is mkApCell a w (hint_of M a w). *)
        rewrite Hlink in H.
        simpl in H.
        destruct H as [Hhead | Htail].
        { (* c = mkApCell a w (hint_of M a w). *)
          subst c.
          exists w.
          split.
          { reflexivity. }
          { exact Hlink. } }
        { (* c is in the tail. *)
          apply IH in Htail.
          exact Htail. } }
      { (* main_main_link = false: links_from M a (w :: rest) = links_from M a rest. *)
        rewrite Hlink in H.
        simpl in H.
        apply IH in H.
        exact H. } }
    { (* a < w = false: links_from M a (w :: rest) = links_from M a rest. *)
      rewrite Hlt in H.
      simpl in H.
      apply IH in H.
      exact H. }
  }
Qed.

(** [new_active_pairs_rec_sound]: every cell emitted by
    [new_active_pairs_rec M ws] is [mkApCell a b (hint_of M a b)] for some
    [a], [b] that are main–main linked. *)
Local Lemma new_active_pairs_rec_sound {P : EncParams} {L : Layout} (M : Memory P L) (ws : list nat) (c : ap_cell P) :
  In c (new_active_pairs_rec M ws) ->
  exists a b : nat, c = mkApCell a b (hint_of M a b) /\ main_main_link M a b = true.
Proof.
  induction ws as [| a rest IH]; intros H.
  { (* ws = nil: new_active_pairs_rec M nil = nil. *)
    simpl in H.
    inversion H. }
  { (* ws = a :: rest. *)
    simpl in H.
    (* H : In c (links_from M a (a :: rest) ++ new_active_pairs_rec M rest). *)
    apply List.in_app_or in H.
    destruct H as [Hleft | Hright].
    { (* c is in links_from M a (a :: rest). *)
      pose proof (links_from_sound M a (a :: rest) c Hleft) as Hls.
      destruct Hls as [b Hconj].
      exists a, b.
      exact Hconj. }
    { (* c is in new_active_pairs_rec M rest. *)
      apply IH in Hright.
      exact Hright. }
  }
Qed.

(** [new_active_pairs_sound]: every active pair emitted by
    [new_active_pairs A cfg M] is a genuine main–main link: if
    [c = mkApCell a b h] is in the list, then [a]'s main port and [b]'s main
    port are mutually connected on port 0 ([main_main_link M a b = true]). *)
Lemma new_active_pairs_sound {P : EncParams} {L : Layout} (A : Type) (cfg : ReducerCfg A) (M : Memory P L) (c : ap_cell P) :
  In c (new_active_pairs A cfg M) ->
  main_main_link M (ap_va1 c) (ap_va2 c) = true.
Proof.
  intros H.
  unfold new_active_pairs in H.
  pose proof (new_active_pairs_rec_sound M (agent_words M) c H) as Hrec.
  destruct Hrec as [a Hinner].
  destruct Hinner as [b Hconj].
  destruct Hconj as [Heqc Hlink].
  subst c.
  simpl.
  exact Hlink.
Qed.

(**************************************************************************)
(** ** Field-preservation and AP-height helpers for reduce_step *)

(* The active-pairs stack ops touch only the AP region: [ap_push] changes
   [mem_ap] and [ap_height]; [ap_pop] changes only [ap_height]. Both leave
   the IN region ([in_alloc], [in_free]) and the wires region ([mem_wires],
   [wires_free]) untouched. Conversely, the IN- and wires-region operations
   used by the splice ([dealloc_in], [alloc_in], [agent_write],
   [alloc_wires], [wires_write]) all thread the input's [ap_height] field
   through unchanged. These short lemmas capture those facts and are the
   building blocks for the [reduce_step] invariant-preservation lemmas. *)

Local Lemma ap_push_pres_in_state {P : EncParams} {L : Layout} (M : Memory P L) (c : ap_cell P) (M' : Memory P L) :
  ap_push M c = Some M' -> in_alloc M' = in_alloc M /\ in_free M' = in_free M.
Proof.
  intro H.
  unfold ap_push in H.
  cbn in H.
  destruct (oom_ap M) eqn:Hoom.
  { simpl in H. inversion H. }
  { simpl in H.
    inversion H. subst M'.
    split; reflexivity. }
Qed.

Local Lemma ap_pop_pres_in_state {P : EncParams} {L : Layout} (M : Memory P L) (c : ap_cell P) (M' : Memory P L) :
  ap_pop M = Some (c, M') -> in_alloc M' = in_alloc M /\ in_free M' = in_free M.
Proof.
  intro H.
  unfold ap_pop in H.
  cbn in H.
  destruct (Nat.eqb (ap_height M) 0) eqn:Hh0.
  { simpl in H. inversion H. }
  { simpl in H.
    injection H as _ Heq. subst M'.
    split; reflexivity. }
Qed.

Local Lemma ap_push_pres_wires_state {P : EncParams} {L : Layout} (M : Memory P L) (c : ap_cell P) (M' : Memory P L) :
  ap_push M c = Some M' -> mem_wires M' = mem_wires M /\ wires_free M' = wires_free M.
Proof.
  intro H.
  unfold ap_push in H.
  cbn in H.
  destruct (oom_ap M) eqn:Hoom.
  { simpl in H. inversion H. }
  { simpl in H.
    inversion H. subst M'.
    split; reflexivity. }
Qed.

Local Lemma ap_pop_pres_wires_state {P : EncParams} {L : Layout} (M : Memory P L) (c : ap_cell P) (M' : Memory P L) :
  ap_pop M = Some (c, M') -> mem_wires M' = mem_wires M /\ wires_free M' = wires_free M.
Proof.
  intro H.
  unfold ap_pop in H.
  cbn in H.
  destruct (Nat.eqb (ap_height M) 0) eqn:Hh0.
  { simpl in H. inversion H. }
  { simpl in H.
    injection H as _ Heq. subst M'.
    split; reflexivity. }
Qed.

(* [rd_update_stack] (a sequence of [ap_push]es) preserves [in_wf]: each push
   leaves [in_alloc] and [in_free] untouched, and [in_wf] depends only on
   those two fields. *)
Local Lemma rd_update_stack_pres_in_state {P : EncParams} {L : Layout} (A : Type) (cfg : ReducerCfg A)
    (M : Memory P L) (new_pairs : list (ap_cell P)) (M' : Memory P L) :
  rd_update_stack A cfg M new_pairs = Some M' -> in_wf M -> in_wf M'.
Proof.
  revert M M'.
  induction new_pairs as [| c rest IH]; intros M M' H Hwf.
  { (* new_pairs = nil: M' = M. *)
    simpl in H.
    injection H as Heq. subst M'.
    exact Hwf. }
  { (* new_pairs = c :: rest. *)
    simpl in H.
    destruct (ap_push M c) as [M1 |] eqn:Hpush.
    { (* ap_push M c = Some M1. *)
      simpl in H.
      pose proof (ap_push_pres_in_state M c M1 Hpush) as Hps.
      destruct Hps as [Halloc Hfree].
      assert (Hwf1 : in_wf M1).
      { apply (in_wf_same_state M M1).
        - exact (eq_sym Halloc).
        - exact (eq_sym Hfree).
        - exact Hwf. }
      exact (IH M1 M' H Hwf1). }
    { (* ap_push M c = None: contradicts Some M'. *)
      simpl in H.
      discriminate H. }
  }
Qed.

(* [rd_update_stack] preserves [wires_region_wf]: each push leaves
   [mem_wires] and [wires_free] untouched, and [wires_region_wf] depends only
   on those two fields. *)
Local Lemma rd_update_stack_pres_wires_state {P : EncParams} {L : Layout} (A : Type) (cfg : ReducerCfg A)
    (M : Memory P L) (new_pairs : list (ap_cell P)) (M' : Memory P L) :
  rd_update_stack A cfg M new_pairs = Some M' -> wires_region_wf M -> wires_region_wf M'.
Proof.
  revert M M'.
  induction new_pairs as [| c rest IH]; intros M M' H Hregwf.
  { (* new_pairs = nil: M' = M. *)
    simpl in H.
    injection H as Heq. subst M'.
    exact Hregwf. }
  { (* new_pairs = c :: rest. *)
    simpl in H.
    destruct (ap_push M c) as [M1 |] eqn:Hpush.
    { (* ap_push M c = Some M1. *)
      simpl in H.
      pose proof (ap_push_pres_wires_state M c M1 Hpush) as Hps.
      destruct Hps as [Hmem Hfree].
      assert (Hregwf1 : wires_region_wf M1).
      { apply (wires_region_wf_of_fields M M1).
        - exact (eq_sym Hmem).
        - exact (eq_sym Hfree).
        - exact Hregwf. }
      exact (IH M1 M' H Hregwf1). }
    { (* ap_push M c = None: contradicts Some M'. *)
      simpl in H.
      discriminate H. }
  }
Qed.

(* [rd_update_stack] preserves the height invariant: a sequence of successful
   pushes keeps the height within the capacity (by [ap_push_pres_sane] at each
   step). *)
Local Lemma rd_update_stack_pres_sane {P : EncParams} {L : Layout} (A : Type) (cfg : ReducerCfg A)
    (M : Memory P L) (new_pairs : list (ap_cell P)) (M' : Memory P L) :
  ap_height_sane M -> rd_update_stack A cfg M new_pairs = Some M' -> ap_height_sane M'.
Proof.
  revert M M'.
  induction new_pairs as [| c rest IH]; intros M M' Hsane H.
  { (* new_pairs = nil: M' = M. *)
    simpl in H.
    injection H as Heq. subst M'.
    exact Hsane. }
  { (* new_pairs = c :: rest. *)
    simpl in H.
    destruct (ap_push M c) as [M1 |] eqn:Hpush.
    { (* ap_push M c = Some M1. *)
      simpl in H.
      assert (Hsane1 : ap_height_sane M1).
      { apply (ap_push_pres_sane M c M1).
        - exact Hsane.
        - exact Hpush. }
      exact (IH M1 M' Hsane1 H). }
    { (* ap_push M c = None: contradicts Some M'. *)
      simpl in H.
      discriminate H. }
  }
Qed.

(* The splice's sub-steps all thread [ap_height] through unchanged, so the
   write-result phase preserves [ap_height]. *)
Local Lemma dealloc_in_pres_ap {P : EncParams} {L : Layout} (M : Memory P L) (s k r : nat) (M' : Memory P L) :
  dealloc_in M s k r = Some M' -> ap_height M' = ap_height M.
Proof.
  intro H.
  unfold dealloc_in in H.
  cbn in H.
  destruct (list_elemb (fun p => Nat.eqb (fst (fst p)) s && Nat.eqb (snd (fst p)) k && Nat.eqb (snd p) r) (in_alloc M)) eqn:Hle.
  { simpl in H.
    inversion H. subst M'.
    reflexivity. }
  { simpl in H.
    inversion H. }
Qed.

Local Lemma alloc_in_pres_ap {P : EncParams} {L : Layout} (M : Memory P L) (k r : nat) (M' : Memory P L) :
  alloc_in M k r = Some M' -> ap_height M' = ap_height M.
Proof.
  intro H.
  unfold alloc_in in H.
  simpl in H.
  destruct (alloc_search M k r (in_free M)) as [hs nf] eqn:Has.
  simpl in H.
  destruct hs as [s |].
  { destruct s as [sa sb].
    simpl in H.
    injection H as Heq. subst M'.
    reflexivity. }
  { simpl in H.
    inversion H. }
Qed.

Local Lemma agent_write_pres_ap {P : EncParams} {L : Layout} (M : Memory P L) (s k r pl : nat) (pfs : list (port_field P)) :
  ap_height (agent_write M s k r pl pfs) = ap_height M.
Proof.
  simpl.
  reflexivity.
Qed.

Local Lemma alloc_wires_pres_ap {P : EncParams} {L : Layout} (M : Memory P L) (M' : Memory P L) :
  alloc_wires M = Some M' -> ap_height M' = ap_height M.
Proof.
  intro H.
  unfold alloc_wires in H.
  cbn in H.
  destruct (wires_free M) as [| s rest].
  { inversion H. }
  { injection H as Heq. subst M'.
    reflexivity. }
Qed.

Local Lemma wires_write_pres_ap {P : EncParams} {L : Layout} (M : Memory P L) (s : nat) (e : wire_entry P) :
  ap_height (wires_write M s e) = ap_height M.
Proof.
  simpl.
  reflexivity.
Qed.

Local Lemma alloc_write_rhs_pres_ap {P : EncParams} {L : Layout} (A : Type) (cfg : ReducerCfg A)
    (M : Memory P L) (agents : list (nat * A)) (M' : Memory P L) :
  alloc_write_rhs A cfg M agents = Some M' -> ap_height M' = ap_height M.
Proof.
  revert M M'.
  induction agents as [| h rest IH]; intros M M' H.
  { (* agents = nil: M' = M. *)
    simpl in H.
    injection H as Heq. subst M'.
    reflexivity. }
  { (* agents = h :: rest. *)
    destruct h as [_id α].
    cbn in H.
    destruct (alloc_in M (rc_k cfg (tc_enc (rc_codec cfg) α)) (sys_arity (rc_sys cfg) α)) as [M1 |] eqn:Ha.
    { (* alloc_in = Some M1. *)
      cbn in H.
      set (M'' := agent_write M1 (match in_alloc M1 with (s, _, _) :: _ => s | nil => 0 end)
                          (rc_k cfg (tc_enc (rc_codec cfg) α)) (sys_arity (rc_sys cfg) α)
                          (rc_data cfg α) (List.repeat (mkPortField false 0 0 0) ((sys_arity (rc_sys cfg) α) + 1))) in *.
      cbn in H.
      (* H : alloc_write_rhs A cfg M'' rest = Some M'. *)
      pose proof (IH M'' M' H) as Ha3.
      assert (Ha2 : ap_height M'' = ap_height M1).
      { unfold M''.
        exact (agent_write_pres_ap M1 _ _ _ _ _). }
      assert (Ha1 : ap_height M1 = ap_height M).
      { exact (alloc_in_pres_ap M _ _ M1 Ha). }
      rewrite Ha3.
      rewrite Ha2.
      rewrite Ha1.
      reflexivity. }
    { (* alloc_in = None: contradicts Some M'. *)
      cbn in H.
      discriminate H. }
  }
Qed.

Local Lemma mint_rhs_wires_pres_ap {P : EncParams} {L : Layout} (M : Memory P L)
    (wires : list (nat * nat)) (M' : Memory P L) :
  mint_rhs_wires M wires = Some M' -> ap_height M' = ap_height M.
Proof.
  revert M M'.
  induction wires as [| w rest IH]; intros M M' H.
  { (* wires = nil: M' = M. *)
    simpl in H.
    injection H as Heq. subst M'.
    reflexivity. }
  { (* wires = w :: rest. *)
    cbn in H.
    destruct (alloc_wires M) as [M1 |] eqn:Hal.
    { (* alloc_wires M = Some M1. *)
      cbn in H.
      destruct (fresh_end M1) as [e1 |] eqn:Hfe1.
      { cbn in H.
        destruct (fresh_end_excl M1 e1) as [e2 |] eqn:Hfe2.
        { cbn in H.
          set (M2 := wires_write M1 (match wires_free M with s :: _ => s | nil => 0 end)
                               (mkWireEntry (min e1 e2) (max e1 e2))) in *.
          cbn in H.
          (* H : mint_rhs_wires M2 rest = Some M'. *)
          pose proof (IH M2 M' H) as Ha3.
          assert (Ha2 : ap_height M2 = ap_height M1).
          { unfold M2.
            exact (wires_write_pres_ap M1 _ _). }
          assert (Ha1 : ap_height M1 = ap_height M).
          { exact (alloc_wires_pres_ap M M1 Hal). }
          rewrite Ha3.
          rewrite Ha2.
          rewrite Ha1.
          reflexivity. }
        { cbn in H.
          discriminate H. } }
      { cbn in H.
        discriminate H. } }
    { (* alloc_wires M = None: contradicts Some M'. *)
      cbn in H.
      discriminate H. }
  }
Qed.

Local Lemma rd_write_result_pres_ap {P : EncParams} {L : Layout} (A : Type) (cfg : ReducerCfg A)
    (M : Memory P L) (a1 a2 : nat) (k1 r1 k2 r2 : nat) (r : Rule A) (M' : Memory P L) :
  rd_write_result A cfg M a1 a2 k1 r1 k2 r2 r = Some M' -> ap_height M' = ap_height M.
Proof.
  intro H.
  unfold rd_write_result in H.
  cbn in H.
  destruct (dealloc_in M a1 k1 r1) as [M1 |] eqn:Hd1.
  { simpl in H.
    assert (Ha1 : ap_height M1 = ap_height M).
    { exact (dealloc_in_pres_ap M a1 k1 r1 M1 Hd1). }
    destruct (dealloc_in M1 a2 k2 r2) as [M2 |] eqn:Hd2.
    { simpl in H.
      assert (Ha2 : ap_height M2 = ap_height M1).
      { exact (dealloc_in_pres_ap M1 a2 k2 r2 M2 Hd2). }
      destruct (alloc_write_rhs A cfg M2 (nt_agents (ru_rhs r))) as [M3 |] eqn:Haw.
      { simpl in H.
        assert (Ha3 : ap_height M3 = ap_height M2).
        { exact (alloc_write_rhs_pres_ap A cfg M2 (nt_agents (ru_rhs r)) M3 Haw). }
        destruct (mint_rhs_wires M3 (nt_wires (ru_rhs r))) as [M4 |] eqn:Hmw.
        { simpl in H.
          assert (Ha4 : ap_height M4 = ap_height M3).
          { exact (mint_rhs_wires_pres_ap M3 (nt_wires (ru_rhs r)) M4 Hmw). }
          injection H as Heq. subst M'.
          rewrite Ha4.
          rewrite Ha3.
          rewrite Ha2.
          rewrite Ha1.
          reflexivity. }
        { simpl in H.
          inversion H. } }
      { simpl in H.
        inversion H. } }
    { simpl in H.
      inversion H. } }
  { simpl in H.
    inversion H. }
Qed.

(**************************************************************************)
(** ** reduce_step invariant-preservation lemmas *)

(* The main reducer [reduce_step] threads the memory through five phases.
   The result memory is one of: the input [M] (the stack was empty), the
   post-pop memory [M1] (a later phase halted, or the splice OOM'd), or the
   post-push memory [M3] (a full reduction succeeded). These lemmas show that
   the memory invariants are preserved in every outcome. The proofs case-split
   on the phases in order; the pure phases ([rd_load_agents], [rd_apply_rule],
   [agent_dims]) do not change the memory, so the only memory transitions to
   reason about are the pop, the splice ([rd_write_result]), and the push
   ([rd_update_stack]). *)

(** [reduce_step_pres_in_wf]: a [reduce_step] preserves the IN-region
    well-formedness invariant [in_wf]. The pop and the push leave the IN
    allocator state untouched; the splice preserves [in_wf] by
    [rd_write_result_pres_in_wf]. *)
Lemma reduce_step_pres_in_wf {P : EncParams} {L : Layout} (A : Type) (cfg : ReducerCfg A) (ch : Channel)
    (M : Memory P L) (st : status P) (M' : Memory P L) (st' : status P) (cyc : nat) :
  in_wf M -> 0 < in_word_width L ->
  reduce_step A cfg ch M st = (M', st', cyc) -> in_wf M'.
Proof.
  intros Hwf HW Hres.
  unfold reduce_step in Hres.
  cbn in Hres.
  destruct (rd_load_pair M) as [p |] eqn:Hlp.
  { (* rd_load_pair = Some (c, M1). *)
    destruct p as [c M1].
    (* in_wf M1: the pop leaves the IN allocator state untouched. *)
    assert (Hwf1 : in_wf M1).
    { pose proof (ap_pop_pres_in_state M c M1 Hlp) as Hps.
      destruct Hps as [Halloc Hfree].
      apply (in_wf_same_state M M1).
      - exact (eq_sym Halloc).
      - exact (eq_sym Hfree).
      - exact Hwf. }
    destruct (rd_load_agents M1 c) as [p |] eqn:Hla.
    { (* rd_load_agents = Some (t1, t2). *)
      destruct p as [t1 t2].
      destruct (rd_apply_rule A cfg t1 t2) as [r |] eqn:Har.
      { (* rd_apply_rule = Some r. *)
        destruct (agent_dims M1 (ap_va1 c)) as [d1 |] eqn:Hd1.
        { (* agent_dims a1 = Some d1. *)
          destruct d1 as [k1 r1].
          destruct (agent_dims M1 (ap_va2 c)) as [d2 |] eqn:Hd2.
          { (* agent_dims a2 = Some d2. *)
            destruct d2 as [k2 r2].
            destruct (rd_write_result A cfg M1 (ap_va1 c) (ap_va2 c) k1 r1 k2 r2 r) as [M2 |] eqn:Hwr.
            { (* rd_write_result = Some M2. *)
              (* in_wf M2: the splice preserves [in_wf]. *)
              assert (Hwf2 : in_wf M2).
              { apply (rd_write_result_pres_in_wf A cfg M1 (ap_va1 c) (ap_va2 c) k1 r1 k2 r2 r M2).
                - exact Hwf1.
                - exact HW.
                - exact Hwr. }
              destruct (rd_update_stack A cfg M2 (new_active_pairs A cfg M2)) as [M3 |] eqn:Hus.
              { (* rd_update_stack = Some M3: result (M3, st_in_progress _, 0). *)
                simpl in Hres.
                injection Hres as Heqm _. subst M'.
                apply (rd_update_stack_pres_in_state A cfg M2 (new_active_pairs A cfg M2) M3).
                - exact Hus.
                - exact Hwf2. }
              { (* rd_update_stack = None: result (M2, st_failed OOM_AP _, 0). *)
                simpl in Hres.
                injection Hres as Heqm _. subst M'.
                exact Hwf2. } }
            { (* rd_write_result = None: result (M1, st_failed _, 0). *)
              simpl in Hres.
              injection Hres as Heqm _. subst M'.
              exact Hwf1. } }
          { (* agent_dims a2 = None: result (M1, st, 0). *)
            simpl in Hres.
            injection Hres as Heqm _. subst M'.
            exact Hwf1. } }
        { (* agent_dims a1 = None: result (M1, st, 0). *)
          simpl in Hres.
          injection Hres as Heqm _. subst M'.
          exact Hwf1. } }
      { (* rd_apply_rule = None: result (M1, st, 0). *)
        simpl in Hres.
        injection Hres as Heqm _. subst M'.
        exact Hwf1. } }
    { (* rd_load_agents = None: result (M1, st, 0). *)
      simpl in Hres.
      injection Hres as Heqm _. subst M'.
      exact Hwf1. } }
  { (* rd_load_pair = None: result (M, st, 0). *)
    simpl in Hres.
    injection Hres as Heqm _. subst M'.
    exact Hwf. }
Qed.

(** [reduce_step_pres_wires_wf]: a [reduce_step] preserves the wires-region
    normalization invariant [wires_region_wf]. The pop and the push leave the
    wires region ([mem_wires], [wires_free]) untouched; the splice preserves
    [wires_region_wf] by [rd_write_result_pres_wires_wf] (the minted wires have
    canonical entries with fresh endpoints). *)
Lemma reduce_step_pres_wires_wf {P : EncParams} {L : Layout} (A : Type) (cfg : ReducerCfg A) (ch : Channel)
    (M : Memory P L) (st : status P) (M' : Memory P L) (st' : status P) (cyc : nat) :
  wires_wf M -> wires_region_wf M ->
  reduce_step A cfg ch M st = (M', st', cyc) -> wires_region_wf M'.
Proof.
  intros Hwf Hregwf Hres.
  unfold reduce_step in Hres.
  cbn in Hres.
  destruct (rd_load_pair M) as [p |] eqn:Hlp.
  { (* rd_load_pair = Some (c, M1). *)
    destruct p as [c M1].
    (* wires_region_wf M1 and wires_wf M1: the pop leaves the wires region
       untouched. *)
    assert (Hregwf1 : wires_region_wf M1).
    { pose proof (ap_pop_pres_wires_state M c M1 Hlp) as Hps.
      destruct Hps as [Hmem Hfree].
      apply (wires_region_wf_of_fields M M1).
      - exact (eq_sym Hmem).
      - exact (eq_sym Hfree).
      - exact Hregwf. }
    assert (Hwf1 : wires_wf M1).
    { pose proof (ap_pop_pres_wires_state M c M1 Hlp) as Hps.
      destruct Hps as [Hmem Hfree].
      apply (wires_wf_of_fields M M1).
      - exact (eq_sym Hfree).
      - exact Hwf. }
    destruct (rd_load_agents M1 c) as [q |] eqn:Hla.
    { (* rd_load_agents = Some (t1, t2). *)
      destruct q as [t1 t2].
      destruct (rd_apply_rule A cfg t1 t2) as [r |] eqn:Har.
      { (* rd_apply_rule = Some r. *)
        destruct (agent_dims M1 (ap_va1 c)) as [d1 |] eqn:Hd1.
        { (* agent_dims a1 = Some d1. *)
          destruct d1 as [k1 r1].
          destruct (agent_dims M1 (ap_va2 c)) as [d2 |] eqn:Hd2.
          { (* agent_dims a2 = Some d2. *)
            destruct d2 as [k2 r2].
            destruct (rd_write_result A cfg M1 (ap_va1 c) (ap_va2 c) k1 r1 k2 r2 r) as [M2 |] eqn:Hwr.
            { (* rd_write_result = Some M2. *)
              (* wires_region_wf M2: the splice preserves it. *)
              assert (Hregwf2 : wires_region_wf M2).
              { apply (rd_write_result_pres_wires_wf A cfg M1 (ap_va1 c) (ap_va2 c) k1 r1 k2 r2 r M2).
                - exact Hwf1.
                - exact Hregwf1.
                - exact Hwr. }
              destruct (rd_update_stack A cfg M2 (new_active_pairs A cfg M2)) as [M3 |] eqn:Hus.
              { (* rd_update_stack = Some M3: result (M3, st_in_progress _, 0). *)
                simpl in Hres.
                injection Hres as Heqm _. subst M'.
                (* wires_region_wf M3: the push leaves the wires region
                   untouched. *)
                exact (rd_update_stack_pres_wires_state A cfg M2 (new_active_pairs A cfg M2) M3 Hus Hregwf2). }
              { (* rd_update_stack = None: result (M2, st_failed OOM_AP _, 0). *)
                simpl in Hres.
                injection Hres as Heqm _. subst M'.
                exact Hregwf2. } }
            { (* rd_write_result = None: result (M1, st_failed _, 0). *)
              simpl in Hres.
              injection Hres as Heqm _. subst M'.
              exact Hregwf1. } }
          { (* agent_dims a2 = None: result (M1, st, 0). *)
            simpl in Hres.
            injection Hres as Heqm _. subst M'.
            exact Hregwf1. } }
        { (* agent_dims a1 = None: result (M1, st, 0). *)
          simpl in Hres.
          injection Hres as Heqm _. subst M'.
          exact Hregwf1. } }
      { (* rd_apply_rule = None: result (M1, st, 0). *)
        simpl in Hres.
        injection Hres as Heqm _. subst M'.
        exact Hregwf1. } }
    { (* rd_load_agents = None: result (M1, st, 0). *)
      simpl in Hres.
      injection Hres as Heqm _. subst M'.
      exact Hregwf1. } }
  { (* rd_load_pair = None: result (M, st, 0). *)
    simpl in Hres.
    injection Hres as Heqm _. subst M'.
    exact Hregwf. }
Qed.

(** [reduce_step_pres_ap_sane]: a [reduce_step] preserves the active-pairs
    height invariant [ap_height_sane]. The pop decrements the height (staying
    within capacity, by [ap_pop_pres_sane]); the splice threads the height
    through unchanged (by [rd_write_result_pres_ap]); the push keeps the height
    within capacity (by [rd_update_stack_pres_sane]). *)
Lemma reduce_step_pres_ap_sane {P : EncParams} {L : Layout} (A : Type) (cfg : ReducerCfg A) (ch : Channel)
    (M : Memory P L) (st : status P) (M' : Memory P L) (st' : status P) (cyc : nat) :
  ap_height_sane M ->
  reduce_step A cfg ch M st = (M', st', cyc) -> ap_height_sane M'.
Proof.
  intros Hsane Hres.
  unfold reduce_step in Hres.
  cbn in Hres.
  destruct (rd_load_pair M) as [p |] eqn:Hlp.
  { (* rd_load_pair = Some (c, M1). *)
    destruct p as [c M1].
    (* ap_height_sane M1: the pop stays within capacity. *)
    assert (Hsane1 : ap_height_sane M1).
    { exact (ap_pop_pres_sane M c M1 Hsane Hlp). }
    destruct (rd_load_agents M1 c) as [q |] eqn:Hla.
    { (* rd_load_agents = Some (t1, t2). *)
      destruct q as [t1 t2].
      destruct (rd_apply_rule A cfg t1 t2) as [r |] eqn:Har.
      { (* rd_apply_rule = Some r. *)
        destruct (agent_dims M1 (ap_va1 c)) as [d1 |] eqn:Hd1.
        { (* agent_dims a1 = Some d1. *)
          destruct d1 as [k1 r1].
          destruct (agent_dims M1 (ap_va2 c)) as [d2 |] eqn:Hd2.
          { (* agent_dims a2 = Some d2. *)
            destruct d2 as [k2 r2].
            destruct (rd_write_result A cfg M1 (ap_va1 c) (ap_va2 c) k1 r1 k2 r2 r) as [M2 |] eqn:Hwr.
            { (* rd_write_result = Some M2. *)
              (* ap_height_sane M2: the splice threads the height unchanged. *)
              assert (Hsane2 : ap_height_sane M2).
              { unfold ap_height_sane.
                rewrite (rd_write_result_pres_ap A cfg M1 (ap_va1 c) (ap_va2 c) k1 r1 k2 r2 r M2 Hwr).
                exact Hsane1. }
              destruct (rd_update_stack A cfg M2 (new_active_pairs A cfg M2)) as [M3 |] eqn:Hus.
              { (* rd_update_stack = Some M3: result (M3, st_in_progress _, 0). *)
                simpl in Hres.
                injection Hres as Heqm _. subst M'.
                exact (rd_update_stack_pres_sane A cfg M2 (new_active_pairs A cfg M2) M3 Hsane2 Hus). }
              { (* rd_update_stack = None: result (M2, st_failed OOM_AP _, 0). *)
                simpl in Hres.
                injection Hres as Heqm _. subst M'.
                exact Hsane2. } }
            { (* rd_write_result = None: result (M1, st_failed _, 0). *)
              simpl in Hres.
              injection Hres as Heqm _. subst M'.
              exact Hsane1. } }
          { (* agent_dims a2 = None: result (M1, st, 0). *)
            simpl in Hres.
            injection Hres as Heqm _. subst M'.
            exact Hsane1. } }
        { (* agent_dims a1 = None: result (M1, st, 0). *)
          simpl in Hres.
          injection Hres as Heqm _. subst M'.
          exact Hsane1. } }
      { (* rd_apply_rule = None: result (M1, st, 0). *)
        simpl in Hres.
        injection Hres as Heqm _. subst M'.
        exact Hsane1. } }
    { (* rd_load_agents = None: result (M1, st, 0). *)
      simpl in Hres.
      injection Hres as Heqm _. subst M'.
      exact Hsane1. } }
  { (* rd_load_pair = None: result (M, st, 0). *)
    simpl in Hres.
    injection Hres as Heqm _. subst M'.
    exact Hsane. }
Qed.

(** [reduce_step_oom_status]: the only failure codes a [reduce_step] can
    report are the three OOM codes it actually tests for — [OOM_IN] (the IN
    region ran out during the splice), [OOM_WIRES] (the wires region ran out
    while minting the RHS wires), and [OOM_AP] (the active-pairs stack ran out
    while pushing the new pairs). In particular, it never reports
    [OOM_TYPES] (the types region is not touched by the reducer).

    The precondition [st = st_in_progress n0] is the documented contract that
    [reduce_step] is only called while a reduction is in progress; under it,
    the "no reduction" outcomes leave the status as [st_in_progress n0] (never
    a failure), so any [st_failed] result must come from one of the three OOM
    branches. *)
Lemma reduce_step_oom_status {P : EncParams} {L : Layout} (A : Type) (cfg : ReducerCfg A) (ch : Channel)
    (M : Memory P L) (st : status P) (M' : Memory P L) (st' : status P) (cyc : nat)
    (n0 : nat) (Hstip : st = st_in_progress P n0) (e : err_code) (n : nat) :
  reduce_step A cfg ch M st = (M', st', cyc) ->
  st' = st_failed P e n ->
  e = OOM_IN \/ e = OOM_WIRES \/ e = OOM_AP.
Proof.
  intros Hres Hfail.
  unfold reduce_step in Hres.
  cbn in Hres.
  rewrite Hstip in Hres.
  destruct (rd_load_pair M) as [p |] eqn:Hlp.
  { (* rd_load_pair = Some (c, M1). *)
    destruct p as [c M1].
    destruct (rd_load_agents M1 c) as [q |] eqn:Hla.
    { (* rd_load_agents = Some (t1, t2). *)
      destruct q as [t1 t2].
      destruct (rd_apply_rule A cfg t1 t2) as [r |] eqn:Har.
      { (* rd_apply_rule = Some r. *)
        destruct (agent_dims M1 (ap_va1 c)) as [d1 |] eqn:Hd1.
        { (* agent_dims a1 = Some d1. *)
          destruct d1 as [k1 r1].
          destruct (agent_dims M1 (ap_va2 c)) as [d2 |] eqn:Hd2.
          { (* agent_dims a2 = Some d2. *)
            destruct d2 as [k2 r2].
            destruct (rd_write_result A cfg M1 (ap_va1 c) (ap_va2 c) k1 r1 k2 r2 r) as [M2 |] eqn:Hwr.
            { (* rd_write_result = Some M2. *)
              destruct (rd_update_stack A cfg M2 (new_active_pairs A cfg M2)) as [M3 |] eqn:Hus.
              { (* Some M3: st' = st_in_progress (n0 + 1), not a failure. *)
                simpl in Hres.
                injection Hres as _ Hstp _.
                rewrite <- Hstp in Hfail.
                discriminate Hfail. }
              { (* None: st' = st_failed OOM_AP n0. *)
                simpl in Hres.
                injection Hres as _ Hstp _.
                rewrite <- Hstp in Hfail.
                injection Hfail as Heq _.
                right. right. exact (eq_sym Heq). } }
            { (* rd_write_result = None: st' = st_failed code n0, where code is
                 OOM_IN or OOM_WIRES (the first allocation step that fails). *)
              simpl in Hres.
              injection Hres as _ Hstp _.
              rewrite <- Hstp in Hfail.
              destruct (dealloc_in M1 (ap_va1 c) k1 r1) as [M1' |] eqn:Hd1'.
              { (* dealloc a1 = Some: continue. *)
                destruct (dealloc_in M1' (ap_va2 c) k2 r2) as [M2' |] eqn:Hd2'.
                { (* dealloc a2 = Some: continue. *)
                  destruct (alloc_write_rhs A cfg M2' (nt_agents (ru_rhs r))) as [M3' |] eqn:Haw'.
                  { (* alloc RHS = Some: code = OOM_WIRES. *)
                    simpl in Hfail.
                    injection Hfail as Heq _.
                    right. left. exact (eq_sym Heq). }
                  { (* alloc RHS = None: code = OOM_IN. *)
                    simpl in Hfail.
                    injection Hfail as Heq _.
                    left. exact (eq_sym Heq). } }
                { (* dealloc a2 = None: code = OOM_IN. *)
                  simpl in Hfail.
                  injection Hfail as Heq _.
                  left. exact (eq_sym Heq). } }
              { (* dealloc a1 = None: code = OOM_IN. *)
                simpl in Hfail.
                injection Hfail as Heq _.
                left. exact (eq_sym Heq). } } }
          { (* agent_dims a2 = None: st' = st_in_progress n0, not a failure. *)
            simpl in Hres.
            injection Hres as _ Hstp _.
            rewrite <- Hstp in Hfail.
            discriminate Hfail. } }
        { (* agent_dims a1 = None: st' = st_in_progress n0, not a failure. *)
          simpl in Hres.
          injection Hres as _ Hstp _.
          rewrite <- Hstp in Hfail.
          discriminate Hfail. } }
      { (* rd_apply_rule = None: st' = st_in_progress n0, not a failure. *)
        simpl in Hres.
        injection Hres as _ Hstp _.
        rewrite <- Hstp in Hfail.
        discriminate Hfail. } }
    { (* rd_load_agents = None: st' = st_in_progress n0, not a failure. *)
      simpl in Hres.
      injection Hres as _ Hstp _.
      rewrite <- Hstp in Hfail.
      discriminate Hfail. } }
  { (* rd_load_pair = None: st' = st_in_progress n0, not a failure. *)
    simpl in Hres.
    injection Hres as _ Hstp _.
    rewrite <- Hstp in Hfail.
    discriminate Hfail. }
Qed.

(* [triple_cyc_zero] / [triple_first_eq]: project the third / first component
   out of a triple equality whose LHS third component is the constant [0].
   These are the two facts every "no reduction" branch of
   [reduce_step_no_reduction] needs from its result triple
   [(X, st, 0) = (M', st', cyc)]; factoring them keeps the case-split proof
   free of repeated [f_equal] boilerplate. *)
Local Lemma triple_cyc_zero {P : EncParams} {L : Layout} (M M' : Memory P L)
    (st st' : status P) (cyc : nat) :
  (M, st, 0) = (M', st', cyc) -> cyc = 0.
Proof.
  intro H.
  pose proof (f_equal (fun t => match t with (_, _, z) => z end) H) as Hcyc.
  exact (eq_sym Hcyc).
Qed.

Local Lemma triple_first_eq {P : EncParams} {L : Layout} (M M' : Memory P L)
    (st st' : status P) (cyc : nat) :
  (M, st, 0) = (M', st', cyc) -> M' = M.
Proof.
  intro H.
  pose proof (f_equal (fun t => match t with (m, _, _) => m end) H) as Heqm.
  exact (eq_sym Heqm).
Qed.

(** [reduce_step_no_reduction]: the "no reduction" outcome of a [reduce_step]
    is characterized *exactly* by the status being left unchanged. Under the
    documented precondition that [reduce_step] is only called while a reduction
    is in progress ([st = st_in_progress n0]), a successful reduction advances
    the status to [st_in_progress (n0 + 1)] and an OOM leaves a [st_failed]
    status — in both cases the status *changes*, so [st' = st] rules them out.
    The only outcomes that leave [st' = st] are the "no reduction" ones (empty
    stack, stale pair, non-reducible pair, or an agent whose dimensions cannot
    be recovered), and in all of them the cycle count is [0] (the placeholder;
    refined later) and the memory is either the input [M] (empty stack) or the
    post-pop memory [M1] (a pair was popped but could not be reduced). *)
Lemma reduce_step_no_reduction {P : EncParams} {L : Layout} (A : Type) (cfg : ReducerCfg A) (ch : Channel)
    (M : Memory P L) (st : status P) (M' : Memory P L) (st' : status P) (cyc : nat)
    (n0 : nat) (Hstip : st = st_in_progress P n0) :
  reduce_step A cfg ch M st = (M', st', cyc) ->
  st' = st ->
  cyc = 0 /\
  (M' = M \/ exists (c : ap_cell P) (M1 : Memory P L),
              rd_load_pair M = Some (c, M1) /\ M' = M1).
Proof.
  intros Hres Hst.
  unfold reduce_step in Hres.
  cbn in Hres.
  (* Reduce the let-bound reduction count [n] using the precondition: with
     [st = st_in_progress n0], [n = n0]. *)
  rewrite Hstip in Hres.
  simpl in Hres.
  destruct (rd_load_pair M) as [p |] eqn:Hlp.
  { (* rd_load_pair = Some (c, M1). The goal's [rd_load_pair M] is now
       substituted by [Some (c, M1)]. *)
    destruct p as [c M1].
    destruct (rd_load_agents M1 c) as [q |] eqn:Hla.
    { (* rd_load_agents = Some (t1, t2). *)
      destruct q as [t1 t2].
      destruct (rd_apply_rule A cfg t1 t2) as [r |] eqn:Har.
      { (* rd_apply_rule = Some r. *)
        destruct (agent_dims M1 (ap_va1 c)) as [d1 |] eqn:Hd1.
        { (* agent_dims a1 = Some d1. *)
          destruct d1 as [k1 r1].
          destruct (agent_dims M1 (ap_va2 c)) as [d2 |] eqn:Hd2.
          { (* agent_dims a2 = Some d2. *)
            destruct d2 as [k2 r2].
            destruct (rd_write_result A cfg M1 (ap_va1 c) (ap_va2 c) k1 r1 k2 r2 r) as [M2 |] eqn:Hwr.
            { (* rd_write_result = Some M2. *)
              destruct (rd_update_stack A cfg M2 (new_active_pairs A cfg M2)) as [M3 |] eqn:Hus.
              { (* Some M3: success. st' = st_in_progress (n0+1) <> st. *)
                simpl in Hres.
                injection Hres as _ Hstp _.
                rewrite <- Hstp in Hst.
                rewrite Hstip in Hst.
                injection Hst as Hnat.
                exfalso.
                lia. }
              { (* None: OOM_AP. st' = st_failed OOM_AP n0 <> st. *)
                simpl in Hres.
                injection Hres as _ Hstp _.
                rewrite <- Hstp in Hst.
                rewrite Hstip in Hst.
                discriminate Hst. } }
            { (* rd_write_result = None: OOM. st' = st_failed _ n0 <> st. *)
              simpl in Hres.
              injection Hres as _ Hstp _.
              rewrite <- Hstp in Hst.
              rewrite Hstip in Hst.
              discriminate Hst. } }
          { (* agent_dims a2 = None: no reduction. result (M1, st, 0). *)
            simpl in Hres.
            split.
            { exact (triple_cyc_zero _ _ _ _ _ Hres). }
            { right. exists c, M1. split. { reflexivity. }
              { exact (triple_first_eq _ _ _ _ _ Hres). } } } }
        { (* agent_dims a1 = None: no reduction. result (M1, st, 0). *)
          simpl in Hres.
          split.
          { exact (triple_cyc_zero _ _ _ _ _ Hres). }
          { right. exists c, M1. split. { reflexivity. }
            { exact (triple_first_eq _ _ _ _ _ Hres). } } } }
      { (* rd_apply_rule = None: no reduction. result (M1, st, 0). *)
        simpl in Hres.
        split.
        { exact (triple_cyc_zero _ _ _ _ _ Hres). }
        { right. exists c, M1. split. { reflexivity. }
          { exact (triple_first_eq _ _ _ _ _ Hres). } } } }
    { (* rd_load_agents = None: no reduction. result (M1, st, 0). *)
      simpl in Hres.
      split.
      { exact (triple_cyc_zero _ _ _ _ _ Hres). }
      { right. exists c, M1. split. { reflexivity. }
        { exact (triple_first_eq _ _ _ _ _ Hres). } } } }
  { (* rd_load_pair = None: no reduction. result (M, st, 0). The goal's
       [rd_load_pair M] is now substituted by [None]. *)
    simpl in Hres.
    split.
    { exact (triple_cyc_zero _ _ _ _ _ Hres). }
    { left. exact (triple_first_eq _ _ _ _ _ Hres). } }
Qed.

(**************************************************************************)
(** ** types_wf preservation, step totality, and the invariant summary (S7) *)

(* The **types region** (the isolated-agent-types table) is **not touched** by
   the reducer in B3: none of the operations the step threads the memory
   through ([ap_pop], [ap_push], [dealloc_in], [alloc_in], [agent_write],
   [alloc_wires], [wires_write]) allocates or frees a types slot — each passes
   the [types_free] list (and the [mem_types] table) through unchanged. The
   lemmas below make this precise: the step preserves the types-region
   well-formedness invariant [types_wf] (the [types_free] list stays
   duplicate-free and in range). This is the fourth invariant the full step
   preserves, completing the set {[in_wf], [wires_region_wf],
   [ap_height_sane], [types_wf]} that the B4 correspondence and the B5
   progress / no-spurious-OOM arguments build on.

   The field-preservation lemmas below are [Local] proof scaffolding: each
   states that one operation threads [types_free] through unchanged. They are
   the building blocks of [reduce_step_pres_types_wf]. *)

(* [types_wf_of_fields]: [types_wf] depends only on the [types_free] list; two
   memories with equal [types_free] lists have equal [types_wf]. This is the
   workhorse for the "the operation touches only fields that [types_wf]
   ignores" arguments. *)
Local Lemma types_wf_of_fields {P : EncParams} {L : Layout} (M M' : Memory P L) :
  types_free M = types_free M' -> types_wf M -> types_wf M'.
Proof.
  intros Hfree Hwf.
  unfold types_wf in Hwf.
  unfold types_wf.
  rewrite <- Hfree.
  exact Hwf.
Qed.

(* [ap_pop] threads [types_free] through unchanged: it changes only the AP
   region ([mem_ap], [ap_height]). *)
Local Lemma ap_pop_pres_types_state {P : EncParams} {L : Layout} (M : Memory P L) (c : ap_cell P) (M' : Memory P L) :
  ap_pop M = Some (c, M') -> types_free M' = types_free M.
Proof.
  intro H.
  unfold ap_pop in H.
  cbn in H.
  destruct (Nat.eqb (ap_height M) 0) eqn:Hh0.
  { simpl in H. inversion H. }
  { simpl in H.
    injection H as _ Heq. subst M'.
    reflexivity. }
Qed.

(* [ap_push] threads [types_free] through unchanged: it changes only the AP
   region ([mem_ap], [ap_height]). *)
Local Lemma ap_push_pres_types_state {P : EncParams} {L : Layout} (M : Memory P L) (c : ap_cell P) (M' : Memory P L) :
  ap_push M c = Some M' -> types_free M' = types_free M.
Proof.
  intro H.
  unfold ap_push in H.
  cbn in H.
  destruct (oom_ap M) eqn:Hoom.
  { simpl in H. inversion H. }
  { simpl in H.
    injection H as Heq. subst M'.
    reflexivity. }
Qed.

(* [dealloc_in] threads [types_free] through unchanged: it changes only the IN
   allocator state ([in_alloc], [in_free]). *)
Local Lemma dealloc_in_pres_types {P : EncParams} {L : Layout} (M : Memory P L) (s k r : nat) (M' : Memory P L) :
  dealloc_in M s k r = Some M' -> types_free M' = types_free M.
Proof.
  intro H.
  unfold dealloc_in in H.
  cbn in H.
  destruct (list_elemb (fun p => Nat.eqb (fst (fst p)) s && Nat.eqb (snd (fst p)) k && Nat.eqb (snd p) r) (in_alloc M)) eqn:Hle.
  { simpl in H.
    injection H as Heq. subst M'.
    reflexivity. }
  { simpl in H.
    inversion H. }
Qed.

(* [alloc_write_rhs] threads [types_free] through unchanged: each iteration
   does [alloc_in] (threads [types_free]) followed by [agent_write] (threads
   [types_free]). *)
Local Lemma alloc_write_rhs_pres_types {P : EncParams} {L : Layout} (A : Type)
    (cfg : ReducerCfg A) (agents : list (nat * A)) :
  forall (M M' : Memory P L),
  alloc_write_rhs A cfg M agents = Some M' -> types_free M' = types_free M.
Proof.
  induction agents as [| h rest IH]; intros M M' H.
  { (* agents = nil: M' = M. *)
    simpl in H.
    injection H as Heq. subst M'.
    reflexivity. }
  { (* agents = h :: rest. *)
    destruct h as [_id α].
    cbn in H.
    destruct (alloc_in M (rc_k cfg (tc_enc (rc_codec cfg) α)) (sys_arity (rc_sys cfg) α)) as [M1 |] eqn:Ha.
    { (* alloc_in = Some M1. *)
      cbn in H.
      set (M'' := agent_write M1 (match in_alloc M1 with (s, _, _) :: _ => s | nil => 0 end)
                          (rc_k cfg (tc_enc (rc_codec cfg) α)) (sys_arity (rc_sys cfg) α)
                          (rc_data cfg α) (List.repeat (mkPortField false 0 0 0) ((sys_arity (rc_sys cfg) α) + 1))) in *.
      (* H : alloc_write_rhs A cfg M'' rest = Some M'. *)
      pose proof (IH M'' M' H) as Ht3.
      (* types_free M'' = types_free M1 (agent_write threads types_free). *)
      assert (Ht2 : types_free M'' = types_free M1).
      { unfold M''.
        simpl.
        reflexivity. }
      (* types_free M1 = types_free M (alloc_in threads types_free). *)
      assert (Ht1 : types_free M1 = types_free M).
      { unfold alloc_in in Ha.
        cbn in Ha.
        destruct (alloc_search M (rc_k cfg (tc_enc (rc_codec cfg) α)) (sys_arity (rc_sys cfg) α) (in_free M)) as [hs nf] eqn:Has.
        simpl in Ha.
        destruct hs as [s |].
        { destruct s as [sa sb].
          simpl in Ha.
          injection Ha as Heq. subst M1.
          reflexivity. }
        { simpl in Ha.
          inversion Ha. } }
      rewrite Ht3.
      rewrite Ht2.
      rewrite Ht1.
      reflexivity. }
    { (* alloc_in = None: contradicts Some M'. *)
      cbn in H.
      discriminate H. }
  }
Qed.

(* [mint_rhs_wires] threads [types_free] through unchanged: each iteration
   does [alloc_wires] (threads [types_free]) followed by [wires_write]
   (threads [types_free]). *)
Local Lemma mint_rhs_wires_pres_types {P : EncParams} {L : Layout} (M : Memory P L)
    (wires : list (nat * nat)) (M' : Memory P L) :
  mint_rhs_wires M wires = Some M' -> types_free M' = types_free M.
Proof.
  revert M M'.
  induction wires as [| w rest IH]; intros M M' H.
  { (* wires = nil: M' = M. *)
    simpl in H.
    injection H as Heq. subst M'.
    reflexivity. }
  { (* wires = w :: rest. *)
    cbn in H.
    destruct (alloc_wires M) as [M1 |] eqn:Hal.
    { (* alloc_wires M = Some M1. *)
      cbn in H.
      destruct (fresh_end M1) as [e1 |] eqn:Hfe1.
      { cbn in H.
        destruct (fresh_end_excl M1 e1) as [e2 |] eqn:Hfe2.
        { cbn in H.
          set (M2 := wires_write M1 (match wires_free M with s :: _ => s | nil => 0 end)
                             (mkWireEntry (min e1 e2) (max e1 e2))) in *.
          (* H : mint_rhs_wires M2 rest = Some M'. *)
          pose proof (IH M2 M' H) as Ht3.
          (* types_free M2 = types_free M1 (wires_write threads types_free). *)
          assert (Ht2 : types_free M2 = types_free M1).
          { unfold M2.
            simpl.
            reflexivity. }
          (* types_free M1 = types_free M (alloc_wires threads types_free). *)
          assert (Ht1 : types_free M1 = types_free M).
          { unfold alloc_wires in Hal.
            cbn in Hal.
            destruct (wires_free M) as [| s wfree].
            { inversion Hal. }
            { injection Hal as Heq. subst M1.
              reflexivity. } }
          rewrite Ht3.
          rewrite Ht2.
          rewrite Ht1.
          reflexivity. }
        { cbn in H.
          discriminate H. } }
      { cbn in H.
        discriminate H. } }
    { (* alloc_wires M = None: contradicts Some M'. *)
      cbn in H.
      discriminate H. }
  }
Qed.

(* [rd_write_result] threads [types_free] through unchanged: the deallocs and
   the RHS agent allocation / wire minting all thread [types_free] through
   (by the lemmas above). *)
Local Lemma rd_write_result_pres_types_free {P : EncParams} {L : Layout} (A : Type) (cfg : ReducerCfg A)
    (M : Memory P L) (a1 a2 : nat) (k1 r1 k2 r2 : nat) (r : Rule A) (M' : Memory P L) :
  rd_write_result A cfg M a1 a2 k1 r1 k2 r2 r = Some M' -> types_free M' = types_free M.
Proof.
  intro H.
  unfold rd_write_result in H.
  cbn in H.
  destruct (dealloc_in M a1 k1 r1) as [M1 |] eqn:Hd1.
  { (* dealloc_in M a1 k1 r1 = Some M1. *)
    simpl in H.
    assert (Ht1 : types_free M1 = types_free M).
    { exact (dealloc_in_pres_types M a1 k1 r1 M1 Hd1). }
    destruct (dealloc_in M1 a2 k2 r2) as [M2 |] eqn:Hd2.
    { (* = Some M2. *)
      simpl in H.
      assert (Ht2 : types_free M2 = types_free M1).
      { exact (dealloc_in_pres_types M1 a2 k2 r2 M2 Hd2). }
      destruct (alloc_write_rhs A cfg M2 (nt_agents (ru_rhs r))) as [M3 |] eqn:Haw.
      { (* = Some M3. *)
        simpl in H.
        assert (Ht3 : types_free M3 = types_free M2).
        { exact (alloc_write_rhs_pres_types A cfg (nt_agents (ru_rhs r)) M2 M3 Haw). }
        destruct (mint_rhs_wires M3 (nt_wires (ru_rhs r))) as [M4 |] eqn:Hmw.
        { (* = Some M4. *)
          simpl in H.
          assert (Ht4 : types_free M4 = types_free M3).
          { exact (mint_rhs_wires_pres_types M3 (nt_wires (ru_rhs r)) M4 Hmw). }
          injection H as Heq. subst M'.
          rewrite Ht4.
          rewrite Ht3.
          rewrite Ht2.
          rewrite Ht1.
          reflexivity. }
        { (* mint_rhs_wires = None. *)
          simpl in H.
          inversion H. } }
      { (* alloc_write_rhs = None. *)
        simpl in H.
        inversion H. } }
    { (* dealloc_in M1 a2 k2 r2 = None. *)
      simpl in H.
      inversion H. } }
  { (* dealloc_in M a1 k1 r1 = None. *)
    simpl in H.
    inversion H. }
Qed.

(* [rd_update_stack] threads [types_free] through unchanged: each push
   ([ap_push]) threads [types_free] through. *)
Local Lemma rd_update_stack_pres_types_free {P : EncParams} {L : Layout} (A : Type) (cfg : ReducerCfg A)
    (M : Memory P L) (new_pairs : list (ap_cell P)) (M' : Memory P L) :
  rd_update_stack A cfg M new_pairs = Some M' -> types_free M' = types_free M.
Proof.
  revert M M'.
  induction new_pairs as [| c rest IH]; intros M M' H.
  { (* new_pairs = nil: M' = M. *)
    simpl in H.
    injection H as Heq. subst M'.
    reflexivity. }
  { (* new_pairs = c :: rest. *)
    simpl in H.
    destruct (ap_push M c) as [M1 |] eqn:Hpush.
    { (* ap_push M c = Some M1. *)
      simpl in H.
      assert (Ht1 : types_free M1 = types_free M).
      { exact (ap_push_pres_types_state M c M1 Hpush). }
      pose proof (IH M1 M' H) as Ht2.
      rewrite Ht2.
      rewrite Ht1.
      reflexivity. }
    { (* ap_push M c = None: contradicts Some M'. *)
      simpl in H.
      discriminate H. }
  }
Qed.

(** [reduce_step_pres_types_wf]: a [reduce_step] preserves the types-region
    well-formedness invariant [types_wf]. The reducer does **not** allocate or
    free any types slot in B3: the pop and the push leave the types region
    untouched, and the splice ([rd_write_result]) threads the [types_free]
    list through unchanged. Hence the [types_free] list of the output memory
    is exactly that of the input, and [types_wf] (which depends only on
    [types_free]) is preserved.

    (This is about the [types_free] **list** invariant, not the content of the
    types table [mem_types]; the latter is a separate concern.) *)
Lemma reduce_step_pres_types_wf {P : EncParams} {L : Layout} (A : Type) (cfg : ReducerCfg A) (ch : Channel)
    (M : Memory P L) (st : status P) (M' : Memory P L) (st' : status P) (cyc : nat) :
  types_wf M ->
  reduce_step A cfg ch M st = (M', st', cyc) -> types_wf M'.
Proof.
  intros Htwf Hres.
  unfold reduce_step in Hres.
  cbn in Hres.
  destruct (rd_load_pair M) as [p |] eqn:Hlp.
  { (* rd_load_pair = Some (c, M1). *)
    destruct p as [c M1].
    (* types_wf M1: the pop leaves the types region untouched. *)
    assert (Htwf1 : types_wf M1).
    { apply (types_wf_of_fields M M1).
      - exact (eq_sym (ap_pop_pres_types_state M c M1 Hlp)).
      - exact Htwf. }
    destruct (rd_load_agents M1 c) as [q |] eqn:Hla.
    { (* rd_load_agents = Some (t1, t2). *)
      destruct q as [t1 t2].
      destruct (rd_apply_rule A cfg t1 t2) as [r |] eqn:Har.
      { (* rd_apply_rule = Some r. *)
        destruct (agent_dims M1 (ap_va1 c)) as [d1 |] eqn:Hd1.
        { (* agent_dims a1 = Some d1. *)
          destruct d1 as [k1 r1].
          destruct (agent_dims M1 (ap_va2 c)) as [d2 |] eqn:Hd2.
          { (* agent_dims a2 = Some d2. *)
            destruct d2 as [k2 r2].
            destruct (rd_write_result A cfg M1 (ap_va1 c) (ap_va2 c) k1 r1 k2 r2 r) as [M2 |] eqn:Hwr.
            { (* rd_write_result = Some M2. *)
              (* types_wf M2: the splice leaves the types region untouched. *)
              assert (Htwf2 : types_wf M2).
              { apply (types_wf_of_fields M1 M2).
                - exact (eq_sym (rd_write_result_pres_types_free A cfg M1 (ap_va1 c) (ap_va2 c) k1 r1 k2 r2 r M2 Hwr)).
                - exact Htwf1. }
              destruct (rd_update_stack A cfg M2 (new_active_pairs A cfg M2)) as [M3 |] eqn:Hus.
              { (* rd_update_stack = Some M3: result (M3, st_in_progress _, ...). *)
                simpl in Hres.
                injection Hres as Heqm _. subst M'.
                (* types_wf M3: the push leaves the types region untouched. *)
                apply (types_wf_of_fields M2 M3).
                - exact (eq_sym (rd_update_stack_pres_types_free A cfg M2 (new_active_pairs A cfg M2) M3 Hus)).
                - exact Htwf2. }
              { (* rd_update_stack = None: result (M2, st_failed OOM_AP _, 0). *)
                simpl in Hres.
                injection Hres as Heqm _. subst M'.
                exact Htwf2. } }
            { (* rd_write_result = None: result (M1, st_failed _, 0). *)
              simpl in Hres.
              injection Hres as Heqm _. subst M'.
              exact Htwf1. } }
          { (* agent_dims a2 = None: result (M1, st, 0). *)
            simpl in Hres.
            injection Hres as Heqm _. subst M'.
            exact Htwf1. } }
        { (* agent_dims a1 = None: result (M1, st, 0). *)
          simpl in Hres.
          injection Hres as Heqm _. subst M'.
          exact Htwf1. } }
      { (* rd_apply_rule = None: result (M1, st, 0). *)
        simpl in Hres.
        injection Hres as Heqm _. subst M'.
        exact Htwf1. } }
    { (* rd_load_agents = None: result (M1, st, 0). *)
      simpl in Hres.
      injection Hres as Heqm _. subst M'.
      exact Htwf1. } }
  { (* rd_load_pair = None: result (M, st, 0). *)
    simpl in Hres.
    injection Hres as Heqm _. subst M'.
    exact Htwf. }
Qed.

(** [reduce_step_total]: the step is a **total function**: for every input
    (configuration, channel, memory, status) it returns a well-defined
    (memory, status, cycle-count) triple. There is no partiality and no
    exception — an OOM is signalled **through the status** ([st_failed] with
    the corresponding error code), not through divergence. This is stated as
    the existence of the result triple for every input. *)
Lemma reduce_step_total {P : EncParams} {L : Layout} (A : Type) (cfg : ReducerCfg A) (ch : Channel)
    (M : Memory P L) (st : status P) :
  exists (M' : Memory P L) (st' : status P) (cyc : nat),
    reduce_step A cfg ch M st = (M', st', cyc).
Proof.
  destruct (reduce_step A cfg ch M st) as [[M' st'] cyc].
  exists M', st', cyc.
  reflexivity.
Qed.

(** [reduce_step_invariants]: the **summary** invariant-preservation fact for
    the full step: on any outcome (success, OOM, or no reduction), the output
    memory preserves all four memory invariants — [in_wf] (the IN-region
    tiling), [wires_region_wf] (the wires-region normalization),
    [ap_height_sane] (the active-pairs height bound), and [types_wf] (the
    types-region free-list well-formedness). This bundles the four
    invariant-preservation lemmas ([reduce_step_pres_in_wf],
    [reduce_step_pres_wires_wf], [reduce_step_pres_ap_sane],
    [reduce_step_pres_types_wf]) into a single fact for reuse by the B4
    correspondence and the B5 progress / no-spurious-OOM arguments. *)
Lemma reduce_step_invariants {P : EncParams} {L : Layout} (A : Type) (cfg : ReducerCfg A) (ch : Channel)
    (M : Memory P L) (st : status P) (M' : Memory P L) (st' : status P) (cyc : nat) :
  in_wf M -> 0 < in_word_width L ->
  wires_wf M -> wires_region_wf M ->
  ap_height_sane M ->
  types_wf M ->
  reduce_step A cfg ch M st = (M', st', cyc) ->
  in_wf M' /\ wires_region_wf M' /\ ap_height_sane M' /\ types_wf M'.
Proof.
  intros Hwf HW Hwwf Hregwf Hsane Htwf Hres.
  split.
  { (* in_wf M'. *)
    apply (reduce_step_pres_in_wf A cfg ch M st M' st' cyc).
    - exact Hwf.
    - exact HW.
    - exact Hres. }
  split.
  { (* wires_region_wf M'. *)
    apply (reduce_step_pres_wires_wf A cfg ch M st M' st' cyc).
    - exact Hwwf.
    - exact Hregwf.
    - exact Hres. }
  split.
  { (* ap_height_sane M'. *)
    apply (reduce_step_pres_ap_sane A cfg ch M st M' st' cyc).
    - exact Hsane.
    - exact Hres. }
  { (* types_wf M'. *)
    apply (reduce_step_pres_types_wf A cfg ch M st M' st' cyc).
    - exact Htwf.
    - exact Hres. }
Qed.
