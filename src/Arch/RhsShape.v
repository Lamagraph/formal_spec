(**
 * RhsShape — the RHS-shape part (issue #76, A7a).
 *
 * This module is the **RHS-shape component**: a stateful machine that, given
 * the normalized LHS (the two LHS agent labels), emits the **RHS sizes** (the
 * per-agent size list + the total). It is a **part** of the compute unit (like
 * the loader / reducer / processor): an **abstract signature**
 * ([RhsShapeSig]) with strong guardrails. Like every other part, it has **no
 * concrete instance in this tree** — concrete instances are downstream
 * developers' job (they prove the signature's guardrails); the spec stays
 * abstract (guardrails, not an implementation proposal, `docs/design.md`).
 *
 * **Design (user-confirmed, 2026-12-23).** The reduction-rule set is a
 * **compute-unit design parameter** (not an oracle). The component takes a
 * **LHS→RHS-sizes map** as a **signature parameter** ([rhs_map]); the map is
 * derived at the composition from the rule table ([sys_rules]) + the agent-size
 * oracle ([agent_size]) + the tag function ([agent_tag]). The component is
 * driven in **CtlPrepare** (after the loader populates the LHS) and emits the
 * RHS sizes (per-agent list + total) directly. The allocator's
 * [init_alloc_proto] reads [RhsShape.out] for the per-agent size list;
 * [global_cycle_bound] sums the per-agent alloc bounds (bounded via
 * [rsi_total] × [size_bound]).
 *
 * **Shared context (Option C, task #92).** [RhsShape] takes the **shared
 * compute-unit context** ([ComputeUnitContext]) and shares the label type
 * [A] with the rest of the compute unit **by construction** (the same term),
 * not by proof. This is what enables the RhsShape [A] wiring of the
 * composition (task #76, A7b).
 *
 * **Layering.** [RhsShape] is a **leaf** in [Arch]: it requires only Stdlib +
 * [LamaGraph.Arch.ClockDomain] + [LamaGraph.Arch.ComputeUnitContext] (the
 * [RhsSizeAlignment] module type of 65-T8 additionally references the
 * [INet] rule/net vocabulary). It sits at the same layer as the other
 * parts ([LoaderSig], [ReducerSig], [ReductionResultProcessorSig]).
 *)

Require Import Stdlib.Lists.List.
Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.micromega.Lia.
Require Import LamaGraph.Arch.ClockDomain.
Require Import LamaGraph.Arch.Util.
Require Import LamaGraph.Arch.ComputeUnitContext.
Require Import LamaGraph.Arch.AgentSizeSig.
Require Import LamaGraph.Arch.Reducer.
Require Import LamaGraph.Arch.Rtl.
Require Import LamaGraph.Arch.Ltl.
Require Import LamaGraph.Arch.LtlTac.
Require Import LamaGraph.INet.Net.
Require Import LamaGraph.INet.Agent.

(**************************************************************************)
(** ** The RHS-sizes info record *)

(** [RhsSizesInfo] is the **RHS-sizes info**: the per-agent size list (one
    size per RHS agent, in [ru_rhs] order) and the total size (the sum of the
    per-agent sizes). It is the output payload of the [RhsShape] component. *)
Record RhsSizesInfo := mkRhsSizesInfo {
  rsi_per_agent : list nat
; rsi_total     : nat
}.

(** [total_is_sum i] holds iff the total size is the sum of the per-agent
    sizes. *)
Definition total_is_sum (i : RhsSizesInfo) : Prop :=
  rsi_total i = list_sum (rsi_per_agent i).

(** [sizes_positive i] holds iff every per-agent size is positive. *)
Definition sizes_positive (i : RhsSizesInfo) : Prop :=
  forall n, In n (rsi_per_agent i) -> 0 < n.

(**************************************************************************)
(** ** The abstract signature *)

(** [RhsShapeSig clk ctx] is the **abstract RHS-shape component**: a stateful
    machine that, given the LHS label pair (of label type [ctx.A]), looks up
    the [rhs_map] and emits the RHS sizes. The label type [ctx.A] comes from
    the **shared compute-unit context** ([ComputeUnitContext], Option C,
    task #92), so it is shared with the rest of the compute unit by
    construction. The [rhs_map] is a **signature parameter** (the
    LHS→RHS-sizes map, derived at the composition from the rule table +
    oracle + tag). The guardrails ([total_is_sum_law],
    [sizes_positive_law]) constrain the machine's output. *)
Module Type RhsShapeSig (clk : ClockCfg) (ctx : ComputeUnitContext).
  (** The LHS→RHS-sizes map (a design parameter). *)
  Parameter rhs_map : ctx.A * ctx.A -> option RhsSizesInfo.
  (** **rhs_map_total.** Every LHS has an RHS-sizes image, discharging
      [progress]'s premise (D2 premise bridge; consumer: 65-S1/S2
      stay/advance lemmas, 65-S5 packaging). *)
  Parameter rhs_map_total : forall lhs, exists info, rhs_map lhs = Some info.
  (** The machine's state. *)
  Parameter state : Type.
  (** The initial state. *)
  Parameter init : state.
  (** The per-cycle transition: [step s lhs] advances the machine by one cycle,
      consuming the LHS input [lhs] ([None] = no input this cycle). *)
  Parameter step : state -> option (ctx.A * ctx.A) -> state.
  (** The output window: the RHS sizes for the last input ([None] = no output
      yet). *)
  Parameter out : state -> option RhsSizesInfo.
  (** [init_out_none]: the initial state has no output yet. *)
  Parameter init_out_none : out init = None.
  (** **out_step_none**: stepping with no input ([None]) produces no
      output, whatever the previous output was. The controller drives
      [Rhs] with [None] until the loader handles the pair; this law
      keeps [Rhs] unpopulated in that window, and rules out a stale
      output firing [ctl_prepare_done] on the loader's first handled
      step (issue #76, A7b; strengthened in 65-T9b). *)
  Parameter out_step_none : forall (s : state),
    out (step s None) = None.
  (** [out_in_map]: any produced output is the image of [rhs_map] for some
      LHS. The [CtlAlloc] entry condition's [alloc_chain_ok] guardrail is
      quantified over [rhs_map] images, so the entry proof transports it to
      the produced [info] via this law (issue #76, A7b). *)
  Parameter out_in_map : forall (s : state),
    match out s with
    | Some info => exists lhs, rhs_map lhs = Some info
    | None => True
    end.
  (** **out_step_pinned** (65-T9b): one step fed [lhs] that produces
      [info] has produced exactly the [rhs_map] image of [lhs],
      whatever the previous output was. This pins the emitted sizes
      to the fed LHS pair, which [out_in_map] alone (existential over
      the LHS) does not. The previous output is unrestricted: [Rhs]
      is never reset between transactions, so a stale [Some] output
      from an earlier transaction is the normal case. *)
  Parameter out_step_pinned : forall (s : state) (lhs : ctx.A * ctx.A)
      (info : RhsSizesInfo),
    out (step s (Some lhs)) = Some info ->
    rhs_map lhs = Some info.
  (** [max_agents]: a uniform bound on the number of RHS agents in any
      [rhs_map] image. Together with [cycle_bound_alloc_uniform] on the
      allocator, it makes the alloc loop's worst-case bound computable
      before [CtlPrepare] emits the sizes (issue #76, A7b). *)
  Parameter max_agents : nat.
  Parameter per_agent_length_bound : forall lhs,
    match rhs_map lhs with
    | Some info => length (rsi_per_agent info) <= max_agents
    | None => True
    end.
  (** The uniform bound on the cycles to produce the output. *)
  Parameter cycle_bound : state -> option (ctx.A * ctx.A) -> nat.
  (** The progress law: if the map has a value for [lhs], the machine reaches
      it within [cycle_bound] cycles. *)
  Parameter progress : forall (s : state) (lhs : ctx.A * ctx.A),
    (exists info, rhs_map lhs = Some info) ->
    exists n, n <= cycle_bound s (Some lhs) /\
      out (iter (fun s' => step s' (Some lhs)) n s) = rhs_map lhs.
  (** [cycle_bound_some_le_none]: the bound for a concrete input [Some lhs]
      is bounded by the input-free bound [cycle_bound s None] (the uniform
      bound [global_cycle_bound] uses [None]). *)
  Parameter cycle_bound_some_le_none : forall (s : state) (lhs : ctx.A * ctx.A),
    cycle_bound s (Some lhs) <= cycle_bound s None.
  (** [cycle_bound_step_mono]: stepping (with any input) does not increase
      the bound evaluated with any input. Iterated, this bounds
      [cycle_bound] at a state reached during [CtlPrepare] by the bound at
      the [CtlPrepare] entry state. *)
  Parameter cycle_bound_step_mono : forall (s : state)
      (inp1 inp2 : option (ctx.A * ctx.A)),
    cycle_bound (step s inp1) inp2 <= cycle_bound s inp2.
  (** **init_cycle_bound.** Uniform cap on [cycle_bound] at the initial
      state (input-free bound). *)
  Parameter init_cycle_bound : nat.
  Parameter cycle_bound_init : cycle_bound init None <= init_cycle_bound.
  (** [reachable]: the states reachable from [init] by iterated [step]. *)
  Inductive reachable : state -> Prop :=
  | reachable_init : reachable init
  | reachable_step : forall (s : state) (inp : option (ctx.A * ctx.A)),
      reachable s -> reachable (step s inp).
  (** [cycle_bound_reachable_le]: every reachable state has input-free
      bound at most [init_cycle_bound]. *)
  Lemma cycle_bound_reachable_le : forall (s : state),
    reachable s -> cycle_bound s None <= init_cycle_bound.
  Proof.
    intros s H. induction H as [| s inp _ IH].
    - exact cycle_bound_init.
    - exact (Nat.le_trans _ _ _ (cycle_bound_step_mono s inp None) IH).
  Qed.
  (** Guardrail: the total size is the sum of the per-agent sizes (when the
      output is populated). *)
  Parameter total_is_sum_law : forall (s : state),
    match out s with
    | Some info => total_is_sum info
    | None => True
    end.
  (** Guardrail: every per-agent size is positive (when the output is
      populated). *)
  Parameter sizes_positive_law : forall (s : state),
    match out s with
    | Some info => sizes_positive info
    | None => True
    end.

  (** [sig_state inp s] is the **state waveform** of the machine from start
      state [s] with the LHS input [inp] **held**: the [Rtl.sig] trajectory
      of the input-specialized step driven by the constant [tt] input (a
      named instance of [unfold], A2/A3). *)
  Definition sig_state (inp : option (ctx.A * ctx.A)) (s : state) :
      Rtl.sig state :=
    unfold s (fun st _ => step st inp) (sig_const tt).

  (** The waveform is the held-input [iter] trajectory. *)
  Lemma sig_state_iter : forall (inp : option (ctx.A * ctx.A)) (s : state)
      (k : nat),
    sig_state inp s k = iter (fun s' => step s' inp) k s.
  Proof. intros inp s k. unfold sig_state. apply sig_iter. Qed.

  (** **progress_sig.** The **folded** form of [progress]: from cycle 0
      with [lhs] presented, the output window holds the [rhs_map] image of
      [lhs] within [cycle_bound s (Some lhs)] on the [sig_state] waveform
      — stated as a [LeadsTo] so the [Ltl]/[LtlTac] layer fires on it.
      Derived from the unfolded [progress] via [sig_state_iter] — no new
      guardrail is imposed on implementations. *)
  Lemma progress_sig : forall (s : state) (lhs : ctx.A * ctx.A),
    (exists info, rhs_map lhs = Some info) ->
    LeadsTo (cycle_bound s (Some lhs))
      (fun k => k = 0 /\ (exists info, rhs_map lhs = Some info))
      (fun k => out (sig_state (Some lhs) s k) = rhs_map lhs).
  Proof.
    intros s lhs Hlhs. ltl_leadsto. destruct Hphi as [Hk0 _]. subst k.
    destruct (progress s lhs Hlhs) as [n [Hn Hout]].
    exists n. split; [lia|]. rewrite sig_state_iter. exact Hout.
  Qed.
End RhsShapeSig.

(** [RhsSizeAlignment] is the **size-by-tag alignment** (65-T8): the
    per-agent sizes [Rhs.rhs_map] emits are the oracle sizes of the rule's
    RHS agents, and distinct RHS agents' blocks are disjoint. The system
    is taken via [reducer_cfg.S]: a module type cannot take a [System]
    term binder, so the [ReducerParams] module is the binder. *)
Module Type RhsSizeAlignment (clk : ClockCfg) (ctx : ComputeUnitContext)
    (reducer_cfg : ReducerParams ctx) (agent_size : AgentSizeSig)
    (agent_tag : AgentTag ctx agent_size) (Rhs : RhsShapeSig clk ctx).
  (** The per-agent sizes [rhs_map] emits for a LHS pair are exactly the
      oracle sizes of the rule's RHS agents, in [nt_agents] order. (65-T8) *)
  Parameter rhs_per_agent_sizes : forall (l1 l2 : ctx.A) (r : Rule ctx.A)
      (info : RhsSizesInfo),
    sys_rules reducer_cfg.S l1 l2 = Some r -> Rhs.rhs_map (l1, l2) = Some info ->
    rsi_per_agent info = map (fun p => agent_size.size (agent_tag.tag (snd p)))
                             (nt_agents (ru_rhs r)).
  (** RHS agent ids are cumulative block offsets: distinct RHS agents'
      blocks [x, x + size(tag lx)) are disjoint. (65-T8) *)
  Parameter rhs_ids_spaced : forall (r : Rule ctx.A) (x y : nat) (lx ly : ctx.A),
    In (x, lx) (nt_agents (ru_rhs r)) -> In (y, ly) (nt_agents (ru_rhs r)) ->
    x <> y ->
    x + agent_size.size (agent_tag.tag lx) <= y \/
    y + agent_size.size (agent_tag.tag ly) <= x.
End RhsSizeAlignment.

