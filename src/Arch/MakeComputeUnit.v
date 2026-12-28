(**
 * MakeComputeUnit — the top-level composition functor.
 *
 * This module is the **single composition point** of the compute unit: the
 * functor [MakeComputeUnit] takes the six part modules (inhabiting their
 * Sigs) + the two seams + the two active-pairs components (the active-pairs
 * allocator + memory) and constructs the composite machine. It does **not**
 * hold the role adapters or the protocol instantiations — the actual wiring
 * (the four protocols [ProtoGet] / [ProtoAlloc] / [ProtoSave] / [ProtoFree],
 * the controller FSM, the composite state [cu_state], and the per-cycle
 * drivers [cu_drive] / [cu_step]) lives in [MakeController]
 * ([ComputeUnitProto.v:2844]).
 *
 * **The composition map (top to bottom).** The single composition point, in
 * four steps:
 *   1. **Instantiate the shared core.** [Inf] is the [MakeInfra] functor
 *      ([Infra.v]) over the part Sigs; it instantiates [MakeCore] ([Core.v]),
 *      which instantiates [MakeController] ([ComputeUnitProto.v:2844]), which
 *      instantiates the four protocols.
 *   2. **Re-export the core interface.** The local aliases expose the core's
 *      opaque state [t], the initial state [init], the status window
 *      [status], the phase-aware entry condition [well_configured], the
 *      auxiliary predicates ([has_reducible_pair], [completed_reduction]),
 *      the global bound [global_cycle_bound], the representation invariant
 *      [rep_inv], and the generic iteration helpers ([iter_S] / [iter_comm]);
 *      the per-cycle transition is used as [Inf.step].
 *   3. **Discharge the nine [unit_progress_Ctl*] lemmas.** A bounded-liveness
 *      lemma for each controller phase ([CtlIdle], [CtlGet], [CtlPrepare],
 *      [CtlAlloc], [CtlReduce], [CtlApply], [CtlFree1], [CtlFree2],
 *      [CtlSave]): from a well-configured state in the phase, one completed
 *      reduction lands within [global_cycle_bound].
 *   4. **Assemble [unit_progress].** The final law dispatches on the
 *      controller phase to the nine per-phase lemmas.
 *
 * **Organization (issue #92).** This file is being reorganized into a single,
 * readable composition point: the per-phase concerns are being split into
 * one-concern-per-file sub-functors (S10–S20), so this file becomes a thin
 * composition and the composition map above stays the single source of truth
 * for the wiring.
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Lists.List.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Logic.Classical_Prop.
Require Import LamaGraph.Basics.
Require Import ClockDomain.
Require Import Util.
Require Import LamaGraph.Arch.Tactics.
Require Import LamaGraph.Arch.Agent.
Require Import Allocator.
Require Import ActivePairsStorage.
Require Import ActivePairsLoader.
Require Import Reducer.
Require Import LamaGraph.Arch.ComputeUnitContext.
Require Import LamaGraph.Arch.RhsShape.
Require Import ReductionResultProcessor.
Require Import Mem.
Require Import AgentSizeSig.
Require Import Protocol.
Require Import ComputeUnit.
Require Import LamaGraph.INet.Net.
Require Import LamaGraph.INet.Agent.
Require Import LamaGraph.INet.RawSplice.
Require Import LamaGraph.INet.Step.
Require Import ComputeUnitProto.
Require Import MemContents.
Require Import Core.
Require Import Infra.
Require Import CUIdle.
Require Import CUGet.
Require Import CUPrepare.
Require Import CUAlloc.
Require Import CUReduce.
Require Import CUApply.
Require Import CUFree1.
Require Import CUFree2.
Require Import CUSave.
Require Import CUHelpers.
Require Import CUGlobal.

Open Scope nat_scope.
Open Scope bool_scope.


 (**************************************************************************)
 (** ** The composite machine (S6) *)

 (** [MakeComputeUnit] is the **composition functor**: it takes the six part
     modules (inhabiting their Sigs) + the two seams + the two active-pairs
     components (the active-pairs allocator + memory) and constructs the
     composite machine. It reuses [MakeController] (S5) for the controller FSM
     and the composite state, and exposes the composite machine's interface:
     the opaque state [t], the initial state [init], the per-cycle transition
     [step], the status window [status], and the auxiliary predicates
     ([has_reducible_pair], [completed_reduction], [global_cycle_bound],
     [rep_inv]).
     **Packaging.** [MakeComputeUnit] itself is a plain module, not a
     [ComputeUnitSig] implementation: it exposes the composite machine and
     proves the core-three laws in their internal forms ([unit_progress]
     with the [Hrhs_total]/[Hppair] part-contract premises,
     [one_step_soundness] with the [cu_ctl = CtlIdle] premise,
     [inv_preservation] in [Inf.IB]). The [ComputeUnitSig] packaging
     functor [MakeComputeUnitImpl] ([ComputeUnitImpl.v], 65-S5)
     instantiates this functor and discharges every [ComputeUnitSig]
     [Parameter] from those internal forms, bridging the premise gaps
     from the part contracts. This functor defines only the composite
     machine (the laws' subject matter), so the laws are not re-declared
     here in signature form.
     **Status.** [init] remains a [Parameter] (deferred to the follow-up
     task); [completed_reduction], [global_cycle_bound], and [rep_inv] are
     concrete definitions (the phase-aware representation invariant, S2).
     See their individual comments. *)
 Module MakeComputeUnit
     (clk : ClockCfg)
     (ctx : ComputeUnitContext)
     (alloc_cfg : RegionCfg) (Alloc : AllocatorSig clk alloc_cfg)
     (ap_alloc_cfg : RegionCfg) (ApAlloc : AllocatorSig clk ap_alloc_cfg)
     (ap_mem_cfg : MemCfg) (ApMem : MemView ap_mem_cfg)
     (Stor : ActivePairsStorageSig clk ap_alloc_cfg ApAlloc ap_mem_cfg ApMem)
     (mem_cfg : MemCfg) (Mem : MemorySig clk ctx mem_cfg)
     (MemClk : LamaGraph.Arch.Mem.MemorySig clk mem_cfg) (Dec : DecodeSig ctx mem_cfg)
     (Loader : LoaderSig clk ctx mem_cfg MemClk Dec)
     (reducer_cfg : ReducerParams ctx) (Reducer : ReducerSig clk ctx reducer_cfg)
     (Processor : ReductionResultProcessorSig clk ctx mem_cfg MemClk Dec
                      ap_alloc_cfg ApAlloc ap_mem_cfg ApMem Stor)
     (Rhs : RhsShapeSig clk ctx)
     (agent_size : AgentSizeSig) (agent_tag : AgentTag ctx agent_size)
     (align : RhsSizeAlignment clk ctx reducer_cfg agent_size agent_tag Rhs).
   Module Inf := Infra.MakeInfra clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc ap_mem_cfg ApMem Stor mem_cfg Mem MemClk Dec Loader reducer_cfg Reducer Processor Rhs agent_size agent_tag align.
   Module Idle := CUIdle.MakeIdle clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc ap_mem_cfg ApMem Stor mem_cfg Mem MemClk Dec Loader reducer_cfg Reducer Processor Rhs agent_size agent_tag align Inf.
   Module Get := CUGet.MakeGet clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc ap_mem_cfg ApMem Stor mem_cfg Mem MemClk Dec Loader reducer_cfg Reducer Processor Rhs agent_size agent_tag align Inf.
   Module Prepare := CUPrepare.MakePrepare clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc ap_mem_cfg ApMem Stor mem_cfg Mem MemClk Dec Loader reducer_cfg Reducer Processor Rhs agent_size agent_tag align Inf.
   Module Alloc := CUAlloc.MakeAlloc clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc ap_mem_cfg ApMem Stor mem_cfg Mem MemClk Dec Loader reducer_cfg Reducer Processor Rhs agent_size agent_tag align Inf.
   Module Reduce := CUReduce.MakeReduce clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc ap_mem_cfg ApMem Stor mem_cfg Mem MemClk Dec Loader reducer_cfg Reducer Processor Rhs agent_size agent_tag align Inf.
   Module Apply := CUApply.MakeApply clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc ap_mem_cfg ApMem Stor mem_cfg Mem MemClk Dec Loader reducer_cfg Reducer Processor Rhs agent_size agent_tag align Inf.
   Module Free1 := CUFree1.MakeFree1 clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc ap_mem_cfg ApMem Stor mem_cfg Mem MemClk Dec Loader reducer_cfg Reducer Processor Rhs agent_size agent_tag align Inf.
   Module Free2 := CUFree2.MakeFree2 clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc ap_mem_cfg ApMem Stor mem_cfg Mem MemClk Dec Loader reducer_cfg Reducer Processor Rhs agent_size agent_tag align Inf.
   Module Save := CUSave.MakeSave clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc ap_mem_cfg ApMem Stor mem_cfg Mem MemClk Dec Loader reducer_cfg Reducer Processor Rhs agent_size agent_tag align Inf.
   Module Helpers := CUHelpers.MakeHelpers clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc ap_mem_cfg ApMem Stor mem_cfg Mem MemClk Dec Loader reducer_cfg Reducer Processor Rhs agent_size agent_tag align Inf.
   Module Global := MakeCUGlobal clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc ap_mem_cfg ApMem Stor mem_cfg Mem MemClk Dec Loader reducer_cfg Reducer Processor Rhs agent_size agent_tag align Inf.


   (** Local aliases for the core type/predicate names. The generic iteration
       helpers [iter_S] / [iter_comm] / [iter_add] are the [Util] lemmas,
       used directly by the proofs (no local re-asserts — dedup, #92 S7/S19). **)
   Definition t := Inf.t.
   Definition init : t := Inf.init.
   Definition status (s : t) : cu_status := Inf.Core.status s.
   Definition well_configured (s : t) : Prop := Inf.Core.well_configured s.
   Definition has_reducible_pair (s : t) : Prop := Inf.Core.has_reducible_pair s.
   Definition completed_reduction (s s' : t) : Prop := Inf.Core.completed_reduction s s'.
   Definition global_cycle_bound (s : t) : nat := Inf.Core.global_cycle_bound s.
   Definition rep_inv (s : t) (N : Net ctx.A) : Prop := Inf.Core.rep_inv s N.

   Definition phase_next := Helpers.phase_next.
   Definition ctl_forward := Helpers.ctl_forward.
   Definition ctl_alloc12_range := Helpers.ctl_alloc12_range.
   Definition phase_rank := Helpers.phase_rank.
   Definition rank_step_bound := Helpers.rank_step_bound.
   Definition rank_step_mono := Helpers.rank_step_mono.
   Definition mono_le := Helpers.mono_le.
   Definition rank_ivt := Helpers.rank_ivt.
   Definition phase_rank_2_is_alloc1 := Helpers.phase_rank_2_is_alloc1.
   Definition first_of := Helpers.first_of.
   Definition iter_sticky := Helpers.iter_sticky.
   Definition apply_alloc_invariant := Helpers.apply_alloc_invariant.
   Definition apply_alloc_invariant_lt := Helpers.apply_alloc_invariant_lt.
   Definition free1_exit_alloc_eq_traj := Helpers.free1_exit_alloc_eq_traj.
   Definition free1_stay_until_exit := Helpers.free1_stay_until_exit.
   Definition pstep_req_held_freepending := Helpers.pstep_req_held_freepending.
   Definition req_held_along_free_traj := Helpers.req_held_along_free_traj.
   Definition unit_progress_CtlSave := Save.unit_progress_CtlSave.
   Definition unit_progress_CtlFree2 := Free2.unit_progress_CtlFree2.
   Definition unit_progress_CtlFree1 := Free1.unit_progress_CtlFree1.
   Definition unit_progress_CtlApply := Apply.unit_progress_CtlApply.
   Definition reduce_progress_stay := Reduce.reduce_progress_stay.
   Definition reduce_alloc_proc_invariant_lt := Reduce.reduce_alloc_proc_invariant_lt.
   Definition reduce_exit_proto_none := Reduce.reduce_exit_proto_none.
   Definition reduce_suffix_tight := Reduce.reduce_suffix_tight.
   Definition unit_progress_CtlReduce := Reduce.unit_progress_CtlReduce.
   Definition alloc2_exit_alloc_eq_traj := Alloc.alloc2_exit_alloc_eq_traj.
   Definition alloc2_exit_proto_none := Alloc.alloc2_exit_proto_none.
   Definition alloc_traj_ready_quiescent := Alloc.alloc_traj_ready_quiescent.
   Definition alloc2_red_proc_stor_invariant_lt := Alloc.alloc2_red_proc_stor_invariant_lt.
       Definition alloc1_red_proc_stor_invariant_lt := Alloc.alloc1_red_proc_stor_invariant_lt.
   Definition unit_progress_CtlAlloc_suffix := Alloc.unit_progress_CtlAlloc_suffix.
   Definition unit_progress_CtlAlloc_tight := Alloc.unit_progress_CtlAlloc_tight.
   Definition unit_progress_CtlAlloc := Alloc.unit_progress_CtlAlloc.
   Definition prepare_red_proc_stor_alloc_invariant_lt := Prepare.prepare_red_proc_stor_alloc_invariant_lt.
   Definition prepare_exit_proto := Prepare.prepare_exit_proto.
   Definition unit_progress_CtlPrepare_tight := Prepare.unit_progress_CtlPrepare_tight.
   Definition unit_progress_CtlPrepare := Prepare.unit_progress_CtlPrepare.
   Definition get_preserves_parts := Get.get_preserves_parts.
   Definition unit_progress_CtlGet := Get.unit_progress_CtlGet.
   Definition step_idle_to_get := Idle.step_idle_to_get.
   Definition reaches_alloc1 := Idle.reaches_alloc1.
   Definition step_to_alloc1_from_prepare := Idle.step_to_alloc1_from_prepare.
   Definition loader_out_sticky_through_step := Idle.loader_out_sticky_through_step.
   Definition loader_out_sticky_iter := Idle.loader_out_sticky_iter.
   Definition reduction_terminal_loader_populated := Idle.reduction_terminal_loader_populated.
   Definition unit_progress_CtlIdle := Idle.unit_progress_CtlIdle.
   (* [wc_reestablish s1 Hctl] : BEGIN the re-establishment of
       [well_configured s1] by unfolding the predicate, specializing to the
       next phase via [Hctl] (the [cu_ctl s1 = <next phase>] fact),
       simplifying, and splitting the conjunction into its conjunct goals.
       [well_configured] is a MATCH on [cu_ctl s1], so the rewrite targets
       the match scrutinee: if [Hctl] is stated with the [s1] set-binding
       LHS it matches directly; if it is stated with the UNFOLDED LHS
       (e.g. [cu_ctl (Inf.step s)]), the [unfold s1] fallback rewrites the
       scrutinee first (the conjuncts then come out in unfolded form, which
       [wc_close]'s own [unfold s1] fallback also copes with).
       It leaves the conjuncts OPEN; the caller closes them with
       [all: wc_close s1 pres] (from [Tactics]) using the preservation facts
       [pres] asserted/posed beforehand. The two-line form
       [wc_reestablish s1 Hctl. all: wc_close s1 pres.] is REQUIRED: Rocq 9.3
       drops the focus after a sub-tactic closes a goal, so no single compound
       tactic can both split and close all conjuncts (see the note on
       [wc_close] in [Tactics]). Factors the mechanical [well_configured]
       re-establishment boilerplate (task #78). *)
   Tactic Notation "wc_reestablish" ident(s1) constr(Hctl) :=
     unfold well_configured, Inf.Core.well_configured;
     first [ rewrite Hctl | unfold s1; rewrite Hctl ];
     simpl;
     repeat split.

  (** [phase_next p] is the **successor** of phase [p] in the cyclic
      controller order [CtlIdle -> CtlGet -> CtlPrepare -> CtlAlloc ->
      CtlReduce -> CtlApply -> CtlFree1 -> CtlFree2 ->
      CtlSave -> CtlIdle]. *)


  (** [ctl_forward]: one [step] advances the controller phase to the **same**
      or the **next** phase in the cyclic order. The controller FSM is
      forward-only: [ctl_next_phase] maps each phase to itself (the
      completion condition is not met) or to its successor (the completion
      condition is met), and [cu_drive] preserves the phase. *)

  (** [ctl_alloc12_range]: the **range fact** for the [CtlAlloc] window.
      If the controller starts in [CtlAlloc] and **never** reaches [CtlReduce]
      within [n] steps, then every state [iter step k s] for [k <= n] is in
      [CtlAlloc].
      **Why.** The controller is forward-only ([ctl_forward]): from [CtlAlloc]
      it can only stay in [CtlAlloc] or move to [CtlReduce]. Since [CtlReduce]
      is never reached in the window, the controller is trapped in [CtlAlloc]
      throughout. The conclusion is stated as the disjunction
      [= CtlAlloc \/ = CtlAlloc] (a vestige of the old two-phase
      [CtlAlloc]\/[CtlAlloc] range) so that it matches the shape of the
      RANGE premise of the [Inf] entry lemmas
      ([Inf.alloc1_endpoint_alloc_state] / [Inf.alloc2_entry_*]). *)

  (**************************************************************************)
  (** ** [unit_progress] (S5d final piece) *)

  (** Per-phase progress-to-idle helpers: from a well-configured state in
      phase [P] (with a reducible pair), the composite machine reaches
      [CtlIdle] (one completed reduction) within [global_cycle_bound s]
      cycles. Each helper chains the per-phase progress lemmas from [P] to
      [CtlIdle], carrying [well_configured] at each intermediate state, and
      sums the per-phase bounds (a suffix of the [global_cycle_bound] sum,
      hence [<= global_cycle_bound s]). *)

  (** [unit_progress_CtlSave]: from [CtlSave], one [step] reaches [CtlIdle]
      ([save_progress]); the state changes (the phase moves [CtlSave ->
      CtlIdle]). The bound [1] is trivially [<= global_cycle_bound s]. *)
 (**************************************************************************)
 (** ** Per-phase unit_progress lemmas (complete a reduction within the bound) *)

  (** [unit_progress_CtlFree2]: from [CtlFree2], the machine reaches [CtlIdle]
      (one completed reduction) within [global_cycle_bound s] cycles. Chains
      [free2_progress] (to [CtlSave]) + [save_progress] (to [CtlIdle]). *)

 


  (** [apply_alloc_invariant]: [cu_alloc] is preserved by [iter step n]
      throughout the [CtlApply] phase (including the transition step to
      [CtlFree1]). Requires the stay property: the controller is [CtlApply]
      for all k < n. *)

  (** [apply_alloc_invariant_lt]: [cu_alloc] is preserved by [iter step n]
      when the controller is [CtlApply] for all k < n (strict). This is the
      variant needed when the phase transitions at step n (e.g. CtlApply ->
      CtlFree1). *)

  (** [free1_exit_alloc_eq_traj]: the allocator at the [n]-th step from a
      [CtlFree1] entry (where the controller stays in [CtlFree1] for steps
      [0..n-1]) equals the allocator in the [free_traj] trajectory at step [n].
      Bridges the [cu_step] trajectory to the [free_traj] trajectory at the
      exit point (the [CtlFree2] entry). *)

  (** [free1_stay_until_exit]: from a quiescent [CtlFree1] entry (proto
      [PLFree frst0], [frst0] at [CheckReady]/[FreePending t], the free port
      idle, the request [t] held along the [free_traj] trajectory), if the
      [free_traj] trajectory reaches [CheckReady]/[FreePending2 t] at step [n]
      (the first free ack consumed at the transition [n-1 -> n]), then the
      machine stays in [CtlFree1] for every step [k < n]. This is the
      machine-level stay property that [free1_exit_alloc_eq_traj] needs as a
      hypothesis. Derived from [free_traj_fp2_checkready_first_ack] (the aux is
      [FreePending] at step [n-1]) + [pf_is_pending2_backward] (the aux is
      [FreePending] for all [j <= n-1]) + [free1_stay_when_pending] (the
      machine stays in [CtlFree1] while the aux is [FreePending]). *)

  (** [pstep_req_held_freepending]: one [PF.pstep] from a state whose aux is
      [FreePending FT] keeps the free request [FT] held: the resulting aux is
      either [FreePending FT] (CheckReady/Request/Wait, or Done without the ack)
      or [FreePending2 FT] (Done with the ack), both of which carry [Some FT]. *)

  (** [req_held_along_free_traj]: along the free trajectory starting from
      [init_free_proto s1], the free request ([free_target s1]) is held for
      every step [k <= n2]. The aux is monotone (FreePending -> FreePending2
      -> Freed) and the target is preserved; the "first pending2" fact ensures
      the aux is [FreePending] for [k < n2], hence never [Freed] for
      [k <= n2] (at [k = n2] it is at most [FreePending2]). *)

  (** [unit_progress_CtlApply]: from [CtlApply], the machine reaches [CtlIdle]
      (one completed reduction) within [global_cycle_bound s] cycles. Chains
      [apply_to_free1] (to [CtlFree1]) + [free1_progress] (to [CtlFree2]) +
      [free2_progress] (to [CtlSave]) + [save_progress] (to [CtlIdle]). *)

  (** [unit_progress_CtlFree1]: from [CtlFree1], the machine reaches [CtlIdle]
      (one completed reduction) within [global_cycle_bound s] cycles. Chains
      [free1_progress] (to [CtlFree2]) + [free2_progress] (to [CtlSave]) +
      [save_progress] (to [CtlIdle]). *)

  (** [alloc2_exit_alloc_eq_traj]: at the [CtlReduce] entry reached from
      [CtlAlloc] (after [n1] steps, the machine having stayed in [CtlAlloc]
      for every step [k < n1]), the allocator is exactly the [alloc_traj]
      endpoint. Bridges [cu_alloc] to the allocator trajectory, the analogue of
      [free1_exit_alloc_eq_traj] for the allocation phase. *)

  (** [alloc2_exit_proto_none]: at the CtlAlloc -> CtlReduce transition, the
      controller sets [cu_proto := PLNone]. Captures the ~30-line sub-proof
      repeated in the CtlReduce-entry [well_configured] re-establishments
      (task #78). *)

  (** [alloc_traj_ready_quiescent]: the **first** time the [alloc_traj]
      trajectory becomes [pa_is_allocdone] (i.e. every RHS agent has been
      allocated and the aux has finalized to [AllocDone]), the alloc-port
      in-flight window is closed. This is the allocation-phase analogue of the
      free trajectory's first-ack / first-pending2 characterization: the
      [pa_is_allocdone] flag flips to [true] at the finalize step (the
      [Rq.step] of a [CheckReady] / [Request] / [Wait] phase whose aux is
      [Allocating (k, nil)]), at which point [in_flight_alloc] has cleared.
      The "first" precondition ([forall k < n, pa_is_allocdone ... = false])
      rules out earlier done states so that [n] is pinned to the finalize
      cycle. The [in_flight_alloc A0 = false] premise is the quiescent-entry
      condition (the alloc port is closed at the trajectory's start). *)

  (** [reduce_progress_stay]: from a [well_configured] state in [CtlReduce]
      (protocol-local state [PLNone]), the controller reaches [CtlApply] within
      [Reducer.cycle_bound (cu_red s)] global cycles, **staying in [CtlReduce]**
      for every step [k < n]. This is [reduce_progress] with the stay property
      exposed (needed to carry the undriven parts — allocator and processor —
      through the [CtlReduce] phase). *)


  (** [reduce_alloc_proc_invariant_lt]: [cu_alloc] and [cu_proc] are preserved
      by [iter step n] when the controller is [CtlReduce] for all k < n (strict).
      This is the variant needed when the phase transitions at step n
      (e.g. CtlReduce -> CtlApply). *)

  (** [reduce_exit_proto_none]: at the **CtlApply entry** reached from a
      [CtlReduce] state (the machine stays in [CtlReduce] for steps [0..n-1]
      and transitions at step [n]), the protocol-local state is [PLNone]. The
      [CtlReduce -> CtlApply] transition of [cu_step] initializes the protocol
      to [PLNone] (see [step_reduce_eval]). *)

  (** [unit_progress_CtlReduce]: from a [well_configured] state in [CtlReduce]
      with a reducible pair, the machine reaches [CtlIdle] (one completed
      reduction) within [global_cycle_bound s] cycles. Chains
      [reduce_progress_stay] (to [CtlApply]) + [apply_to_free1] (to [CtlFree1])
      + [free1_progress] (to [CtlFree2]) + [free2_progress] (to [CtlSave]) +
      [save_progress] (to [CtlIdle]). The allocator and processor are undriven
      throughout [CtlReduce] and [CtlApply], so their quiescence facts (PA / PF
      in-flight windows, processor [done]) carry through unchanged to the
      [CtlFree1] entry, where [well_configured] is re-established. *)
  (** [reduce_suffix_tight]: from a [well_configured] [CtlReduce] entry, the
      machine completes a reduction within the **tight** reduce-suffix bound
      [CBr + CBa + 2*X + 7] where [CBr] / [CBa] are the reducer / processor cycle
      bounds and [X] is the free-port cycle bound at the entry allocator (the
      [alloc] steps never change it, by [pf_cycle_bound_alloc_eq]). This is the
      tight analogue of [unit_progress_CtlReduce] (whose conclusion is the loose
      [global_cycle_bound s]); it is the reusable suffix needed by the
      early-phase lemmas (CtlAlloc / CtlPrepare / CtlGet) to sum a tight
      alloc-prefix bound with the reduce-suffix bound. *)


  (** [alloc2_red_proc_stor_invariant_lt]: [cu_red], [cu_proc] and [cu_stor]
      are preserved by [iter step n] when the controller is [CtlAlloc] for all
      k < n (strict). This is the variant needed when the phase transitions at
      step n (e.g. CtlAlloc -> CtlReduce): the step taken *from* a CtlAlloc
      state carries these parts unchanged, even though the resulting state is
      already in the next phase. Mirrors [reduce_alloc_proc_invariant_lt]. *)

  (** [alloc2_ready_at_transition]: if the machine transitions from [CtlAlloc]
      to [CtlReduce] at step [n] (staying in [CtlAlloc] for all k < n), then the
      alloc protocol is done at step [n] of the [alloc_traj] trajectory
      ([pa_is_allocdone] holds on the trajectory endpoint). The transition
      requires [ctl_alloc_done] to be true at the drive of step [n-1], which
      checks [pa_is_allocdone] on the PA state at step [n]. *)

  (** [unit_progress_CtlAlloc_suffix]: from a [well_configured] [CtlAlloc]
      state at a **suffix** entry — the alloc protocol in [CheckReady] with
      aux [Allocating (length prefix, rem)] and [alloc_sizes s = prefix ++ rem] —
      the machine completes a reduction within the global cycle bound.
      Structure: [alloc_loop_to_reduce] iterates the single-agent alloc lemmas
      over [rem] to reach [CtlReduce], then the [unit_progress_CtlReduce]
      suffix completes the reduction. *)


  (** [alloc1_red_proc_stor_invariant_lt]: [cu_red], [cu_proc] and [cu_stor]
      are preserved by [iter step n] when the controller is [CtlAlloc] at the
      start and for every step [k < n]. The endpoint phase at step [n] is
      irrelevant to the preservation: each step taken from a [CtlAlloc] state
      carries these parts unchanged, so the invariant holds up to and including
      step [n]. Mirrors [alloc2_red_proc_stor_invariant_lt] (two premises, no
      endpoint). *)



  (** [prepare_red_proc_stor_alloc_invariant_lt]: while the controller stays in
      [CtlPrepare] for [k < n] steps, the undriven part-states (allocator,
      reducer, processor, storage) are preserved after [n] [step]s. Mirrors
      [alloc1_red_proc_stor_invariant_lt] (which additionally preserves
      [cu_alloc], since the prepare phase does not drive the allocator). *)

  (** [prepare_exit_proto]: at the [CtlAlloc] entry reached from [CtlPrepare]
      (the transition fires at step [n]), the protocol state is
      [PLAlloc (init_alloc_proto s1)] where [s1 = iter step n s]. The transition
      sets the proto to [PLAlloc (init_alloc_proto (cu_drive sm1))] (the driven
      predecessor); since the transition preserves [cu_alloc], [cu_load] and
      [cu_rhs] from the driven state, [init_alloc_proto (cu_drive sm1) =
      init_alloc_proto s1] (the sizes come from [Rhs.out], so [cu_rhs]
      preservation is essential). This is the [well_configured] CtlAlloc
      conjunct [cu_proto s1 = PLAlloc (init_alloc_proto s1)]. *)



  (** [unit_progress_CtlAlloc]: from a [well_configured] [CtlAlloc] state with
      a reducible pair, the machine completes a reduction within the global
      cycle bound. Structure: [alloc_loop_to_reduce] iterates the
      single-agent alloc lemmas ([alloc_one_progress] / [alloc_last_progress]
      / [alloc_empty_progress]) over the [alloc_sizes] list from either the
      first entry ([init_alloc_proto]) or a suffix entry, reaching
      [CtlReduce]; the [unit_progress_CtlReduce] suffix completes the
      reduction. *)
  (** [unit_progress_CtlAlloc_tight]: the [unit_progress_CtlAlloc] pipeline with
      the **tight** bound ([alloc_loop_bound (cu_alloc s) (alloc_sizes s)] +
      reducer + processor + 2 * PF bound at the [alloc_chain] endpoint + 8),
      so it can be chained under an earlier phase without double-counting. *)

  (** [unit_progress_CtlPrepare_tight]: the [unit_progress_CtlPrepare] pipeline
      with the **tight** bound (loader + [Rhs] [None]-input bound +
      [alloc_worst_bound] + reducer + processor + 2 * PF bound + 8, no
      unused-phase slack), so it can be chained under an earlier phase
      (CtlGet/CtlIdle) without double-counting. Takes the [Hrhs_total] and
      [Hppair] premises (the [rhs_map] is total and the first loader output is
      a [PPair]). *)
  (** [unit_progress_CtlPrepare]: from a [well_configured] [CtlPrepare] state
      with a reducible pair, the machine completes a reduction within the
      global cycle bound. Structure: the [prepare_progress] prefix drives the
      prepare phase to the [CtlAlloc] entry, then the
      [unit_progress_CtlAlloc_tight] suffix completes the reduction with the
      tight bound. *)



  (** [get_preserves_parts]: over [n] [step]s that stay in [CtlGet] (the
      [k < n] premise), the get phase preserves [cu_load] / [cu_alloc] /
      [cu_red] / [cu_proc] / [cu_rhs]. This is what the [unit_progress_CtlGet]
      bound argument needs: the loader is unchanged at the [CtlPrepare] entry
      reached from [CtlGet], so [Loader.cycle_bound] matches the
      [global_cycle_bound] term exactly. *)


  (** [unit_progress_CtlGet]: from a [well_configured] [CtlGet] state with a
      reducible pair, the machine reaches [CtlIdle] within [global_cycle_bound]
      cycles, **leaving one cycle of slack** ([n + 1 <= global_cycle_bound s]).
      The get phase fetches the pair (consuming it from storage) and reaches
      [CtlPrepare]; the get phase does not advance the loader (only [CtlPrepare]
      does), so [cu_load] is unchanged at the [CtlPrepare] entry and the
      [Loader.cycle_bound] term matches [global_cycle_bound] exactly. The rest
      of the pipeline is discharged by [unit_progress_CtlPrepare_tight]. The
      get + prepare-tight constants sum to [13] against the [20] in
      [global_cycle_bound], leaving slack of at least one cycle; that slack is
      what lets [unit_progress_CtlIdle] prepend its single
      [CtlIdle -> CtlGet] step and still land within the bound. *)

  (**************************************************************************)
  (** ** CtlIdle phase: the full pipeline (S5d, 10th per-phase lemma) *)

  (** [step_idle_to_get]: from a [CtlIdle] state with a reducible pair, one
      [step] transitions to [CtlGet] (initializing the get protocol) and
      preserves all six part-states. The [CtlIdle] arm of [cu_step] fires the
      [CtlIdle -> CtlGet] transition exactly when [ctl_has_reducible_pair] is
      [true]; the [CtlIdle] drive is a no-op, so the parts are carried. *)

  (**************************************************************************)
  (** ** Phase rank + the "reaches CtlAlloc" fact (for the CtlIdle s <> s') *)

  (** [phase_rank] orders the controller phases along the pipeline
      [CtlGet -> CtlPrepare -> CtlAlloc -> ... -> CtlSave -> CtlIdle] (rank
      [0] to [8]). It is the witness that a completed reduction from [CtlGet]
      to [CtlIdle] must pass through every intermediate phase. *)

  (** [rank_step_bound]: one [step] raises the phase rank by **at most one**
      (the controller is forward-only: it stays or advances to [phase_next];
      the only "backward" move is the [CtlIdle -> CtlGet] reset, which drops
      the rank to [0] and still satisfies the bound). *)

  (** [rank_step_mono]: one [step] does **not lower** the phase rank, provided
      the current phase is not [CtlIdle] (the only "backward" move is the
      [CtlIdle -> CtlGet] reset). *)

  (** [mono_le]: a non-decreasing function satisfies [r j <= r n'] for
      [j <= n']. *)

  (** [rank_ivt]: a discrete intermediate-value fact. A rank trajectory that
      starts at [0], ends at [>= 2], and rises by **at most one** per step must
      hit [2] at some step in [1, n]. (The [CtlIdle -> CtlGet] reset drops the
      rank to [0], but the bound [r (j+1) <= r j + 1] still holds, so the
      argument is unaffected.) *)

  (** [first_of]: a generic "first witness" fact. If [P] holds somewhere in
      [0, n], then there is a **least** [k <= n] with [P k] (no [P j] for
      [j < k]). Used to isolate the first [CtlIdle] of a trajectory so the
      phase-rank IVT runs on a segment with no [CtlIdle -> CtlGet] reset. *)

  (** [reaches_alloc1]: a completed reduction from [CtlGet] to [CtlIdle]
      **passes through [CtlAlloc]**: there is a step [q] in [1, n] at which
      the controller is in [CtlAlloc], and [q] is the **first** such step
      (no [CtlAlloc] before it). This is the phase-graph fact the CtlIdle
      [s <> s'] argument needs (the loader is populated exactly at the
      [CtlPrepare -> CtlAlloc] transition).

      The argument isolates the **first** [CtlIdle] [k <= n] (via
      [first_of]) and runs the phase-rank IVT on [0, k]: on that segment the
      controller never sits in [CtlIdle], so the rank is non-decreasing and
      the IVT yields the first rank-[2] (=[CtlAlloc]) step. *)

  (** [step_to_alloc1_from_prepare]: [CtlAlloc] is entered **only** from
      [CtlPrepare] (the [CtlPrepare] arm of [cu_step] is the sole producer of
      [CtlAlloc]). Hence the step before a [CtlAlloc] **entry** (i.e. when
      the controller was **not** already in [CtlAlloc]) is [CtlPrepare]. *)

  (**************************************************************************)
  (** ** Loader.out stickiness through the composite step *)

  (** [loader_out_sticky_through_step]: the loader's [out] window, once
      populated, stays populated after one composite [step]. In every phase
      except [CtlPrepare] the loader part-state is carried unchanged; in
      [CtlPrepare] it is advanced by [Loader.step], and [Loader.out_sticky]
      preserves the populated window. *)

  (** [loader_out_sticky_iter]: the loader's [out] window, once populated at
      step [q], stays populated at every later step [n >= q]. *)

  (** [reduction_terminal_loader_populated]: the terminal of a completed
      reduction from [CtlGet] has a **populated** loader [out] window. The
      reduction passes through [CtlAlloc] ([reaches_alloc1]); at the
      [CtlPrepare -> CtlAlloc] transition the loader's [out] is populated
      ([alloc_entry_outs]); and the populated window is sticky through every
      later step ([loader_out_sticky_iter]). *)

  (**************************************************************************)
  (** ** unit_progress_CtlIdle (the 9th per-phase lemma) *)

  (** [unit_progress_CtlIdle]: from a well-configured [CtlIdle] state with a
      reducible pair, one completed reduction (the **full** pipeline
      [CtlIdle -> CtlGet -> ... -> CtlSave -> CtlIdle]) lands within
      [global_cycle_bound s]. The single [CtlIdle -> CtlGet] step is prepended
      to the [CtlGet] progress ([unit_progress_CtlGet], which carries one cycle
      of slack). The [s <> s'] conjunct of [completed_reduction] is the
      non-trivial part: both endpoints are [CtlIdle], so the controller cannot
      distinguish them; instead the **loader** does — its [out] window is
      [None] at the entry and populated (and sticky) at the terminal
      ([reduction_terminal_loader_populated]). *)

  (**************************************************************************)
  (** ** [unit_progress] (9-case assembly) *)

  (** [unit_progress]: from a well-configured state with a reducible pair,
      one completed reduction lands within [global_cycle_bound s]. The proof
      splits on the current phase and dispatches to the per-phase lemma.
      The [CtlGet] case carries one cycle of slack ([n + 1 <= gcb]), which
      is weakened to [n <= gcb] via [lia]. The [CtlIdle] case prepends the
      single [CtlIdle -> CtlGet] step to the [CtlGet] progress. *)
  Lemma unit_progress (s : Inf.t) :
    Inf.Core.well_configured s ->
    Inf.Core.has_reducible_pair s ->
    (forall lhs, exists info, Rhs.rhs_map lhs = Some info) ->
    (forall p, In p (Stor.stored (Inf.Ctrl.cu_stor s)) ->
       exists pa1 pa2, Loader.prepare
         (fun a => Mem.mem (Processor.wr_state (Inf.Ctrl.cu_proc s)) a) p
         = Some (pa1, pa2)) ->
    (exists (p : nat * nat) (pa1 pa2 : PreparedAgent ctx.A ctx.P),
       Inf.Ctrl.cu_load s = Loader.init p /\
       Loader.prepare (fun a => Mem.mem (Processor.wr_state (Inf.Ctrl.cu_proc s)) a) p
         = Some (pa1, pa2)) ->
    exists n, n <= Inf.Core.global_cycle_bound s /\
              Inf.Core.completed_reduction s (iter Inf.step n s).
  Proof.
    intros Hwc Hred Hrhs_total Hprep_stored Hprep_load.
    destruct (Inf.Ctrl.cu_ctl s) eqn:Hctl.
    - (* CtlIdle *)
      exact (unit_progress_CtlIdle s Hwc Hctl Hred Hrhs_total Hprep_stored).
    - (* CtlGet: n + 1 <= gcb implies n <= gcb. *)
      pose proof (unit_progress_CtlGet s Hwc Hred Hctl Hrhs_total Hprep_stored) as Hres.
      destruct Hres as [n Hrest].
      destruct Hrest as [Hn Hcomp].
      exists n.
      split.
      + lia.
      + exact Hcomp.
    - (* CtlPrepare *)
      exact (unit_progress_CtlPrepare s Hwc Hctl Hrhs_total Hprep_load).
    - (* CtlAlloc *)
      assert (Hppair0 : exists pa1 pa2, Loader.out (Inf.Ctrl.cu_load s) = Some (PPair ctx.A ctx.P pa1 pa2)).
      { pose proof Hwc as Hwc'. unfold Inf.Core.well_configured in Hwc'.
        rewrite Hctl in Hwc'. cbn in Hwc'.
        destruct Hwc' as [_ [_ [_ [_ [_ [_ [_ [_ [_ Hppair0]]]]]]]]]. exact Hppair0. }
      exact (unit_progress_CtlAlloc s Hwc Hctl Hppair0).
    - (* CtlReduce *)
      exact (unit_progress_CtlReduce s Hwc Hctl).
    - (* CtlApply *)
      exact (unit_progress_CtlApply s Hwc Hctl).
    - (* CtlFree1 *)
      exact (unit_progress_CtlFree1 s Hwc Hctl).
    - (* CtlFree2 *)
      exact (unit_progress_CtlFree2 s Hwc Hctl).
    - (* CtlSave *)
      exact (unit_progress_CtlSave s Hwc Hctl).
  Qed.

  (**************************************************************************)
  (** ** [one_step_soundness] (partial correctness) *)

  (** [one_step_soundness]: from a [CtlIdle] state representing [N], one
      completed reduction ends representing a net one abstract [Step.step]
      from [N]. The [CtlIdle] premise is essential: from a mid-transaction
      phase (e.g. [CtlFree1]) [rep_inv] already describes the post-splice
      net, so the abstract step has already fired and the conclusion (which
      needs a fresh [Step.step] from [N]) is not available. The pipeline
      ([Inf.IB.completed_reduction_pipeline]) gives either the splice
      witness or a no-op endpoint; the latter is excluded by
      [Inf.IB.completed_reduction_noop_no_rule] under the rule-existence
      premise. *)
  Lemma one_step_soundness (s s' : Inf.t) (N : Net ctx.A) :
    rep_inv s N ->
    Inf.Ctrl.cu_ctl s = CtlIdle ->
    completed_reduction s s' ->
    (forall a b, is_active_pair ctx.A (sys_arity reducer_cfg.S) N a b ->
       exists (r : Rule ctx.A) (alpha beta : ctx.A),
         agent_label ctx.A N a = Some alpha /\
         agent_label ctx.A N b = Some beta /\
         sys_rules reducer_cfg.S alpha beta = Some r) ->
    exists (N' : Net ctx.A) (w : Step.step ctx.A reducer_cfg.S N N'),
      rep_inv s' N'.
  Proof.
    intros Hinv Hidle Hcomp HC2.
    destruct (Inf.IB.completed_reduction_pipeline s N Hinv Hidle s' Hcomp)
      as [[N' [a [b [r [bases [alpha [beta [Hrep [HNeq [Hla [Hlb [Hap [Hsys [Hlhs [Hnd [Hdisj Hlen]]]]]]]]]]]]]]]] | Hrep].
    - assert (Hiso : NetIso.net_iso ctx.A (sys_arity reducer_cfg.S)
      (raw_splice ctx.A (sys_arity reducer_cfg.S) N a b r) N').
      { rewrite HNeq.
        apply (splice_at_iso ctx.A (sys_arity reducer_cfg.S) N a b r bases Hnd Hdisj Hlen).
        exact (wf_ids (sys_valid_wf ctx.A reducer_cfg.S alpha beta r Hsys)). }
      exists N'. exists (Step.step_intro ctx.A reducer_cfg.S N N' a b alpha beta r
        (Inf.IB.rep_inv_wf s N Hinv) Hap Hla Hlb Hsys Hlhs Hiso).
      exact Hrep.
    - exfalso.
      exact (Inf.IB.completed_reduction_noop_no_rule s s' N Hinv Hidle Hcomp HC2 Hrep).
  Qed.

  (**************************************************************************)
  (** ** [unit_progress_sig] (the folded [LeadsTo] form, S30) *)

  (** [unit_progress_sig] is the **folded [LeadsTo] form** of [unit_progress]:
      the [Ltl.LeadsTo] re-expression over the composite trace [sig_state],
      proved by the [LeadsTo_trans] chain in [CUGlobal] (the nine per-phase
      [link_*] lemmas). It is logically equivalent to [unit_progress] (which
      stays intact above); the folded form is the one the [Ltl]/[LtlTac] layer
      fires on. Re-exported here so it is accessible at the top level. *)
  Definition unit_progress_sig (s : Inf.t) := Global.unit_progress_sig s.

End MakeComputeUnit.
