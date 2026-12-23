(**
 * LtlCu — the compute unit's temporal laws as LTL.
 *
 * This module re-expresses the compute unit's **temporal core laws** as
 * **LTL properties** over the unit's state trace, and discharges them by
 * **delegation** to the existing [MakeComputeUnit] / [Infra] lemmas — via the
 * [LtlTac] automation layer ([ltl_auto], S3/S4): the CU discharge lemmas are
 * registered in [ltl_db], and each law's proof is [ltl_auto] (the cascade
 * recognizes the temporal shape, emits the skeleton, and discharges the
 * residual by [eauto with ltl_db] applying the registered CU lemma). It is the
 * compute-unit application of the concrete [Ltl] layer: the laws read as
 * temporal properties (bounded liveness, safety, bounded safety), and the
 * existing rank/invariant machinery is the discharge mechanism (no new hard
 * lemmas — the LTL forms are definitionally the same propositions).
 *
 * **The laws.**
 *  * [ltl_unit_progress] — [unit_progress] as **bounded liveness** ([BEven]):
 *    a reduction completes within [global_cycle_bound] cycles.
 *  * [ltl_inv_preservation] — [inv_preservation] as **safety** ([Always]): every
 *    state on the trace represents a net.
 *  * [ltl_alloc12_range] — [ctl_alloc12_range] as **bounded safety**
 *    ([BAlways]): the controller range fact (a complex property with a "never
 *    reaches" premise).
 *
 * **Layering.** [LtlCu] sits at the **top** of the compute-unit stack: it
 * depends on [Ltl] (the temporal layer) and [MakeComputeUnit] (the composite
 * machine + its laws). It is a **functor** over the same part Sigs as
 * [MakeComputeUnit] (there is no concrete part implementation in the tree yet,
 * so it is parametric over the parts, exactly like [MakeComputeUnit]).
 *
 * **Scope.** This module covers the **temporal** core laws. It does not touch
 * the semantic/refinement laws (e.g. [one_step_soundness]), which are not
 * temporal. The deferred B5 properties (termination, no-spurious-OOM,
 * empty-stack-on-success, status-stability) are the natural next applications
 * of the [Ltl] layer, once the concrete status refinement makes the terminal
 * statuses reachable (see the task #77 detailed plan, Design Notes).
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import ClockDomain.
Require Import Allocator.
Require Import ActivePairsStorage.
Require Import ActivePairsLoader.
Require Import Reducer.
Require Import LamaGraph.Arch.ComputeUnitContext.
Require Import ReductionResultProcessor.
Require Import Mem.
Require Import AgentSizeSig.
Require Import LamaGraph.INet.Net.
Require Import ComputeUnitProto.
Require Import MakeComputeUnit.
Require Import Ltl.
Require Import LtlTac.

Open Scope nat_scope.

Module MakeLtlCu
    (clk : ClockCfg)
    (ctx : ComputeUnitContext)
    (alloc_cfg : RegionCfg) (Alloc : AllocatorSig clk alloc_cfg)
    (ap_alloc_cfg : RegionCfg) (ApAlloc : AllocatorSig clk ap_alloc_cfg)
    (ap_mem_cfg : MemCfg) (ApMem : MemSig clk ap_mem_cfg)
    (storage : ActivePairsStorageSig clk ap_alloc_cfg ApAlloc ap_mem_cfg ApMem)
    (loader_cfg : LoaderParams ctx) (rd : MemoryReaderSig ctx loader_cfg)
    (loader : LoaderSig clk ctx loader_cfg rd)
    (reducer_cfg : ReducerParams ctx) (reducer : ReducerSig clk ctx reducer_cfg)
    (proc_cfg : ProcessorParams ctx) (wr : MemoryWriterSig ctx proc_cfg)
    (processor : ReductionResultProcessorSig clk ctx proc_cfg wr
                 ap_alloc_cfg ApAlloc ap_mem_cfg ApMem storage)
    (mem_cfg : MemCfg) (mem : MemSig clk mem_cfg)
    (agent_size : AgentSizeSig) (agent_tag : AgentTag agent_size).

  (** [CU] is the composite machine (the [MakeComputeUnit] instantiation): its
      opaque state [t], per-cycle [step], the auxiliary predicates, and the two
      temporal laws ([unit_progress], [Inf.inv_preservation]). *)
  Module CU := MakeComputeUnit clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
    ap_mem_cfg ApMem storage loader_cfg rd loader reducer_cfg reducer
    proc_cfg wr processor agent_size agent_tag.

  (** [tr s] is the **state trace** of the unit from [s]: [tr s k = iter step k
      s] (the state at global cycle [k]). It is the [Ltl] trace the properties
      below quantify over. *)
  Definition tr (s : CU.t) : trace CU.t := trace_of_step CU.t CU.Inf.step s.

  (** [phase s] is the **controller phase** of the state [s] (the [ctl_phase]
      projection). Lifted to a waveform over the trace by [phase_sig], it is the
      predicate the controller-range LTL property below quantifies over. *)
  Definition phase (s : CU.t) : ctl_phase := CU.Inf.Ctrl.cu_ctl s.

  (** [phase_sig s] is the **phase waveform** over the trace from [s]:
      [phase_sig s k = phase (tr s k)] (the controller phase at global cycle
      [k]). *)
  Definition phase_sig (s : CU.t) : Rtl.sig ctl_phase := fun k => phase (tr s k).

  (** [tr_S]: the trace step law — [tr s (S k) = step (tr s k)]. This is what
      lets an [Always] (safety) induction step apply [inv_preservation] to the
      trace. It is [iter_comm] (commuting one [step] past [k] iterations). *)
  Lemma tr_S (s : CU.t) (k : nat) : tr s (S k) = CU.Inf.step (tr s k).
  Proof.
    cbn.
    exact (CU.Inf.iter_comm _ CU.Inf.step k s).
  Qed.

  (** The CU discharge lemmas, registered in [ltl_db] for [ltl_auto]'s
      [eauto with ltl_db] branch (the D3 hint-DB contract: consumers register
      their own lemmas). [CU.unit_progress] / [CU.ctl_alloc12_range] are the
      premise-carrying delegations the [ltl_unit_progress] /
      [ltl_alloc12_range] goals reduce to; [CU.Inf.inv_preservation] is the
      one-step invariant law; [tr_S] is the trace-step law (inert for these
      goals per D4 — [eauto] does not rewrite non-equality goals via [Resolve]
      equality hints — but registered for a future refined [rep_inv]). *)
  Hint Resolve CU.unit_progress CU.ctl_alloc12_range CU.Inf.inv_preservation
    tr_S : ltl_db.

  (**************************************************************************)
  (** ** The two core laws, re-expressed as LTL *)

  (** **ltl_inv_preservation (safety).** If the trace starts in a state
      representing a net, then **every** state on the trace represents some net:
      [rep_inv s N0 -> Always (fun k => exists N, rep_inv (tr s k) N)]. This is
      the [inv_preservation] law in LTL form (□-style safety), discharged by
      iterating [CU.Inf.inv_preservation] along the trace. (With the current
      well-formedness-only [rep_inv] the proof is degenerate — [rep_inv] ignores
      its state argument — but the structure (induction + [inv_preservation] +
      [tr_S]) is exactly what the refined [rep_inv] will need.) *)
  Lemma ltl_inv_preservation (s : CU.t) (N0 : Net ctx.A) :
    CU.rep_inv s N0 ->
    Always (fun k => exists (N : Net ctx.A), CU.rep_inv (tr s k) N).
  Proof.
    intro Hrep.
    ltl_auto.
  Qed.

  (** **ltl_unit_progress (bounded liveness).** From a well-configured state
      with a reducible pair, a reduction completes **within
      [global_cycle_bound s] cycles**: [well_configured s /\ has_reducible_pair
      s -> BEven (global_cycle_bound s) (fun k => completed_reduction s (tr s
      k))]. This is the [unit_progress] law in LTL form (bounded ◇), and the
      conclusion is **definitionally** the conclusion of [CU.unit_progress]
      (since [tr s k = iter step k s]), so the proof is a direct delegation. *)
  Lemma ltl_unit_progress (s : CU.t) :
    CU.well_configured s ->
    CU.has_reducible_pair s ->
    BEven (CU.global_cycle_bound s)
      (fun k => CU.completed_reduction s (tr s k)).
  Proof.
    intros Hwc Hred.
    ltl_auto.
    exact (CU.unit_progress s Hwc Hred).
  Qed.

  (**************************************************************************)
  (** ** A complex property: the controller range fact as bounded safety *)

  (** **ltl_alloc12_range (bounded safety).** If the trace starts in
      [CtlAlloc] and **never** reaches [CtlReduce] within [n] cycles, then every
      state in [0, n] is in [CtlAlloc]:
      [phase (tr s 0) = CtlAlloc ->
       BAlways n (fun k => phase (tr s k) <> CtlReduce) ->
       BAlways n (fun k => phase (tr s k) = CtlAlloc \/ phase (tr s k) =
       CtlAlloc)]. This is the [ctl_alloc12_range] range fact in LTL form
      (bounded □) — a genuinely complex property (bounded, with a "never
      reaches" premise) — and the premises/conclusion are **definitionally** the
      same as [CU.ctl_alloc12_range] (since [phase (tr s k) = cu_ctl (iter step
      k s)]), so the proof is a direct delegation. *)
  Lemma ltl_alloc12_range (s : CU.t) (n : nat) :
    phase (tr s 0) = CtlAlloc ->
    BAlways n (fun k => phase (tr s k) <> CtlReduce) ->
    BAlways n (fun k => phase (tr s k) = CtlAlloc \/ phase (tr s k) = CtlAlloc).
  Proof.
    intros Hstart Hnoreduce.
    ltl_auto.
  Qed.

End MakeLtlCu.
