(**
 * CUGlobal — the folded [LeadsTo] form of [unit_progress] (issue #92, S30).
 *
 * This module builds the **global bounded-liveness law** of the compute unit
 * as a **folded [Ltl.LeadsTo]** over the composite trace, assembled by a
 * [Ltl.LeadsTo_trans] chain over nine per-phase **link** lemmas. It is the
 * LTL re-expression of the native [unit_progress] law (which stays intact in
 * [MakeComputeUnit]); the two are logically equivalent, but the folded form
 * is the one the [Ltl]/[LtlTac] layer fires on.
 *
 * **The composite trace.** [sig_state s] is the trace of the total
 * deterministic system [Inf.step] starting from [s]: at cycle [k] it is
 * [iter Inf.step k s]. The [unit_progress_sig] law quantifies over this trace.
 *
 * **The chain.** The nine links
 * [CtlIdle -> CtlGet -> CtlPrepare -> CtlAlloc -> CtlReduce -> CtlApply ->
 * CtlFree1 -> CtlFree2 -> CtlSave -> CtlIdle] are each a
 * [Ltl.LeadsTo (ni s) (at_p s) (at_q s)]; the intermediate predicates
 * [at_P] CARRY [well_configured] forward (the next link's local-law premises
 * are [well_configured] conjuncts that cannot be derived from the phase
 * alone). The per-link bounds [ni s] are sums of the [gcb_*] summands (the
 * summands of [Inf.Core.global_cycle_bound]) plus fixed phase-transition
 * overhead, and their total equals [Inf.Core.global_cycle_bound s] exactly.
 *)

Require Import Stdlib.Arith.PeanoNat.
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
Require Import ReductionResultProcessor.
Require Import Mem.
Require Import AgentSizeSig.
Require Import Protocol.
Require Import ComputeUnit.
Require Import LamaGraph.INet.Net.
Require Import LamaGraph.INet.Agent.
Require Import ComputeUnitProto.
Require Import Core.
Require Import Infra.
Require Import CUHelpers.
Require Import CUGet.
Require Import CUIdle.
Require Import CUPrepare.
Require Import CUAlloc.
Require Import CUReduce.
Require Import CUApply.
Require Import CUFree2.
Require Import CUPrepare.
Require Import CUAlloc.
Require Import CUReduce.
Require Import CUApply.
Require Import CUFree2.
Require Import Ltl.
Require Import LamaGraph.Arch.LtlTac.

Open Scope nat_scope.
Open Scope bool_scope.

Module MakeCUGlobal
    (clk : ClockCfg)
    (ctx : ComputeUnitContext)
    (alloc_cfg : RegionCfg) (Alloc : AllocatorSig clk alloc_cfg)
    (ap_alloc_cfg : RegionCfg) (ApAlloc : AllocatorSig clk ap_alloc_cfg)
    (ap_mem_cfg : MemCfg) (ApMem : MemSig clk ap_mem_cfg)
    (Stor : ActivePairsStorageSig clk ap_alloc_cfg ApAlloc ap_mem_cfg ApMem)
    (loader_cfg : LoaderParams ctx) (Rd : MemoryReaderSig clk ctx loader_cfg)
    (Loader : LoaderSig clk ctx loader_cfg Rd)
    (reducer_cfg : ReducerParams ctx) (Reducer : ReducerSig clk ctx reducer_cfg)
    (proc_cfg : ProcessorParams ctx) (Wr : MemoryWriterSig clk ctx proc_cfg)
    (Processor : ReductionResultProcessorSig clk ctx proc_cfg Wr
                 ap_alloc_cfg ApAlloc ap_mem_cfg ApMem Stor)
    (agent_size : AgentSizeSig) (agent_tag : AgentTag agent_size)
    (Inf : Infra.InfraSig clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
         ap_mem_cfg ApMem Stor loader_cfg Rd Loader reducer_cfg Reducer
         proc_cfg Wr Processor agent_size agent_tag).

  Module G := CUGet.MakeGet clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
      ap_mem_cfg ApMem Stor loader_cfg Rd Loader reducer_cfg Reducer
      proc_cfg Wr Processor agent_size agent_tag Inf.
  Module I := CUIdle.MakeIdle clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
      ap_mem_cfg ApMem Stor loader_cfg Rd Loader reducer_cfg Reducer
      proc_cfg Wr Processor agent_size agent_tag Inf.
  Module H := CUHelpers.MakeHelpers clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
      ap_mem_cfg ApMem Stor loader_cfg Rd Loader reducer_cfg Reducer
      proc_cfg Wr Processor agent_size agent_tag Inf.
  Module P := CUPrepare.MakePrepare clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
      ap_mem_cfg ApMem Stor loader_cfg Rd Loader reducer_cfg Reducer
      proc_cfg Wr Processor agent_size agent_tag Inf.
  Module AL := CUAlloc.MakeAlloc clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
      ap_mem_cfg ApMem Stor loader_cfg Rd Loader reducer_cfg Reducer
      proc_cfg Wr Processor agent_size agent_tag Inf.
  Module RD := CUReduce.MakeReduce clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
      ap_mem_cfg ApMem Stor loader_cfg Rd Loader reducer_cfg Reducer
      proc_cfg Wr Processor agent_size agent_tag Inf.
  Module AP := CUApply.MakeApply clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
      ap_mem_cfg ApMem Stor loader_cfg Rd Loader reducer_cfg Reducer
      proc_cfg Wr Processor agent_size agent_tag Inf.
  Module F2 := CUFree2.MakeFree2 clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
      ap_mem_cfg ApMem Stor loader_cfg Rd Loader reducer_cfg Reducer
      proc_cfg Wr Processor agent_size agent_tag Inf.

  (* [wc_reestablish s1 Hctl] : re-establish [well_configured s1] by unfolding
      the predicate, specializing to the next phase via [Hctl] (the
      [cu_ctl s1 = <next phase>] fact), simplifying, and splitting the
      conjunction into its conjunct goals. It leaves the conjuncts OPEN; the
      caller closes them with [all: wc_close s1 pres] (from [Tactics]) using
      the preservation facts [pres] asserted/posed beforehand. Mirrors the
      local notation in the [CU*] modules (dedup, #92 S7). *)
  Tactic Notation "wc_reestablish" ident(s1) constr(Hctl) :=
    unfold Inf.Core.well_configured;
    first [ rewrite Hctl | unfold s1; rewrite Hctl ];
    simpl;
    repeat split.

  (* [cr_split] : unfold [completed_reduction] and split the resulting
      two-conjunct goal ([cu_ctl s' = CtlIdle] /\ [s <> s']). Mirrors the
      local notation in the [CU*] modules (dedup, #92 S7). *)
  Tactic Notation "cr_split" :=
    unfold Inf.Core.completed_reduction;
    split.

  (**************************************************************************)
  (** ** The composite trace *)

  (** [sig_state s] is the **composite trace** of the unit starting from [s]:
      at cycle [k] it is [iter Inf.step k s] (the state reached from [s] after
      [k] global cycles). This is the trace the [unit_progress_sig] law
      quantifies over (the [LeadsTo] re-expression of [unit_progress]). *)
  Definition sig_state (s : Inf.t) : Rtl.sig Inf.t := Ltl.trace_of_step Inf.t Inf.step s.
  Lemma sig_state_iter (s : Inf.t) (k : nat) : sig_state s k = iter Inf.step k s.
  Proof. unfold sig_state, Ltl.trace_of_step. reflexivity. Qed.

  (**************************************************************************)
  (** ** The phase predicates (carry [well_configured] forward) *)

  (** [at_P s k] is the **phase predicate** for the composite trace: the state
      at cycle [k] is well-configured and in controller phase [P]. These are
      the intermediate predicates of the [unit_progress_sig] [LeadsTo_trans]
      chain; they CARRY [well_configured] forward because the next link's
      local-law premises (e.g. "reducer busy") are [well_configured] conjuncts
      that cannot be derived from the phase alone. *)
  Definition at_Idle    (s : Inf.t) (k : nat) : Prop := Inf.Ctrl.cu_ctl (sig_state s k) = CtlIdle.
  Definition at_Get     (s : Inf.t) (k : nat) : Prop := Inf.Core.well_configured (sig_state s k) /\ Inf.Ctrl.cu_ctl (sig_state s k) = CtlGet /\ Inf.Core.has_reducible_pair (sig_state s k) /\ Inf.Ctrl.cu_stor (sig_state s k) = Inf.Ctrl.cu_stor s /\ Inf.Ctrl.cu_load (sig_state s k) = Inf.Ctrl.cu_load s /\ Inf.Ctrl.cu_alloc (sig_state s k) = Inf.Ctrl.cu_alloc s /\ Inf.Ctrl.cu_red (sig_state s k) = Inf.Ctrl.cu_red s /\ Inf.Ctrl.cu_proc (sig_state s k) = Inf.Ctrl.cu_proc s.
  Definition at_Prepare (s : Inf.t) (k : nat) : Prop := Inf.Core.well_configured (sig_state s k) /\ Inf.Ctrl.cu_ctl (sig_state s k) = CtlPrepare /\ Inf.Ctrl.cu_load (sig_state s k) = Inf.Ctrl.cu_load s /\ Inf.Ctrl.cu_alloc (sig_state s k) = Inf.Ctrl.cu_alloc s /\ Inf.Ctrl.cu_red (sig_state s k) = Inf.Ctrl.cu_red s /\ Inf.Ctrl.cu_proc (sig_state s k) = Inf.Ctrl.cu_proc s.
  Definition at_Alloc   (s : Inf.t) (k : nat) : Prop := Inf.Core.well_configured (sig_state s k) /\ Inf.Ctrl.cu_ctl (sig_state s k) = CtlAlloc /\ Inf.Ctrl.cu_alloc (sig_state s k) = Inf.Ctrl.cu_alloc s /\ Inf.Ctrl.cu_red (sig_state s k) = Inf.Ctrl.cu_red s /\ Inf.Ctrl.cu_proc (sig_state s k) = Inf.Ctrl.cu_proc s.
  Definition at_Reduce  (s : Inf.t) (k : nat) : Prop := Inf.Core.well_configured (sig_state s k) /\ Inf.Ctrl.cu_ctl (sig_state s k) = CtlReduce /\ Inf.Ctrl.cu_red (sig_state s k) = Inf.Ctrl.cu_red s /\ Inf.Ctrl.cu_proc (sig_state s k) = Inf.Ctrl.cu_proc s /\ Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc (sig_state s k)) (Some (0, 0)) <= Inf.Ctrl.PF.Rp.cycle_bound (fst (Alloc.alloc (fst (Alloc.alloc (Inf.Ctrl.cu_alloc s) 1)) 1)) (Some (0, 0)).
  Definition at_Apply   (s : Inf.t) (k : nat) : Prop := Inf.Core.well_configured (sig_state s k) /\ Inf.Ctrl.cu_ctl (sig_state s k) = CtlApply /\ Inf.Ctrl.cu_proc (sig_state s k) = Inf.Ctrl.cu_proc s /\ Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc (sig_state s k)) (Some (0, 0)) <= Inf.Ctrl.PF.Rp.cycle_bound (fst (Alloc.alloc (fst (Alloc.alloc (Inf.Ctrl.cu_alloc s) 1)) 1)) (Some (0, 0)).
  Definition at_Free1   (s : Inf.t) (k : nat) : Prop := Inf.Core.well_configured (sig_state s k) /\ Inf.Ctrl.cu_ctl (sig_state s k) = CtlFree1 /\ Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc (sig_state s k)) (Some (0, 0)) <= Inf.Ctrl.PF.Rp.cycle_bound (fst (Alloc.alloc (fst (Alloc.alloc (Inf.Ctrl.cu_alloc s) 1)) 1)) (Some (0, 0)).
  Definition at_Free2   (s : Inf.t) (k : nat) : Prop := Inf.Core.well_configured (sig_state s k) /\ Inf.Ctrl.cu_ctl (sig_state s k) = CtlFree2 /\ Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc (sig_state s k)) (Some (0, 0)) <= Inf.Ctrl.PF.Rp.cycle_bound (fst (Alloc.alloc (fst (Alloc.alloc (Inf.Ctrl.cu_alloc s) 1)) 1)) (Some (0, 0)).
  Definition at_Save    (s : Inf.t) (k : nat) : Prop := Inf.Ctrl.cu_ctl (sig_state s k) = CtlSave.

  (**************************************************************************)
  (** ** The bound summands (the summands of [Inf.Core.global_cycle_bound]) *)

  (** The [gcb_*] bounds are the **summands** of [Inf.Core.global_cycle_bound]
      (the per-transaction part bounds), each evaluated at [s]'s part states
      (the entry states for those phases, by the carry-through). The alloc and
      free bounds are evaluated at the **pure-core proxy states**
      [A0 = cu_alloc s], [A1 = fst (Alloc.alloc A0 1)],
      [A2 = fst (Alloc.alloc A1 1)] (see [Inf.Core.global_cycle_bound]). The
      per-link bounds of the [unit_progress_sig] [LeadsTo_trans] chain are
      sums of these summands plus fixed phase-transition overhead, and their
      total equals [Inf.Core.global_cycle_bound s] exactly. *)
  Definition gcb_PG        (s : Inf.t) : nat := Inf.Ctrl.PG.Rp.cycle_bound (Inf.Ctrl.PG.Rp.step (Inf.Ctrl.cu_stor s) None) (Some tt).
  Definition gcb_Loader    (s : Inf.t) : nat := Loader.cycle_bound (Inf.Ctrl.cu_load s).
  Definition gcb_PA1       (s : Inf.t) : nat := let A0 := Inf.Ctrl.cu_alloc s in Inf.Ctrl.PA.Rp.cycle_bound (Inf.Ctrl.PA.Rp.step A0 None) (Some 1).
  Definition gcb_PA2       (s : Inf.t) : nat := let A0 := Inf.Ctrl.cu_alloc s in let A1 := fst (Alloc.alloc A0 1) in Inf.Ctrl.PA.Rp.cycle_bound A1 (Some 1).
  Definition gcb_Reducer   (s : Inf.t) : nat := Reducer.cycle_bound (Inf.Ctrl.cu_red s).
  Definition gcb_Processor (s : Inf.t) : nat := Processor.cycle_bound (Inf.Ctrl.cu_proc s).
  Definition gcb_PF        (s : Inf.t) : nat := let A0 := Inf.Ctrl.cu_alloc s in let A1 := fst (Alloc.alloc A0 1) in let A2 := fst (Alloc.alloc A1 1) in Inf.Ctrl.PF.Rp.cycle_bound A2 (Some (0, 0)).

  (**************************************************************************)
  (** ** The nine link lemmas (the [LeadsTo_trans] chain atoms) *)

  (** The **nine link lemmas** of the [unit_progress_sig] [LeadsTo_trans]
      chain, one per phase transition
      [CtlIdle -> CtlGet -> CtlPrepare -> CtlAlloc -> CtlReduce -> CtlApply ->
      CtlFree1 -> CtlFree2 -> CtlSave -> CtlIdle]. Each [link_p_q] is a
      [Ltl.LeadsTo (ni s) (at_p s) (at_q s)] over the composite trace
      [sig_state s]. The first link's antecedent is the entry condition
      ([k = 0] /\ [well_configured s] /\ [has_reducible_pair s] /\
      [cu_ctl s = CtlIdle]); the last link's consequent is the terminal phase
      predicate [at_Idle s] (the [s <> s'] conjunct of
      [completed_reduction s (sig_state s k)] is discharged by the assembly,
      which alone carries the entry facts [well_configured s] /\
      [has_reducible_pair s] and the entry phase [cu_ctl s]). The bounds
      [ni s] are sums of the [gcb_*] summands plus fixed phase-transition
      overhead; their total equals [Inf.Core.global_cycle_bound s] exactly. *)
  Lemma link_idle_get    (s : Inf.t) : Ltl.LeadsTo 1 (fun k => k = 0 /\ Inf.Core.well_configured s /\ Inf.Core.has_reducible_pair s /\ Inf.Ctrl.cu_ctl s = CtlIdle) (at_Get s).
  Proof.
    unfold Ltl.LeadsTo.
    intros k Hat.
    destruct Hat as [Hk0 Hrest].
    destruct Hrest as [Hwc Hrest2].
    destruct Hrest2 as [Hred Hctl].
    assert (Hwc_orig : Inf.Core.well_configured s). { exact Hwc. }
    (* Decompose [well_configured s] (CtlIdle case, 14 conjuncts) so that
       [wc_close]'s [assumption] can reach each conjunct. *)
    unfold Inf.Core.well_configured in Hwc.
    rewrite Hctl in Hwc.
    cbn in Hwc.
    destruct Hwc as [Hpg1 Hwc_rest].
    destruct Hwc_rest as [Hloadout Hwc_rest].
    destruct Hwc_rest as [Hbusy Hwc_rest].
    destruct Hwc_rest as [Hproc Hwc_rest].
    destruct Hwc_rest as [Hsz1 Hwc_rest].
    destruct Hwc_rest as [Hsz2 Hwc_rest].
    destruct Hwc_rest as [Hps Hwc_rest].
    destruct Hwc_rest as [Hpa Hwc_rest].
    destruct Hwc_rest as [Hpa2 Hwc_rest].
    destruct Hwc_rest as [Hfree Hwc_rest].
    destruct Hwc_rest as [Hdone Hwc_rest].
    destruct Hwc_rest as [Hpf Hwc_rest].
    destruct Hwc_rest as [Hpf2 Hproto_none].
    set (s1 := Inf.step s).
    pose proof (I.step_idle_to_get s Hctl Hred) as Htrans.
    repeat (rewrite let_pair_eq in Htrans).
    cbn in Htrans.
    destruct Htrans as [Hctl_s1 [Hproto_s1 [Hstor_s1 [Hload_s1 [Halloc_s1 [Hred_s1 Hproc_s1]]]]]].
    (* init_get_proto is preserved by the CtlIdle->CtlGet step. *)
    assert (Hinit_eq : Inf.Ctrl.init_get_proto (Inf.step s) = Inf.Ctrl.init_get_proto s).
    { unfold Inf.Ctrl.init_get_proto.
      repeat (rewrite let_pair_eq).
      rewrite Hstor_s1, Hload_s1.
      reflexivity. }
    (* The extra CtlGet conjunct: in_flight (step stor) = false. *)
    pose proof (Inf.get_entry_pg_quiescent s Hwc_orig Hctl Hctl_s1) as Hpgq.
    (* well_configured s1 (CtlGet case, 15 conjuncts). *)
    assert (Hwc_s1 : Inf.Core.well_configured s1).
    { wc_reestablish s1 Hctl_s1. all: wc_close s1 Hstor_s1 Hload_s1 Hred_s1 Hproc_s1 Halloc_s1 Hinit_eq. }
    (* has_reducible_pair s1: the storage is preserved. *)
    assert (Hhrp_s1 : Inf.Core.has_reducible_pair s1).
    {
      unfold Inf.Core.has_reducible_pair, Inf.Core.has_reducible_pair.
      unfold Inf.Core.has_reducible_pair, Inf.Core.has_reducible_pair in Hred.
      assert (Hhrp_eq : Inf.Ctrl.ctl_has_reducible_pair s1 = Inf.Ctrl.ctl_has_reducible_pair s).
      { unfold Inf.Ctrl.ctl_has_reducible_pair, s1.
        cbn.
        rewrite Hstor_s1.
        reflexivity. }
      rewrite Hhrp_eq.
      exact Hred.
    }
    (* at_Get s 1: well_configured + cu_ctl = CtlGet + has_reducible_pair + cu_stor preserved.
       Bridge [sig_state s 1] to [Inf.step s] (the state the facts are about). *)
    exists 1.
    split.
    - split. lia. lia.
    - unfold at_Get.
      rewrite (sig_state_iter s 1).
      split.
      + exact Hwc_s1.
      + split.
        * exact Hctl_s1.
        * split.
          -- exact Hhrp_s1.
          -- split.
            *** exact Hstor_s1.
            *** split.
              **** exact Hload_s1.
              **** split.
                ***** exact Halloc_s1.
                ***** split.
                  ****** exact Hred_s1.
                  ****** exact Hproc_s1.
  Qed.
  Lemma link_get_prepare (s : Inf.t) : Ltl.LeadsTo (gcb_PG s + 5) (at_Get s) (at_Prepare s).
  Proof.
    unfold Ltl.LeadsTo.
    intros k Hat.
    unfold at_Get in Hat.
    destruct Hat as [Hwc Hrest].
    destruct Hrest as [Hctl Hrest2].
    destruct Hrest2 as [Hred Hrest3].
    destruct Hrest3 as [Hstor_eq Hrest4].
    destruct Hrest4 as [Hload_eq Hrest5].
    destruct Hrest5 as [Halloc_eq Hrest6].
    destruct Hrest6 as [Hred_eq Hproc_eq].
    set (s1 := sig_state s k).
    assert (Hctl_s1 : Inf.Ctrl.cu_ctl s1 = CtlGet). { exact Hctl. }
    assert (Hwc_orig : Inf.Core.well_configured s1). { exact Hwc. }
    unfold Inf.Core.well_configured in Hwc.
    rewrite Hctl in Hwc.
    cbn in Hwc.
    destruct Hwc as [Hpg1 [Hpg2 [Hps [Hloadout [Hbusy [Hproc [Hsz1 [Hsz2 [Hpa [Hpa2 [Hpf [Hdone [Hpf2 [Hpf2_2 Hproto]]]]]]]]]]]]]].
    pose proof (Inf.get_progress s1 Hwc_orig Hctl_s1 Hproto Hred) as Hp.
    destruct Hp as [n Hrest].
    destruct Hrest as [Hn Hrest2].
    destruct Hrest2 as [Hstay Hctl1].
    (* The bound: n <= PG.Rp.cb (PG.Rp.step (cu_stor s1) None) (Some tt) + 5.
       Since cu_stor s1 = cu_stor s (Hstor_eq), this is n <= gcb_PG s + 5. *)
    assert (Hn' : n <= gcb_PG s + 5).
    { unfold gcb_PG.
      unfold s1 in Hn.
      rewrite Hstor_eq in Hn.
      exact Hn. }
    (* Preservation facts for s2 = iter step n s1 (the CtlPrepare state). *)
    pose proof (G.get_preserves_parts s1 n Hctl_s1 Hstay) as Hrp.
    repeat (rewrite let_pair_eq in Hrp).
    cbn in Hrp.
    destruct Hrp as [Hload_s2 [Halloc_s2 [Hred_s2 Hproc_s2]]].
    assert (Hiter : iter Inf.step n s1 = sig_state s (k + n)).
    { unfold s1, sig_state.
      change (iter Inf.step n (iter Inf.step k s) = iter Inf.step (k + n) s).
      rewrite (iter_add _ Inf.step k n s).
      reflexivity. }
    assert (Hctl_prep : Inf.Ctrl.cu_ctl (sig_state s (k + n)) = CtlPrepare).
    { rewrite <- Hiter. exact Hctl1. }
    (* cu_proto (iter step n s1) = PLNone: the nth step transitions
       CtlGet -> CtlPrepare, which sets cu_proto = PLNone (step_get_eval
       done branch). Mirrors the unit_progress_CtlGet template. *)
    assert (Hproto_s2 : Inf.Ctrl.cu_proto (iter Inf.step n s1) = Inf.Ctrl.PLNone).
    {
      assert (Hnnz : n <> 0).
      { intro Hn0. subst n.
        assert (Hiter0 : iter Inf.step 0 s1 = s1). { reflexivity. }
        rewrite Hiter0 in Hctl1.
        congruence. }
      assert (Hnpos : n > 0). { lia. }
      assert (Hctl_n1 : Inf.Ctrl.cu_ctl (iter Inf.step (n - 1) s1) = CtlGet).
      { apply Hstay. lia. }
      assert (Hiter2 : iter Inf.step n s1 = Inf.step (iter Inf.step (n - 1) s1)).
      { assert (Hm1 : n = S (n - 1)). { lia. }
        rewrite Hm1 at 1.
        rewrite (iter_S _ Inf.step (n - 1) s1).
        rewrite (iter_comm _ Inf.step (n - 1) s1).
        reflexivity. }
      assert (Hctl_drive_n1 : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive (iter Inf.step (n - 1) s1)) = CtlGet).
      { rewrite (Inf.cu_drive_preserves_ctl (iter Inf.step (n - 1) s1)). exact Hctl_n1. }
      pose proof (Inf.step_get_eval (iter Inf.step (n - 1) s1) Hctl_drive_n1) as Hsge.
      rewrite Hiter2.
      rewrite Hsge.
      destruct (Inf.Ctrl.ctl_get_done (Inf.Ctrl.cu_drive (iter Inf.step (n - 1) s1))) eqn:Hgetdone.
      - repeat (rewrite let_pair_eq).
        cbn.
        reflexivity.
      - rewrite Hiter2 in Hctl1.
        rewrite Hsge in Hctl1.
        rewrite Hctl_drive_n1 in Hctl1.
        congruence.
    }
    exists (k + n).
    split.
    - split. lia. lia.
    - unfold at_Prepare.
      split.
      + set (s2 := sig_state s (k + n)).
        assert (Hctl_s2 : Inf.Ctrl.cu_ctl s2 = CtlPrepare). { exact Hctl_prep. }
        wc_reestablish s2 Hctl_s2.
        all: (unfold s2; rewrite <- Hiter;
              try assumption;
              try (rewrite Hload_s2; assumption);
              try (rewrite Hred_s2; assumption);
              try (rewrite Hproc_s2; assumption);
              try (rewrite Halloc_s2; assumption);
              try (rewrite Halloc_s2; assumption);
              try (rewrite Halloc_s2; assumption);
              try (rewrite Hred_s2; assumption);
              try (rewrite Halloc_s2; assumption);
              try (rewrite Halloc_s2; assumption);
              rewrite Hproto_s2; reflexivity).
      + split.
        ** exact Hctl_prep.
        ** split.
          *** rewrite <- Hiter.
              rewrite Hload_s2.
              exact Hload_eq.
          *** split.
             ---- rewrite <- Hiter.
                  rewrite Halloc_s2.
                  exact Halloc_eq.
             ---- split.
                  ***** rewrite <- Hiter.
                        rewrite Hred_s2.
                        exact Hred_eq.
                  ***** rewrite <- Hiter.
                        rewrite Hproc_s2.
                        exact Hproc_eq.
  Qed.
  Lemma link_prepare_alloc (s : Inf.t) : Ltl.LeadsTo (gcb_Loader s) (at_Prepare s) (at_Alloc s).
  Proof.
    unfold Ltl.LeadsTo.
    intros k Hat.
    unfold at_Prepare in Hat.
    destruct Hat as [Hwc Hrest].
    destruct Hrest as [Hctl Hrest2].
    destruct Hrest2 as [Hload_eq Hrest3].
    destruct Hrest3 as [Halloc_eq Hrest4].
    destruct Hrest4 as [Hred_eq Hproc_eq].
    set (s1 := sig_state s k).
    assert (Hwc_orig : Inf.Core.well_configured s1). { exact Hwc. }
    unfold Inf.Core.well_configured in Hwc.
    rewrite Hctl in Hwc.
    cbn in Hwc.
    destruct Hwc as [Hloadout Hrest1]. destruct Hrest1 as [Hbusy Hrest2]. destruct Hrest2 as [Hproc Hrest3]. destruct Hrest3 as [Hsz1 Hrest4]. destruct Hrest4 as [Hsz2 Hrest5]. destruct Hrest5 as [Hpa Hrest6]. destruct Hrest6 as [Hpa2 Hrest7]. destruct Hrest7 as [Hfree Hrest8]. destruct Hrest8 as [Hredone Hrest9]. destruct Hrest9 as [Hpf Hrest10]. destruct Hrest10 as [Hpf2 Hproto].
    pose proof (Inf.prepare_progress s1 Hwc_orig Hctl Hproto) as Hp.
    destruct Hp as [n Hrest]. destruct Hrest as [Hn Hrest2]. destruct Hrest2 as [Hctl1 Hstay].
    set (s2 := iter Inf.step n s1).
    assert (Hctl_s2 : Inf.Ctrl.cu_ctl s2 = CtlAlloc). { exact Hctl1. }
    pose proof (P.prepare_red_proc_stor_alloc_invariant_lt s1 n Hctl Hstay) as Hrp.
    destruct Hrp as [Halloc_s2 [Hred_s2 [Hproc_s2 Hstor_s2]]].
    assert (Hnnz : n <> 0).
    { intro Hn0. subst n. unfold s2 in Hctl1. cbn in Hctl1.
      unfold s1 in Hctl1. rewrite Hctl in Hctl1. discriminate Hctl1. }
    assert (Hnpos : n > 0). { lia. }
    assert (Hprep : Inf.Ctrl.cu_ctl (iter Inf.step (n - 1) s1) = CtlPrepare).
    { apply Hstay. lia. }
    pose proof (P.prepare_exit_proto s1 n Hnpos Hprep Hctl1) as Hproto_s2.
    pose proof (Inf.alloc1_entry_alloc_size s1 n Hnpos Hprep Hctl1) as Halloc_size_s2.
    assert (Hiter : iter Inf.step n s1 = sig_state s (k + n)).
    { unfold s1, sig_state.
      change (iter Inf.step n (iter Inf.step k s) = iter Inf.step (k + n) s).
      rewrite (iter_add _ Inf.step k n s).
      reflexivity. }
    assert (Hwc_s2 : Inf.Core.well_configured s2).
    { wc_reestablish s2 Hctl_s2.
      all: (unfold s2;
            try (rewrite Halloc_s2; assumption);
            try (rewrite Hred_s2; assumption);
            try (rewrite Hproc_s2; assumption);
            try (intro Hpe; rewrite Halloc_s2; assumption);
            try (left; split; [exact Hproto_s2 | exact Halloc_size_s2])). }
    assert (Hn' : n <= gcb_Loader s).
    { unfold gcb_Loader.
      unfold s1 in Hn.
      rewrite Hload_eq in Hn.
      exact Hn. }
    exists (k + n).
    split.
    - split. lia. lia.
    - unfold at_Alloc.
      split.
      + rewrite <- Hiter. exact Hwc_s2.
      + split.
        ** rewrite <- Hiter. exact Hctl_s2.
        ** split.
          --- rewrite <- Hiter.
              rewrite Halloc_s2.
              exact Halloc_eq.
          --- split.
             **** rewrite <- Hiter.
                  rewrite Hred_s2.
                  exact Hred_eq.
             **** rewrite <- Hiter.
                  rewrite Hproc_s2.
                  exact Hproc_eq.
  Qed.
  Lemma link_alloc_reduce (s : Inf.t) : Ltl.LeadsTo (gcb_PA1 s + gcb_PA2 s + 7) (at_Alloc s) (at_Reduce s).
  Proof.
    unfold Ltl.LeadsTo.
    intros k Hat.
    unfold at_Alloc in Hat.
    destruct Hat as [Hwc Hrest].
    destruct Hrest as [Hctl Hrest2].
    destruct Hrest2 as [Halloc_eq Hrest3].
    destruct Hrest3 as [Hred_eq Hproc_eq].
    set (s1 := sig_state s k).
    assert (Hwc_orig : Inf.Core.well_configured s1). { exact Hwc. }
    assert (Hctl_s1 : Inf.Ctrl.cu_ctl s1 = CtlAlloc). { exact Hctl. }
    unfold Inf.Core.well_configured in Hwc.
    rewrite Hctl in Hwc.
    cbn in Hwc.
    destruct Hwc as [Hpa [Hpa2 [Hpf [Hbusy [Hproc [Ha1ok [Ha2ok [Hdone [Hpf2 [Hpf2_2 Hproto_disj]]]]]]]]]].
    destruct Hproto_disj as [Hleft | Hright].
    - destruct Hleft as [Hproto Hsz].
      set (a1 := 1).
      pose proof (Inf.alloc1_progress s1 Hwc_orig Hctl_s1 Hproto Hsz) as Hp.
      destruct Hp as [n Hrest_p].
      destruct Hrest_p as [Hn Hrest_p2].
      destruct Hrest_p2 as [Hctl1 Hrest_p3].
      destruct Hrest_p3 as [Hstay Hendpoint].
      set (s1m := iter Inf.step n s1).
      assert (Hctl_s1m : Inf.Ctrl.cu_ctl s1m = CtlAlloc). { exact Hctl1. }
      destruct Hendpoint as [Hwaiting Hexists_ast0].
      destruct Hexists_ast0 as [ast0' Hproto1].
      destruct Hproto1 as [Hproto_eq Hrest_e].
      destruct Hrest_e as [Haux Hphase].
      assert (Hnofull : forall j, j <= n -> Inf.Ctrl.cu_ctl (iter Inf.step j s1) <> CtlReduce).
      { intros j Hj.
        destruct (Nat.eq_dec j n) as [Hje | Hjne].
        - subst j. intro Heq. rewrite Hctl1 in Heq. discriminate Heq.
        - assert (Hjl : j < n). { lia. }
          intro Heq. apply Hstay in Hjl. rewrite Hjl in Heq. discriminate Heq. }
      pose proof (H.ctl_alloc12_range s1 n Hctl_s1 Hnofull) as Hrange.
      assert (Haux_pre : forall j, j < n ->
        Inf.pa_aux (fst (Inf.alloc_traj (Inf.Ctrl.init_alloc_proto s1) (Inf.Ctrl.cu_alloc s1) j))
        = Allocating (0, 1 :: 1 :: nil)).
      {
        intros j Hj.
        assert (Haux0 : Inf.pa_aux (Inf.Ctrl.init_alloc_proto s1) = Allocating (0, 1 :: 1 :: nil)).
        { unfold Inf.pa_aux, Inf.Ctrl.init_alloc_proto. cbn.
          assert (Hsz1 : Inf.Ctrl.alloc_size s1 = 1). { exact Hsz. }
          rewrite Hsz1. reflexivity. }
        assert (Hjle : j <= n). { lia. }
        pose proof (Inf.pa_aux_len_progress (Inf.Ctrl.init_alloc_proto s1) (Inf.Ctrl.cu_alloc s1) n Haux0 j Hjle) as Hlen.
        pose proof (Inf.pa_aux_always_one (Inf.Ctrl.init_alloc_proto s1) (Inf.Ctrl.cu_alloc s1) n Haux0 j Hjle) as Hone.
        unfold Inf.pa_aux_sizes_one in Hone.
        specialize (Hwaiting j Hj) as Hw.
        unfold Inf.pa_is_waiting2 in Hw.
        destruct (Inf.pa_aux (fst (Inf.alloc_traj (Inf.Ctrl.init_alloc_proto s1) (Inf.Ctrl.cu_alloc s1) j))) as [Halloc | Hdone_case].
        - destruct Halloc as [n_sz szs].
          assert (Hn_sz : n_sz = 0).
          { simpl in Hw.
            destruct n_sz; simpl in Hw; [reflexivity | discriminate Hw]. }
          subst n_sz.
          assert (Hszs : szs = 1 :: 1 :: nil).
          { rewrite Nat.add_0_r in Hlen.
            destruct szs as [| x szs1].
            simpl in Hlen. inversion Hlen.
            destruct szs1 as [| y szs2].
            simpl in Hlen. inversion Hlen.
            destruct szs2 as [| z szs3].
            + simpl in Hlen.
              assert (Hx : x = 1). { apply Hone. left. reflexivity. }
              assert (Hy : y = 1). { apply Hone. right. left. reflexivity. }
              subst x y.
              reflexivity.
            + simpl in Hlen. inversion Hlen. }
          subst szs.
          reflexivity.
        - rewrite Hlen.
          exfalso.
          rewrite Hlen in Hw.
          simpl in Hw.
          lia.
      }
      assert (Hwc_s1m : Inf.Core.well_configured s1m).
      {
        unfold Inf.Core.well_configured.
        rewrite Hctl_s1m.
        simpl.
        pose proof (AL.alloc1_red_proc_stor_invariant_lt s1 n Hctl_s1 Hstay) as Hrp_s1m.
        destruct Hrp_s1m as [Hred_s1m [Hproc_s1m _]].
        repeat split.
        - change (Inf.Ctrl.cu_alloc s1m) with (Inf.Ctrl.cu_alloc (iter Inf.step n s1)).
          exact (Inf.alloc2_entry_pa_quiescent s1 n ast0' Hwc_orig Hctl_s1 Hproto Hsz Hrange Hstay Hctl1 Hproto_eq Haux Hphase Haux_pre).
        - change (Inf.Ctrl.cu_alloc s1m) with (Inf.Ctrl.cu_alloc (iter Inf.step n s1)).
          assert (Hpa_q : Inf.Ctrl.PA.Rp.in_flight (Inf.Ctrl.cu_alloc (iter Inf.step n s1)) = false).
          { exact (Inf.alloc2_entry_pa_quiescent s1 n ast0' Hwc_orig Hctl_s1 Hproto Hsz Hrange Hstay Hctl1 Hproto_eq Haux Hphase Haux_pre). }
          change (Inf.Ctrl.PA.Rp.in_flight (Inf.Ctrl.PA.Rp.step (Inf.Ctrl.cu_alloc (iter Inf.step n s1)) None))
            with (Alloc.in_flight_alloc (Alloc.step (Inf.Ctrl.cu_alloc (iter Inf.step n s1)) None None)).
          exact (Alloc.idle_alloc_preserves_quiescence (Inf.Ctrl.cu_alloc (iter Inf.step n s1)) None Hpa_q).
        - change (Inf.Ctrl.cu_alloc s1m) with (Inf.Ctrl.cu_alloc (iter Inf.step n s1)).
          exact (Inf.alloc2_entry_pf_quiescent s1 n ast0' Hwc_orig Hctl_s1 Hproto Hsz Hrange Hstay Hctl1 Hproto_eq Haux Hphase Haux_pre).
        - change (Inf.Ctrl.cu_red s1m) with (Inf.Ctrl.cu_red (iter Inf.step n s1)).
          rewrite Hred_s1m.
          exact Hbusy.
        - change (Inf.Ctrl.cu_proc s1m) with (Inf.Ctrl.cu_proc (iter Inf.step n s1)).
          rewrite Hproc_s1m.
          exact Hproc.
        - change (Inf.Ctrl.cu_alloc s1m) with (Inf.Ctrl.cu_alloc (iter Inf.step n s1)).
          exact (Inf.alloc2_entry_oom_guard s1 n ast0' Hwc_orig Hctl_s1 Hproto Hsz Hrange Hstay Hctl1 Hproto_eq Haux Hphase Haux_pre).
        - intro Hproto_init.
          exfalso.
          change (Inf.Ctrl.cu_proto s1m) with (Inf.Ctrl.cu_proto (iter Inf.step n s1)) in Hproto_init.
          rewrite Hproto_eq in Hproto_init.
          change (Inf.Ctrl.init_alloc_proto s1m) with (Inf.Ctrl.init_alloc_proto (iter Inf.step n s1)) in Hproto_init.
          injection Hproto_init as Hast_eq.
          subst ast0'.
          unfold Inf.pa_aux, Inf.Ctrl.init_alloc_proto in Haux.
          cbn in Haux.
          discriminate Haux.
        - change (Inf.Ctrl.cu_red s1m) with (Inf.Ctrl.cu_red (iter Inf.step n s1)).
          rewrite Hred_s1m.
          exact Hdone.
        - change (Inf.Ctrl.PF.Rp.in_flight (Inf.Ctrl.cu_alloc s1m)) with (Alloc.in_flight_free (Inf.Ctrl.cu_alloc s1m)).
          change (Inf.Ctrl.cu_alloc s1m) with (Inf.Ctrl.cu_alloc (iter Inf.step n s1)).
          exact (Inf.alloc2_entry_pf_quiescent s1 n ast0' Hwc_orig Hctl_s1 Hproto Hsz Hrange Hstay Hctl1 Hproto_eq Haux Hphase Haux_pre).
        - change (Inf.Ctrl.PF.Rp.in_flight (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s1m) None))
            with (Alloc.in_flight_free (Alloc.step (Inf.Ctrl.cu_alloc s1m) None None)).
          change (Inf.Ctrl.cu_alloc s1m) with (Inf.Ctrl.cu_alloc (iter Inf.step n s1)).
          assert (Hpf_q : Alloc.in_flight_free (Inf.Ctrl.cu_alloc (iter Inf.step n s1)) = false).
          { exact (Inf.alloc2_entry_pf_quiescent s1 n ast0' Hwc_orig Hctl_s1 Hproto Hsz Hrange Hstay Hctl1 Hproto_eq Haux Hphase Haux_pre). }
          exact (Alloc.idle_free_preserves_quiescence (Inf.Ctrl.cu_alloc (iter Inf.step n s1)) None Hpf_q).
        - right.
          exists ast0'.
          repeat split.
          + exact Hproto_eq.
          + change (snd (fst ast0')) with (Inf.pa_aux ast0').
            exact Haux.
          + exact Hphase.
      }
      pose proof (Inf.alloc2_progress s1m ast0' a1 Hwc_s1m Hctl_s1m Hproto_eq Haux Hphase) as Hp2.
      destruct Hp2 as [n2 Hrest2].
      destruct Hrest2 as [Hn2 Hrest2b].
      destruct Hrest2b as [Hctl2 Hrest2c].
      destruct Hrest2c as [Hstay2 Hfirst_ready2].
      set (s2 := iter Inf.step n2 s1m).
      pose proof (AL.alloc2_red_proc_stor_invariant_lt s1m n2 Hctl_s1m Hstay2) as Hrp2.
      destruct Hrp2 as [Hred_s2 [Hproc_s2 Hstor_s2]].
      pose proof (AL.alloc1_red_proc_stor_invariant_lt s1 n Hctl_s1 Hstay) as Hrp1.
      destruct Hrp1 as [Hred_s1 [Hproc_s1 Hstor_s1]].
      assert (Hwc_s1m_copy : Inf.Core.well_configured s1m). { exact Hwc_s1m. }
      unfold Inf.Core.well_configured in Hwc_s1m_copy.
      rewrite Hctl_s1m in Hwc_s1m_copy.
      cbn in Hwc_s1m_copy.
      destruct Hwc_s1m_copy as [Hpa_s1m [Hpa2_s1m [Hpf_s1m [Hbusy_s1m [Hproc_s1m [Ha1ok_s1m [Ha2ok_imp_s1m [Hdone_s1m [Hpf2_s1m [Hpf2_2_s1m Hproto_disj_s1m]]]]]]]]]].
      assert (Hnnz2 : n2 <> 0).
      { intro Hnz. subst n2. cbn in Hctl2. rewrite Hctl_s1m in Hctl2. discriminate Hctl2. }
      assert (Hctl_s2 : Inf.Ctrl.cu_ctl s2 = CtlReduce). { exact Hctl2. }
      assert (Hwc_s2 : Inf.Core.well_configured s2).
      {
        unfold Inf.Core.well_configured.
        rewrite Hctl_s2.
        simpl.
        repeat split.
        - change (Inf.Ctrl.cu_red s2) with (Inf.Ctrl.cu_red (iter Inf.step n2 s1m)).
          rewrite Hred_s2.
          change (Inf.Ctrl.cu_red s1m) with (Inf.Ctrl.cu_red (iter Inf.step n s1)).
          rewrite Hred_s1. exact Hbusy.
        - change (Inf.Ctrl.cu_red s2) with (Inf.Ctrl.cu_red (iter Inf.step n2 s1m)).
          rewrite Hred_s2.
          change (Inf.Ctrl.cu_red s1m) with (Inf.Ctrl.cu_red (iter Inf.step n s1)).
          rewrite Hred_s1. exact Hdone.
        - change (Inf.Ctrl.cu_proc s2) with (Inf.Ctrl.cu_proc (iter Inf.step n2 s1m)).
          rewrite Hproc_s2.
          change (Inf.Ctrl.cu_proc s1m) with (Inf.Ctrl.cu_proc (iter Inf.step n s1)).
          rewrite Hproc_s1. exact Hproc.
        - change (Inf.Ctrl.PF.Rp.in_flight (Inf.Ctrl.cu_alloc s2)) with (Alloc.in_flight_free (Inf.Ctrl.cu_alloc s2)).
          change (Inf.Ctrl.cu_alloc s2) with (Inf.Ctrl.cu_alloc (iter Inf.step n2 s1m)).
          pose proof (AL.alloc2_exit_alloc_eq_traj s1m ast0' n2 Hctl_s1m Hproto_eq Hstay2 Hctl2) as Hexit.
          rewrite Hexit.
          exact (Inf.in_flight_free_idle_alloc_traj ast0' (Inf.Ctrl.cu_alloc s1m) n2 Hpf_s1m).
        - change (Inf.Ctrl.PF.Rp.in_flight (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s2) None))
            with (Alloc.in_flight_free (Alloc.step (Inf.Ctrl.cu_alloc s2) None None)).
          change (Inf.Ctrl.cu_alloc s2) with (Inf.Ctrl.cu_alloc (iter Inf.step n2 s1m)).
          pose proof (AL.alloc2_exit_alloc_eq_traj s1m ast0' n2 Hctl_s1m Hproto_eq Hstay2 Hctl2) as Hexit.
          rewrite Hexit.
          assert (Hqf : Alloc.in_flight_free (snd (Inf.alloc_traj ast0' (Inf.Ctrl.cu_alloc s1m) n2)) = false).
          { exact (Inf.in_flight_free_idle_alloc_traj ast0' (Inf.Ctrl.cu_alloc s1m) n2 Hpf_s1m). }
          exact (Alloc.idle_free_preserves_quiescence (snd (Inf.alloc_traj ast0' (Inf.Ctrl.cu_alloc s1m) n2)) None Hqf).
        - exact (AL.alloc2_exit_proto_none s1m n2 Hctl_s1m Hstay2 Hctl_s2).
        - change (Inf.Ctrl.PA.Rp.in_flight (Inf.Ctrl.cu_alloc s2)) with (Alloc.in_flight_alloc (Inf.Ctrl.cu_alloc s2)).
          change (Inf.Ctrl.cu_alloc s2) with (Inf.Ctrl.cu_alloc (iter Inf.step n2 s1m)).
          pose proof (AL.alloc2_exit_alloc_eq_traj s1m ast0' n2 Hctl_s1m Hproto_eq Hstay2 Hctl2) as Hexit.
          rewrite Hexit.
          apply (AL.alloc_traj_ready_quiescent ast0' (Inf.Ctrl.cu_alloc s1m) n2).
          + assert (Hn2_ne_1 : n2 <> 1).
            { intro Hn1. subst n2.
              pose proof (AL.alloc2_ready_at_transition s1m ast0' 1 Hctl_s1m Hproto_eq Hstay2 Hctl2 Hnnz2) as Hauxn1.
              pose proof (AL.alloc2_not_ready_at_1 ast0' (Inf.Ctrl.cu_alloc s1m) a1 Haux Hphase Hpa_s1m) as Hnr1.
              rewrite Hnr1 in Hauxn1.
              discriminate Hauxn1. }
            lia.
          + exact Hpf_s1m.
          + change (Alloc.in_flight_alloc (Inf.Ctrl.cu_alloc s1m) = false) with
              (Inf.Ctrl.PA.Rp.in_flight (Inf.Ctrl.cu_alloc s1m) = false).
            exact Hpa_s1m.
          + pose proof (AL.alloc2_ready_at_transition s1m ast0' n2 Hctl_s1m Hproto_eq Hstay2 Hctl2 Hnnz2) as Hauxn.
            exact Hauxn.
          + exact Hfirst_ready2.
      }
      assert (Halloc_s1eq : Inf.Ctrl.cu_alloc s1 = Inf.Ctrl.cu_alloc s). { exact Halloc_eq. }
      assert (Halloc_s1m : Inf.Ctrl.cu_alloc s1m = fst (Alloc.alloc (Inf.Ctrl.cu_alloc s) 1)).
      { pose proof (Inf.alloc1_endpoint_alloc_state s1 n ast0' Hwc_orig Hctl_s1 Hproto Hsz Hrange Hstay Hctl1 Hproto_eq Haux Hphase Haux_pre) as Hcrux1.
        change (Inf.Ctrl.cu_alloc (iter Inf.step n s1)) with (Inf.Ctrl.cu_alloc s1m) in Hcrux1.
        rewrite Halloc_s1eq in Hcrux1.
        exact Hcrux1. }
      assert (Hn' : n <= gcb_PA1 s + 3).
      { unfold gcb_PA1. rewrite Halloc_s1eq in Hn. exact Hn. }
      assert (Hn2' : n2 <= gcb_PA2 s + 4).
      { unfold gcb_PA2. rewrite Halloc_s1m in Hn2.
        assert (Hmono2 : Inf.Ctrl.PA.Rp.cycle_bound (Inf.Ctrl.PA.Rp.step (fst (Alloc.alloc (Inf.Ctrl.cu_alloc s) 1)) None) (Some 1)
          <= Inf.Ctrl.PA.Rp.cycle_bound (fst (Alloc.alloc (Inf.Ctrl.cu_alloc s) 1)) (Some 1)).
        { exact (Alloc.cycle_bound_step_mono (fst (Alloc.alloc (Inf.Ctrl.cu_alloc s) 1)) None None (Some 1) None). }
        lia. }
      assert (Hiter : iter Inf.step (n + n2) s1 = sig_state s (k + n + n2)).
      { assert (Hkn : k + n + n2 = k + (n + n2)). { lia. }
        rewrite Hkn.
        unfold s1, sig_state.
        change (iter Inf.step (n + n2) (iter Inf.step k s) = iter Inf.step (k + (n + n2)) s).
        rewrite (iter_add _ Inf.step k (n + n2) s).
        reflexivity. }
      assert (Hiter2 : iter Inf.step (n + n2) s1 = s2).
      { unfold s2, s1m. rewrite (iter_add _ Inf.step n n2 s1). reflexivity. }
      exists (k + n + n2).
      split.
      + split. lia. unfold a1. lia.
      + assert (Hred_s2_s : Inf.Ctrl.cu_red s2 = Inf.Ctrl.cu_red s).
        { change (Inf.Ctrl.cu_red s2) with (Inf.Ctrl.cu_red (iter Inf.step n2 s1m)).
          rewrite Hred_s2.
          change (Inf.Ctrl.cu_red s1m) with (Inf.Ctrl.cu_red (iter Inf.step n s1)).
          rewrite Hred_s1. exact Hred_eq. }
        assert (Hproc_s2_s : Inf.Ctrl.cu_proc s2 = Inf.Ctrl.cu_proc s).
        { change (Inf.Ctrl.cu_proc s2) with (Inf.Ctrl.cu_proc (iter Inf.step n2 s1m)).
          rewrite Hproc_s2.
          change (Inf.Ctrl.cu_proc s1m) with (Inf.Ctrl.cu_proc (iter Inf.step n s1)).
          rewrite Hproc_s1. exact Hproc_eq. }
        assert (Halloc_s2 : Inf.Ctrl.cu_alloc s2 = fst (Alloc.alloc (fst (Alloc.alloc (Inf.Ctrl.cu_alloc s) 1)) 1)).
        { pose proof (AL.alloc2_endpoint_alloc_state s1m n2 ast0' a1 Hwc_s1m Hctl_s1m Hproto_eq Haux Hphase Hstay2 Hctl2) as Hcrux2.
          change (Inf.Ctrl.cu_alloc (iter Inf.step n2 s1m)) with (Inf.Ctrl.cu_alloc s2) in Hcrux2.
          rewrite Halloc_s1m in Hcrux2.
          exact Hcrux2. }
        unfold at_Reduce.
        split.
        * rewrite <- Hiter. rewrite Hiter2. exact Hwc_s2.
        * split.
          -- rewrite <- Hiter. rewrite Hiter2. exact Hctl_s2.
          -- split.
             *** rewrite <- Hiter. rewrite Hiter2. exact Hred_s2_s.
             *** split.
                ---- rewrite <- Hiter. rewrite Hiter2. exact Hproc_s2_s.
                ---- rewrite <- Hiter. rewrite Hiter2. rewrite Halloc_s2. apply Nat.le_refl.
    - destruct Hright as [ast0 Hadv_rest].
      destruct Hadv_rest as [Hproto_adv Hrest_adv].
      destruct Hrest_adv as [Haux_eq Hphase].
      pose proof (Inf.alloc2_progress s1 ast0 1 Hwc_orig Hctl_s1 Hproto_adv Haux_eq Hphase) as Hp.
      destruct Hp as [n Hrest_p].
      destruct Hrest_p as [Hn Hrest_p2].
      destruct Hrest_p2 as [Hctl1 Hrest_p3].
      destruct Hrest_p3 as [Hstay Hfirst_ready].
      set (s2 := iter Inf.step n s1).
      assert (Hctl_s2 : Inf.Ctrl.cu_ctl s2 = CtlReduce). { exact Hctl1. }
      assert (Hnnz : n <> 0).
      { intro Hnz. subst n. cbn in Hctl1. rewrite Hctl_s1 in Hctl1. discriminate Hctl1. }
      pose proof (AL.alloc2_red_proc_stor_invariant_lt s1 n Hctl_s1 Hstay) as Hrp.
      destruct Hrp as [Hred_s2 [Hproc_s2 Hstor_s2]].
      assert (Hwc_s2 : Inf.Core.well_configured s2).
      {
        unfold Inf.Core.well_configured.
        rewrite Hctl_s2.
        simpl.
        repeat split.
        - change (Inf.Ctrl.cu_red s2) with (Inf.Ctrl.cu_red (iter Inf.step n s1)).
          rewrite Hred_s2. exact Hbusy.
        - change (Inf.Ctrl.cu_red s2) with (Inf.Ctrl.cu_red (iter Inf.step n s1)).
          rewrite Hred_s2. exact Hdone.
        - change (Inf.Ctrl.cu_proc s2) with (Inf.Ctrl.cu_proc (iter Inf.step n s1)).
          rewrite Hproc_s2. exact Hproc.
        - change (Inf.Ctrl.PF.Rp.in_flight (Inf.Ctrl.cu_alloc s2)) with (Alloc.in_flight_free (Inf.Ctrl.cu_alloc s2)).
          change (Inf.Ctrl.cu_alloc s2) with (Inf.Ctrl.cu_alloc (iter Inf.step n s1)).
          pose proof (AL.alloc2_exit_alloc_eq_traj s1 ast0 n Hctl_s1 Hproto_adv Hstay Hctl1) as Hexit.
          rewrite Hexit.
          exact (Inf.in_flight_free_idle_alloc_traj ast0 (Inf.Ctrl.cu_alloc s1) n Hpf).
        - change (Inf.Ctrl.PF.Rp.in_flight (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s2) None))
            with (Alloc.in_flight_free (Alloc.step (Inf.Ctrl.cu_alloc s2) None None)).
          change (Inf.Ctrl.cu_alloc s2) with (Inf.Ctrl.cu_alloc (iter Inf.step n s1)).
          pose proof (AL.alloc2_exit_alloc_eq_traj s1 ast0 n Hctl_s1 Hproto_adv Hstay Hctl1) as Hexit.
          rewrite Hexit.
          assert (Hqf : Alloc.in_flight_free (snd (Inf.alloc_traj ast0 (Inf.Ctrl.cu_alloc s1) n)) = false).
          { exact (Inf.in_flight_free_idle_alloc_traj ast0 (Inf.Ctrl.cu_alloc s1) n Hpf). }
          exact (Alloc.idle_free_preserves_quiescence (snd (Inf.alloc_traj ast0 (Inf.Ctrl.cu_alloc s1) n)) None Hqf).
        - exact (AL.alloc2_exit_proto_none s1 n Hctl_s1 Hstay Hctl1).
        - change (Inf.Ctrl.PA.Rp.in_flight (Inf.Ctrl.cu_alloc s2)) with (Alloc.in_flight_alloc (Inf.Ctrl.cu_alloc s2)).
          change (Inf.Ctrl.cu_alloc s2) with (Inf.Ctrl.cu_alloc (iter Inf.step n s1)).
          pose proof (AL.alloc2_exit_alloc_eq_traj s1 ast0 n Hctl_s1 Hproto_adv Hstay Hctl1) as Hexit.
          rewrite Hexit.
          apply (AL.alloc_traj_ready_quiescent ast0 (Inf.Ctrl.cu_alloc s1) n).
          + assert (Hn_ne_1 : n <> 1).
            { intro Hn1. subst n.
              pose proof (AL.alloc2_ready_at_transition s1 ast0 1 Hctl_s1 Hproto_adv Hstay Hctl1 Hnnz) as Hauxn1.
              pose proof (AL.alloc2_not_ready_at_1 ast0 (Inf.Ctrl.cu_alloc s1) 1 Haux_eq Hphase Hpa) as Hnr1.
              rewrite Hnr1 in Hauxn1.
              discriminate Hauxn1. }
            lia.
          + exact Hpf.
          + change (Alloc.in_flight_alloc (Inf.Ctrl.cu_alloc s1) = false) with
              (Inf.Ctrl.PA.Rp.in_flight (Inf.Ctrl.cu_alloc s1) = false).
            exact Hpa.
          + pose proof (AL.alloc2_ready_at_transition s1 ast0 n Hctl_s1 Hproto_adv Hstay Hctl1 Hnnz) as Hauxn.
            exact Hauxn.
          + exact Hfirst_ready.
      }
      assert (Halloc_s1eq : Inf.Ctrl.cu_alloc s1 = Inf.Ctrl.cu_alloc s). { exact Halloc_eq. }
      assert (Hn' : n <= gcb_PA1 s + 4).
      { unfold gcb_PA1. rewrite Halloc_s1eq in Hn. exact Hn. }
      assert (Hiter : iter Inf.step n s1 = sig_state s (k + n)).
      { unfold s1, sig_state.
        change (iter Inf.step n (iter Inf.step k s) = iter Inf.step (k + n) s).
        rewrite (iter_add _ Inf.step k n s).
        reflexivity. }
      exists (k + n).
      split.
      + split. lia. lia.
      + assert (Hred_s2_s : Inf.Ctrl.cu_red s2 = Inf.Ctrl.cu_red s).
        { change (Inf.Ctrl.cu_red s2) with (Inf.Ctrl.cu_red (iter Inf.step n s1)).
          rewrite Hred_s2. exact Hred_eq. }
        assert (Hproc_s2_s : Inf.Ctrl.cu_proc s2 = Inf.Ctrl.cu_proc s).
        { change (Inf.Ctrl.cu_proc s2) with (Inf.Ctrl.cu_proc (iter Inf.step n s1)).
          rewrite Hproc_s2. exact Hproc_eq. }
        assert (Halloc_s2 : Inf.Ctrl.cu_alloc s2 = fst (Alloc.alloc (Inf.Ctrl.cu_alloc s) 1)).
        { pose proof (AL.alloc2_endpoint_alloc_state s1 n ast0 1 Hwc_orig Hctl_s1 Hproto_adv Haux_eq Hphase Hstay Hctl1) as Hcrux.
          change (Inf.Ctrl.cu_alloc (iter Inf.step n s1)) with (Inf.Ctrl.cu_alloc s2) in Hcrux.
          rewrite Halloc_s1eq in Hcrux.
          exact Hcrux. }
        assert (Hcb_s2 : Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s2) (Some (0, 0))
          <= Inf.Ctrl.PF.Rp.cycle_bound (fst (Alloc.alloc (fst (Alloc.alloc (Inf.Ctrl.cu_alloc s) 1)) 1)) (Some (0, 0))).
        { rewrite Halloc_s2.
          exact (Alloc.cycle_bound_alloc_free_mono (fst (Alloc.alloc (Inf.Ctrl.cu_alloc s) 1)) 1 (0, 0)). }
        unfold at_Reduce.
        split.
        * rewrite <- Hiter. exact Hwc_s2.
        * split.
          -- rewrite <- Hiter. exact Hctl_s2.
          -- split.
             *** rewrite <- Hiter. exact Hred_s2_s.
             *** split.
                ---- rewrite <- Hiter. exact Hproc_s2_s.
                ---- rewrite <- Hiter. exact Hcb_s2.
  Qed.
  Lemma link_reduce_apply (s : Inf.t) : Ltl.LeadsTo (gcb_Reducer s) (at_Reduce s) (at_Apply s).
  Proof.
    unfold Ltl.LeadsTo.
    intros k Hat.
    unfold at_Reduce in Hat.
    destruct Hat as [Hwc Hrest].
    destruct Hrest as [Hctl Hrest2].
    destruct Hrest2 as [Hred_eq Hrest3].
    destruct Hrest3 as [Hproc_eq Hcb_eq].
    set (s1 := sig_state s k).
    assert (Hwc_orig : Inf.Core.well_configured s1). { exact Hwc. }
    assert (Hctl_s1 : Inf.Ctrl.cu_ctl s1 = CtlReduce). { exact Hctl. }
    unfold Inf.Core.well_configured in Hwc.
    rewrite Hctl in Hwc.
    cbn in Hwc.
    destruct Hwc as [Hbusy [Hdone [Hproc [Hpf [Hpf2 [Hproto Hpa]]]]]].
    pose proof (RD.reduce_progress_stay s1 Hwc_orig Hctl_s1 Hproto) as Hp.
    destruct Hp as [n Hrest].
    destruct Hrest as [Hn Hrest2].
    destruct Hrest2 as [Hstay Hctl1].
    set (s2 := iter Inf.step n s1).
    assert (Hctl_s2 : Inf.Ctrl.cu_ctl s2 = CtlApply). { exact Hctl1. }
    pose proof (RD.reduce_alloc_proc_invariant_lt s1 n Hctl_s1 Hstay) as Hrp.
    destruct Hrp as [Halloc_s2 Hproc_s2].
    assert (Hwc_s2 : Inf.Core.well_configured s2).
    {
      unfold Inf.Core.well_configured.
      rewrite Hctl_s2.
      simpl.
      repeat split.
      - change (Inf.Ctrl.cu_alloc s2) with (Inf.Ctrl.cu_alloc (iter Inf.step n s1)).
        rewrite Halloc_s2. exact Hpa.
      - change (Inf.Ctrl.cu_proc s2) with (Inf.Ctrl.cu_proc (iter Inf.step n s1)).
        rewrite Hproc_s2. exact Hproc.
      - change (Inf.Ctrl.cu_alloc s2) with (Inf.Ctrl.cu_alloc (iter Inf.step n s1)).
        rewrite Halloc_s2. exact Hpf.
      - change (Inf.Ctrl.cu_alloc s2) with (Inf.Ctrl.cu_alloc (iter Inf.step n s1)).
        rewrite Halloc_s2. exact Hpf2.
      - exact (RD.reduce_exit_proto_none s1 n Hctl_s1 Hproto Hstay Hctl1).
    }
    assert (Hred_s1eq : Inf.Ctrl.cu_red s1 = Inf.Ctrl.cu_red s). { exact Hred_eq. }
    assert (Hn' : n <= gcb_Reducer s).
    { unfold gcb_Reducer. rewrite Hred_s1eq in Hn. exact Hn. }
    assert (Hiter : iter Inf.step n s1 = sig_state s (k + n)).
    { unfold s1, sig_state.
      change (iter Inf.step n (iter Inf.step k s) = iter Inf.step (k + n) s).
      rewrite (iter_add _ Inf.step k n s).
      reflexivity. }
    exists (k + n).
    split.
    - split. lia. lia.
    - unfold at_Apply.
      split.
      + rewrite <- Hiter. exact Hwc_s2.
      + split.
        * rewrite <- Hiter. exact Hctl_s2.
        * split.
          -- rewrite <- Hiter. rewrite Hproc_s2. exact Hproc_eq.
          -- rewrite <- Hiter. rewrite Halloc_s2. exact Hcb_eq.
  Qed.
  Lemma link_apply_free1 (s : Inf.t) : Ltl.LeadsTo (gcb_Processor s) (at_Apply s) (at_Free1 s).
  Proof.
    unfold Ltl.LeadsTo.
    intros k Hat.
    unfold at_Apply in Hat.
    destruct Hat as [Hwc Hrest].
    destruct Hrest as [Hctl Hrest2].
    destruct Hrest2 as [Hproc_eq Hcb_eq].
    set (s1 := sig_state s k).
    assert (Hwc_orig : Inf.Core.well_configured s1). { exact Hwc. }
    assert (Hctl_s1 : Inf.Ctrl.cu_ctl s1 = CtlApply). { exact Hctl. }
    unfold Inf.Core.well_configured in Hwc.
    rewrite Hctl in Hwc.
    cbn in Hwc.
    destruct Hwc as [Hpa [Hproc [Hpf [Hpf2 Hproto]]]].
    pose proof (Inf.apply_to_free1 s1 Hctl Hproto Hproc) as Hatf.
    destruct Hatf as [n Hrest].
    destruct Hrest as [Hnpos Hrest2].
    destruct Hrest2 as [Hn Hrest3].
    destruct Hrest3 as [Hstay Hrest4].
    destruct Hrest4 as [Hctl1 Hproto_atf].
    set (s2 := iter Inf.step n s1).
    assert (Hctl_s2 : Inf.Ctrl.cu_ctl s2 = CtlFree1). { exact Hctl1. }
    assert (Halloc_unchanged : Inf.Ctrl.cu_alloc s2 = Inf.Ctrl.cu_alloc s1).
    { exact (H.apply_alloc_invariant_lt s1 n Hctl Hstay). }
    assert (Hwc_s2 : Inf.Core.well_configured s2).
    { wc_reestablish s2 Hctl_s2. all: wc_close s2 Halloc_unchanged. }
    assert (Hproc_s1eq : Inf.Ctrl.cu_proc s1 = Inf.Ctrl.cu_proc s). { exact Hproc_eq. }
    assert (Hn' : n <= gcb_Processor s).
    { unfold gcb_Processor. rewrite Hproc_s1eq in Hn. exact Hn. }
    assert (Hiter : iter Inf.step n s1 = sig_state s (k + n)).
    { unfold s1, sig_state.
      change (iter Inf.step n (iter Inf.step k s) = iter Inf.step (k + n) s).
      rewrite (iter_add _ Inf.step k n s).
      reflexivity. }
    exists (k + n).
    split.
    - split. lia. lia.
    - unfold at_Free1.
      split.
      + rewrite <- Hiter. exact Hwc_s2.
      + split.
        * rewrite <- Hiter. exact Hctl_s2.
        * rewrite <- Hiter.
          change (Inf.Ctrl.cu_alloc (iter Inf.step n s1)) with (Inf.Ctrl.cu_alloc s2).
          rewrite Halloc_unchanged. exact Hcb_eq.
  Qed.
  Lemma link_free1_free2 (s : Inf.t) : Ltl.LeadsTo (gcb_PF s + 3) (at_Free1 s) (at_Free2 s).
  Proof.
    unfold Ltl.LeadsTo.
    intros k Hat.
    unfold at_Free1 in Hat.
    destruct Hat as [Hwc Hrest].
    destruct Hrest as [Hctl Halloc_eq].
    set (s1 := sig_state s k).
    assert (Hwc_orig : Inf.Core.well_configured s1). { exact Hwc. }
    unfold Inf.Core.well_configured in Hwc.
    rewrite Hctl in Hwc.
    cbn in Hwc.
    destruct Hwc as [Hpa_q [Hpf_q [Hpf_q2 Hproto]]].
    pose proof (Inf.free1_progress s1 Hwc_orig Hctl Hproto) as Hf1.
    destruct Hf1 as [n Hrest1].
    destruct Hrest1 as [Hn Hrest2].
    destruct Hrest2 as [Hctl1 Hrest3].
    destruct Hrest3 as [Hnpos Hs1_proto].
    destruct Hs1_proto as [frst0' Hrest4].
    destruct Hrest4 as [t Hrest5].
    destruct Hrest5 as [Hproto1 Hrest6].
    destruct Hrest6 as [Haux1 Hrest7].
    destruct Hrest7 as [Hphase1 Hrest8].
    destruct Hrest8 as [Hfrst0_eq Hfirst_pend2].
    assert (Hiter : iter Inf.step n s1 = sig_state s (k + n)).
    { unfold s1, sig_state.
      change (iter Inf.step n (iter Inf.step k s) = iter Inf.step (k + n) s).
      rewrite (iter_add _ Inf.step k n s).
      reflexivity. }
    assert (Hstay_s : forall k0, k0 < n -> Inf.Ctrl.cu_ctl (iter Inf.step k0 s1) = CtlFree1).
    {
      assert (Haux_false : forall j, j <= n - 1 ->
                 Inf.pf_is_pending2 (fst (Inf.free_traj (Inf.Ctrl.init_free_proto s1) (Inf.Ctrl.cu_alloc s1) j)) = false).
      { intros j Hjle.
        assert (Hjlt : j < n). { lia. }
        exact (Hfirst_pend2 j Hjlt). }
      pose proof (Inf.free1_stay_when_pending s1 (Inf.Ctrl.init_free_proto s1) (n - 1)
                 Hctl Hproto Haux_false) as Hstay_le.
      intros k0 Hk0.
      assert (Hkle : k0 <= n - 1). { lia. }
      exact (Hstay_le k0 Hkle).
    }
    assert (Halloc_s1_traj :
      Inf.Ctrl.cu_alloc (iter Inf.step n s1) = snd (Inf.free_traj (Inf.Ctrl.init_free_proto s1) (Inf.Ctrl.cu_alloc s1) n)).
    {
      pose proof (H.free1_exit_alloc_eq_traj s1 (Inf.Ctrl.init_free_proto s1) n
                 Hctl Hproto Hstay_s Hnpos) as Hexit.
      exact Hexit.
    }
    pose proof (H.req_held_along_free_traj s1 n Hfirst_pend2) as Hreq_held.
    assert (Hinflight_s1 : Alloc.in_flight_free (Inf.Ctrl.cu_alloc (iter Inf.step n s1)) = false).
    {
      rewrite Halloc_s1_traj.
      set (frst0_s := Inf.Ctrl.init_free_proto s1).
      set (A0_s := Inf.Ctrl.cu_alloc s1).
      change (Alloc.in_flight_free (snd (Inf.free_traj (Inf.Ctrl.init_free_proto s1) (Inf.Ctrl.cu_alloc s1) n)))
        with (Alloc.in_flight_free (snd (Inf.free_traj frst0_s A0_s n))).
      assert (Hph0 : fst (fst frst0_s) = ChannelSig.CheckReady).
      { change (frst0_s) with (Inf.Ctrl.init_free_proto s1).
        cbn.
        reflexivity. }
      assert (Hph_n : fst (fst (fst (Inf.free_traj frst0_s A0_s n))) = ChannelSig.CheckReady).
      { change (fst (fst (fst (Inf.free_traj frst0_s A0_s n))))
          with (fst (fst (fst (Inf.free_traj (Inf.Ctrl.init_free_proto s1) (Inf.Ctrl.cu_alloc s1) n)))).
        rewrite <- Hfrst0_eq.
        exact Hphase1. }
      pose proof (Inf.free_traj_phase_inflight (Inf.Ctrl.free_target s1) frst0_s A0_s n
                 Hph0 Hpa_q Hpf_q Hreq_held) as Hip.
      destruct Hip as [_ Hfree_end].
      rewrite Hph_n in Hfree_end.
      cbn in Hfree_end.
      exact Hfree_end.
    }
    set (s2 := iter Inf.step n s1).
    assert (Hctl_s2 : Inf.Ctrl.cu_ctl s2 = CtlFree2). { exact Hctl1. }
    assert (Hwc_s2 : Inf.Core.well_configured s2).
    {
      unfold Inf.Core.well_configured.
      rewrite Hctl_s2.
      simpl.
      repeat split.
      - change (Inf.Ctrl.PF.Rp.in_flight (Inf.Ctrl.cu_alloc s2)) with (Alloc.in_flight_free (Inf.Ctrl.cu_alloc s2)).
        exact Hinflight_s1.
      - change (Inf.Ctrl.PF.Rp.in_flight (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s2) None))
          with (Alloc.in_flight_free (Alloc.step (Inf.Ctrl.cu_alloc s2) None None)).
        exact (Alloc.idle_free_preserves_quiescence (Inf.Ctrl.cu_alloc s2) None Hinflight_s1).
      - exists frst0'.
        exists t.
        change (Inf.Ctrl.cu_proto s2) with (Inf.Ctrl.cu_proto (iter Inf.step n s1)).
        assert (Hc1 : Inf.Ctrl.cu_proto (iter Inf.step n s1) = Inf.Ctrl.PLFree frst0').
        { exact Hproto1. }
        assert (Hc2 : Inf.pf_aux frst0' = FreePending2 t).
        { exact Haux1. }
        assert (Hc3 : fst (fst frst0') = ChannelSig.CheckReady).
        { exact Hphase1. }
        exact (conj Hc1 (conj Hc2 Hc3)).
    }
    (* New conjunct: PF.Rp.cb (cu_alloc s2) <= PF.Rp.cb A2 (the two-alloc-ahead
       proxy), via free-traj cb decrease + the at_Free1 carry. *)
    assert (Hcb_new : Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s2) (Some (0, 0))
      <= Inf.Ctrl.PF.Rp.cycle_bound (fst (Alloc.alloc (fst (Alloc.alloc (Inf.Ctrl.cu_alloc s) 1)) 1)) (Some (0, 0))).
    {
      unfold s2.
      rewrite Halloc_s1_traj.
      pose proof (Inf.free_traj_cb_decreasing (Inf.Ctrl.init_free_proto s1) (Inf.Ctrl.cu_alloc s1) n (Some (0, 0))) as Hdec.
      apply Nat.le_trans with (Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s1) (Some (0, 0))).
      - exact Hdec.
      - exact Halloc_eq.
    }
    (* Close the bound: n <= gcb_PF s + 3. *)
    assert (Hstep_mono :
      Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s1) None) (Some (0, 0))
      <= Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s1) (Some (0, 0))).
    { exact (Alloc.cycle_bound_step_mono (Inf.Ctrl.cu_alloc s1) None None None (Some (0, 0))). }
    assert (Halloc_cb : Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s1) (Some (0, 0))
      <= Inf.Ctrl.PF.Rp.cycle_bound (fst (Alloc.alloc (fst (Alloc.alloc (Inf.Ctrl.cu_alloc s) 1)) 1)) (Some (0, 0))).
    { exact Halloc_eq. }
    assert (Hn' : n <= Inf.Ctrl.PF.Rp.cycle_bound (fst (Alloc.alloc (fst (Alloc.alloc (Inf.Ctrl.cu_alloc s) 1)) 1)) (Some (0, 0)) + 3).
    { lia. }
    exists (k + n).
    split.
    - split. lia. unfold gcb_PF. cbn. lia.
    - unfold at_Free2.
      rewrite (sig_state_iter s (k + n)).
      split.
      + rewrite <- (sig_state_iter s (k + n)).
        rewrite <- Hiter.
        exact Hwc_s2.
      + split.
        * rewrite <- (sig_state_iter s (k + n)).
          rewrite <- Hiter.
          exact Hctl_s2.
        * rewrite <- (sig_state_iter s (k + n)).
          rewrite <- Hiter.
          exact Hcb_new.
  Qed.
  Lemma link_free2_save  (s : Inf.t) : Ltl.LeadsTo (gcb_PF s + 3) (at_Free2 s) (at_Save s).
  Proof.
    unfold Ltl.LeadsTo.
    intros k Hat.
    unfold at_Free2 in Hat.
    destruct Hat as [Hwc Hrest].
    destruct Hrest as [Hctl Hcb_eq].
    set (s1 := sig_state s k).
    assert (Hwc_orig : Inf.Core.well_configured s1). { exact Hwc. }
    assert (Hctl_s1 : Inf.Ctrl.cu_ctl s1 = CtlFree2). { exact Hctl. }
    unfold Inf.Core.well_configured in Hwc.
    rewrite Hctl in Hwc.
    cbn in Hwc.
    destruct Hwc as [Hpf [Hpf2 Hexist]].
    destruct Hexist as [frst0 [p [Hproto [Haux Hphase]]]].
    pose proof (Inf.free2_progress s1 frst0 p Hwc_orig Hctl_s1 Hproto Haux Hphase) as Hf2.
    destruct Hf2 as [n Hrest].
    destruct Hrest as [Hn Hctl1].
    assert (Hstep_mono :
      Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s1) None) (Some (0, 0))
      <= Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s1) (Some (0, 0))).
    { exact (Alloc.cycle_bound_step_mono (Inf.Ctrl.cu_alloc s1) None None None (Some (0, 0))). }
    assert (Hcb_s1 : Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s1) (Some (0, 0))
      <= Inf.Ctrl.PF.Rp.cycle_bound (fst (Alloc.alloc (fst (Alloc.alloc (Inf.Ctrl.cu_alloc s) 1)) 1)) (Some (0, 0))).
    { exact Hcb_eq. }
    assert (Hn' : n <= gcb_PF s + 3).
    { unfold gcb_PF. cbn. lia. }
    assert (Hiter : iter Inf.step n s1 = sig_state s (k + n)).
    { unfold s1, sig_state.
      change (iter Inf.step n (iter Inf.step k s) = iter Inf.step (k + n) s).
      rewrite (iter_add _ Inf.step k n s).
      reflexivity. }
    exists (k + n).
    split.
    - split. lia. lia.
    - unfold at_Save.
      rewrite <- Hiter. exact Hctl1.
  Qed.
  Lemma link_save_idle   (s : Inf.t) : Ltl.LeadsTo 1 (at_Save s) (at_Idle s).
  Proof.
    unfold Ltl.LeadsTo.
    intros k Hat.
    unfold at_Save in Hat.
    assert (Hctl : Inf.Ctrl.cu_ctl (sig_state s k) = CtlSave). { exact Hat. }
    set (s1 := sig_state s k).
    pose proof (Inf.save_progress s1 Hctl) as Hsave.
    exists (k + 1).
    split.
    - split. lia. lia.
    - unfold at_Idle.
      assert (Hbridge : sig_state s (k + 1) = Inf.step s1).
      {
        unfold s1, sig_state, Ltl.trace_of_step.
        assert (Hk1 : k + 1 = S k). { lia. }
        rewrite Hk1.
        rewrite (iter_S _ Inf.step k s).
        rewrite (iter_comm _ Inf.step k s).
        reflexivity.
      }
      rewrite Hbridge.
      exact Hsave.
  Qed.

  (**************************************************************************)
  (** ** [unit_progress_sig] (the [LeadsTo_trans] assembly) *)

  (** [unit_progress_sig] is the **folded [LeadsTo] form** of [unit_progress]:
      from a well-configured state with a reducible pair, one completed
      reduction lands within [Inf.Core.global_cycle_bound s] cycles, stated as
      a bounded leads-to over the composite trace [sig_state s]. Assembled by
      the [LeadsTo_trans] chain over the nine [link_*] lemmas (the [k = 0]
      pinning collapses the antecedent to the entry condition; the final bound
      weakening is a reflexive [lia] since the link bounds sum to
      [Inf.Core.global_cycle_bound s] exactly). *)
  (** [terminal_loader_populated]: from a [CtlGet] state, any later [CtlIdle]
      state has a populated loader output. Mirrors
      [CUIdle.reduction_terminal_loader_populated] but takes only the two
      [cu_ctl] facts (its proof uses only the [CtlIdle] component of
      [completed_reduction]). Used by [unit_progress_sig] for the
      [s <> sig_state s j] close. *)
  Lemma terminal_loader_populated (s1 : Inf.t) (n : nat) :
    Inf.Ctrl.cu_ctl s1 = CtlGet ->
    Inf.Ctrl.cu_ctl (iter Inf.step n s1) = CtlIdle ->
    Loader.out (Inf.Ctrl.cu_load (iter Inf.step n s1)) <> None.
  Proof.
    intros Hctl Hidle.
    pose proof (I.reaches_alloc1 s1 n Hctl Hidle) as Hra.
    destruct Hra as [q Hq].
    destruct Hq as [Hqpos Hqrest].
    destruct Hqrest as [Hqle Hqrest2].
    destruct Hqrest2 as [Hqalloc1 Hqmin].
    assert (Hiter_q : iter Inf.step q s1 = Inf.step (iter Inf.step (q - 1) s1)).
    { assert (HqS : q = S (q - 1)). { lia. }
      rewrite HqS at 1.
      transitivity (iter Inf.step (q - 1) (Inf.step s1)).
      - exact (iter_S _ Inf.step (q - 1) s1).
      - exact (iter_comm _ Inf.step (q - 1) s1). }
    assert (Hqminus1_lt_q : q - 1 < q). { lia. }
    assert (Hne_alloc1 : Inf.Ctrl.cu_ctl (iter Inf.step (q - 1) s1) <> CtlAlloc).
    { exact (Hqmin (q - 1) Hqminus1_lt_q). }
    assert (Hqalloc1_step : Inf.Ctrl.cu_ctl (Inf.step (iter Inf.step (q - 1) s1)) = CtlAlloc).
    { rewrite <- Hiter_q. exact Hqalloc1. }
    assert (Hprep : Inf.Ctrl.cu_ctl (iter Inf.step (q - 1) s1) = CtlPrepare).
    { exact (I.step_to_alloc1_from_prepare (iter Inf.step (q - 1) s1) Hqalloc1_step Hne_alloc1). }
    pose proof (Inf.alloc1_entry_alloc_size s1 q Hqpos Hprep Hqalloc1) as Hasz.
    unfold Inf.Ctrl.alloc_size.
    cbn in Hasz.
    destruct (Loader.out (Inf.Ctrl.cu_load (iter Inf.step q s1))) eqn:Houtq.
    + apply (I.loader_out_sticky_iter s1 q n Hqle).
      intro Heq.
      rewrite Houtq in Heq.
      inversion Heq.
    + unfold Inf.Ctrl.alloc_size in Hasz.
      rewrite Houtq in Hasz.
      cbn in Hasz.
      discriminate Hasz.
  Qed.

  Lemma unit_progress_sig (s : Inf.t) :
    Ltl.LeadsTo (Inf.Core.global_cycle_bound s)
      (fun k => k = 0 /\ Inf.Core.well_configured s /\ Inf.Core.has_reducible_pair s /\ Inf.Ctrl.cu_ctl s = CtlIdle)
      (fun k => Inf.Core.completed_reduction s (sig_state s k)).
  Proof.
    unfold Ltl.LeadsTo.
    intros k Hat.
    destruct Hat as [Hk0 [Hwc [Hred Hctl]]].
    subst k.
    assert (Hentry : (fun k0 => k0 = 0 /\ Inf.Core.well_configured s /\ Inf.Core.has_reducible_pair s /\ Inf.Ctrl.cu_ctl s = CtlIdle) 0).
    { split. reflexivity. split. exact Hwc. split. exact Hred. exact Hctl. }
    destruct (link_idle_get s 0 Hentry) as [j1 [[H0_j1 Hj1_1] HatGet]].
    assert (Hj1 : j1 = 1).
    { assert (Hj1_ne0 : j1 <> 0).
      { intro Hj0. subst j1.
        assert (Hsig0 : sig_state s 0 = s). { reflexivity. }
        unfold at_Get in HatGet.
        destruct HatGet as [_ [Hctl1 _]].
        rewrite Hsig0 in Hctl1.
        rewrite Hctl in Hctl1. discriminate Hctl1. }
      lia. }
    subst j1.
    destruct (link_get_prepare s 1 HatGet) as [j2 [[H1_j2 Hj2] HatPrep]].
    destruct (link_prepare_alloc s j2 HatPrep) as [j3 [[Hj2_j3 Hj3] HatAlloc]].
    destruct (link_alloc_reduce s j3 HatAlloc) as [j4 [[Hj3_j4 Hj4] HatReduce]].
    destruct (link_reduce_apply s j4 HatReduce) as [j5 [[Hj4_j5 Hj5] HatApply]].
    destruct (link_apply_free1 s j5 HatApply) as [j6 [[Hj5_j6 Hj6] HatFree1]].
    destruct (link_free1_free2 s j6 HatFree1) as [j7 [[Hj6_j7 Hj7] HatFree2]].
    destruct (link_free2_save s j7 HatFree2) as [j8 [[Hj7_j8 Hj8] HatSave]].
    destruct (link_save_idle s j8 HatSave) as [j9 [[Hj8_j9 Hj9] HatIdle]].
    assert (Hj9_ge1 : 1 <= j9). { lia. }
    assert (Hbound : j9 <= 0 + Inf.Core.global_cycle_bound s).
    { unfold Inf.Core.global_cycle_bound, gcb_PG, gcb_Loader, gcb_PA1, gcb_PA2, gcb_Reducer, gcb_Processor, gcb_PF.
      cbn.
      unfold gcb_PG, gcb_Loader, gcb_PA1, gcb_PA2, gcb_Reducer, gcb_Processor, gcb_PF in Hj2, Hj3, Hj4, Hj5, Hj6, Hj7, Hj8.
      cbn in Hj2, Hj3, Hj4, Hj5, Hj6, Hj7, Hj8.
      lia. }
    exists j9.
    split.
    - split. lia. lia.
    - unfold Inf.Core.completed_reduction.
      split.
      + exact HatIdle.
      + intro Heq.
        assert (Hwc0 : Inf.Core.well_configured s). { exact Hwc. }
        unfold Inf.Core.well_configured in Hwc0.
        rewrite Hctl in Hwc0.
        cbn in Hwc0.
        destruct Hwc0 as [_ [Hloadout _]].
        assert (Hctl_get : Inf.Ctrl.cu_ctl (sig_state s 1) = CtlGet).
        { unfold at_Get in HatGet. destruct HatGet as [_ [Hctl1 _]]. exact Hctl1. }
        assert (Hterm_eq : iter Inf.step (j9 - 1) (sig_state s 1) = sig_state s j9).
        { assert (Hadd : 1 + (j9 - 1) = j9). { lia. }
          rewrite <- Hadd.
          unfold sig_state.
          unfold Ltl.trace_of_step.
          assert (Hadd2 : 1 + (j9 - 1) - 1 = j9 - 1). { lia. }
          rewrite Hadd2.
          rewrite <- (iter_add _ Inf.step 1 (j9 - 1) s).
          f_equal. }
        assert (Hidle_term : Inf.Ctrl.cu_ctl (iter Inf.step (j9 - 1) (sig_state s 1)) = CtlIdle).
        { rewrite Hterm_eq. exact HatIdle. }
        pose proof (terminal_loader_populated (sig_state s 1) (j9 - 1) Hctl_get Hidle_term) as Hpop.
        rewrite Hterm_eq in Hpop.
        assert (Hload_eq : Inf.Ctrl.cu_load s = Inf.Ctrl.cu_load (sig_state s j9)).
        { rewrite <- Heq. reflexivity. }
        assert (Hout_same : Loader.out (Inf.Ctrl.cu_load s) = Loader.out (Inf.Ctrl.cu_load (sig_state s j9))).
        { rewrite Hload_eq. reflexivity. }
        rewrite Hloadout in Hout_same.
        exact (Hpop (eq_sym Hout_same)).
  Qed.

End MakeCUGlobal.
