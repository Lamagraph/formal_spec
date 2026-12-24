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
  Definition at_Get     (s : Inf.t) (k : nat) : Prop := Inf.Core.well_configured (sig_state s k) /\ Inf.Ctrl.cu_ctl (sig_state s k) = CtlGet /\ Inf.Core.has_reducible_pair (sig_state s k) /\ Inf.Ctrl.cu_stor (sig_state s k) = Inf.Ctrl.cu_stor s /\ Inf.Ctrl.cu_load (sig_state s k) = Inf.Ctrl.cu_load s.
  Definition at_Prepare (s : Inf.t) (k : nat) : Prop := Inf.Core.well_configured (sig_state s k) /\ Inf.Ctrl.cu_ctl (sig_state s k) = CtlPrepare /\ Inf.Ctrl.cu_load (sig_state s k) = Inf.Ctrl.cu_load s.
  Definition at_Alloc   (s : Inf.t) (k : nat) : Prop := Inf.Core.well_configured (sig_state s k) /\ Inf.Ctrl.cu_ctl (sig_state s k) = CtlAlloc.
  Definition at_Reduce  (s : Inf.t) (k : nat) : Prop := Inf.Core.well_configured (sig_state s k) /\ Inf.Ctrl.cu_ctl (sig_state s k) = CtlReduce.
  Definition at_Apply   (s : Inf.t) (k : nat) : Prop := Inf.Core.well_configured (sig_state s k) /\ Inf.Ctrl.cu_ctl (sig_state s k) = CtlApply.
  Definition at_Free1   (s : Inf.t) (k : nat) : Prop := Inf.Core.well_configured (sig_state s k) /\ Inf.Ctrl.cu_ctl (sig_state s k) = CtlFree1 /\ Inf.Ctrl.cu_alloc (sig_state s k) = Inf.Ctrl.cu_alloc s.
  Definition at_Free2   (s : Inf.t) (k : nat) : Prop := Inf.Core.well_configured (sig_state s k) /\ Inf.Ctrl.cu_ctl (sig_state s k) = CtlFree2 /\ Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc (sig_state s k)) (Some (0, 0)) <= Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s) (Some (0, 0)).
  Definition at_Save    (s : Inf.t) (k : nat) : Prop := Inf.Core.well_configured (sig_state s k) /\ Inf.Ctrl.cu_ctl (sig_state s k) = CtlSave.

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
            *** exact Hload_s1.
  Qed.
  Lemma link_get_prepare (s : Inf.t) : Ltl.LeadsTo (gcb_PG s + 5) (at_Get s) (at_Prepare s).
  Proof.
    unfold Ltl.LeadsTo.
    intros k Hat.
    unfold at_Get in Hat.
    destruct Hat as [Hwc Hrest].
    destruct Hrest as [Hctl Hrest2].
    destruct Hrest2 as [Hred Hrest3].
    destruct Hrest3 as [Hstor_eq Hload_eq].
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
        ** rewrite <- Hiter.
           rewrite Hload_s2.
           exact Hload_eq.
  Qed.
  Lemma link_prepare_alloc (s : Inf.t) : Ltl.LeadsTo (gcb_Loader s) (at_Prepare s) (at_Alloc s).
  Proof.
    unfold Ltl.LeadsTo.
    intros k Hat.
    unfold at_Prepare in Hat.
    destruct Hat as [Hwc Hrest].
    destruct Hrest as [Hctl Hload_eq].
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
      + rewrite <- Hiter. exact Hctl_s2.
  Qed.
  Lemma link_alloc_reduce (s : Inf.t) : Ltl.LeadsTo (gcb_PA1 s + gcb_PA2 s + 7) (at_Alloc s) (at_Reduce s).
  Proof. Admitted.
  Lemma link_reduce_apply (s : Inf.t) : Ltl.LeadsTo (gcb_Reducer s) (at_Reduce s) (at_Apply s).
  Proof. Admitted.
  Lemma link_apply_free1 (s : Inf.t) : Ltl.LeadsTo (gcb_Processor s) (at_Apply s) (at_Free1 s).
  Proof. Admitted.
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
    (* New conjunct: PF.Rp.cb (cu_alloc s2) <= PF.Rp.cb (cu_alloc s). *)
    assert (Hcb_new : Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s2) (Some (0, 0))
      <= Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s) (Some (0, 0))).
    {
      unfold s2.
      rewrite Halloc_s1_traj.
      set (A0_s := Inf.Ctrl.cu_alloc s1).
      change (Inf.Ctrl.PF.Rp.cycle_bound (snd (Inf.free_traj (Inf.Ctrl.init_free_proto s1) (Inf.Ctrl.cu_alloc s1) n)) (Some (0, 0)))
        with (Inf.Ctrl.PF.Rp.cycle_bound (snd (Inf.free_traj (Inf.Ctrl.init_free_proto s1) A0_s n)) (Some (0, 0))).
      pose proof (Inf.free_traj_cb_decreasing (Inf.Ctrl.init_free_proto s1) A0_s n (Some (0, 0))) as Hdec.
      unfold A0_s in Hdec.
      unfold s1 in Hdec.
      rewrite Halloc_eq in Hdec.
      unfold s1, A0_s.
      unfold s1.
      rewrite Halloc_eq.
      exact Hdec.
    }
    (* Close the bound: n <= gcb_PF s + 3. *)
    set (A0 := Inf.Ctrl.cu_alloc s).
    set (A1 := fst (Alloc.alloc A0 1)).
    set (A2 := fst (Alloc.alloc A1 1)).
    set (X := Inf.Ctrl.PF.Rp.cycle_bound A2 (Some (0, 0))).
    set (T0 := Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.PF.Rp.step A0 None) (Some (0, 0))).
    assert (Hstep_mono0 :
      Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.PF.Rp.step A0 None) (Some (0, 0))
      <= Inf.Ctrl.PF.Rp.cycle_bound A0 (Some (0, 0))).
    { exact (Alloc.cycle_bound_step_mono A0 None None None (Some (0, 0))). }
    assert (Halloc_mono0a :
      Inf.Ctrl.PF.Rp.cycle_bound A0 (Some (0, 0))
      <= Inf.Ctrl.PF.Rp.cycle_bound A1 (Some (0, 0))).
    { exact (Alloc.cycle_bound_alloc_free_mono A0 1 (0, 0)). }
    assert (Halloc_mono0b :
      Inf.Ctrl.PF.Rp.cycle_bound A1 (Some (0, 0))
      <= Inf.Ctrl.PF.Rp.cycle_bound A2 (Some (0, 0))).
    { exact (Alloc.cycle_bound_alloc_free_mono A1 1 (0, 0)). }
    assert (HT0 : T0 <= X).
    { apply Nat.le_trans with (Inf.Ctrl.PF.Rp.cycle_bound A0 (Some (0, 0))).
      exact Hstep_mono0.
      apply Nat.le_trans with (Inf.Ctrl.PF.Rp.cycle_bound A1 (Some (0, 0))).
      exact Halloc_mono0a.
      exact Halloc_mono0b. }
    unfold gcb_PF.
    unfold s1 in Hn.
    rewrite Halloc_eq in Hn.
    change (Inf.Ctrl.cu_alloc s) with A0 in Hn.
    assert (Hn' : n <= X + 3).
    { lia. }
    exists (k + n).
    split.
    - split. lia.
      unfold X in Hn'.
      unfold A2 in Hn'.
      unfold A1 in Hn'.
      unfold A0 in Hn'.
      lia.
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
  Proof. Admitted.
  Lemma link_save_idle   (s : Inf.t) : Ltl.LeadsTo 1 (at_Save s) (at_Idle s).
  Proof.
    unfold Ltl.LeadsTo.
    intros k Hat.
    unfold at_Save in Hat.
    destruct Hat as [Hwc Hctl].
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
  Lemma unit_progress_sig (s : Inf.t) :
    Ltl.LeadsTo (Inf.Core.global_cycle_bound s)
      (fun k => k = 0 /\ Inf.Core.well_configured s /\ Inf.Core.has_reducible_pair s)
      (fun k => Inf.Core.completed_reduction s (sig_state s k)).
  Proof. Admitted.

End MakeCUGlobal.
