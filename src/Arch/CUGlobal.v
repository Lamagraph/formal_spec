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
    (Rhs : RhsShapeSig clk ctx)
    (agent_size : AgentSizeSig) (agent_tag : AgentTag ctx agent_size)
    (Inf : Infra.InfraSig clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
         ap_mem_cfg ApMem Stor loader_cfg Rd Loader reducer_cfg Reducer
         proc_cfg Wr Processor Rhs agent_size agent_tag).

  Module G := CUGet.MakeGet clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
      ap_mem_cfg ApMem Stor loader_cfg Rd Loader reducer_cfg Reducer
      proc_cfg Wr Processor Rhs agent_size agent_tag Inf.
  Module I := CUIdle.MakeIdle clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
      ap_mem_cfg ApMem Stor loader_cfg Rd Loader reducer_cfg Reducer
      proc_cfg Wr Processor Rhs agent_size agent_tag Inf.
  Module H := CUHelpers.MakeHelpers clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
      ap_mem_cfg ApMem Stor loader_cfg Rd Loader reducer_cfg Reducer
      proc_cfg Wr Processor Rhs agent_size agent_tag Inf.
  Module P := CUPrepare.MakePrepare clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
      ap_mem_cfg ApMem Stor loader_cfg Rd Loader reducer_cfg Reducer
      proc_cfg Wr Processor Rhs agent_size agent_tag Inf.
  Module AL := CUAlloc.MakeAlloc clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
      ap_mem_cfg ApMem Stor loader_cfg Rd Loader reducer_cfg Reducer
      proc_cfg Wr Processor Rhs agent_size agent_tag Inf.
  Module RD := CUReduce.MakeReduce clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
      ap_mem_cfg ApMem Stor loader_cfg Rd Loader reducer_cfg Reducer
      proc_cfg Wr Processor Rhs agent_size agent_tag Inf.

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
  Definition at_Get     (s : Inf.t) (k : nat) : Prop := Inf.Core.well_configured (sig_state s k) /\ Inf.Ctrl.cu_ctl (sig_state s k) = CtlGet /\ Inf.Core.has_reducible_pair (sig_state s k) /\ Inf.Ctrl.cu_stor (sig_state s k) = Inf.Ctrl.cu_stor s /\ Inf.Ctrl.cu_load (sig_state s k) = Inf.Ctrl.cu_load s /\ Inf.Ctrl.cu_alloc (sig_state s k) = Inf.Ctrl.cu_alloc s /\ Inf.Ctrl.cu_red (sig_state s k) = Inf.Ctrl.cu_red s /\ Inf.Ctrl.cu_proc (sig_state s k) = Inf.Ctrl.cu_proc s /\ Inf.Ctrl.cu_rhs (sig_state s k) = Inf.Ctrl.cu_rhs s.
  Definition at_Prepare (s : Inf.t) (k : nat) : Prop := Inf.Core.well_configured (sig_state s k) /\ Inf.Ctrl.cu_ctl (sig_state s k) = CtlPrepare /\ Inf.Ctrl.cu_load (sig_state s k) = Inf.Ctrl.cu_load s /\ Inf.Ctrl.cu_alloc (sig_state s k) = Inf.Ctrl.cu_alloc s /\ Inf.Ctrl.cu_red (sig_state s k) = Inf.Ctrl.cu_red s /\ Inf.Ctrl.cu_proc (sig_state s k) = Inf.Ctrl.cu_proc s /\ Inf.Ctrl.cu_rhs (sig_state s k) = Inf.Ctrl.cu_rhs s.
  Definition at_Alloc   (s : Inf.t) (k : nat) : Prop := Inf.Core.well_configured (sig_state s k) /\ Inf.Ctrl.cu_ctl (sig_state s k) = CtlAlloc /\ Inf.Ctrl.cu_alloc (sig_state s k) = Inf.Ctrl.cu_alloc s /\ Inf.Ctrl.cu_red (sig_state s k) = Inf.Ctrl.cu_red s /\ Inf.Ctrl.cu_proc (sig_state s k) = Inf.Ctrl.cu_proc s.
  Definition at_Reduce  (s : Inf.t) (k : nat) : Prop := Inf.Core.well_configured (sig_state s k) /\ Inf.Ctrl.cu_ctl (sig_state s k) = CtlReduce /\ Inf.Ctrl.cu_red (sig_state s k) = Inf.Ctrl.cu_red s /\ Inf.Ctrl.cu_proc (sig_state s k) = Inf.Ctrl.cu_proc s /\ Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc (sig_state s k)) (Some (0, 0)) <= Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s) (Some (0, 0)).
  Definition at_Apply   (s : Inf.t) (k : nat) : Prop := Inf.Core.well_configured (sig_state s k) /\ Inf.Ctrl.cu_ctl (sig_state s k) = CtlApply /\ Inf.Ctrl.cu_proc (sig_state s k) = Inf.Ctrl.cu_proc s /\ Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc (sig_state s k)) (Some (0, 0)) <= Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s) (Some (0, 0)).
  Definition at_Free1   (s : Inf.t) (k : nat) : Prop := Inf.Core.well_configured (sig_state s k) /\ Inf.Ctrl.cu_ctl (sig_state s k) = CtlFree1 /\ Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc (sig_state s k)) (Some (0, 0)) <= Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s) (Some (0, 0)).
  Definition at_Free2   (s : Inf.t) (k : nat) : Prop := Inf.Core.well_configured (sig_state s k) /\ Inf.Ctrl.cu_ctl (sig_state s k) = CtlFree2 /\ Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc (sig_state s k)) (Some (0, 0)) <= Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s) (Some (0, 0)).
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
  Definition gcb_Rhs       (s : Inf.t) : nat := Rhs.cycle_bound (Inf.Ctrl.cu_rhs s) None.
  Definition gcb_PA        (s : Inf.t) : nat := Inf.alloc_worst_bound (Inf.Ctrl.cu_alloc s).
  Definition gcb_Reducer   (s : Inf.t) : nat := Reducer.cycle_bound (Inf.Ctrl.cu_red s).
  Definition gcb_Processor (s : Inf.t) : nat := Processor.cycle_bound (Inf.Ctrl.cu_proc s).
  Definition gcb_PF        (s : Inf.t) : nat := Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s) (Some (0, 0)).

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
    destruct Htrans as [Hctl_s1 Htrans].
    destruct Htrans as [Hproto_s1 Htrans].
    destruct Htrans as [Hstor_s1 Htrans].
    destruct Htrans as [Hload_s1 Htrans].
    destruct Htrans as [Halloc_s1 Htrans].
    destruct Htrans as [Hred_s1 Htrans].
    destruct Htrans as [Hproc_s1 Hrhs_s1].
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
    { wc_reestablish s1 Hctl_s1. all: wc_close s1 Hstor_s1 Hload_s1 Hred_s1 Hproc_s1 Halloc_s1 Hrhs_s1 Hinit_eq. }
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
                  ****** split.
                    ******* exact Hproc_s1.
                    ******* exact Hrhs_s1.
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
    destruct Hrest6 as [Hred_eq Hrest7].
    destruct Hrest7 as [Hproc_eq Hrhs_eq].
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
    destruct Hrp as [Hload_s2 [Halloc_s2 [Hred_s2 [Hproc_s2 Hrhs_s2]]]].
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
              try (rewrite Hrhs_s2; assumption);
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
                  ***** split.
                        ****** rewrite <- Hiter.
                               rewrite Hproc_s2.
                               exact Hproc_eq.
                        ****** rewrite <- Hiter.
                               rewrite Hrhs_s2.
                               exact Hrhs_eq.
  Qed.
  Lemma link_prepare_alloc (s : Inf.t)
      (Hrhs_total : forall lhs, exists info, Rhs.rhs_map lhs = Some info)
      (Hppair : forall j, Loader.out (iter Loader.step j (Inf.Ctrl.cu_load s)) <> None ->
                 exists pa1 pa2, Loader.out (iter Loader.step j (Inf.Ctrl.cu_load s))
                                   = Some (PPair ctx.A ctx.P pa1 pa2)) :
    Ltl.LeadsTo (gcb_Loader s + gcb_Rhs s) (at_Prepare s) (at_Alloc s).
  Proof.
    unfold Ltl.LeadsTo.
    intros k Hat.
    unfold at_Prepare in Hat.
    destruct Hat as [Hwc Hrest].
    destruct Hrest as [Hctl Hrest2].
    destruct Hrest2 as [Hload_eq Hrest3].
    destruct Hrest3 as [Halloc_eq Hrest4].
    destruct Hrest4 as [Hred_eq Hrest5].
    destruct Hrest5 as [Hproc_eq Hrhs_eq].
    set (s1 := sig_state s k).
    assert (Hwc_orig : Inf.Core.well_configured s1). { exact Hwc. }
    unfold Inf.Core.well_configured in Hwc.
    rewrite Hctl in Hwc.
    cbn in Hwc.
    destruct Hwc as [Hloadout Hrest1]. destruct Hrest1 as [Hbusy Hrest2]. destruct Hrest2 as [Hproc Hrest3]. destruct Hrest3 as [Hchain Hrest4]. destruct Hrest4 as [Hrhs_none Hrest5]. destruct Hrest5 as [Hpa Hrest6]. destruct Hrest6 as [Hpa2 Hrest7]. destruct Hrest7 as [Hfree Hrest8]. destruct Hrest8 as [Hredone Hrest9]. destruct Hrest9 as [Hpf Hrest10]. destruct Hrest10 as [Hpf2 Hproto].
    (* The [Hppair] premise transfers to [s1] (the loader is preserved). *)
    assert (Hppair_s1 : forall j, Loader.out (iter Loader.step j (Inf.Ctrl.cu_load s1)) <> None ->
               exists pa1 pa2, Loader.out (iter Loader.step j (Inf.Ctrl.cu_load s1))
                                 = Some (PPair ctx.A ctx.P pa1 pa2)).
    { intros j Hj. change (Inf.Ctrl.cu_load s1) with (Inf.Ctrl.cu_load (sig_state s k)) in Hj |- *.
      rewrite Hload_eq in Hj |- *. exact (Hppair j Hj). }
    pose proof (Inf.prepare_progress s1 Hwc_orig Hctl Hproto Hrhs_total Hppair_s1) as Hp.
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
    pose proof (Inf.alloc_entry_outs s1 n Hnpos Hprep Hctl1) as Hentry.
    destruct Hentry as [l [Hl [info Hinfo]]].
    (* The [alloc_chain_ok] entry guardrail: [alloc_sizes s2] is the produced
       [rsi_per_agent info], and [info] is an [rhs_map] image. *)
    assert (Hchain_s2 : Inf.alloc_chain_ok (Inf.Ctrl.cu_alloc s2) (Inf.Ctrl.alloc_sizes s2)).
    { change (Inf.Ctrl.cu_alloc s2) with (Inf.Ctrl.cu_alloc (iter Inf.step n s1)).
      rewrite Halloc_s2.
      unfold Inf.Ctrl.alloc_sizes.
      change (Inf.Ctrl.cu_rhs s2) with (Inf.Ctrl.cu_rhs (iter Inf.step n s1)).
      rewrite Hinfo.
      pose proof (Rhs.out_in_map (Inf.Ctrl.cu_rhs (iter Inf.step n s1))) as Hin.
      rewrite Hinfo in Hin.
      destruct Hin as [lhs Hlhs].
      specialize (Hchain lhs).
      rewrite Hlhs in Hchain.
      exact Hchain. }
    assert (Hiter : iter Inf.step n s1 = sig_state s (k + n)).
    { unfold s1, sig_state.
      change (iter Inf.step n (iter Inf.step k s) = iter Inf.step (k + n) s).
      rewrite (iter_add _ Inf.step k n s).
      reflexivity. }
    assert (Hwc_s2 : Inf.Core.well_configured s2).
    { unfold Inf.Core.well_configured.
      rewrite Hctl_s2.
      cbn.
      repeat split.
      - change (Inf.Ctrl.cu_alloc s2) with (Inf.Ctrl.cu_alloc (iter Inf.step n s1)).
        rewrite Halloc_s2. exact Hpa.
      - change (Inf.Ctrl.cu_alloc s2) with (Inf.Ctrl.cu_alloc (iter Inf.step n s1)).
        rewrite Halloc_s2. exact Hpa2.
      - change (Inf.Ctrl.cu_alloc s2) with (Inf.Ctrl.cu_alloc (iter Inf.step n s1)).
        rewrite Halloc_s2. exact Hfree.
      - change (Inf.Ctrl.cu_red s2) with (Inf.Ctrl.cu_red (iter Inf.step n s1)).
        rewrite Hred_s2. exact Hbusy.
      - change (Inf.Ctrl.cu_proc s2) with (Inf.Ctrl.cu_proc (iter Inf.step n s1)).
        rewrite Hproc_s2. exact Hproc.
      - change (Inf.Ctrl.cu_red s2) with (Inf.Ctrl.cu_red (iter Inf.step n s1)).
        rewrite Hred_s2. exact Hredone.
      - change (Inf.Ctrl.cu_alloc s2) with (Inf.Ctrl.cu_alloc (iter Inf.step n s1)).
        rewrite Halloc_s2. exact Hpf.
      - change (Inf.Ctrl.cu_alloc s2) with (Inf.Ctrl.cu_alloc (iter Inf.step n s1)).
        rewrite Halloc_s2. exact Hpf2.
      - left. split.
        + change (Inf.Core.Ctrl.cu_proto s2) with (Inf.Ctrl.cu_proto (iter Inf.step n s1)).
          change (Inf.Core.Ctrl.init_alloc_proto s2) with (Inf.Ctrl.init_alloc_proto (iter Inf.step n s1)).
          exact Hproto_s2.
        + change (Inf.Core.Ctrl.cu_alloc s2) with (Inf.Ctrl.cu_alloc (iter Inf.step n s1)).
          change (Inf.Core.Ctrl.alloc_sizes s2) with (Inf.Ctrl.alloc_sizes (iter Inf.step n s1)).
          exact Hchain_s2. }
    assert (Hn' : n <= gcb_Loader s + gcb_Rhs s).
    { unfold gcb_Loader, gcb_Rhs.
      unfold s1 in Hn.
      rewrite Hload_eq in Hn.
      rewrite Hrhs_eq in Hn.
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
  Lemma link_alloc_reduce (s : Inf.t) : Ltl.LeadsTo (gcb_PA s + 1) (at_Alloc s) (at_Reduce s).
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
    destruct Hwc as [Hpa Hrest].
    destruct Hrest as [Hpa2 Hrest].
    destruct Hrest as [Hpf Hrest].
    destruct Hrest as [Hbusy Hrest].
    destruct Hrest as [Hproc Hrest].
    destruct Hrest as [Hdone Hrest].
    destruct Hrest as [Hpf2 Hrest].
    destruct Hrest as [Hpf2_2 Hdisj].
    assert (Hiter_gen : forall n, iter Inf.step n s1 = sig_state s (k + n)).
    { intros n. unfold s1, sig_state.
      change (iter Inf.step n (iter Inf.step k s) = iter Inf.step (k + n) s).
      rewrite (iter_add _ Inf.step k n s).
      reflexivity. }
    destruct Hdisj as [Hleft | Hright].
    - (* First entry: fresh [init_alloc_proto], sizes = [alloc_sizes s1]. *)
      destruct Hleft as [Hproto Hchain].
      assert (Hproto' : Inf.Ctrl.cu_proto s1
                  = Inf.Ctrl.PLAlloc (ChannelSig.CheckReady, Allocating (0, Inf.Ctrl.alloc_sizes s1, None), Inf.Ctrl.cu_alloc s1)).
      { unfold Inf.Ctrl.init_alloc_proto in Hproto. exact Hproto. }
      assert (Hsizes0 : Inf.Ctrl.alloc_sizes s1 = nil ++ Inf.Ctrl.alloc_sizes s1)
        by (rewrite app_nil_l; reflexivity).
      destruct (AL.alloc_loop_to_reduce (Inf.Ctrl.alloc_sizes s1) s1 0 nil (Inf.Ctrl.cu_alloc s1) None
                 Hwc_orig Hctl_s1 Hproto' Hsizes0 (eq_refl 0) Hchain)
        as [n [Hn [Hctl1 [Hstay [Hwc2 [Hred2 [Hproc2 Hpfb]]]]]]].
      assert (Hn' : n <= gcb_PA s + 1).
      { unfold gcb_PA.
        pose proof (Inf.alloc_loop_bound_alloc_sizes_le_worst s1) as Hworst.
        unfold s1 in Hworst, Hn.
        rewrite Halloc_eq in Hworst, Hn.
        lia. }
      exists (k + n).
      split.
      + split. lia. lia.
      + unfold at_Reduce.
        split.
        * rewrite <- (Hiter_gen n). exact Hwc2.
        * split.
          -- rewrite <- (Hiter_gen n). exact Hctl1.
          -- split.
             ++ rewrite <- (Hiter_gen n). rewrite Hred2. exact Hred_eq.
             ++ split.
                ** rewrite <- (Hiter_gen n). rewrite Hproc2. exact Hproc_eq.
                ** rewrite <- (Hiter_gen n).
                   apply Nat.le_trans with (Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s1) (Some (0, 0))).
                   *** exact Hpfb.
                   *** unfold s1. rewrite Halloc_eq. apply Nat.le_refl.
    - (* Suffix entry: [Allocating (length prefix, rem, first)] in [CheckReady]. *)
      destruct Hright as [ast0 Hright].
      destruct Hright as [prefix Hright].
      destruct Hright as [rem Hright].
      destruct Hright as [first Hright].
      destruct Hright as [Hproto_r Hright].
      destruct Hright as [Haux_r Hright].
      destruct Hright as [Hphase_r Hright].
      destruct Hright as [Hsizes_r Hchain_r].
      destruct ast0 as [[ph rq] snap]. cbn in Haux_r, Hphase_r. subst ph rq.
      destruct (AL.alloc_loop_to_reduce rem s1 (length prefix) prefix snap first
                 Hwc_orig Hctl_s1 Hproto_r Hsizes_r (eq_refl (length prefix)) Hchain_r)
        as [n [Hn [Hctl1 [Hstay [Hwc2 [Hred2 [Hproc2 Hpfb]]]]]]].
      assert (Hn' : n <= gcb_PA s + 1).
      { unfold gcb_PA.
        assert (Hlen_rem : length rem <= Rhs.max_agents).
        { assert (Hlen2 : length (Inf.Core.Ctrl.alloc_sizes s1) <= Rhs.max_agents)
            by exact (Inf.alloc_sizes_length_le_max s1).
          unfold s1 in Hlen2.
          rewrite Hsizes_r in Hlen2. rewrite app_length in Hlen2. lia. }
        pose proof (Inf.alloc_loop_bound_le_worst_of_length (Inf.Ctrl.cu_alloc s1) rem Hlen_rem) as Hworst.
        unfold s1 in Hworst, Hn.
        rewrite Halloc_eq in Hworst, Hn.
        lia. }
      exists (k + n).
      split.
      + split. lia. lia.
      + unfold at_Reduce.
        split.
        * rewrite <- (Hiter_gen n). exact Hwc2.
        * split.
          -- rewrite <- (Hiter_gen n). exact Hctl1.
          -- split.
             ++ rewrite <- (Hiter_gen n). rewrite Hred2. exact Hred_eq.
             ++ split.
                ** rewrite <- (Hiter_gen n). rewrite Hproc2. exact Hproc_eq.
                ** rewrite <- (Hiter_gen n).
                   apply Nat.le_trans with (Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s1) (Some (0, 0))).
                   *** exact Hpfb.
                   *** unfold s1. rewrite Halloc_eq. apply Nat.le_refl.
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
      <= Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s) (Some (0, 0))).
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
      <= Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s) (Some (0, 0))).
    { exact Halloc_eq. }
    assert (Hn' : n <= Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s) (Some (0, 0)) + 3).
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
      <= Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s) (Some (0, 0))).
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
    pose proof (Inf.alloc_entry_outs s1 q Hqpos Hprep Hqalloc1) as Hentry.
    destruct Hentry as [l [Houtq _]].
    apply (I.loader_out_sticky_iter s1 q n Hqle).
    intro Heq.
    rewrite Houtq in Heq.
    inversion Heq.
  Qed.

  Lemma unit_progress_sig (s : Inf.t)
      (Hrhs_total : forall lhs, exists info, Rhs.rhs_map lhs = Some info)
      (Hppair : forall j, Loader.out (iter Loader.step j (Inf.Ctrl.cu_load s)) <> None ->
                 exists pa1 pa2, Loader.out (iter Loader.step j (Inf.Ctrl.cu_load s))
                                   = Some (PPair ctx.A ctx.P pa1 pa2)) :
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
    destruct (link_prepare_alloc s Hrhs_total Hppair j2 HatPrep) as [j3 [[Hj2_j3 Hj3] HatAlloc]].
    destruct (link_alloc_reduce s j3 HatAlloc) as [j4 [[Hj3_j4 Hj4] HatReduce]].
    destruct (link_reduce_apply s j4 HatReduce) as [j5 [[Hj4_j5 Hj5] HatApply]].
    destruct (link_apply_free1 s j5 HatApply) as [j6 [[Hj5_j6 Hj6] HatFree1]].
    destruct (link_free1_free2 s j6 HatFree1) as [j7 [[Hj6_j7 Hj7] HatFree2]].
    destruct (link_free2_save s j7 HatFree2) as [j8 [[Hj7_j8 Hj8] HatSave]].
    destruct (link_save_idle s j8 HatSave) as [j9 [[Hj8_j9 Hj9] HatIdle]].
    assert (Hj9_ge1 : 1 <= j9). { lia. }
    assert (Hbound : j9 <= 0 + Inf.Core.global_cycle_bound s).
    { unfold Inf.Core.global_cycle_bound, gcb_PG, gcb_Loader, gcb_Rhs, gcb_PA, gcb_Reducer, gcb_Processor, gcb_PF.
      cbn.
      unfold gcb_PG, gcb_Loader, gcb_Rhs, gcb_PA, gcb_Reducer, gcb_Processor, gcb_PF in Hj2, Hj3, Hj4, Hj5, Hj6, Hj7, Hj8.
      cbn in Hj2, Hj3, Hj4, Hj5, Hj6, Hj7, Hj8.
      pose proof (Inf.pf_cycle_bound_alloc_chain_eq (Inf.Ctrl.cu_alloc s)
                    (Inf.Ctrl.alloc_sizes s)) as Hpfeq.
      change (Inf.Core.alloc_worst_bound (Inf.Core.Ctrl.cu_alloc s))
        with (Inf.alloc_worst_bound (Inf.Ctrl.cu_alloc s)).
      change (Inf.Core.Ctrl.PF.Rp.cycle_bound
                (Inf.Core.alloc_chain (Inf.Core.Ctrl.cu_alloc s) (Inf.Core.Ctrl.alloc_sizes s)) (Some (0, 0)))
        with (Inf.Ctrl.PF.Rp.cycle_bound
                (Inf.alloc_chain (Inf.Ctrl.cu_alloc s) (Inf.Ctrl.alloc_sizes s)) (Some (0, 0))).
      lia. }
    (* Truncate the chain's terminal [CtlIdle] at [j9] to its first
       return from [sig_state s 1], then prepend the [CtlIdle -> CtlGet]
       step. *)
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
    { rewrite Hterm_eq. unfold at_Idle in HatIdle. exact HatIdle. }
    assert (Hj9_gt1 : 1 < j9).
    { destruct (Nat.eq_dec j9 1) as [Hj9_1 | Hne].
      - subst j9. cbn in Hidle_term.
        change (Inf.step s) with (sig_state s 1) in Hidle_term.
        rewrite Hctl_get in Hidle_term. discriminate Hidle_term.
      - lia. }
    assert (Hnonidle1 : Inf.Ctrl.cu_ctl (sig_state s 1) <> CtlIdle).
    { intro Hbad. rewrite Hctl_get in Hbad. discriminate Hbad. }
    assert (Hpos : 0 < j9 - 1). { lia. }
    pose proof (H.first_idle_completed (sig_state s 1) (j9 - 1) Hnonidle1 Hpos Hidle_term) as [n [Hn_le Hcomp_n]].
    assert (Hidle_n : Inf.Ctrl.cu_ctl (iter Inf.step n (sig_state s 1)) = CtlIdle).
    { exact (H.completed_reduction_idle _ _ Hcomp_n). }
    pose proof (terminal_loader_populated (sig_state s 1) n Hctl_get Hidle_n) as Hpop.
    assert (Hiter_n : iter Inf.step (1 + n) s = iter Inf.step n (sig_state s 1)).
    { rewrite (sig_state_iter s 1).
      rewrite (iter_add _ Inf.step 1 n s). reflexivity. }
    assert (Hstep_nonidle : Inf.Ctrl.cu_ctl (Inf.step s) <> CtlIdle).
    { change (Inf.step s) with (iter Inf.step 1 s).
      rewrite <- (sig_state_iter s 1). exact Hnonidle1. }
    assert (Hloadout : Loader.out (Inf.Ctrl.cu_load s) = None).
    { unfold Inf.Core.well_configured in Hwc. rewrite Hctl in Hwc. cbn in Hwc.
      destruct Hwc as [_ [Hloadout _]]. exact Hloadout. }
    (* s <> iter step (1+n) s: the loader distinguishes the two [CtlIdle]
       endpoints (out = None at the entry, populated at the terminal). *)
    assert (Hneq : s <> iter Inf.step (1 + n) s).
    { intro Heq.
      assert (Hout_term : Loader.out (Inf.Ctrl.cu_load (iter Inf.step (1 + n) s)) <> None).
      { rewrite Hiter_n. exact Hpop. }
      assert (Hload_eq : Inf.Ctrl.cu_load s = Inf.Ctrl.cu_load (iter Inf.step (1 + n) s)).
      { rewrite <- Heq. reflexivity. }
      assert (Hout_same : Loader.out (Inf.Ctrl.cu_load s) = Loader.out (Inf.Ctrl.cu_load (iter Inf.step (1 + n) s))).
      { rewrite Hload_eq. reflexivity. }
      rewrite Hloadout in Hout_same.
      exact (Hout_term (eq_sym Hout_same)). }
    exists (1 + n).
    split.
    - split; lia.
    - rewrite (sig_state_iter s (1 + n)).
      exact (H.completed_reduction_cons s n Hstep_nonidle Hcomp_n Hneq).
  Qed.

End MakeCUGlobal.
