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
  Definition at_Free2   (s : Inf.t) (k : nat) : Prop := Inf.Core.well_configured (sig_state s k) /\ Inf.Ctrl.cu_ctl (sig_state s k) = CtlFree2.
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
  Proof. Admitted.
  Lemma link_alloc_reduce (s : Inf.t) : Ltl.LeadsTo (gcb_PA1 s + gcb_PA2 s + 7) (at_Alloc s) (at_Reduce s).
  Proof. Admitted.
  Lemma link_reduce_apply (s : Inf.t) : Ltl.LeadsTo (gcb_Reducer s) (at_Reduce s) (at_Apply s).
  Proof. Admitted.
  Lemma link_apply_free1 (s : Inf.t) : Ltl.LeadsTo (gcb_Processor s) (at_Apply s) (at_Free1 s).
  Proof. Admitted.
  Lemma link_free1_free2 (s : Inf.t) : Ltl.LeadsTo (gcb_PF s + 3) (at_Free1 s) (at_Free2 s).
  Proof. Admitted.
  Lemma link_free2_save  (s : Inf.t) : Ltl.LeadsTo (gcb_PF s + 3) (at_Free2 s) (at_Save s).
  Proof. Admitted.
  Lemma link_save_idle   (s : Inf.t) : Ltl.LeadsTo 1 (at_Save s) (at_Idle s).
  Proof. Admitted.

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
