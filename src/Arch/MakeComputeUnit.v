(**
 * MakeComputeUnit — the composition functor.
 *
 * This module defines the **role adapters** — [ResponderSig] adapters (one per
 * 2-port part × driven port: the driven port is exposed, the other port is
 * held idle) and [RequesterSig] adapters (one per requesting part) — and the
 * **protocol instantiations** ([ProtoGet] / [ProtoAlloc] / [ProtoSave] /
 * [ProtoFree]) that wire them into the [Protocol] machinery.
 *
 * **The [resp_valid] choice (D1).** Each [ResponderSig] adapter's
 * [resp_valid] / [correct] take a **snapshot** argument [s0] — the part's
 * state at the **start of the transaction**. On the held-request trajectory
 * from [s0], the response is the pure core's result applied to [s0]. This is
 * provable from [corr_*] + [stable_*] (D1) and is useful in the guardrail
 * proof: [pcorrect] applied to this adapter gives [resp = snd (pure_core s0
 * r)] — exactly the relation the guardrail proof needs. The snapshot is
 * carried in the **joint state** of the protocol (the per-transaction values
 * live there, not in the adapter), so the adapter itself is a plain functor
 * over the part.
 *
 * **The [RequesterSig] adapters.** The auxiliary state [t] tracks the
 * requester's protocol phase (which request is outstanding, what has been
 * received); it does **not** wrap the part's machine state — the part state is
 * carried externally (by the controller / composite machine). [step] is the
 * identity on [t]; [consume] transitions the auxiliary state on the response
 * and exposes the result through a **window** (an extra [Definition] outside
 * the [RequesterSig] interface). The per-transaction inputs the [req] needs
 * (the requested size [n] for the alloc requester, the boundary pair for the
 * save requester, the [(base, size)] for the free requester) are carried in
 * the auxiliary state (D1 / D2: they are not part states, so carrying them in
 * the aux state does not violate D2).
 *
 * **The protocols.** All four ([ProtoGet] / [ProtoAlloc] / [ProtoSave] /
 * [ProtoFree]) are **generalized** (D1): the per-transaction values (the
 * part-state snapshots at transaction start) live in the joint state, and
 * [pstep] takes the **live** responder state as a separate argument (D2);
 * each [pprogress] / [pcorrect] is re-derived for the generalized functor.
 *
 * **Layering.** [MakeComputeUnit] sits in the [Arch] layer, above the part
 * Sigs it is parameterized by. It [Require Import]s the part Sigs +
 * [Protocol] + [Util] + Rocq Stdlib. Arch→Arch, a valid downward dependency.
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
     **Plain module (not a [ComputeUnitSig] implementation).** The core-three
     unit laws are the guardrail: [inv_preservation] is proved here (S7);
     [unit_progress] and [one_step_soundness] are deferred to the follow-up
     task (they require [step] to actually drive the parts, which is a
     placeholder). A [ComputeUnitSig] implementation packaging all three laws
     is built in the follow-up task. This functor defines only the composite
     machine (the laws' subject matter), so the deferred laws are not declared
     here (avoiding unchecked placeholders).
     **Placeholders.** [init] and [completed_reduction] are placeholders
     deferred to the follow-up task; [global_cycle_bound] is a placeholder
     constant (S8); [rep_inv] is the well-formedness condition (S7). See their
     individual comments. *)
 Module MakeComputeUnit
     (clk : ClockCfg)
     (ctx : ComputeUnitContext)
     (alloc_cfg : RegionCfg) (Alloc : AllocatorSig clk alloc_cfg)
     (ap_alloc_cfg : RegionCfg) (ApAlloc : AllocatorSig clk ap_alloc_cfg)
     (ap_mem_cfg : MemCfg) (ApMem : MemSig clk ap_mem_cfg)
     (Stor : ActivePairsStorageSig clk ap_alloc_cfg ApAlloc ap_mem_cfg ApMem)
     (loader_cfg : LoaderParams ctx) (Rd : MemoryReaderSig ctx loader_cfg)
     (Loader : LoaderSig clk ctx loader_cfg Rd)
     (reducer_cfg : ReducerParams ctx) (Reducer : ReducerSig clk ctx reducer_cfg)
     (proc_cfg : ProcessorParams ctx) (Wr : MemoryWriterSig ctx proc_cfg)
     (Processor : ReductionResultProcessorSig clk ctx proc_cfg Wr
                  ap_alloc_cfg ApAlloc ap_mem_cfg ApMem Stor)
     (agent_size : AgentSizeSig) (agent_tag : AgentTag agent_size).
   Module Inf := Infra.MakeInfra clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc ap_mem_cfg ApMem Stor loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr Processor agent_size agent_tag.


   (** Local aliases for the core type/predicate names + generic iteration helpers (issue #71). **)
   Definition t := Inf.t.
   Definition init : t := Inf.init.
   Definition status (s : t) : cu_status := Inf.Core.status s.
   Definition well_configured (s : t) : Prop := Inf.Core.well_configured s.
   Definition has_reducible_pair (s : t) : Prop := Inf.Core.has_reducible_pair s.
   Definition completed_reduction (s s' : t) : Prop := Inf.Core.completed_reduction s s'.
   Definition global_cycle_bound (s : t) : nat := Inf.Core.global_cycle_bound s.
   Definition rep_inv (s : t) (N : Net ctx.A) : Prop := Inf.Core.rep_inv s N.
   Definition iter_S := Inf.iter_S.
   Definition iter_comm := Inf.iter_comm.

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
  Definition phase_next (p : ctl_phase) : ctl_phase :=
    match p with
    | CtlIdle => CtlGet
    | CtlGet => CtlPrepare
    | CtlPrepare => CtlAlloc
    | CtlAlloc => CtlReduce
    | CtlReduce => CtlApply
    | CtlApply => CtlFree1
    | CtlFree1 => CtlFree2
    | CtlFree2 => CtlSave
    | CtlSave => CtlIdle
    end.


  (** [ctl_forward]: one [step] advances the controller phase to the **same**
      or the **next** phase in the cyclic order. The controller FSM is
      forward-only: [ctl_next_phase] maps each phase to itself (the
      completion condition is not met) or to its successor (the completion
      condition is met), and [cu_drive] preserves the phase. *)
  Lemma ctl_forward (s : t) :
    Inf.Ctrl.cu_ctl (Inf.step s) = Inf.Ctrl.cu_ctl s \/
    Inf.Ctrl.cu_ctl (Inf.step s) = phase_next (Inf.Ctrl.cu_ctl s).
  Proof.
    rewrite (Inf.step_ctl s).
    unfold Inf.Ctrl.ctl_next_phase.
    destruct (Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive s)) eqn:Hctl.
    - destruct (Inf.Ctrl.ctl_has_reducible_pair (Inf.Ctrl.cu_drive s)) eqn:Hh.
      + right. cbn.
        assert (Hs : Inf.Ctrl.cu_ctl s = CtlIdle).
        { rewrite <- (Inf.cu_drive_preserves_ctl s). exact Hctl. }
        rewrite Hs. cbn. reflexivity.
      + left. cbn.
        assert (Hs : Inf.Ctrl.cu_ctl s = CtlIdle).
        { rewrite <- (Inf.cu_drive_preserves_ctl s). exact Hctl. }
        rewrite Hs. cbn. reflexivity.
    - destruct (Inf.Ctrl.ctl_get_done (Inf.Ctrl.cu_drive s)) eqn:Hh.
      + right. cbn.
        assert (Hs : Inf.Ctrl.cu_ctl s = CtlGet).
        { rewrite <- (Inf.cu_drive_preserves_ctl s). exact Hctl. }
        rewrite Hs. cbn. reflexivity.
      + left. cbn.
        assert (Hs : Inf.Ctrl.cu_ctl s = CtlGet).
        { rewrite <- (Inf.cu_drive_preserves_ctl s). exact Hctl. }
        rewrite Hs. cbn. reflexivity.
    - destruct (Inf.Ctrl.ctl_prepare_done (Inf.Ctrl.cu_drive s)) eqn:Hh.
      + right. cbn.
        assert (Hs : Inf.Ctrl.cu_ctl s = CtlPrepare).
        { rewrite <- (Inf.cu_drive_preserves_ctl s). exact Hctl. }
        rewrite Hs. cbn. reflexivity.
      + left. cbn.
        assert (Hs : Inf.Ctrl.cu_ctl s = CtlPrepare).
        { rewrite <- (Inf.cu_drive_preserves_ctl s). exact Hctl. }
        rewrite Hs. cbn. reflexivity.
    - destruct (Inf.Ctrl.ctl_alloc_done (Inf.Ctrl.cu_drive s)) eqn:Hh.
      + right. cbn.
        assert (Hs : Inf.Ctrl.cu_ctl s = CtlAlloc).
        { rewrite <- (Inf.cu_drive_preserves_ctl s). exact Hctl. }
        rewrite Hs. cbn. reflexivity.
      + left. cbn.
        assert (Hs : Inf.Ctrl.cu_ctl s = CtlAlloc).
        { rewrite <- (Inf.cu_drive_preserves_ctl s). exact Hctl. }
        rewrite Hs. cbn. reflexivity.
    - destruct (Inf.Ctrl.ctl_reduce_done (Inf.Ctrl.cu_drive s)) eqn:Hh.
      + right. cbn.
        assert (Hs : Inf.Ctrl.cu_ctl s = CtlReduce).
        { rewrite <- (Inf.cu_drive_preserves_ctl s). exact Hctl. }
        rewrite Hs. cbn. reflexivity.
      + left. cbn.
        assert (Hs : Inf.Ctrl.cu_ctl s = CtlReduce).
        { rewrite <- (Inf.cu_drive_preserves_ctl s). exact Hctl. }
        rewrite Hs. cbn. reflexivity.
    - destruct (Inf.Ctrl.ctl_apply_done (Inf.Ctrl.cu_drive s)) eqn:Hh.
      + right. cbn.
        assert (Hs : Inf.Ctrl.cu_ctl s = CtlApply).
        { rewrite <- (Inf.cu_drive_preserves_ctl s). exact Hctl. }
        rewrite Hs. cbn. reflexivity.
      + left. cbn.
        assert (Hs : Inf.Ctrl.cu_ctl s = CtlApply).
        { rewrite <- (Inf.cu_drive_preserves_ctl s). exact Hctl. }
        rewrite Hs. cbn. reflexivity.
    - destruct (Inf.Ctrl.ctl_free1_done (Inf.Ctrl.cu_drive s)) eqn:Hh.
      + right. cbn.
        assert (Hs : Inf.Ctrl.cu_ctl s = CtlFree1).
        { rewrite <- (Inf.cu_drive_preserves_ctl s). exact Hctl. }
        rewrite Hs. cbn. reflexivity.
      + left. cbn.
        assert (Hs : Inf.Ctrl.cu_ctl s = CtlFree1).
        { rewrite <- (Inf.cu_drive_preserves_ctl s). exact Hctl. }
        rewrite Hs. cbn. reflexivity.
    - destruct (Inf.Ctrl.ctl_free2_done (Inf.Ctrl.cu_drive s)) eqn:Hh.
      + right. cbn.
        assert (Hs : Inf.Ctrl.cu_ctl s = CtlFree2).
        { rewrite <- (Inf.cu_drive_preserves_ctl s). exact Hctl. }
        rewrite Hs. cbn. reflexivity.
      + left. cbn.
        assert (Hs : Inf.Ctrl.cu_ctl s = CtlFree2).
        { rewrite <- (Inf.cu_drive_preserves_ctl s). exact Hctl. }
        rewrite Hs. cbn. reflexivity.
    - right. cbn.
      assert (Hs : Inf.Ctrl.cu_ctl s = CtlSave).
      { rewrite <- (Inf.cu_drive_preserves_ctl s). exact Hctl. }
      rewrite Hs. cbn. reflexivity.
  Qed.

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
  Lemma ctl_alloc12_range (s : t) (n : nat) :
    Inf.Ctrl.cu_ctl s = CtlAlloc ->
    (forall k, k <= n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) <> CtlReduce) ->
    forall k, k <= n ->
      Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlAlloc \/
      Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlAlloc.
  Proof.
    induction n as [| n IH].
    - (* n = 0: k = 0, so cu_ctl (iter step 0 s) = cu_ctl s = CtlAlloc. *)
      intros H1 H2 k Hk.
      assert (Heq : k = 0). { lia. }
      subst k.
      cbn.
      left. exact H1.
    - (* n = S n *)
      intros H1 H2 k Hk.
      (* Hk : k <= S n *)
      (* H2 restricted to the window [j <= n]. *)
      assert (H2n : forall j, j <= n -> Inf.Ctrl.cu_ctl (iter Inf.step j s) <> CtlReduce).
      { intros j Hj. apply H2. lia. }
      assert (Hnn : n <= n). { lia. }
      assert (Hcase : k <= n \/ k = S n). { lia. }
      destruct Hcase as [Hkn|Hkeq].
      + (* k <= n: apply IH *)
        exact (IH H1 H2n k Hkn).
      + (* k = S n *)
        subst k.
        rewrite (iter_S _ Inf.step n s).
        rewrite (iter_comm _ Inf.step n s).
        (* goal: cu_ctl (step (iter step n s)) = CtlAlloc \/ CtlAlloc *)
        destruct (ctl_forward (iter Inf.step n s)) as [Hstay|Hadv].
        * (* stay: cu_ctl (step (iter step n s)) = cu_ctl (iter step n s) *)
          rewrite Hstay.
          exact (IH H1 H2n n Hnn).
        * (* advance: = phase_next (cu_ctl (iter step n s)) *)
          rewrite Hadv.
          destruct (IH H1 H2n n Hnn) as [Ha|Hb];
            [ (* cu_ctl (iter step n s) = CtlAlloc: next is CtlReduce *)
              exfalso;
              apply (H2 (S n));
              [ lia
              | rewrite (iter_S _ Inf.step n s);
                rewrite (iter_comm _ Inf.step n s);
                rewrite Hadv;
                rewrite Ha;
                cbn;
                reflexivity ]
            | (* = CtlAlloc: next is CtlReduce *)
              exfalso;
              apply (H2 (S n));
              [ lia
              | rewrite (iter_S _ Inf.step n s);
                rewrite (iter_comm _ Inf.step n s);
                rewrite Hadv;
                rewrite Hb;
                cbn;
                reflexivity ] ].
  Qed.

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

  Lemma unit_progress_CtlSave (s : t) :
    well_configured s ->
    Inf.Ctrl.cu_ctl s = CtlSave ->
    exists n, n <= global_cycle_bound s /\
              completed_reduction s (iter Inf.step n s).
  Proof.
    intros Hwc Hctl.
    exists 1.
    split.
    - (* 1 <= global_cycle_bound s (the bound is >= 19). *)
      unfold global_cycle_bound, Inf.Core.global_cycle_bound.
      lia.
    - (* completed_reduction s (iter step 1 s). *)
      unfold completed_reduction, Inf.Core.completed_reduction.
      split.
      + (* cu_ctl (iter step 1 s) = CtlIdle. *)
        cbn.
        exact (Inf.save_progress s Hctl).
      + (* s <> iter step 1 s. *)
        intro Heq.
        cbn in Heq.
        assert (Hctl_s : Inf.Ctrl.cu_ctl s = Inf.Ctrl.cu_ctl (Inf.step s)).
        { f_equal. exact Heq. }
        rewrite Hctl in Hctl_s.
        rewrite (Inf.save_progress s Hctl) in Hctl_s.
        discriminate Hctl_s.
  Qed.

  (** [unit_progress_CtlFree2]: from [CtlFree2], the machine reaches [CtlIdle]
      (one completed reduction) within [global_cycle_bound s] cycles. Chains
      [free2_progress] (to [CtlSave]) + [save_progress] (to [CtlIdle]). *)
  Lemma unit_progress_CtlFree2 (s : t) :
    well_configured s ->
    Inf.Ctrl.cu_ctl s = CtlFree2 ->
    exists n, n <= global_cycle_bound s /\
              completed_reduction s (iter Inf.step n s).
  Proof.
    intros Hwc Hctl.
    (* Keep a copy of Hwc for free2_progress (which expects well_configured s). *)
    assert (Hwc_orig : well_configured s).
    { exact Hwc. }
    (* Extract the existential from well_configured (CtlFree2 case: 3 conjuncts). *)
    unfold well_configured, Inf.Core.well_configured in Hwc.
    rewrite Hctl in Hwc.
    cbn in Hwc.
    assert (Hexist : exists (frst0 : Inf.Ctrl.PF.state) (p : nat * nat),
      Inf.Ctrl.cu_proto s = Inf.Ctrl.PLFree frst0 /\
      snd (fst frst0) = FreePending2 p /\
      fst (fst frst0) = Inf.Ctrl.PF.CheckReady).
    { destruct Hwc as [_ [_ H3]]. exact H3. }
    destruct Hexist as [frst0 [p [Hproto [Haux Hphase]]]].
    (* free2_progress: CtlFree2 -> CtlSave. *)
    pose proof (Inf.free2_progress s frst0 p Hwc_orig Hctl Hproto Haux Hphase) as Hf2.
    destruct Hf2 as [n1 [Hn1 Hctl1]].
    (* save_progress: CtlSave -> CtlIdle. *)
    set (s1 := iter Inf.step n1 s).
    assert (Hctl_s1 : Inf.Ctrl.cu_ctl s1 = CtlSave).
    { exact Hctl1. }
    assert (Hsave : Inf.Ctrl.cu_ctl (Inf.step s1) = CtlIdle).
    { exact (Inf.save_progress s1 Hctl_s1). }
    (* n = n1 + 1. *)
    exists (n1 + 1).
    split.
    - (* n1 + 1 <= global_cycle_bound s. *)
      unfold global_cycle_bound, Inf.Core.global_cycle_bound.
      cbn.
      set (A0 := Inf.Ctrl.cu_alloc s).
      set (A1 := fst (Alloc.alloc A0 1)).
      set (A2 := fst (Alloc.alloc A1 1)).
      (* Shrink the goal: bind each CB term to a short name so the
          arithmetic solver constructs a small witness. *)
      set (CBg := Inf.Ctrl.PG.Rp.cycle_bound (Inf.Ctrl.PG.Rp.step (Inf.Ctrl.cu_stor s) None) (Some tt)).
      set (CBp := Loader.cycle_bound (Inf.Ctrl.cu_load s)).
      set (CBA1 := Inf.Ctrl.PA.Rp.cycle_bound (Inf.Ctrl.PA.Rp.step A0 None) (Some 1)).
      set (CBA2 := Inf.Ctrl.PA.Rp.cycle_bound A1 (Some 1)).
      set (CBr := Reducer.cycle_bound (Inf.Ctrl.cu_red s)).
      set (CBa := Processor.cycle_bound (Inf.Ctrl.cu_proc s)).
      set (X := Inf.Ctrl.PF.Rp.cycle_bound A2 (Some (0, 0))).
      (* Goal is now: n1 + 1 <= 19 + CBg + CBp + CBA1 + CBA2 + CBr + CBa + X + X. *)
      (* cycle_bound_step_mono: stepping does not increase the free cycle_bound. *)
      assert (Hstep_mono :
        Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.PF.Rp.step A0 None) (Some (0, 0))
        <= Inf.Ctrl.PF.Rp.cycle_bound A0 (Some (0, 0))).
      { exact (Alloc.cycle_bound_step_mono A0 None None None (Some (0, 0))). }
      (* cycle_bound_alloc_free_mono (twice): allocating does not decrease
          the free cycle_bound. *)
      assert (Halloc_mono1 :
        Inf.Ctrl.PF.Rp.cycle_bound A0 (Some (0, 0))
        <= Inf.Ctrl.PF.Rp.cycle_bound A1 (Some (0, 0))).
      { exact (Alloc.cycle_bound_alloc_free_mono A0 1 (0, 0)). }
      assert (Halloc_mono2 :
        Inf.Ctrl.PF.Rp.cycle_bound A1 (Some (0, 0))
        <= Inf.Ctrl.PF.Rp.cycle_bound A2 (Some (0, 0))).
      { exact (Alloc.cycle_bound_alloc_free_mono A1 1 (0, 0)). }
      (* Chain: step_mono + alloc_mono1 + alloc_mono2. *)
      assert (Hchain :
        Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.PF.Rp.step A0 None) (Some (0, 0))
        <= Inf.Ctrl.PF.Rp.cycle_bound A2 (Some (0, 0))).
      { apply Nat.le_trans with (Inf.Ctrl.PF.Rp.cycle_bound A0 (Some (0, 0))).
        exact Hstep_mono.
        apply Nat.le_trans with (Inf.Ctrl.PF.Rp.cycle_bound A1 (Some (0, 0))).
        exact Halloc_mono1.
        exact Halloc_mono2. }
      (* Rewrite Hn1 to use A0 (so lia can connect it to Hchain). *)
      change (Inf.Ctrl.cu_alloc s) with A0 in Hn1.
      (* n1 + 1 <= X + 4, from Hn1 (n1 <= T + 3) and Hchain (T <= X). *)
      assert (Hn1b : n1 + 1 <= X + 4).
      { lia. }
      (* X + 4 <= 19 + CBg + CBp + CBA1 + CBA2 + CBr + CBa + X + X:
          all CB terms and X are nat (>= 0) and 4 <= 19. *)
      apply Nat.le_trans with (X + 4).
      exact Hn1b.
      lia.
    - (* completed_reduction s (iter step (n1 + 1) s). *)
      unfold completed_reduction, Inf.Core.completed_reduction.
      (* iter step (n1 + 1) s = step (iter step n1 s) = step s1.
          (Cannot [revert s]: s is used in Hwc. Use iter_S + iter_comm.) *)
      assert (Hiter : iter Inf.step (n1 + 1) s = Inf.step (iter Inf.step n1 s)).
      { assert (iter_S : forall (A : Type) (f : A -> A) (n' : nat) (a : A),
          iter f (S n') a = iter f n' (f a)).
        { intros. reflexivity. }
        assert (iter_comm : forall (A : Type) (g : A -> A) (k : nat) (a : A),
          iter g k (g a) = g (iter g k a)).
        { intros A g k a.
          revert a. induction k; intros a; cbn; auto. }
        assert (Hadd : n1 + 1 = S n1).
        { lia. }
        rewrite Hadd.
        rewrite (iter_S _ Inf.step n1 s).
        rewrite (iter_comm _ Inf.step n1 s).
        reflexivity. }
      split.
      + (* cu_ctl (iter step (n1 + 1) s) = CtlIdle. *)
        rewrite Hiter.
        exact Hsave.
      + (* s <> iter step (n1 + 1) s. *)
        intro Heq.
        assert (Hctl_eq : Inf.Ctrl.cu_ctl s = Inf.Ctrl.cu_ctl (iter Inf.step (n1 + 1) s)).
        { f_equal. exact Heq. }
        rewrite Hctl in Hctl_eq.
        rewrite Hiter in Hctl_eq.
        (* Bridge the [set] variable: step (iter step n1 s) = step s1. *)
        change (Inf.step (iter Inf.step n1 s)) with (Inf.step s1) in Hctl_eq.
        rewrite Hsave in Hctl_eq.
        discriminate Hctl_eq.
  Qed.

 


  (** [apply_alloc_invariant]: [cu_alloc] is preserved by [iter step n]
      throughout the [CtlApply] phase (including the transition step to
      [CtlFree1]). Requires the stay property: the controller is [CtlApply]
      for all k < n. *)
  Lemma apply_alloc_invariant (s : t) (n : nat) :
    Inf.Ctrl.cu_ctl s = CtlApply ->
    (forall k, k <= n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlApply) ->
    Inf.Ctrl.cu_alloc (iter Inf.step n s) = Inf.Ctrl.cu_alloc s.
  Proof.
    generalize s as s0.
    induction n as [| n' IH].
    - intros s0 Hctl Hstay. cbn. reflexivity.
    - intros s0 Hctl Hstay.
      (* n = S n'. *)
      simpl.
      (* Goal: cu_alloc (iter step n' (step s0)) = cu_alloc s0 *)
      (* Apply IH to step s0. *)
      assert (Hctl_step : Inf.Ctrl.cu_ctl (Inf.step s0) = CtlApply).
      { cbn in Hstay.
        assert (H1 : 1 <= S n'). { lia. }
        exact (Hstay 1 H1). }
      assert (Hstay_step : forall k, k <= n' ->
        Inf.Ctrl.cu_ctl (iter Inf.step k (Inf.step s0)) = CtlApply).
      { intros k Hk.
        assert (Hk' : k + 1 <= S n'). { lia. }
        pose proof (Hstay (k + 1) Hk') as Hk''.
        assert (Hadd : k + 1 = S k). { lia. }
        rewrite Hadd in Hk''.
        cbn in Hk''.
        exact Hk''. }
      pose proof (IH (Inf.step s0) Hctl_step Hstay_step) as Halloc_step.
      (* Halloc_step : cu_alloc (iter step n' (step s0)) = cu_alloc (step s0). *)
      assert (Halloc_one : Inf.Ctrl.cu_alloc (Inf.step s0) = Inf.Ctrl.cu_alloc s0).
      { exact (Inf.step_preserves_alloc_in_apply s0 Hctl). }
      rewrite Halloc_step.
      rewrite Halloc_one.
      reflexivity.
  Qed.

  (** [apply_alloc_invariant_lt]: [cu_alloc] is preserved by [iter step n]
      when the controller is [CtlApply] for all k < n (strict). This is the
      variant needed when the phase transitions at step n (e.g. CtlApply ->
      CtlFree1). *)
  Lemma apply_alloc_invariant_lt (s : t) (n : nat) :
    Inf.Ctrl.cu_ctl s = CtlApply ->
    (forall k, k < n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlApply) ->
    Inf.Ctrl.cu_alloc (iter Inf.step n s) = Inf.Ctrl.cu_alloc s.
  Proof.
    intros Hctl Hstay.
    induction n as [| n' IH].
    - cbn. reflexivity.
    - (* n = S n'. *)
      assert (Hstay' : forall k, k < n' ->
        Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlApply).
      { intros k Hk.
        apply Hstay. lia. }
      pose proof (IH Hstay') as Halloc'.
      (* Halloc' : cu_alloc (iter step n' s) = cu_alloc s. *)
      assert (Hctln' : Inf.Ctrl.cu_ctl (iter Inf.step n' s) = CtlApply).
      { apply Hstay. lia. }
      assert (Hone : Inf.Ctrl.cu_alloc (Inf.step (iter Inf.step n' s)) =
                   Inf.Ctrl.cu_alloc (iter Inf.step n' s)).
      { exact (Inf.step_preserves_alloc_in_apply (iter Inf.step n' s) Hctln'). }
      (* iter step (S n') s = step (iter step n' s) by iter_S + iter_comm. *)
      assert (Hiter_S : iter Inf.step (S n') s = Inf.step (iter Inf.step n' s)).
      { assert (iter_S : forall (A : Type) (f : A -> A) (n' : nat) (a : A),
          iter f (S n') a = iter f n' (f a)).
        { intros. reflexivity. }
        assert (iter_comm : forall (A : Type) (g : A -> A) (k : nat) (a : A),
          iter g k (g a) = g (iter g k a)).
        { intros A g k a.
          revert a. induction k; intros a; cbn; auto. }
        rewrite (iter_S _ Inf.step n' s).
        rewrite (iter_comm _ Inf.step n' s).
        reflexivity. }
      rewrite Hiter_S.
      rewrite Hone.
      exact Halloc'.
  Qed.

  (** [free1_exit_alloc_eq_traj]: the allocator at the [n]-th step from a
      [CtlFree1] entry (where the controller stays in [CtlFree1] for steps
      [0..n-1]) equals the allocator in the [free_traj] trajectory at step [n].
      Bridges the [cu_step] trajectory to the [free_traj] trajectory at the
      exit point (the [CtlFree2] entry). *)
  Lemma free1_exit_alloc_eq_traj (s : t) (frst0 : Inf.Ctrl.PF.state) (n : nat) :
    Inf.Ctrl.cu_ctl s = CtlFree1 ->
    Inf.Ctrl.cu_proto s = Inf.Ctrl.PLFree frst0 ->
    (forall k, k < n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlFree1) ->
    0 < n ->
    Inf.Ctrl.cu_alloc (iter Inf.step n s) = snd (Inf.free_traj frst0 (Inf.Ctrl.cu_alloc s) n).
  Proof.
    intros Hctl Hproto Hstay Hnpos.
    assert (Hstay_le : forall k, k <= n - 1 -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlFree1).
    { intros k Hk.
      assert (Hklt : k < n). { lia. }
      exact (Hstay k Hklt). }
    pose proof (Inf.free1_bridge s frst0 (n - 1) Hctl Hproto Hstay_le) as Hbridge.
    repeat (rewrite let_pair_eq in Hbridge).
    cbn in Hbridge.
    destruct Hbridge as [Hproto_mid Halloc_mid].
    assert (Hadd : S (n - 1) = n). { lia. }
    assert (Hsn_step : iter Inf.step n s = Inf.step (iter Inf.step (n - 1) s)).
    { assert (Hlhs : iter Inf.step n s = iter Inf.step (S (n - 1)) s).
      { f_equal. symmetry. exact Hadd. }
      rewrite Hlhs.
      rewrite (iter_S _ Inf.step (n - 1) s).
      rewrite (iter_comm _ Inf.step (n - 1) s).
      reflexivity. }
    rewrite Hsn_step.
    assert (Hctl_sm : Inf.Ctrl.cu_ctl (iter Inf.step (n - 1) s) = CtlFree1).
    { exact (Hstay_le (n - 1) (le_n (n - 1))). }
    (* [cu_alloc (step st)] = [cu_alloc (cu_drive st)]: in every branch of
       [cu_step] the [cu_alloc] field is [cu_alloc (cu_drive st)]. Evaluated
       via [step_free1_eval] (robust: avoids the fragile [step]/[cu_step]
       unfold + let-zeta in this goal). *)
    assert (Halloc_step : Inf.Ctrl.cu_alloc (Inf.step (iter Inf.step (n - 1) s)) =
                         Inf.Ctrl.cu_alloc (Inf.Ctrl.cu_drive (iter Inf.step (n - 1) s))).
    { assert (Hph : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive (iter Inf.step (n - 1) s)) = CtlFree1).
      { unfold Inf.Ctrl.cu_drive.
        rewrite Hctl_sm.
        rewrite Hproto_mid.
        cbn.
        repeat (rewrite let_pair_eq).
        cbn.
        reflexivity. }
      rewrite (Inf.step_free1_eval (iter Inf.step (n - 1) s) Hph).
      destruct (Inf.Ctrl.ctl_free1_done (Inf.Ctrl.cu_drive (iter Inf.step (n - 1) s))).
      - simpl. reflexivity.
      - reflexivity. }
    rewrite Halloc_step.
    unfold Inf.Ctrl.cu_drive.
    rewrite Hctl_sm.
    rewrite Hproto_mid.
    cbn.
    repeat (rewrite let_pair_eq).
    cbn.
    rewrite Halloc_mid.
    (* Bridge via [snd (F (S (n-1)))], where [F k := free_traj frst0 (cu_alloc s) k]:
       LHS = snd (F (S (n-1))) by [free_traj_S] + [PF.Rp.step]; and
       snd (F (S (n-1))) = snd (F n) by [Hadd : S (n-1) = n]. *)
    transitivity (snd (Inf.free_traj frst0 (Inf.Ctrl.cu_alloc s) (S (n - 1)))).
    - (* LHS = snd (F (S (n-1))): expand the RHS via [free_traj_S]. *)
      rewrite (Inf.free_traj_S frst0 (Inf.Ctrl.cu_alloc s) (n - 1)).
      cbn.
      repeat (rewrite let_pair_eq).
      cbn.
      unfold Inf.Ctrl.PF.Rp.step.
      reflexivity.
    - (* snd (F (S (n-1))) = snd (F n): by [Hadd]. *)
      rewrite Hadd.
      reflexivity.
  Qed.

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
  Lemma free1_stay_until_exit (s : t) (frst0 : Inf.Ctrl.PF.state) (t : nat * nat) (n : nat) :
    Inf.Ctrl.cu_ctl s = CtlFree1 ->
    Inf.Ctrl.cu_proto s = Inf.Ctrl.PLFree frst0 ->
    fst (fst frst0) = Inf.Ctrl.PF.CheckReady ->
    Inf.pf_aux frst0 = FreePending t ->
    Alloc.in_flight_alloc (Inf.Ctrl.cu_alloc s) = false ->
    Alloc.in_flight_free (Inf.Ctrl.cu_alloc s) = false ->
    (forall k, k <= n ->
       Inf.Ctrl.PF.Rq.req (Inf.pf_aux (fst (Inf.free_traj frst0 (Inf.Ctrl.cu_alloc s) k))) = Some t) ->
    0 < n ->
    fst (fst (fst (Inf.free_traj frst0 (Inf.Ctrl.cu_alloc s) n))) = Inf.Ctrl.PF.CheckReady ->
    Inf.pf_aux (fst (Inf.free_traj frst0 (Inf.Ctrl.cu_alloc s) n)) = FreePending2 t ->
    (forall k, k < n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlFree1).
  Proof.
    intros Hctl Hproto Hph0 Haux0 Halloc0 Hfree0 Hreq Hpos Hphn Hauxn.
    (* Step 1: the aux is [FreePending] at step [n-1] (the first free ack is
       consumed at the transition [n-1 -> n]). *)
    pose proof (Inf.free_traj_fp2_checkready_first_ack t frst0 (Inf.Ctrl.cu_alloc s) n
               Hph0 Haux0 Halloc0 Hfree0 Hreq Hpos Hphn Hauxn) as Hfp.
    (* Hfp : pf_aux (fst (free_traj frst0 (cu_alloc s) (n - 1))) = FreePending t.
       [FreePending] has progress 0, hence [pf_is_pending2] is [false]. *)
    assert (Hpend_false :
           Inf.pf_is_pending2 (fst (Inf.free_traj frst0 (Inf.Ctrl.cu_alloc s) (n - 1))) = false).
    {
      unfold Inf.pf_is_pending2.
      rewrite Hfp.
      cbn.
      reflexivity.
    }
    (* Step 2: the aux is [FreePending] for every step [j <= n-1] (backward
       propagation along the trajectory). *)
    pose proof (Inf.pf_is_pending2_backward frst0 (Inf.Ctrl.cu_alloc s) (n - 1) Hpend_false)
      as Hback.
    (* Hback : forall j, j <= n - 1 ->
                pf_is_pending2 (fst (free_traj frst0 (cu_alloc s) j)) = false. *)
    (* Step 3: the machine stays in [CtlFree1] while the aux is [FreePending]. *)
    pose proof (Inf.free1_stay_when_pending s frst0 (n - 1) Hctl Hproto Hback) as Hstay.
    (* Hstay : forall j, j <= n - 1 -> cu_ctl (iter step j s) = CtlFree1.
       [j <= n - 1] is [j < n] (with [0 < n]). *)
    intros k Hk.
    apply Hstay.
    lia.
  Qed.

  (** [pstep_req_held_freepending]: one [PF.pstep] from a state whose aux is
      [FreePending FT] keeps the free request [FT] held: the resulting aux is
      either [FreePending FT] (CheckReady/Request/Wait, or Done without the ack)
      or [FreePending2 FT] (Done with the ack), both of which carry [Some FT]. *)
  Lemma pstep_req_held_freepending (frst : Inf.Ctrl.PF.state) (alloc : Alloc.t)
      (FT : nat * nat) :
    Inf.pf_aux frst = FreePending FT ->
      Inf.Ctrl.PF.Rq.req (Inf.pf_aux (fst (Inf.Ctrl.PF.pstep frst alloc))) = Some FT.
  Proof.
    intros Haux.
    destruct frst as [[ph aux] alloc0].
    cbn in Haux.
    subst aux.
    destruct FT as [b0 sz0].
    destruct ph.
    - (* CheckReady: aux_next = Rq.step (FreePending (b0, sz0)) = FreePending (b0, sz0). *)
      cbn.
      repeat (rewrite let_pair_eq).
      cbn.
      reflexivity.
    - (* Request: aux_next = Rq.step (FreePending (b0, sz0)) = FreePending (b0, sz0). *)
      cbn.
      repeat (rewrite let_pair_eq).
      cbn.
      reflexivity.
    - (* Wait: aux_next = Rq.step (FreePending (b0, sz0)) = FreePending (b0, sz0). *)
      cbn.
      repeat (rewrite let_pair_eq).
      cbn.
      reflexivity.
    - (* Done: aux_next = Rq.consume (FreePending (b0, sz0)) s (if ack) or FreePending (b0, sz0). *)
      cbn.
      repeat (rewrite let_pair_eq).
      cbn.
      destruct (Inf.Ctrl.PF.Rp.out alloc (Some (b0, sz0))) as [s |].
      + (* ack: aux_next = FreePending2 (b0, sz0). *)
        cbn.
        reflexivity.
      + (* no ack: aux_next = FreePending (b0, sz0). *)
        cbn.
        reflexivity.
  Qed.

  (** [req_held_along_free_traj]: along the free trajectory starting from
      [init_free_proto s1], the free request ([free_target s1]) is held for
      every step [k <= n2]. The aux is monotone (FreePending -> FreePending2
      -> Freed) and the target is preserved; the "first pending2" fact ensures
      the aux is [FreePending] for [k < n2], hence never [Freed] for
      [k <= n2] (at [k = n2] it is at most [FreePending2]). *)
  Lemma req_held_along_free_traj (s1 : t) (n2 : nat)
      (Hfirst_pend2 : forall k, k < n2 ->
         Inf.pf_is_pending2 (fst (Inf.free_traj (Inf.Ctrl.init_free_proto s1) (Inf.Ctrl.cu_alloc s1) k)) = false) :
    forall k, k <= n2 ->
      Inf.Ctrl.PF.Rq.req (Inf.pf_aux (fst (Inf.free_traj (Inf.Ctrl.init_free_proto s1) (Inf.Ctrl.cu_alloc s1) k)))
      = Some (Inf.Ctrl.free_target s1).
  Proof.
    set (FT := Inf.Ctrl.free_target s1).
    change (forall k, k <= n2 ->
             Inf.Ctrl.PF.Rq.req (Inf.pf_aux (fst (Inf.free_traj (Inf.Ctrl.init_free_proto s1) (Inf.Ctrl.cu_alloc s1) k)))
             = Some FT).
    induction n2 as [| n2' IH].
    - (* n2 = 0: k = 0; aux_0 = FreePending FT. *)
      intros k Hk.
      assert (Hk0 : k = 0). { lia. }
      subst k.
      change (Inf.free_traj (Inf.Ctrl.init_free_proto s1) (Inf.Ctrl.cu_alloc s1) 0)
        with ((Inf.Ctrl.init_free_proto s1), (Inf.Ctrl.cu_alloc s1)).
      change (Inf.Ctrl.init_free_proto s1)
        with (Inf.Ctrl.PF.CheckReady, FreePending FT, Inf.Ctrl.cu_alloc s1).
      destruct FT as [b0 sz0].
      cbn.
      reflexivity.
    - (* n2 = S n2': k <= S n2' splits into k <= n2' or k = S n2'. *)
      intros k Hk.
      assert (Hprem : forall j, j < n2' ->
               Inf.pf_is_pending2 (fst (Inf.free_traj (Inf.Ctrl.init_free_proto s1) (Inf.Ctrl.cu_alloc s1) j)) = false).
      { intros j Hj. apply Hfirst_pend2. lia. }
      assert (Hk_split : k <= n2' \/ k = S n2'). { lia. }
      destruct Hk_split as [Hkle | Hkeq].
      + (* k <= n2': by IH. *)
        exact (IH Hprem k Hkle).
      + (* k = S n2': one pstep from n2'. *)
        subst k.
        rewrite (Inf.free_traj_S (Inf.Ctrl.init_free_proto s1) (Inf.Ctrl.cu_alloc s1) n2').
        repeat (rewrite let_pair_eq).
        cbn.
        (* Goal: Rq.req (pf_aux (fst (PF.pstep (fst (free_traj ... n2'))
             (snd (free_traj ... n2'))))) = Some FT. *)
        assert (Haux_n2' : Inf.pf_aux (fst (Inf.free_traj (Inf.Ctrl.init_free_proto s1) (Inf.Ctrl.cu_alloc s1) n2'))
                           = FreePending FT).
        {
          destruct (Inf.free_traj (Inf.Ctrl.init_free_proto s1) (Inf.Ctrl.cu_alloc s1) n2')
            as [[[ph1 aux1] A1pf] A1] eqn:HT1.
          assert (Hreq_n2' : Inf.Ctrl.PF.Rq.req (Inf.pf_aux (fst (Inf.free_traj (Inf.Ctrl.init_free_proto s1) (Inf.Ctrl.cu_alloc s1) n2'))) = Some FT).
          { exact (IH Hprem n2' (le_n n2')). }
          rewrite HT1 in Hreq_n2'.
          cbn in Hreq_n2'.
          assert (Hnot_pend2 : Inf.pf_is_pending2 (fst (Inf.free_traj (Inf.Ctrl.init_free_proto s1) (Inf.Ctrl.cu_alloc s1) n2')) = false).
          { apply Hfirst_pend2. lia. }
          rewrite HT1 in Hnot_pend2.
          cbn in Hnot_pend2.
          cbn.
          (* Goal: aux1 = FreePending FT.
             Hreq_n2' : Rq.req aux1 = Some FT.
             Hnot_pend2 : pf_is_pending2 ((ph1, aux1), A1pf) = false. *)
          destruct aux1 as [b_sz | b_sz2 |].
          + (* FreePending b_sz: show b_sz = FT. *)
            destruct b_sz as [b1 sz1].
            cbn in Hreq_n2'.
            injection Hreq_n2'.
            intros Hpair.
            rewrite Hpair.
            reflexivity.
          + (* FreePending2 b_sz2: contradicts Hnot_pend2. *)
            cbn in Hnot_pend2.
            discriminate Hnot_pend2.
          + (* Freed: contradicts Hreq_n2'. *)
            cbn in Hreq_n2'.
            discriminate Hreq_n2'.
        }
        exact (pstep_req_held_freepending
               (fst (Inf.free_traj (Inf.Ctrl.init_free_proto s1) (Inf.Ctrl.cu_alloc s1) n2'))
               (snd (Inf.free_traj (Inf.Ctrl.init_free_proto s1) (Inf.Ctrl.cu_alloc s1) n2'))
               FT Haux_n2').
  Qed.

  (** [unit_progress_CtlApply]: from [CtlApply], the machine reaches [CtlIdle]
      (one completed reduction) within [global_cycle_bound s] cycles. Chains
      [apply_to_free1] (to [CtlFree1]) + [free1_progress] (to [CtlFree2]) +
      [free2_progress] (to [CtlSave]) + [save_progress] (to [CtlIdle]). *)
  Lemma unit_progress_CtlApply (s : t) :
    well_configured s ->
    Inf.Ctrl.cu_ctl s = CtlApply ->
    exists n, n <= global_cycle_bound s /\
              completed_reduction s (iter Inf.step n s).
  Proof.
    intros Hwc Hctl.
    (* Extract the conjuncts from well_configured (CtlApply case: 5 conjuncts). *)
    unfold well_configured, Inf.Core.well_configured in Hwc.
    rewrite Hctl in Hwc.
    cbn in Hwc.
    destruct Hwc as [Hpa [Hproc [Hpf [Hpf2 Hproto]]]].
    (* apply_to_free1: CtlApply -> CtlFree1 (with bound + stay + proto transition). *)
    pose proof (Inf.apply_to_free1 s Hctl Hproto Hproc) as Hatf.
    destruct Hatf as [n1 Hrest_atf].
    destruct Hrest_atf as [Hn1pos Hrest_atf2].
    destruct Hrest_atf2 as [Hn1 Hrest_atf3].
    destruct Hrest_atf3 as [Hstay Hrest_atf4].
    destruct Hrest_atf4 as [Hctl1 Hproto_atf].
    (* s1 = iter step n1 s is the CtlFree1 entry. *)
    set (s1 := iter Inf.step n1 s).
    assert (Hctl_s1 : Inf.Ctrl.cu_ctl s1 = CtlFree1).
    { exact Hctl1. }
    (* Carry-through: well_configured s1 (at the CtlFree1 entry). The
    allocator is not driven during CtlApply (cu_drive only steps the
    processor), so cu_alloc s1 = cu_alloc s. *)
    assert (Halloc_unchanged : Inf.Ctrl.cu_alloc s1 = Inf.Ctrl.cu_alloc s).
    { exact (apply_alloc_invariant_lt s n1 Hctl Hstay). }
    assert (Hwc_s1 : well_configured s1).
    { wc_reestablish s1 Hctl_s1. all: wc_close s1 Halloc_unchanged. }
    (* Keep a copy of Hwc_s1 for free1_progress. *)
    assert (Hwc_s1_orig : well_configured s1).
    { exact Hwc_s1. }
    (* Extract the CtlFree1 conjuncts (proto = PLFree (init_free_proto s1)). *)
    unfold well_configured, Inf.Core.well_configured in Hwc_s1.
    rewrite Hctl_s1 in Hwc_s1.
    cbn in Hwc_s1.
    destruct Hwc_s1 as [Hpa1 [Hpf1 [Hpf2_1 Hproto1]]].
    (* free1_progress: CtlFree1 -> CtlFree2. *)
    pose proof (Inf.free1_progress s1 Hwc_s1_orig Hctl_s1 Hproto1) as Hf1.
    destruct Hf1 as [n2 Hrest1].
    destruct Hrest1 as [Hn2 Hrest2].
    destruct Hrest2 as [Hctl2 Hrest3].
    destruct Hrest3 as [Hn2pos Hs2_proto].
    destruct Hs2_proto as [frst0' Hrest4].
    destruct Hrest4 as [t Hrest5].
    destruct Hrest5 as [Hproto2 Hrest6].
    destruct Hrest6 as [Haux2 Hrest7].
    destruct Hrest7 as [Hphase2 Hrest8].
    destruct Hrest8 as [Hfrst0_eq Hfirst_pend2].
    (* s2 = iter step n2 s1 is the CtlFree2 entry. *)
    set (s2 := iter Inf.step n2 s1).
    assert (Hctl_s2 : Inf.Ctrl.cu_ctl s2 = CtlFree2).
    { exact Hctl2. }
    (* Machine-level stay: the machine stays in CtlFree1 for every step k < n2.
       From the "first pending2" fact (Hfirst_pend2) + free1_stay_when_pending. *)
    assert (Hstay_s1 : forall k, k < n2 -> Inf.Ctrl.cu_ctl (iter Inf.step k s1) = CtlFree1).
    {
      assert (Haux_false : forall j, j <= n2 - 1 ->
                 Inf.pf_is_pending2 (fst (Inf.free_traj (Inf.Ctrl.init_free_proto s1) (Inf.Ctrl.cu_alloc s1) j)) = false).
      { intros j Hjle.
        assert (Hjlt : j < n2). { lia. }
        exact (Hfirst_pend2 j Hjlt). }
      pose proof (Inf.free1_stay_when_pending s1 (Inf.Ctrl.init_free_proto s1) (n2 - 1)
                 Hctl_s1 Hproto1 Haux_false) as Hstay_le.
      intros k Hk.
      assert (Hkle : k <= n2 - 1). { lia. }
      exact (Hstay_le k Hkle).
    }
    (* cu_alloc s2 = snd (free_traj (init_free_proto s1) (cu_alloc s1) n2).
       Bridges the machine allocator at the CtlFree2 entry to the trajectory. *)
    assert (Halloc_s2_traj :
      Inf.Ctrl.cu_alloc s2 = snd (Inf.free_traj (Inf.Ctrl.init_free_proto s1) (Inf.Ctrl.cu_alloc s1) n2)).
    {
      pose proof (free1_exit_alloc_eq_traj s1 (Inf.Ctrl.init_free_proto s1) n2
                 Hctl_s1 Hproto1 Hstay_s1 Hn2pos) as Hexit.
      exact Hexit.
    }
    (* Request-held: the free request (free_target s1) is held along the
       trajectory for every step k <= n2 (req_held_along_free_traj). *)
    pose proof (req_held_along_free_traj s1 n2 Hfirst_pend2) as Hreq_held.
    (* in_flight_free (cu_alloc s2) = false: the free port is quiescent at the
       CtlFree2 entry. Bridges cu_alloc s2 to the trajectory (Halloc_s2_traj),
       then free_traj_phase_inflight (phase@n2 = CheckReady, so the free port
       is closed, not in the Wait window). *)
    assert (Hinflight_s2 : Alloc.in_flight_free (Inf.Ctrl.cu_alloc s2) = false).
    {
      rewrite Halloc_s2_traj.
      set (frst0_s1 := Inf.Ctrl.init_free_proto s1).
      set (A0_s1 := Inf.Ctrl.cu_alloc s1).
      change (Alloc.in_flight_free (snd (Inf.free_traj (Inf.Ctrl.init_free_proto s1) (Inf.Ctrl.cu_alloc s1) n2)))
        with (Alloc.in_flight_free (snd (Inf.free_traj frst0_s1 A0_s1 n2))).
      (* phase@0 = CheckReady (init_free_proto enters at CheckReady). *)
      assert (Hph0 : fst (fst frst0_s1) = Inf.Ctrl.PF.CheckReady).
      { change (frst0_s1) with (Inf.Ctrl.init_free_proto s1).
        cbn.
        reflexivity. }
      (* phase@n2 = CheckReady (the CtlFree2 entry phase, via Hfrst0_eq + Hphase2). *)
      assert (Hph_n2 : fst (fst (fst (Inf.free_traj frst0_s1 A0_s1 n2))) = Inf.Ctrl.PF.CheckReady).
      { change (fst (fst (fst (Inf.free_traj frst0_s1 A0_s1 n2))))
          with (fst (fst (fst (Inf.free_traj (Inf.Ctrl.init_free_proto s1) (Inf.Ctrl.cu_alloc s1) n2)))).
        rewrite <- Hfrst0_eq.
        exact Hphase2. }
      pose proof (Inf.free_traj_phase_inflight (Inf.Ctrl.free_target s1) frst0_s1 A0_s1 n2
                 Hph0 Hpa1 Hpf1 Hreq_held) as Hip.
      destruct Hip as [_ Hfree_end].
      rewrite Hph_n2 in Hfree_end.
      cbn in Hfree_end.
      exact Hfree_end.
    }
    (* Carry-through: well_configured s2 (at the CtlFree2 entry). *)
    assert (Hwc_s2 : well_configured s2).
    {
      unfold well_configured, Inf.Core.well_configured.
      rewrite Hctl_s2.
      simpl.
      repeat split.
      - (* PF.Rp.in_flight (cu_alloc s2) = false. *)
        change (Inf.Ctrl.PF.Rp.in_flight (Inf.Ctrl.cu_alloc s2)) with (Alloc.in_flight_free (Inf.Ctrl.cu_alloc s2)).
        exact Hinflight_s2.
      - (* PF.Rp.in_flight (PF.Rp.step (cu_alloc s2) None) = false. *)
        change (Inf.Ctrl.PF.Rp.in_flight (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s2) None))
          with (Alloc.in_flight_free (Alloc.step (Inf.Ctrl.cu_alloc s2) None None)).
        exact (Alloc.idle_free_preserves_quiescence (Inf.Ctrl.cu_alloc s2) None Hinflight_s2).
      - (* exists conjunct. *)
        exists frst0'.
        exists t.
        change (Inf.Ctrl.cu_proto s2) with (Inf.Ctrl.cu_proto (iter Inf.step n2 s1)).
        assert (Hc1 : Inf.Ctrl.cu_proto (iter Inf.step n2 s1) = Inf.Ctrl.PLFree frst0').
        { exact Hproto2. }
        assert (Hc2 : Inf.pf_aux frst0' = FreePending2 t).
        { exact Haux2. }
        assert (Hc3 : fst (fst frst0') = Inf.Ctrl.PF.CheckReady).
        { exact Hphase2. }
        exact (conj Hc1 (conj Hc2 Hc3)).
    }
    (* free2_progress: CtlFree2 -> CtlSave. *)
    pose proof (Inf.free2_progress s2 frst0' t Hwc_s2 Hctl_s2 Hproto2 Haux2 Hphase2) as Hf2.
    destruct Hf2 as [n3 [Hn3 Hctl3]].
    (* save_progress: CtlSave -> CtlIdle. *)
    set (s3 := iter Inf.step n3 s2).
    assert (Hctl_s3 : Inf.Ctrl.cu_ctl s3 = CtlSave).
    { exact Hctl3. }
    assert (Hsave : Inf.Ctrl.cu_ctl (Inf.step s3) = CtlIdle).
    { exact (Inf.save_progress s3 Hctl_s3). }
    (* n = n1 + n2 + n3 + 1. *)
    exists (n1 + n2 + n3 + 1).
    split.
    - (* n1 + n2 + n3 + 1 <= global_cycle_bound s. *)
      unfold global_cycle_bound, Inf.Core.global_cycle_bound.
      cbn.
      set (A0 := Inf.Ctrl.cu_alloc s).
      set (A1 := fst (Alloc.alloc A0 1)).
      set (A2 := fst (Alloc.alloc A1 1)).
      set (CBg := Inf.Ctrl.PG.Rp.cycle_bound (Inf.Ctrl.PG.Rp.step (Inf.Ctrl.cu_stor s) None) (Some tt)).
      set (CBp := Loader.cycle_bound (Inf.Ctrl.cu_load s)).
      set (CBA1 := Inf.Ctrl.PA.Rp.cycle_bound (Inf.Ctrl.PA.Rp.step A0 None) (Some 1)).
      set (CBA2 := Inf.Ctrl.PA.Rp.cycle_bound A1 (Some 1)).
      set (CBr := Reducer.cycle_bound (Inf.Ctrl.cu_red s)).
      set (CBa := Processor.cycle_bound (Inf.Ctrl.cu_proc s)).
      set (X := Inf.Ctrl.PF.Rp.cycle_bound A2 (Some (0, 0))).
      (* T0: free1 bound (at CtlFree1 entry) chains to X. *)
      set (T0 := Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s1) None) (Some (0, 0))).
      assert (Hstep_mono0 :
        Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s1) None) (Some (0, 0))
        <= Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s1) (Some (0, 0))).
      { exact (Alloc.cycle_bound_step_mono (Inf.Ctrl.cu_alloc s1) None None None (Some (0, 0))). }
      (* cu_alloc s1 = A0 (the allocator is not driven during CtlApply). *)
      assert (Halloc_s1 : Inf.Ctrl.cu_alloc s1 = A0).
      { exact (apply_alloc_invariant_lt s n1 Hctl Hstay). }
      rewrite Halloc_s1 in Hstep_mono0.
      (* cycle_bound A0 <= cycle_bound A1 <= cycle_bound A2 = X. *)
      assert (Halloc_mono0a :
        Inf.Ctrl.PF.Rp.cycle_bound A0 (Some (0, 0))
        <= Inf.Ctrl.PF.Rp.cycle_bound A1 (Some (0, 0))).
      { exact (Alloc.cycle_bound_alloc_free_mono A0 1 (0, 0)). }
      assert (Halloc_mono0b :
        Inf.Ctrl.PF.Rp.cycle_bound A1 (Some (0, 0))
        <= Inf.Ctrl.PF.Rp.cycle_bound A2 (Some (0, 0))).
      { exact (Alloc.cycle_bound_alloc_free_mono A1 1 (0, 0)). }
      assert (HT0 : T0 <= X).
      { unfold T0.
        rewrite Halloc_s1.
        apply Nat.le_trans with (Inf.Ctrl.PF.Rp.cycle_bound A0 (Some (0, 0))).
        exact Hstep_mono0.
        apply Nat.le_trans with (Inf.Ctrl.PF.Rp.cycle_bound A1 (Some (0, 0))).
        exact Halloc_mono0a.
        exact Halloc_mono0b. }
      (* T1: free2 bound (at CtlFree2 entry) chains to X. *)
      set (T1 := Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s2) None) (Some (0, 0))).
      assert (Hstep_mono1 :
        Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s2) None) (Some (0, 0))
        <= Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s2) (Some (0, 0))).
      { exact (Alloc.cycle_bound_step_mono (Inf.Ctrl.cu_alloc s2) None None None (Some (0, 0))). }
      (* cu_alloc s2 = snd (free_traj (init_free_proto s1) (cu_alloc s1) n2)
         (Halloc_s2_traj); the trajectory's cycle_bound decreases to cu_alloc s1,
         which equals A0 (Halloc_s1: the allocator is not driven during CtlApply). *)
      assert (Hcb_dec :
        Inf.Ctrl.PF.Rp.cycle_bound (snd (Inf.free_traj (Inf.Ctrl.init_free_proto s1) (Inf.Ctrl.cu_alloc s1) n2)) (Some (0, 0))
        <= Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s1) (Some (0, 0))).
      { exact (Inf.free_traj_cb_decreasing (Inf.Ctrl.init_free_proto s1) (Inf.Ctrl.cu_alloc s1) n2 (Some (0, 0))). }
      assert (HT1 : T1 <= X).
      { unfold T1.
        apply Nat.le_trans with (Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s2) (Some (0, 0))).
        - exact Hstep_mono1.
        - rewrite Halloc_s2_traj.
          apply Nat.le_trans with (Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s1) (Some (0, 0))).
          + exact Hcb_dec.
          + rewrite Halloc_s1.
            apply Nat.le_trans with (Inf.Ctrl.PF.Rp.cycle_bound A1 (Some (0, 0))).
            * exact (Alloc.cycle_bound_alloc_free_mono A0 1 (0, 0)).
            * exact (Alloc.cycle_bound_alloc_free_mono A1 1 (0, 0)). }
      (* n1 + n2 + n3 + 1 <= CBa + T0 + T1 + 7. *)
      assert (Hbound : n1 + n2 + n3 + 1 <= CBa + T0 + T1 + 7).
      { lia. }
      (* CBa + T0 + T1 + 7 <= 19 + CBg + CBp + CBA1 + CBA2 + CBr + CBa + X + X. *)
      apply Nat.le_trans with (CBa + T0 + T1 + 7).
      exact Hbound.
      apply Nat.le_trans with (CBa + X + X + 7).
      { lia. }
      lia.
    - (* completed_reduction s (iter step (n1 + n2 + n3 + 1) s). *)
      unfold completed_reduction, Inf.Core.completed_reduction.
      (* iter step (n1 + n2 + n3 + 1) s = step (iter step (n1 + n2 + n3) s). *)
      assert (Hiter : iter Inf.step (n1 + n2 + n3 + 1) s = Inf.step (iter Inf.step (n1 + n2 + n3) s)).
      { assert (iter_S : forall (A : Type) (f : A -> A) (n' : nat) (a : A),
          iter f (S n') a = iter f n' (f a)).
        { intros. reflexivity. }
        assert (iter_comm : forall (A : Type) (g : A -> A) (k : nat) (a : A),
          iter g k (g a) = g (iter g k a)).
        { intros A g k a.
          revert a. induction k; intros a; cbn; auto. }
        assert (Hadd : n1 + n2 + n3 + 1 = S (n1 + n2 + n3)).
        { lia. }
        rewrite Hadd.
        rewrite (iter_S _ Inf.step (n1 + n2 + n3) s).
        rewrite (iter_comm _ Inf.step (n1 + n2 + n3) s).
        reflexivity. }
      split.
      + (* cu_ctl (iter step (n1 + n2 + n3 + 1) s) = CtlIdle. *)
        rewrite Hiter.
        (* iter step (n1 + n2 + n3) s = iter step n3 (iter step (n1 + n2) s) = iter step n3 s2 = s3. *)
        assert (Hiter2 : iter Inf.step (n1 + n2 + n3) s = s3).
        { assert (iter_add : forall (A : Type) (f : A -> A) (m n' : nat) (a : A),
            iter f (m + n') a = iter f n' (iter f m a)).
          { intros A f m n' a.
            revert a. induction m; intros a; cbn; auto. }
          rewrite (iter_add _ Inf.step (n1 + n2) n3 s).
          rewrite (iter_add _ Inf.step n1 n2 s).
          change (iter Inf.step n3 (iter Inf.step n2 (iter Inf.step n1 s))) with (iter Inf.step n3 s2).
          change (iter Inf.step n3 s2) with s3.
          reflexivity. }
        rewrite Hiter2.
        exact Hsave.
      + (* s <> iter step (n1 + n2 + n3 + 1) s. *)
        intro Heq.
        assert (Hctl_eq : Inf.Ctrl.cu_ctl s = Inf.Ctrl.cu_ctl (iter Inf.step (n1 + n2 + n3 + 1) s)).
        { f_equal. exact Heq. }
        rewrite Hctl in Hctl_eq.
        rewrite Hiter in Hctl_eq.
        assert (Hiter2 : iter Inf.step (n1 + n2 + n3) s = s3).
        { assert (iter_add : forall (A : Type) (f : A -> A) (m n' : nat) (a : A),
            iter f (m + n') a = iter f n' (iter f m a)).
          { intros A f m n' a.
            revert a. induction m; intros a; cbn; auto. }
          rewrite (iter_add _ Inf.step (n1 + n2) n3 s).
          rewrite (iter_add _ Inf.step n1 n2 s).
          change (iter Inf.step n3 (iter Inf.step n2 (iter Inf.step n1 s))) with (iter Inf.step n3 s2).
          change (iter Inf.step n3 s2) with s3.
          reflexivity. }
        rewrite Hiter2 in Hctl_eq.
        rewrite Hsave in Hctl_eq.
        discriminate Hctl_eq.
  Qed.

  (** [unit_progress_CtlFree1]: from [CtlFree1], the machine reaches [CtlIdle]
      (one completed reduction) within [global_cycle_bound s] cycles. Chains
      [free1_progress] (to [CtlFree2]) + [free2_progress] (to [CtlSave]) +
      [save_progress] (to [CtlIdle]). *)
  Lemma unit_progress_CtlFree1 (s : t) :
    well_configured s ->
    Inf.Ctrl.cu_ctl s = CtlFree1 ->
    exists n, n <= global_cycle_bound s /\
              completed_reduction s (iter Inf.step n s).
  Proof.
    intros Hwc Hctl.
    (* Keep a copy of Hwc for free1_progress (which expects well_configured s). *)
    assert (Hwc_orig : well_configured s).
    { exact Hwc. }
    (* Extract the conjuncts from well_configured (CtlFree1 case: 4 conjuncts). *)
    unfold well_configured, Inf.Core.well_configured in Hwc.
    rewrite Hctl in Hwc.
    cbn in Hwc.
    assert (Hpa_q : Inf.Ctrl.PA.Rp.in_flight (Inf.Ctrl.cu_alloc s) = false).
    { exact (proj1 Hwc). }
    assert (Hpf_q : Inf.Ctrl.PF.Rp.in_flight (Inf.Ctrl.cu_alloc s) = false).
    { exact (proj1 (proj2 Hwc)). }
    assert (Hpf_q2 : Inf.Ctrl.PF.Rp.in_flight (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s) None) = false).
    { exact (proj1 (proj2 (proj2 Hwc))). }
    assert (Hproto : Inf.Ctrl.cu_proto s = Inf.Ctrl.PLFree (Inf.Ctrl.init_free_proto s)).
    { exact (proj2 (proj2 (proj2 Hwc))). }
    (* free1_progress: CtlFree1 -> CtlFree2. *)
    pose proof (Inf.free1_progress s Hwc_orig Hctl Hproto) as Hf1.
    destruct Hf1 as [n1 Hrest1].
    destruct Hrest1 as [Hn1 Hrest2].
    destruct Hrest2 as [Hctl1 Hrest3].
    destruct Hrest3 as [Hn1pos Hs1_proto].
    destruct Hs1_proto as [frst0' Hrest4].
    destruct Hrest4 as [t Hrest5].
    destruct Hrest5 as [Hproto1 Hrest6].
    destruct Hrest6 as [Haux1 Hrest7].
    destruct Hrest7 as [Hphase1 Hrest8].
    destruct Hrest8 as [Hfrst0_eq Hfirst_pend2].
    (* s1 = iter step n1 s is the CtlFree2 entry. *)
    set (s1 := iter Inf.step n1 s).
    assert (Hctl_s1 : Inf.Ctrl.cu_ctl s1 = CtlFree2).
    { exact Hctl1. }
    (* Machine-level stay: the machine stays in CtlFree1 for every step k < n1.
       From the "first pending2" fact (Hfirst_pend2) + free1_stay_when_pending. *)
    assert (Hstay_s : forall k, k < n1 -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlFree1).
    {
      assert (Haux_false : forall j, j <= n1 - 1 ->
                 Inf.pf_is_pending2 (fst (Inf.free_traj (Inf.Ctrl.init_free_proto s) (Inf.Ctrl.cu_alloc s) j)) = false).
      { intros j Hjle.
        assert (Hjlt : j < n1). { lia. }
        exact (Hfirst_pend2 j Hjlt). }
      pose proof (Inf.free1_stay_when_pending s (Inf.Ctrl.init_free_proto s) (n1 - 1)
                 Hctl Hproto Haux_false) as Hstay_le.
      intros k Hk.
      assert (Hkle : k <= n1 - 1). { lia. }
      exact (Hstay_le k Hkle).
    }
    (* cu_alloc s1 = snd (free_traj (init_free_proto s) (cu_alloc s) n1).
       Bridges the machine allocator at the CtlFree2 entry to the trajectory. *)
    assert (Halloc_s1_traj :
      Inf.Ctrl.cu_alloc s1 = snd (Inf.free_traj (Inf.Ctrl.init_free_proto s) (Inf.Ctrl.cu_alloc s) n1)).
    {
      pose proof (free1_exit_alloc_eq_traj s (Inf.Ctrl.init_free_proto s) n1
                 Hctl Hproto Hstay_s Hn1pos) as Hexit.
      exact Hexit.
    }
    (* Request-held: the free request (free_target s) is held along the
       trajectory for every step k <= n1 (req_held_along_free_traj). *)
    pose proof (req_held_along_free_traj s n1 Hfirst_pend2) as Hreq_held.
    (* in_flight_free (cu_alloc s1) = false: the free port is quiescent at the
       CtlFree2 entry. Bridges cu_alloc s1 to the trajectory (Halloc_s1_traj),
       then free_traj_phase_inflight (phase@n1 = CheckReady, so the free port
       is closed, not in the Wait window). *)
    assert (Hinflight_s1 : Alloc.in_flight_free (Inf.Ctrl.cu_alloc s1) = false).
    {
      rewrite Halloc_s1_traj.
      set (frst0_s := Inf.Ctrl.init_free_proto s).
      set (A0_s := Inf.Ctrl.cu_alloc s).
      change (Alloc.in_flight_free (snd (Inf.free_traj (Inf.Ctrl.init_free_proto s) (Inf.Ctrl.cu_alloc s) n1)))
        with (Alloc.in_flight_free (snd (Inf.free_traj frst0_s A0_s n1))).
      (* phase@0 = CheckReady (init_free_proto enters at CheckReady). *)
      assert (Hph0 : fst (fst frst0_s) = Inf.Ctrl.PF.CheckReady).
      { change (frst0_s) with (Inf.Ctrl.init_free_proto s).
        cbn.
        reflexivity. }
      (* phase@n1 = CheckReady (the CtlFree2 entry phase, via Hfrst0_eq + Hphase1). *)
      assert (Hph_n1 : fst (fst (fst (Inf.free_traj frst0_s A0_s n1))) = Inf.Ctrl.PF.CheckReady).
      { change (fst (fst (fst (Inf.free_traj frst0_s A0_s n1))))
          with (fst (fst (fst (Inf.free_traj (Inf.Ctrl.init_free_proto s) (Inf.Ctrl.cu_alloc s) n1)))).
        rewrite <- Hfrst0_eq.
        exact Hphase1. }
      pose proof (Inf.free_traj_phase_inflight (Inf.Ctrl.free_target s) frst0_s A0_s n1
                 Hph0 Hpa_q Hpf_q Hreq_held) as Hip.
      destruct Hip as [_ Hfree_end].
      rewrite Hph_n1 in Hfree_end.
      cbn in Hfree_end.
      exact Hfree_end.
    }
    (* ADMIT 1: well_configured carry-through to the CtlFree2 entry. *)
    assert (Hwc_s1 : well_configured s1).
    {
      unfold well_configured, Inf.Core.well_configured.
      rewrite Hctl_s1.
      simpl.
      repeat split.
      - (* PF.Rp.in_flight (cu_alloc s1) = false. *)
        change (Inf.Ctrl.PF.Rp.in_flight (Inf.Ctrl.cu_alloc s1)) with (Alloc.in_flight_free (Inf.Ctrl.cu_alloc s1)).
        exact Hinflight_s1.
      - (* PF.Rp.in_flight (PF.Rp.step (cu_alloc s1) None) = false. *)
        change (Inf.Ctrl.PF.Rp.in_flight (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s1) None))
          with (Alloc.in_flight_free (Alloc.step (Inf.Ctrl.cu_alloc s1) None None)).
        exact (Alloc.idle_free_preserves_quiescence (Inf.Ctrl.cu_alloc s1) None Hinflight_s1).
      - (* exists conjunct. *)
        exists frst0'.
        exists t.
        change (Inf.Ctrl.cu_proto s1) with (Inf.Ctrl.cu_proto (iter Inf.step n1 s)).
        assert (Hc1 : Inf.Ctrl.cu_proto (iter Inf.step n1 s) = Inf.Ctrl.PLFree frst0').
        { exact Hproto1. }
        assert (Hc2 : Inf.pf_aux frst0' = FreePending2 t).
        { exact Haux1. }
        assert (Hc3 : fst (fst frst0') = Inf.Ctrl.PF.CheckReady).
        { exact Hphase1. }
        exact (conj Hc1 (conj Hc2 Hc3)).
    }
    (* free2_progress: CtlFree2 -> CtlSave. *)
    pose proof (Inf.free2_progress s1 frst0' t Hwc_s1 Hctl_s1 Hproto1 Haux1 Hphase1) as Hf2.
    destruct Hf2 as [n2 [Hn2 Hctl2]].
    (* save_progress: CtlSave -> CtlIdle. *)
    set (s2 := iter Inf.step n2 s1).
    assert (Hctl_s2 : Inf.Ctrl.cu_ctl s2 = CtlSave).
    { exact Hctl2. }
    assert (Hsave : Inf.Ctrl.cu_ctl (Inf.step s2) = CtlIdle).
    { exact (Inf.save_progress s2 Hctl_s2). }
    (* n = n1 + n2 + 1. *)
    exists (n1 + n2 + 1).
    split.
    - (* n1 + n2 + 1 <= global_cycle_bound s. *)
      unfold global_cycle_bound, Inf.Core.global_cycle_bound.
      cbn.
      set (A0 := Inf.Ctrl.cu_alloc s).
      set (A1 := fst (Alloc.alloc A0 1)).
      set (A2 := fst (Alloc.alloc A1 1)).
      set (CBg := Inf.Ctrl.PG.Rp.cycle_bound (Inf.Ctrl.PG.Rp.step (Inf.Ctrl.cu_stor s) None) (Some tt)).
      set (CBp := Loader.cycle_bound (Inf.Ctrl.cu_load s)).
      set (CBA1 := Inf.Ctrl.PA.Rp.cycle_bound (Inf.Ctrl.PA.Rp.step A0 None) (Some 1)).
      set (CBA2 := Inf.Ctrl.PA.Rp.cycle_bound A1 (Some 1)).
      set (CBr := Reducer.cycle_bound (Inf.Ctrl.cu_red s)).
      set (CBa := Processor.cycle_bound (Inf.Ctrl.cu_proc s)).
      set (X := Inf.Ctrl.PF.Rp.cycle_bound A2 (Some (0, 0))).
      (* T0: free1 bound chains to X via step_mono + alloc_free_mono x2. *)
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
      (* T1: free2 bound chains to X via step_mono + free_mono + alloc chain. *)
      set (T1 := Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s1) None) (Some (0, 0))).
      assert (Hstep_mono1 :
        Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s1) None) (Some (0, 0))
        <= Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s1) (Some (0, 0))).
      { exact (Alloc.cycle_bound_step_mono (Inf.Ctrl.cu_alloc s1) None None None (Some (0, 0))). }
      (* cu_alloc s1 = snd (free_traj (init_free_proto s) (cu_alloc s) n1)
         (Halloc_s1_traj); the trajectory's cycle_bound decreases to cu_alloc s
         (= A0), then the alloc chain A0 <= A1 <= A2 = X. *)
      assert (Hcb_dec :
        Inf.Ctrl.PF.Rp.cycle_bound (snd (Inf.free_traj (Inf.Ctrl.init_free_proto s) (Inf.Ctrl.cu_alloc s) n1)) (Some (0, 0))
        <= Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s) (Some (0, 0))).
      { exact (Inf.free_traj_cb_decreasing (Inf.Ctrl.init_free_proto s) (Inf.Ctrl.cu_alloc s) n1 (Some (0, 0))). }
      assert (HT1 : T1 <= X).
      { unfold T1.
        apply Nat.le_trans with (Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s1) (Some (0, 0))).
        - exact Hstep_mono1.
        - rewrite Halloc_s1_traj.
          apply Nat.le_trans with (Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s) (Some (0, 0))).
          + exact Hcb_dec.
          + change (Inf.Ctrl.cu_alloc s) with A0.
            apply Nat.le_trans with (Inf.Ctrl.PF.Rp.cycle_bound A1 (Some (0, 0))).
            * exact (Alloc.cycle_bound_alloc_free_mono A0 1 (0, 0)).
            * exact (Alloc.cycle_bound_alloc_free_mono A1 1 (0, 0)). }
      (* n1 + n2 + 1 <= T0 + T1 + 7, from Hn1 (n1 <= T0 + 3) and Hn2 (n2 <= T1 + 3). *)
      change (Inf.Ctrl.cu_alloc s) with A0 in Hn1.
      assert (Hbound : n1 + n2 + 1 <= T0 + T1 + 7).
      { lia. }
      (* T0 + T1 + 7 <= 19 + CBg + CBp + CBA1 + CBA2 + CBr + CBa + X + X:
          T0 <= X, T1 <= X, 7 <= 19, all CB terms >= 0. *)
      apply Nat.le_trans with (T0 + T1 + 7).
      exact Hbound.
      apply Nat.le_trans with (X + X + 7).
      { lia. }
      lia.
    - (* completed_reduction s (iter step (n1 + n2 + 1) s). *)
      unfold completed_reduction, Inf.Core.completed_reduction.
      (* iter step (n1 + n2 + 1) s = step (iter step (n1 + n2) s). *)
      assert (Hiter : iter Inf.step (n1 + n2 + 1) s = Inf.step (iter Inf.step (n1 + n2) s)).
      { assert (iter_S : forall (A : Type) (f : A -> A) (n' : nat) (a : A),
          iter f (S n') a = iter f n' (f a)).
        { intros. reflexivity. }
        assert (iter_comm : forall (A : Type) (g : A -> A) (k : nat) (a : A),
          iter g k (g a) = g (iter g k a)).
        { intros A g k a.
          revert a. induction k; intros a; cbn; auto. }
        assert (Hadd : n1 + n2 + 1 = S (n1 + n2)).
        { lia. }
        rewrite Hadd.
        rewrite (iter_S _ Inf.step (n1 + n2) s).
        rewrite (iter_comm _ Inf.step (n1 + n2) s).
        reflexivity. }
      split.
      + (* cu_ctl (iter step (n1 + n2 + 1) s) = CtlIdle. *)
        rewrite Hiter.
        assert (Hiter2 : iter Inf.step (n1 + n2) s = iter Inf.step n2 (iter Inf.step n1 s)).
        { assert (iter_add : forall (A : Type) (f : A -> A) (m n' : nat) (a : A),
            iter f (m + n') a = iter f n' (iter f m a)).
          { intros A f m n' a.
            revert a. induction m; intros a; cbn; auto. }
          rewrite (iter_add _ Inf.step n1 n2 s).
          reflexivity. }
        rewrite Hiter2.
        change (iter Inf.step n2 (iter Inf.step n1 s)) with (iter Inf.step n2 s1).
        assert (Hstep_s2 : Inf.step (iter Inf.step n2 s1) = Inf.step s2).
        { change (iter Inf.step n2 s1) with s2. reflexivity. }
        rewrite Hstep_s2.
        exact Hsave.
      + (* s <> iter step (n1 + n2 + 1) s. *)
        intro Heq.
        assert (Hctl_eq : Inf.Ctrl.cu_ctl s = Inf.Ctrl.cu_ctl (iter Inf.step (n1 + n2 + 1) s)).
        { f_equal. exact Heq. }
        rewrite Hctl in Hctl_eq.
        rewrite Hiter in Hctl_eq.
        assert (Hiter2 : iter Inf.step (n1 + n2) s = iter Inf.step n2 (iter Inf.step n1 s)).
        { assert (iter_add : forall (A : Type) (f : A -> A) (m n' : nat) (a : A),
            iter f (m + n') a = iter f n' (iter f m a)).
          { intros A f m n' a.
            revert a. induction m; intros a; cbn; auto. }
          rewrite (iter_add _ Inf.step n1 n2 s).
          reflexivity. }
        rewrite Hiter2 in Hctl_eq.
        change (iter Inf.step n2 (iter Inf.step n1 s)) with (iter Inf.step n2 s1) in Hctl_eq.
        assert (Hstep_s2 : Inf.step (iter Inf.step n2 s1) = Inf.step s2).
        { change (iter Inf.step n2 s1) with s2. reflexivity. }
        rewrite Hstep_s2 in Hctl_eq.
        rewrite Hsave in Hctl_eq.
        discriminate Hctl_eq.
  Qed.

  (** [alloc2_exit_alloc_eq_traj]: at the [CtlReduce] entry reached from
      [CtlAlloc] (after [n1] steps, the machine having stayed in [CtlAlloc]
      for every step [k < n1]), the allocator is exactly the [alloc_traj]
      endpoint. Bridges [cu_alloc] to the allocator trajectory, the analogue of
      [free1_exit_alloc_eq_traj] for the allocation phase. *)
  Lemma alloc2_exit_alloc_eq_traj (s : t) (ast0 : Inf.Ctrl.PA.state) (n1 : nat) :
    Inf.Ctrl.cu_ctl s = CtlAlloc ->
    Inf.Ctrl.cu_proto s = Inf.Ctrl.PLAlloc ast0 ->
    (forall k, k < n1 -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlAlloc) ->
    Inf.Ctrl.cu_ctl (iter Inf.step n1 s) = CtlReduce ->
    Inf.Ctrl.cu_alloc (iter Inf.step n1 s) = snd (Inf.alloc_traj ast0 (Inf.Ctrl.cu_alloc s) n1).
  Proof.
    intros Hctl Hproto Hstay Hctl1.
    (* n1 > 0 (the machine transitions to CtlReduce at step n1). *)
    assert (Hn1nz : n1 <> 0).
    { intro Hn1z. subst n1. cbn in Hctl1. rewrite Hctl in Hctl1. discriminate Hctl1. }
    assert (HmS : n1 = S (n1 - 1)).
    { destruct n1 as [| n1'].
      - exfalso. apply Hn1nz. reflexivity.
      - lia. }
    (* Bridge at n1 - 1 (the machine stays in CtlAlloc for all k <= n1 - 1). *)
    assert (Hstay_b : forall k, k <= n1 - 1 -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlAlloc).
    { intros k Hk.
      apply Hstay. lia. }
    pose proof (Inf.alloc_bridge s ast0 (n1 - 1) Hctl Hproto Hstay_b) as Hbr.
    repeat (rewrite let_pair_eq in Hbr).
    cbn in Hbr.
    destruct Hbr as [Hproto_b Halloc_b].
    (* s1 = step (iter step (n1 - 1) s). *)
    assert (Hs1 : iter Inf.step n1 s = Inf.step (iter Inf.step (n1 - 1) s)).
    { rewrite HmS at 1.
      assert (iter_S : forall (A : Type) (f : A -> A) (n' : nat) (a : A),
               iter f (S n') a = iter f n' (f a)).
      { intros. reflexivity. }
      assert (iter_comm : forall (A : Type) (g : A -> A) (k : nat) (a : A),
               iter g k (g a) = g (iter g k a)).
      { intros A g k a. revert a. induction k; intros a; cbn; auto. }
      rewrite (iter_S _ Inf.step (n1 - 1) s).
      rewrite (iter_comm _ Inf.step (n1 - 1) s).
      reflexivity. }
    rewrite Hs1.
    assert (Hprev : Inf.Ctrl.cu_ctl (iter Inf.step (n1 - 1) s) = CtlAlloc).
    { apply Hstay. lia. }
    assert (Hprev_drive : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive (iter Inf.step (n1 - 1) s)) = CtlAlloc).
    { rewrite (Inf.cu_drive_preserves_ctl (iter Inf.step (n1 - 1) s)). exact Hprev. }
    (* In CtlAlloc, cu_alloc (step t) = cu_alloc (cu_drive t) regardless of
       [done] (both the advance and the stay case carry cu_alloc from cu_drive). *)
    assert (Halloc_step : Inf.Ctrl.cu_alloc (Inf.step (iter Inf.step (n1 - 1) s))
                         = Inf.Ctrl.cu_alloc (Inf.Ctrl.cu_drive (iter Inf.step (n1 - 1) s))).
    { pose proof (Inf.step_alloc_eval (iter Inf.step (n1 - 1) s) Hprev_drive) as Hsae.
      rewrite Hsae.
      destruct (Inf.Ctrl.ctl_alloc_done (Inf.Ctrl.cu_drive (iter Inf.step (n1 - 1) s))) eqn:Hd.
      - cbn. unfold Inf.Ctrl.cu_alloc. reflexivity.
      - cbn. unfold Inf.Ctrl.cu_alloc. reflexivity. }
    rewrite Halloc_step.
    (* cu_alloc (cu_drive (iter step (n1-1) s)) = Alloc.step (cu_alloc ...) resp_in None. *)
    unfold Inf.Ctrl.cu_drive.
    cbn.
    rewrite Hprev.
    rewrite Hproto_b.
    cbn.
    repeat (rewrite let_pair_eq).
    cbn.
    (* = Alloc.step (cu_alloc (iter step (n1-1) s))
            (snd (PA.pstep (fst (alloc_traj ... (n1-1))) (cu_alloc ...))) None. *)
    rewrite Halloc_b.
    (* Match the [alloc_traj] endpoint (n1 = S (n1 - 1)); rewrite only the
       RHS occurrence (the LHS contains [n1 - 1] subterms). *)
    rewrite HmS at 4.
    rewrite (Inf.alloc_traj_S ast0 (Inf.Ctrl.cu_alloc s) (n1 - 1)).
    repeat (rewrite let_pair_eq).
    cbn.
    reflexivity.
  Qed.

  (** [alloc2_exit_proto_none]: at the CtlAlloc -> CtlReduce transition, the
      controller sets [cu_proto := PLNone]. Captures the ~30-line sub-proof
      repeated in the CtlReduce-entry [well_configured] re-establishments
      (task #78). *)
  Lemma alloc2_exit_proto_none (s : t) (n : nat) :
    Inf.Ctrl.cu_ctl s = CtlAlloc ->
    (forall k, k < n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlAlloc) ->
    Inf.Ctrl.cu_ctl (iter Inf.step n s) = CtlReduce ->
    Inf.Ctrl.cu_proto (iter Inf.step n s) = Inf.Ctrl.PLNone.
  Proof.
    intros Hctl Hstay Hctl1.
    assert (Hnnz : n <> 0).
    { intro Hnz. subst n. cbn in Hctl1. rewrite Hctl in Hctl1. discriminate Hctl1. }
    assert (Hs1 : iter Inf.step n s = Inf.step (iter Inf.step (n - 1) s)).
    { assert (Hadd : S (n - 1) = n). { lia. }
      assert (Hlhs : iter Inf.step n s = iter Inf.step (S (n - 1)) s).
      { f_equal. symmetry. exact Hadd. }
      rewrite Hlhs.
      assert (iter_S : forall (A : Type) (f : A -> A) (n' : nat) (a : A), iter f (S n') a = iter f n' (f a)).
      { intros. reflexivity. }
      assert (iter_comm : forall (A : Type) (g : A -> A) (k : nat) (a : A), iter g k (g a) = g (iter g k a)).
      { intros A g k a. revert a. induction k; intros a; cbn; auto. }
      rewrite (iter_S _ Inf.step (n - 1) s).
      rewrite (iter_comm _ Inf.step (n - 1) s).
      reflexivity. }
    rewrite Hs1.
    assert (Hprev : Inf.Ctrl.cu_ctl (iter Inf.step (n - 1) s) = CtlAlloc).
    { apply Hstay. lia. }
    assert (Hprev_drive : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive (iter Inf.step (n - 1) s)) = CtlAlloc).
    { rewrite (Inf.cu_drive_preserves_ctl (iter Inf.step (n - 1) s)). exact Hprev. }
    pose proof (Inf.step_alloc_eval (iter Inf.step (n - 1) s) Hprev_drive) as Hsae.
    rewrite Hsae.
    destruct (Inf.Ctrl.ctl_alloc_done (Inf.Ctrl.cu_drive (iter Inf.step (n - 1) s))) eqn:Hd.
    + cbn. reflexivity.
    + exfalso.
      assert (Hs1d : iter Inf.step n s = Inf.Ctrl.cu_drive (iter Inf.step (n - 1) s)).
      { rewrite Hs1. exact Hsae. }
      assert (Hctl_s1_alloc2 : Inf.Ctrl.cu_ctl (iter Inf.step n s) = CtlAlloc).
      { rewrite Hs1d. exact Hprev_drive. }
      rewrite Hctl_s1_alloc2 in Hctl1.
      discriminate Hctl1.
  Qed.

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
  Lemma alloc_traj_ready_quiescent (ast0 : Inf.Ctrl.PA.state) (A0 : Alloc.t) (n : nat) :
    n > 1 ->
    Alloc.in_flight_free A0 = false ->
    Alloc.in_flight_alloc A0 = false ->
    Inf.pa_is_allocdone (fst (Inf.alloc_traj ast0 A0 n)) = true ->
    (forall k, k < n -> Inf.pa_is_allocdone (fst (Inf.alloc_traj ast0 A0 k)) = false) ->
    Alloc.in_flight_alloc (snd (Inf.alloc_traj ast0 A0 n)) = false.
  Proof.
    intros Hn Hqf Hqa Hauxn Haux_pre.
    (* The free port stays idle throughout the trajectory. *)
    assert (Hfree : forall k, Alloc.in_flight_free (snd (Inf.alloc_traj ast0 A0 k)) = false).
    { intros k. apply (Inf.in_flight_free_idle_alloc_traj ast0 A0 k). exact Hqf. }
    (* The aux at step n-1 is not AllocDone (n-1 < n). *)
    assert (Haux_n1 : Inf.pa_is_allocdone (fst (Inf.alloc_traj ast0 A0 (n - 1))) = false).
    { apply Haux_pre. lia. }
    (* Destruct the trajectory at step n-1. *)
    destruct (Inf.alloc_traj ast0 A0 (n - 1)) as [ast_n1 A_n1] eqn:Htraj_n1.
    (* Destruct the PA state at step n-1. *)
    destruct ast_n1 as [[ph_n1 rq_n1] alloc0_n1] eqn:Hast_n1.
    change (Inf.pa_is_allocdone (ph_n1, rq_n1, alloc0_n1) = false) in Haux_n1.
    (* Destruct the phase at step n-1. *)
    destruct ph_n1.
    - (* CheckReady: rq_n = Rq.step rq_n1. For rq_n = AllocDone _, rq_n1 = Allocating (k, nil). *)
      destruct rq_n1 as [[n1 sizes] | ndone].
      + (* rq_n1 = Allocating (n1, sizes). *)
        destruct sizes as [| sz].
        ++ (* rq_n1 = Allocating (n1, nil): the main case. *)
           (* The CheckReady phase feeds None to the allocator. *)
           assert (Hsnd_n : snd (Inf.alloc_traj ast0 A0 n) = Alloc.step A_n1 None None).
           {
             assert (HnS : n = S (n - 1)). { lia. }
             rewrite HnS.
             rewrite (Inf.alloc_traj_S ast0 A0 (n - 1)).
             repeat (rewrite let_pair_eq).
             rewrite Htraj_n1.
             cbn.
             unfold Inf.Ctrl.PA.pstep.
             cbn.
             reflexivity.
           }
           rewrite Hsnd_n.
           apply (Alloc.idle_alloc_preserves_quiescence A_n1 None).
           (* rq_n1 = Allocating (n1, nil) is produced only by Rq.consume in a Done step, *)
           (* so the predecessor phase (step n-2) is Done. Pin it. *)
           destruct (Inf.alloc_traj ast0 A0 (n - 2)) as [ast_n2 A_n2] eqn:Htraj_n2.
           destruct ast_n2 as [[ph_n2 rq_n2] alloc0_n2] eqn:Hast_n2.
           destruct ph_n2.
           +++ (* CheckReady: Rq.step never yields Allocating (n1, nil). Contradiction. *)
               exfalso.
               assert (Haux_eq : Inf.Ctrl.PA.Rq.step rq_n2 = Allocating (n1, nil)).
               {
                 assert (HnS2 : n - 1 = S (n - 2)). { lia. }
                 rewrite HnS2 in Htraj_n1.
                 rewrite (Inf.alloc_traj_S ast0 A0 (n - 2)) in Htraj_n1.
                 repeat (rewrite let_pair_eq in Htraj_n1).
                 rewrite Htraj_n2 in Htraj_n1.
                 cbn in Htraj_n1.
                 unfold Inf.Ctrl.PA.pstep in Htraj_n1.
                 cbn in Htraj_n1.
                 injection Htraj_n1 as _ Haux _ _.
                 exact Haux.
               }
               destruct rq_n2 as [[n2 sizes2] | ndone2].
               --- destruct sizes2 as [| sz2].
                   cbn in Haux_eq. discriminate Haux_eq.
                   cbn in Haux_eq. discriminate Haux_eq.
               --- cbn in Haux_eq. discriminate Haux_eq.
           +++ (* Request: Rq.step never yields Allocating (n1, nil). Contradiction. *)
               exfalso.
               assert (Haux_eq : Inf.Ctrl.PA.Rq.step rq_n2 = Allocating (n1, nil)).
               {
                 assert (HnS2 : n - 1 = S (n - 2)). { lia. }
                 rewrite HnS2 in Htraj_n1.
                 rewrite (Inf.alloc_traj_S ast0 A0 (n - 2)) in Htraj_n1.
                 repeat (rewrite let_pair_eq in Htraj_n1).
                 rewrite Htraj_n2 in Htraj_n1.
                 cbn in Htraj_n1.
                 unfold Inf.Ctrl.PA.pstep in Htraj_n1.
                 cbn in Htraj_n1.
                 injection Htraj_n1 as _ Haux _ _.
                 exact Haux.
               }
               destruct rq_n2 as [[n2 sizes2] | ndone2].
               --- destruct sizes2 as [| sz2].
                   cbn in Haux_eq. discriminate Haux_eq.
                   cbn in Haux_eq. discriminate Haux_eq.
               --- cbn in Haux_eq. discriminate Haux_eq.
           +++ (* Wait: Rq.step never yields Allocating (n1, nil). Contradiction. *)
               exfalso.
               assert (Haux_eq : Inf.Ctrl.PA.Rq.step rq_n2 = Allocating (n1, nil)).
               {
                 assert (HnS2 : n - 1 = S (n - 2)). { lia. }
                 rewrite HnS2 in Htraj_n1.
                 rewrite (Inf.alloc_traj_S ast0 A0 (n - 2)) in Htraj_n1.
                 repeat (rewrite let_pair_eq in Htraj_n1).
                 rewrite Htraj_n2 in Htraj_n1.
                 cbn in Htraj_n1.
                 unfold Inf.Ctrl.PA.pstep in Htraj_n1.
                 cbn in Htraj_n1.
                 injection Htraj_n1 as _ Haux _ _.
                 exact Haux.
               }
               destruct rq_n2 as [[n2 sizes2] | ndone2].
               --- destruct sizes2 as [| sz2].
                   cbn in Haux_eq. discriminate Haux_eq.
                   cbn in Haux_eq. discriminate Haux_eq.
               --- cbn in Haux_eq. discriminate Haux_eq.
           +++ (* Done: the predecessor is Done. The Done step feeds None to the allocator. *)
               assert (Hsnd_n1 : A_n1 = Alloc.step A_n2 None None).
               {
                 assert (HnS2 : n - 1 = S (n - 2)). { lia. }
                 rewrite HnS2 in Htraj_n1.
                 rewrite (Inf.alloc_traj_S ast0 A0 (n - 2)) in Htraj_n1.
                 repeat (rewrite let_pair_eq in Htraj_n1).
                 rewrite Htraj_n2 in Htraj_n1.
                 cbn in Htraj_n1.
                 unfold Inf.Ctrl.PA.pstep in Htraj_n1.
                 cbn in Htraj_n1.
                 destruct (Inf.Ctrl.PA.Rp.out A_n2 (Inf.Ctrl.PA.Rq.req rq_n2)) as [s |].
                 - cbn in Htraj_n1.
                   injection Htraj_n1 as _ _ H4.
                   change (Alloc.step A_n2 None None = A_n1) in H4.
                   exact (eq_sym H4).
                 - cbn in Htraj_n1.
                   injection Htraj_n1 as _ _ H4.
                   change (Alloc.step A_n2 None None = A_n1) in H4.
                   exact (eq_sym H4).
               }
               rewrite Hsnd_n1.
               apply (Alloc.idle_alloc_preserves_quiescence A_n2 None).
               (* Pin the trajectory at step n-3. *)
               destruct (Inf.alloc_traj ast0 A0 (n - 3)) as [ast_n3 A_n3] eqn:Htraj_n3.
               destruct ast_n3 as [[ph_n3 rq_n3] alloc0_n3] eqn:Hast_n3.
               (* in_flight_free A_n3 = false. *)
               assert (Hfree_n3 : Alloc.in_flight_free A_n3 = false).
               {
                 pose proof (Hfree (n - 3)) as Hf.
                 rewrite Htraj_n3 in Hf.
                 cbn in Hf.
                 exact Hf.
               }
               destruct ph_n3.
               ++++ (* CheckReady: cannot reach Done. *)
                   exfalso.
                   destruct (n - 2) as [ | n2'] eqn:Hn2.
                   +++++ (* n - 2 = 0: with n > 1, n = 2, so n - 3 = 0 = n - 2: *)
                         (* steps n-2 and n-3 are the same step, Done <> CheckReady. *)
                       assert (Hn3 : n - 3 = 0). { lia. }
                       rewrite Hn3 in Htraj_n3.
                       rewrite Htraj_n2 in Htraj_n3.
                       injection Htraj_n3 as Haux _.
                       discriminate Haux.
                   +++++ (* n - 2 = S n2' (n >= 3): the usual window law. *)
                       assert (Hn2' : n2' = n - 3). { lia. }
                       rewrite Hn2' in Htraj_n2.
                       rewrite (Inf.alloc_traj_S ast0 A0 (n - 3)) in Htraj_n2.
                       repeat (rewrite let_pair_eq in Htraj_n2).
                       rewrite Htraj_n3 in Htraj_n2.
                       cbn in Htraj_n2.
                       unfold Inf.Ctrl.PA.pstep in Htraj_n2.
                       cbn in Htraj_n2.
                       injection Htraj_n2 as H1 _ _ _.
                       destruct (Inf.Ctrl.PA.Rq.req rq_n3) as [sz3 |].
                       ++++++ destruct (Inf.Ctrl.PA.Rp.in_flight A_n3) eqn:Hinf.
                              +++++++ cbn in H1. discriminate H1.
                              +++++++ cbn in H1. discriminate H1.
                       ++++++ cbn in H1. discriminate H1.
               ++++ (* Request: the request step. Window laws. *)
                   (* n >= 3: if n - 2 = 0 then n = 2 and steps n-2, n-3 coincide, *)
                   (* so ph_n2 = ph_n3, but Done <> Request. *)
                   assert (HnS3 : n - 2 = S (n - 3)).
                   {
                     destruct (n - 2) as [ | n2'] eqn:Hn2.
                     - (* n - 2 = 0: n = 2, so n - 3 = 0 = n - 2: same step. *)
                       exfalso.
                       assert (Hn3 : n - 3 = 0). { lia. }
                       rewrite Hn3 in Htraj_n3.
                       rewrite Htraj_n2 in Htraj_n3.
                       injection Htraj_n3 as Haux _.
                       discriminate Haux.
                     - lia.
                   }
                   (* The request step feeds Some sz to the allocator. *)
                   assert (Hsnd_n2 : A_n2 = Alloc.step A_n3 (Inf.Ctrl.PA.Rq.req rq_n3) None).
                   {
                     rewrite HnS3 in Htraj_n2.
                     rewrite (Inf.alloc_traj_S ast0 A0 (n - 3)) in Htraj_n2.
                     repeat (rewrite let_pair_eq in Htraj_n2).
                     rewrite Htraj_n3 in Htraj_n2.
                     cbn in Htraj_n2.
                     unfold Inf.Ctrl.PA.pstep in Htraj_n2.
                     cbn in Htraj_n2.
                     injection Htraj_n2 as _ _ _ H4.
                     exact (eq_sym H4).
                   }
                   (* The phase became Done, so the response was Some. *)
                   assert (Hreq : Inf.Ctrl.PA.Rq.req rq_n3 <> None).
                   {
                     intro Hreq_none.
                     (* ph_n2 = Done implies pa_is_allocdone at step n-2 is true,
                        which contradicts Haux_pre (false for all k < n). *)
                     assert (Hdone_n2 : Inf.pa_is_allocdone (fst (Inf.alloc_traj ast0 A0 (n - 2))) = true).
                     {
                       (* rq_n2 = Rq.step rq_n3 (the Request phase feeds step rq_n3
                          to the next state). *)
                       assert (Hrq_n2 : rq_n2 = Inf.Ctrl.PA.Rq.step rq_n3).
                       {
                         rewrite HnS3 in Htraj_n2.
                         rewrite (Inf.alloc_traj_S ast0 A0 (n - 3)) in Htraj_n2.
                         repeat (rewrite let_pair_eq in Htraj_n2).
                         rewrite Htraj_n3 in Htraj_n2.
                         cbn in Htraj_n2.
                         unfold Inf.Ctrl.PA.pstep in Htraj_n2.
                         cbn in Htraj_n2.
                         injection Htraj_n2 as _ Hrq _ _.
                         exact (eq_sym Hrq).
                       }
                       unfold Inf.pa_is_allocdone.
                       rewrite Htraj_n2.
                       cbn.
                       rewrite Hrq_n2.
                       (* Hreq_none (req rq_n3 = None) pins rq_n3 to
                          Allocating (n3, nil) or AllocDone n3; in both cases
                          Rq.step rq_n3 = AllocDone _, hence rq_n2 is AllocDone. *)
                       destruct rq_n3 as [[n3 sizes3] | n3done].
                       { (* rq_n3 = Allocating (n3, sizes3). *)
                         destruct sizes3 as [ | sz3 sizes3'].
                         { (* sizes3 = nil: step finalizes to AllocDone n3. *)
                           cbn. reflexivity. }
                         { (* sizes3 = sz3 :: _: req rq_n3 = Some sz3, contradicts Hreq_none. *)
                           exfalso.
                           cbn in Hreq_none.
                           discriminate Hreq_none. }
                       }
                       { (* rq_n3 = AllocDone n3done: step is the identity. *)
                         cbn. reflexivity. }
                     }
                     assert (Hnotdone : Inf.pa_is_allocdone (fst (Inf.alloc_traj ast0 A0 (n - 2))) = false).
                     { apply (Haux_pre (n - 2)). lia. }
                     rewrite Hdone_n2 in Hnotdone.
                     discriminate Hnotdone.
                   }
                   destruct (Inf.Ctrl.PA.Rq.req rq_n3) as [sz3 |] eqn:Hreq_destr.
                   +++++ (* Some sz3: the main case. *)
                   assert (Hout : Inf.Ctrl.PA.Rp.out A_n3 (Some sz3) <> None).
                   {
                     intro Heq.
                     rewrite HnS3 in Htraj_n2.
                     rewrite (Inf.alloc_traj_S ast0 A0 (n - 3)) in Htraj_n2.
                     repeat (rewrite let_pair_eq in Htraj_n2).
                     rewrite Htraj_n3 in Htraj_n2.
                     cbn in Htraj_n2.
                     unfold Inf.Ctrl.PA.pstep in Htraj_n2.
                     cbn in Htraj_n2.
                     rewrite Hreq_destr in Htraj_n2.
                     rewrite Heq in Htraj_n2.
                     cbn in Htraj_n2.
                     injection Htraj_n2 as H1 _ _ _.
                     cbn in H1. discriminate H1.
                   }
                   unfold Inf.Ctrl.PA.Rp.out in Hout.
                   (* in_flight_alloc A_n3 = true (quiescent_no_response, contraposed). *)
                   assert (Hnot_false : Alloc.in_flight_alloc A_n3 = false -> False).
                   {
                     intro Hcontra.
                     apply Hout.
                     apply (Alloc.quiescent_no_response A_n3 sz3).
                     - exact Hcontra.
                     - exact Hfree_n3.
                   }
                   assert (Halloc_true : Alloc.in_flight_alloc A_n3 = true).
                   {
                     destruct (Alloc.in_flight_alloc A_n3) eqn:Hia.
                     - reflexivity.
                     - exfalso. apply Hnot_false. reflexivity.
                   }
                   (* in_flight_alloc A_n2 = false (clearing conjunct). *)
                   assert (Halloc_false : Alloc.in_flight_alloc A_n2 = false).
                   {
                     rewrite Hsnd_n2.
                     exact (proj2 (proj2 (Alloc.in_flight_alloc_consistent)
                       A_n3 (Some sz3) None) Halloc_true Hout).
                   }
                   exact Halloc_false.
                   +++++ (* None: contradicts Hreq. *)
                   exfalso.
                   apply Hreq.
                   reflexivity.
               ++++ (* Wait: the request step. Window laws. *)
                   (* Same as Request. *)
                   assert (HnS3 : n - 2 = S (n - 3)).
                   {
                     destruct (n - 2) as [ | n2'] eqn:Hn2.
                     - (* n - 2 = 0: n = 2, so n - 3 = 0 = n - 2: same step. *)
                       exfalso.
                       assert (Hn3 : n - 3 = 0). { lia. }
                       rewrite Hn3 in Htraj_n3.
                       rewrite Htraj_n2 in Htraj_n3.
                       injection Htraj_n3 as Haux _.
                       discriminate Haux.
                     - lia.
                   }
                   (* The request step feeds Some sz to the allocator. *)
                   assert (Hsnd_n2 : A_n2 = Alloc.step A_n3 (Inf.Ctrl.PA.Rq.req rq_n3) None).
                   {
                     rewrite HnS3 in Htraj_n2.
                     rewrite (Inf.alloc_traj_S ast0 A0 (n - 3)) in Htraj_n2.
                     repeat (rewrite let_pair_eq in Htraj_n2).
                     rewrite Htraj_n3 in Htraj_n2.
                     cbn in Htraj_n2.
                     unfold Inf.Ctrl.PA.pstep in Htraj_n2.
                     cbn in Htraj_n2.
                     injection Htraj_n2 as _ _ _ H4.
                     exact (eq_sym H4).
                   }
                   (* The phase became Done, so the response was Some. *)
                   assert (Hreq : Inf.Ctrl.PA.Rq.req rq_n3 <> None).
                   {
                     intro Hreq_none.
                     (* ph_n2 = Done implies pa_is_allocdone at step n-2 is true,
                        which contradicts Haux_pre (false for all k < n). *)
                     assert (Hdone_n2 : Inf.pa_is_allocdone (fst (Inf.alloc_traj ast0 A0 (n - 2))) = true).
                     {
                       (* rq_n2 = Rq.step rq_n3 (the Wait phase feeds step rq_n3
                          to the next state). *)
                       assert (Hrq_n2 : rq_n2 = Inf.Ctrl.PA.Rq.step rq_n3).
                       {
                         rewrite HnS3 in Htraj_n2.
                         rewrite (Inf.alloc_traj_S ast0 A0 (n - 3)) in Htraj_n2.
                         repeat (rewrite let_pair_eq in Htraj_n2).
                         rewrite Htraj_n3 in Htraj_n2.
                         cbn in Htraj_n2.
                         unfold Inf.Ctrl.PA.pstep in Htraj_n2.
                         cbn in Htraj_n2.
                         injection Htraj_n2 as _ Hrq _ _.
                         exact (eq_sym Hrq).
                       }
                       unfold Inf.pa_is_allocdone.
                       rewrite Htraj_n2.
                       cbn.
                       rewrite Hrq_n2.
                       (* Hreq_none (req rq_n3 = None) pins rq_n3 to
                          Allocating (n3, nil) or AllocDone n3; in both cases
                          Rq.step rq_n3 = AllocDone _, hence rq_n2 is AllocDone. *)
                       destruct rq_n3 as [[n3 sizes3] | n3done].
                       { (* rq_n3 = Allocating (n3, sizes3). *)
                         destruct sizes3 as [ | sz3 sizes3'].
                         { (* sizes3 = nil: step finalizes to AllocDone n3. *)
                           cbn. reflexivity. }
                         { (* sizes3 = sz3 :: _: req rq_n3 = Some sz3, contradicts Hreq_none. *)
                           exfalso.
                           cbn in Hreq_none.
                           discriminate Hreq_none. }
                       }
                       { (* rq_n3 = AllocDone n3done: step is the identity. *)
                         cbn. reflexivity. }
                     }
                     assert (Hnotdone : Inf.pa_is_allocdone (fst (Inf.alloc_traj ast0 A0 (n - 2))) = false).
                     { apply (Haux_pre (n - 2)). lia. }
                     rewrite Hdone_n2 in Hnotdone.
                     discriminate Hnotdone.
                   }
                   destruct (Inf.Ctrl.PA.Rq.req rq_n3) as [sz3 |] eqn:Hreq_destr.
                   +++++ (* Some sz3: the main case. *)
                   assert (Hout : Inf.Ctrl.PA.Rp.out A_n3 (Some sz3) <> None).
                   {
                     intro Heq.
                     rewrite HnS3 in Htraj_n2.
                     rewrite (Inf.alloc_traj_S ast0 A0 (n - 3)) in Htraj_n2.
                     repeat (rewrite let_pair_eq in Htraj_n2).
                     rewrite Htraj_n3 in Htraj_n2.
                     cbn in Htraj_n2.
                     unfold Inf.Ctrl.PA.pstep in Htraj_n2.
                     cbn in Htraj_n2.
                     rewrite Hreq_destr in Htraj_n2.
                     rewrite Heq in Htraj_n2.
                     cbn in Htraj_n2.
                     injection Htraj_n2 as H1 _ _ _.
                     cbn in H1. discriminate H1.
                   }
                   unfold Inf.Ctrl.PA.Rp.out in Hout.
                   (* in_flight_alloc A_n3 = true (quiescent_no_response, contraposed). *)
                   assert (Hnot_false : Alloc.in_flight_alloc A_n3 = false -> False).
                   {
                     intro Hcontra.
                     apply Hout.
                     apply (Alloc.quiescent_no_response A_n3 sz3).
                     - exact Hcontra.
                     - exact Hfree_n3.
                   }
                   assert (Halloc_true : Alloc.in_flight_alloc A_n3 = true).
                   {
                     destruct (Alloc.in_flight_alloc A_n3) eqn:Hia.
                     - reflexivity.
                     - exfalso. apply Hnot_false. reflexivity.
                   }
                   (* in_flight_alloc A_n2 = false (clearing conjunct). *)
                   assert (Halloc_false : Alloc.in_flight_alloc A_n2 = false).
                   {
                     rewrite Hsnd_n2.
                     exact (proj2 (proj2 (Alloc.in_flight_alloc_consistent)
                       A_n3 (Some sz3) None) Halloc_true Hout).
                   }
                   exact Halloc_false.
                   +++++ (* None: contradicts Hreq. *)
                   exfalso.
                   apply Hreq.
                   reflexivity.
               ++++ (* Done: cannot reach Done from Done. *)
                   destruct (n - 2) as [ | n2'] eqn:Hn2.
                   +++++ (* n - 2 = 0: n = 2, so A_n2 = A0 and the goal is Hqa. *)
                       cbn in Htraj_n2.
                       injection Htraj_n2 as _ HA.
                       rewrite <- HA.
                       exact Hqa.
                   +++++ (* n - 2 = S n2' (n >= 3): Done never follows Done. *)
                       exfalso.
                       assert (Hn2' : n2' = n - 3). { lia. }
                       rewrite Hn2' in Htraj_n2.
                       rewrite (Inf.alloc_traj_S ast0 A0 (n - 3)) in Htraj_n2.
                       repeat (rewrite let_pair_eq in Htraj_n2).
                       rewrite Htraj_n3 in Htraj_n2.
                       cbn in Htraj_n2.
                       unfold Inf.Ctrl.PA.pstep in Htraj_n2.
                       cbn in Htraj_n2.
                       destruct (Inf.Ctrl.PA.Rp.out A_n3 (Inf.Ctrl.PA.Rq.req rq_n3)) as [ds |].
                       ++++++ cbn in Htraj_n2.
                              injection Htraj_n2 as H1 _ _ _.
                              discriminate H1.
                       ++++++ cbn in Htraj_n2.
                              injection Htraj_n2 as H1 _ _ _.
                              discriminate H1.
        ++ (* rq_n1 = Allocating (n1, sz::_): Rq.step is identity, not AllocDone. Contradiction. *)
           exfalso.
           assert (Hrq_n : Inf.pa_aux (fst (Inf.alloc_traj ast0 A0 n)) = Allocating (n1, sz :: sizes)).
           {
             assert (HnS : n = S (n - 1)). { lia. }
             rewrite HnS.
             rewrite (Inf.alloc_traj_S ast0 A0 (n - 1)).
             repeat (rewrite let_pair_eq).
             rewrite Htraj_n1.
             subst ast_n1.
             cbn.
             reflexivity.
           }
           unfold Inf.pa_is_allocdone in Hauxn.
           rewrite Hrq_n in Hauxn.
           cbn in Hauxn.
           discriminate Hauxn.
      + (* rq_n1 = AllocDone ndone: contradicts Haux_n1. *)
        exfalso.
        cbn in Haux_n1. discriminate Haux_n1.
    - (* Request: rq_n = Rq.step rq_n1. For rq_n = AllocDone _, rq_n1 = Allocating (k, nil), *)
      (* which implies ph_n1 = CheckReady. Contradiction. *)
      exfalso.
      destruct rq_n1 as [[n1 sizes] | ndone].
      + destruct sizes as [| sz].
        ++ (* nil: rq_n1 = Allocating (n1, nil) implies ph_n1 = CheckReady. *)
           (* rq_n1 = Allocating (n1, nil) is produced only by Rq.consume in a Done step, *)
           (* so ph_n2 = Done, which implies ph_n1 = CheckReady. Contradiction. *)
           destruct (Inf.alloc_traj ast0 A0 (n - 2)) as [ast_n2 A_n2] eqn:Htraj_n2.
           destruct ast_n2 as [[ph_n2 rq_n2] alloc0_n2] eqn:Hast_n2.
           destruct ph_n2.
           +++ (* CheckReady/Request/Wait: Rq.step never yields Allocating (n1, nil). *)
               exfalso.
               assert (Haux_eq : Inf.Ctrl.PA.Rq.step rq_n2 = Allocating (n1, nil)).
               {
                 assert (HnS2 : n - 1 = S (n - 2)). { lia. }
                 rewrite HnS2 in Htraj_n1.
                 rewrite (Inf.alloc_traj_S ast0 A0 (n - 2)) in Htraj_n1.
                 repeat (rewrite let_pair_eq in Htraj_n1).
                 rewrite Htraj_n2 in Htraj_n1.
                 cbn in Htraj_n1.
                 unfold Inf.Ctrl.PA.pstep in Htraj_n1.
                 cbn in Htraj_n1.
                 injection Htraj_n1 as _ Haux _ _.
                 exact Haux.
               }
               destruct rq_n2 as [[n2 sizes2] | ndone2].
               --- destruct sizes2 as [| sz2].
                   cbn in Haux_eq. discriminate Haux_eq.
                   cbn in Haux_eq. discriminate Haux_eq.
               --- cbn in Haux_eq. discriminate Haux_eq.
           +++ (* Request: same. *)
               exfalso.
               assert (Haux_eq : Inf.Ctrl.PA.Rq.step rq_n2 = Allocating (n1, nil)).
               {
                 assert (HnS2 : n - 1 = S (n - 2)). { lia. }
                 rewrite HnS2 in Htraj_n1.
                 rewrite (Inf.alloc_traj_S ast0 A0 (n - 2)) in Htraj_n1.
                 repeat (rewrite let_pair_eq in Htraj_n1).
                 rewrite Htraj_n2 in Htraj_n1.
                 cbn in Htraj_n1.
                 unfold Inf.Ctrl.PA.pstep in Htraj_n1.
                 cbn in Htraj_n1.
                 injection Htraj_n1 as _ Haux _ _.
                 exact Haux.
               }
               destruct rq_n2 as [[n2 sizes2] | ndone2].
               --- destruct sizes2 as [| sz2].
                   cbn in Haux_eq. discriminate Haux_eq.
                   cbn in Haux_eq. discriminate Haux_eq.
               --- cbn in Haux_eq. discriminate Haux_eq.
           +++ (* Wait: same. *)
               exfalso.
               assert (Haux_eq : Inf.Ctrl.PA.Rq.step rq_n2 = Allocating (n1, nil)).
               {
                 assert (HnS2 : n - 1 = S (n - 2)). { lia. }
                 rewrite HnS2 in Htraj_n1.
                 rewrite (Inf.alloc_traj_S ast0 A0 (n - 2)) in Htraj_n1.
                 repeat (rewrite let_pair_eq in Htraj_n1).
                 rewrite Htraj_n2 in Htraj_n1.
                 cbn in Htraj_n1.
                 unfold Inf.Ctrl.PA.pstep in Htraj_n1.
                 cbn in Htraj_n1.
                 injection Htraj_n1 as _ Haux _ _.
                 exact Haux.
               }
               destruct rq_n2 as [[n2 sizes2] | ndone2].
               --- destruct sizes2 as [| sz2].
                   cbn in Haux_eq. discriminate Haux_eq.
                   cbn in Haux_eq. discriminate Haux_eq.
               --- cbn in Haux_eq. discriminate Haux_eq.
           +++ (* Done: ph_n1 = CheckReady. Contradiction (ph_n1 = Request). *)
               exfalso.
               assert (HnS2 : n - 1 = S (n - 2)). { lia. }
               rewrite HnS2 in Htraj_n1.
               rewrite (Inf.alloc_traj_S ast0 A0 (n - 2)) in Htraj_n1.
               repeat (rewrite let_pair_eq in Htraj_n1).
               rewrite Htraj_n2 in Htraj_n1.
               cbn in Htraj_n1.
               unfold Inf.Ctrl.PA.pstep in Htraj_n1.
               cbn in Htraj_n1.
               destruct (Inf.Ctrl.PA.Rp.out A_n2 (Inf.Ctrl.PA.Rq.req rq_n2)) as [s |].
               { cbn in Htraj_n1.
                 injection Htraj_n1 as H1 _ _ _.
                 cbn in H1. discriminate H1. }
               { cbn in Htraj_n1.
                 injection Htraj_n1 as H1 _ _ _.
                 cbn in H1. discriminate H1. }
        ++ (* sz::_: Rq.step is identity, not AllocDone. Contradiction. *)
           exfalso.
           assert (Hrq_n : Inf.pa_aux (fst (Inf.alloc_traj ast0 A0 n)) = Allocating (n1, sz :: sizes)).
           {
             assert (HnS : n = S (n - 1)). { lia. }
             rewrite HnS.
             rewrite (Inf.alloc_traj_S ast0 A0 (n - 1)).
             repeat (rewrite let_pair_eq).
             rewrite Htraj_n1.
             subst ast_n1.
             cbn.
             reflexivity.
           }
           unfold Inf.pa_is_allocdone in Hauxn.
           rewrite Hrq_n in Hauxn.
           cbn in Hauxn.
           discriminate Hauxn.
      + (* AllocDone: contradicts Haux_n1. *)
        exfalso.
        cbn in Haux_n1. discriminate Haux_n1.
    - (* Wait: same as Request. *)
      exfalso.
      destruct rq_n1 as [[n1 sizes] | ndone].
      + destruct sizes as [| sz].
        ++ (* nil: rq_n1 = Allocating (n1, nil) implies ph_n1 = CheckReady. Contradiction. *)
           destruct (Inf.alloc_traj ast0 A0 (n - 2)) as [ast_n2 A_n2] eqn:Htraj_n2.
           destruct ast_n2 as [[ph_n2 rq_n2] alloc0_n2] eqn:Hast_n2.
           destruct ph_n2.
           +++ exfalso.
               assert (Haux_eq : Inf.Ctrl.PA.Rq.step rq_n2 = Allocating (n1, nil)).
               {
                 assert (HnS2 : n - 1 = S (n - 2)). { lia. }
                 rewrite HnS2 in Htraj_n1.
                 rewrite (Inf.alloc_traj_S ast0 A0 (n - 2)) in Htraj_n1.
                 repeat (rewrite let_pair_eq in Htraj_n1).
                 rewrite Htraj_n2 in Htraj_n1.
                 cbn in Htraj_n1.
                 unfold Inf.Ctrl.PA.pstep in Htraj_n1.
                 cbn in Htraj_n1.
                 injection Htraj_n1 as _ Haux _ _.
                 exact Haux.
               }
               destruct rq_n2 as [[n2 sizes2] | ndone2].
               --- destruct sizes2 as [| sz2].
                   cbn in Haux_eq. discriminate Haux_eq.
                   cbn in Haux_eq. discriminate Haux_eq.
               --- cbn in Haux_eq. discriminate Haux_eq.
           +++ exfalso.
               assert (Haux_eq : Inf.Ctrl.PA.Rq.step rq_n2 = Allocating (n1, nil)).
               {
                 assert (HnS2 : n - 1 = S (n - 2)). { lia. }
                 rewrite HnS2 in Htraj_n1.
                 rewrite (Inf.alloc_traj_S ast0 A0 (n - 2)) in Htraj_n1.
                 repeat (rewrite let_pair_eq in Htraj_n1).
                 rewrite Htraj_n2 in Htraj_n1.
                 cbn in Htraj_n1.
                 unfold Inf.Ctrl.PA.pstep in Htraj_n1.
                 cbn in Htraj_n1.
                 injection Htraj_n1 as _ Haux _ _.
                 exact Haux.
               }
               destruct rq_n2 as [[n2 sizes2] | ndone2].
               --- destruct sizes2 as [| sz2].
                   cbn in Haux_eq. discriminate Haux_eq.
                   cbn in Haux_eq. discriminate Haux_eq.
               --- cbn in Haux_eq. discriminate Haux_eq.
           +++ exfalso.
               assert (Haux_eq : Inf.Ctrl.PA.Rq.step rq_n2 = Allocating (n1, nil)).
               {
                 assert (HnS2 : n - 1 = S (n - 2)). { lia. }
                 rewrite HnS2 in Htraj_n1.
                 rewrite (Inf.alloc_traj_S ast0 A0 (n - 2)) in Htraj_n1.
                 repeat (rewrite let_pair_eq in Htraj_n1).
                 rewrite Htraj_n2 in Htraj_n1.
                 cbn in Htraj_n1.
                 unfold Inf.Ctrl.PA.pstep in Htraj_n1.
                 cbn in Htraj_n1.
                 injection Htraj_n1 as _ Haux _ _.
                 exact Haux.
               }
               destruct rq_n2 as [[n2 sizes2] | ndone2].
               --- destruct sizes2 as [| sz2].
                   cbn in Haux_eq. discriminate Haux_eq.
                   cbn in Haux_eq. discriminate Haux_eq.
               --- cbn in Haux_eq. discriminate Haux_eq.
           +++ (* Done: ph_n1 = CheckReady. Contradiction (ph_n1 = Wait). *)
               exfalso.
               assert (HnS2 : n - 1 = S (n - 2)). { lia. }
               rewrite HnS2 in Htraj_n1.
               rewrite (Inf.alloc_traj_S ast0 A0 (n - 2)) in Htraj_n1.
               repeat (rewrite let_pair_eq in Htraj_n1).
               rewrite Htraj_n2 in Htraj_n1.
               cbn in Htraj_n1.
               unfold Inf.Ctrl.PA.pstep in Htraj_n1.
               cbn in Htraj_n1.
               destruct (Inf.Ctrl.PA.Rp.out A_n2 (Inf.Ctrl.PA.Rq.req rq_n2)) as [s |].
               { cbn in Htraj_n1.
                 injection Htraj_n1 as H1 _ _ _.
                 cbn in H1. discriminate H1. }
               { cbn in Htraj_n1.
                 injection Htraj_n1 as H1 _ _ _.
                 cbn in H1. discriminate H1. }
        ++ (* sz::_: Rq.step is identity, not AllocDone. Contradiction. *)
           exfalso.
           assert (Hrq_n : Inf.pa_aux (fst (Inf.alloc_traj ast0 A0 n)) = Allocating (n1, sz :: sizes)).
           {
             assert (HnS : n = S (n - 1)). { lia. }
             rewrite HnS.
             rewrite (Inf.alloc_traj_S ast0 A0 (n - 1)).
             repeat (rewrite let_pair_eq).
             rewrite Htraj_n1.
             subst ast_n1.
             cbn.
             reflexivity.
           }
           unfold Inf.pa_is_allocdone in Hauxn.
           rewrite Hrq_n in Hauxn.
           cbn in Hauxn.
           discriminate Hauxn.
      + (* AllocDone: contradicts Haux_n1. *)
        exfalso.
        cbn in Haux_n1. discriminate Haux_n1.
    - (* Done: rq_n = Rq.consume rq_n1 s or rq_n1. *)
      (* rq_n = AllocDone _. If out = None, rq_n = rq_n1 = AllocDone _, contradicting Haux_n1. *)
      (* If out = Some s, rq_n = Rq.consume rq_n1 s = AllocDone _, so rq_n1 = Allocating (k, nil) *)
      (* (since rq_n1 not AllocDone). This implies ph_n1 = CheckReady. Contradiction. *)
      exfalso.
      destruct (Inf.Ctrl.PA.Rp.out A_n1 (Inf.Ctrl.PA.Rq.req rq_n1)) as [s |] eqn:Hout.
      + (* Some s: rq_n = Rq.consume rq_n1 s = AllocDone _. *)
        destruct rq_n1 as [[n1 sizes] | ndone].
        { (* Allocating (n1, sizes). *)
          destruct sizes as [| sz].
          ++ (* nil: rq_n1 = Allocating (n1, nil). Rq.consume gives AllocDone n1. *)
             (* rq_n1 = Allocating (n1, nil) implies ph_n1 = CheckReady. Contradiction. *)
             destruct (Inf.alloc_traj ast0 A0 (n - 2)) as [ast_n2 A_n2] eqn:Htraj_n2.
             destruct ast_n2 as [[ph_n2 rq_n2] alloc0_n2] eqn:Hast_n2.
             destruct ph_n2.
             +++ exfalso.
                 assert (Haux_eq : Inf.Ctrl.PA.Rq.step rq_n2 = Allocating (n1, nil)).
                 {
                   assert (HnS2 : n - 1 = S (n - 2)). { lia. }
                   rewrite HnS2 in Htraj_n1.
                   rewrite (Inf.alloc_traj_S ast0 A0 (n - 2)) in Htraj_n1.
                   repeat (rewrite let_pair_eq in Htraj_n1).
                   rewrite Htraj_n2 in Htraj_n1.
                   cbn in Htraj_n1.
                   unfold Inf.Ctrl.PA.pstep in Htraj_n1.
                   cbn in Htraj_n1.
                   injection Htraj_n1 as _ Haux _ _.
                   exact Haux.
                 }
                 destruct rq_n2 as [[n2 sizes2] | ndone2].
                 --- destruct sizes2 as [| sz2].
                     cbn in Haux_eq. discriminate Haux_eq.
                     cbn in Haux_eq. discriminate Haux_eq.
                 --- cbn in Haux_eq. discriminate Haux_eq.
             +++ exfalso.
                 assert (Haux_eq : Inf.Ctrl.PA.Rq.step rq_n2 = Allocating (n1, nil)).
                 {
                   assert (HnS2 : n - 1 = S (n - 2)). { lia. }
                   rewrite HnS2 in Htraj_n1.
                   rewrite (Inf.alloc_traj_S ast0 A0 (n - 2)) in Htraj_n1.
                   repeat (rewrite let_pair_eq in Htraj_n1).
                   rewrite Htraj_n2 in Htraj_n1.
                   cbn in Htraj_n1.
                   unfold Inf.Ctrl.PA.pstep in Htraj_n1.
                   cbn in Htraj_n1.
                   injection Htraj_n1 as _ Haux _ _.
                   exact Haux.
                 }
                 destruct rq_n2 as [[n2 sizes2] | ndone2].
                 --- destruct sizes2 as [| sz2].
                     cbn in Haux_eq. discriminate Haux_eq.
                     cbn in Haux_eq. discriminate Haux_eq.
                 --- cbn in Haux_eq. discriminate Haux_eq.
             +++ exfalso.
                 assert (Haux_eq : Inf.Ctrl.PA.Rq.step rq_n2 = Allocating (n1, nil)).
                 {
                   assert (HnS2 : n - 1 = S (n - 2)). { lia. }
                   rewrite HnS2 in Htraj_n1.
                   rewrite (Inf.alloc_traj_S ast0 A0 (n - 2)) in Htraj_n1.
                   repeat (rewrite let_pair_eq in Htraj_n1).
                   rewrite Htraj_n2 in Htraj_n1.
                   cbn in Htraj_n1.
                   unfold Inf.Ctrl.PA.pstep in Htraj_n1.
                   cbn in Htraj_n1.
                   injection Htraj_n1 as _ Haux _ _.
                   exact Haux.
                 }
                 destruct rq_n2 as [[n2 sizes2] | ndone2].
                 --- destruct sizes2 as [| sz2].
                     cbn in Haux_eq. discriminate Haux_eq.
                     cbn in Haux_eq. discriminate Haux_eq.
                 --- cbn in Haux_eq. discriminate Haux_eq.
             +++ (* Done: ph_n1 = CheckReady. Contradiction (ph_n1 = Done). *)
                 exfalso.
                 assert (HnS2 : n - 1 = S (n - 2)). { lia. }
                 rewrite HnS2 in Htraj_n1.
                 rewrite (Inf.alloc_traj_S ast0 A0 (n - 2)) in Htraj_n1.
                 repeat (rewrite let_pair_eq in Htraj_n1).
                 rewrite Htraj_n2 in Htraj_n1.
                 cbn in Htraj_n1.
                 unfold Inf.Ctrl.PA.pstep in Htraj_n1.
                 cbn in Htraj_n1.
                 destruct (Inf.Ctrl.PA.Rp.out A_n2 (Inf.Ctrl.PA.Rq.req rq_n2)) as [s2 |].
                 - cbn in Htraj_n1.
                   injection Htraj_n1 as H1 _ _ _.
                   cbn in H1. discriminate H1.
                 - cbn in Htraj_n1.
                   injection Htraj_n1 as H1 _ _ _.
                   cbn in H1. discriminate H1.
          ++ (* sz::_: Rq.consume gives Allocating (S n1, sz::_) or Allocating (n1, sz::_), not AllocDone. *)
             exfalso.
             assert (Hrq_n : Inf.pa_aux (fst (Inf.alloc_traj ast0 A0 n)) =
               match Inf.Ctrl.PA.Rp.out A_n1 (Some sz) with
               | Some s' => Inf.Ctrl.PA.Rq.consume (Allocating (n1, sz :: sizes)) s'
               | None => Allocating (n1, sz :: sizes)
               end).
             {
               assert (HnS : n = S (n - 1)). { lia. }
               rewrite HnS.
               rewrite (Inf.alloc_traj_S ast0 A0 (n - 1)).
               repeat (rewrite let_pair_eq).
               rewrite Htraj_n1.
               subst ast_n1.
               unfold Inf.pa_aux.
               cbn.
               destruct (Inf.Ctrl.PA.Rp.out A_n1 (Some sz)) as [s0 |].
               - reflexivity.
               - reflexivity.
             }
             unfold Inf.pa_is_allocdone in Hauxn.
             rewrite Hrq_n in Hauxn.
             destruct (Inf.Ctrl.PA.Rp.out A_n1 (Some sz)) as [s' |].
             - destruct s' as [aok |].
               + cbn in Hauxn. discriminate Hauxn.
               + cbn in Hauxn. discriminate Hauxn.
             - cbn in Hauxn. discriminate Hauxn.
        }
        { (* AllocDone ndone: contradicts Haux_n1. *)
          exfalso.
          cbn in Haux_n1. discriminate Haux_n1.
        }
      + (* None: rq_n = rq_n1. Hauxn and Haux_n1 contradict. *)
        exfalso.
        assert (Hrq_n : Inf.pa_aux (fst (Inf.alloc_traj ast0 A0 n)) =
          match Inf.Ctrl.PA.Rp.out A_n1 (Inf.Ctrl.PA.Rq.req rq_n1) with
          | Some s' => Inf.Ctrl.PA.Rq.consume rq_n1 s'
          | None => rq_n1
          end).
        {
          assert (HnS : n = S (n - 1)). { lia. }
          rewrite HnS.
          rewrite (Inf.alloc_traj_S ast0 A0 (n - 1)).
          repeat (rewrite let_pair_eq).
          rewrite Htraj_n1.
          subst ast_n1.
          unfold Inf.pa_aux.
          cbn.
          destruct (Inf.Ctrl.PA.Rp.out A_n1 (Inf.Ctrl.PA.Rq.req rq_n1)) as [s0 |].
          - reflexivity.
          - reflexivity.
        }
        unfold Inf.pa_is_allocdone in Hauxn, Haux_n1.
        rewrite Hrq_n in Hauxn.
        rewrite Hout in Hauxn.
        cbn in Hauxn, Haux_n1.
        rewrite Hauxn in Haux_n1.
        discriminate Haux_n1.
  Qed.

  (** [reduce_progress_stay]: from a [well_configured] state in [CtlReduce]
      (protocol-local state [PLNone]), the controller reaches [CtlApply] within
      [Reducer.cycle_bound (cu_red s)] global cycles, **staying in [CtlReduce]**
      for every step [k < n]. This is [reduce_progress] with the stay property
      exposed (needed to carry the undriven parts — allocator and processor —
      through the [CtlReduce] phase). *)
  Lemma reduce_progress_stay (s : t) :
    well_configured s ->
    Inf.Ctrl.cu_ctl s = CtlReduce ->
    Inf.Ctrl.cu_proto s = Inf.Ctrl.PLNone ->
    exists n,
      n <= Reducer.cycle_bound (Inf.Ctrl.cu_red s)
      /\ (forall k, k < n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlReduce)
      /\ Inf.Ctrl.cu_ctl (iter Inf.step n s) = CtlApply.
  Proof.
    intros Hwc Hctl Hproto.
    (* Extract the CtlReduce preconditions from well_configured. *)
    unfold well_configured, Inf.Core.well_configured in Hwc.
    cbn in Hwc.
    rewrite Hctl in Hwc.
    cbn in Hwc.
    destruct Hwc as [Hbusy [Hdone0 [Hproc _]]].
    (* Reducer.progress: done becomes true within CB_R cycles. *)
    pose proof (Reducer.progress (Inf.Ctrl.cu_red s) Hbusy) as Hprog.
    destruct Hprog as [n0 [Hn0le Hn0]].
    (* P j = the reducer's done window at reducer step j. *)
    set (P := fun j : nat => Reducer.done (iter Reducer.step j (Inf.Ctrl.cu_red s))).
    assert (H0 : P 0 = false).
    { unfold P. cbn. exact Hdone0. }
    assert (Hpn0 : P n0 = true).
    { unfold P. exact Hn0. }
    (* P is monotone (done_sticky). *)
    assert (Hmono : forall k, P k = true -> P (S k) = true).
    { intros k Hpk.
      pose proof (Reducer.done_sticky (iter Reducer.step k (Inf.Ctrl.cu_red s)) Hpk) as Hst.
      unfold P.
      assert (Hiter : Reducer.done (iter Reducer.step (S k) (Inf.Ctrl.cu_red s))
                   = Reducer.done (Reducer.step (iter Reducer.step k (Inf.Ctrl.cu_red s)))).
      { rewrite (iter_S _ Reducer.step k (Inf.Ctrl.cu_red s)).
        rewrite (iter_comm _ Reducer.step k (Inf.Ctrl.cu_red s)).
        reflexivity. }
      rewrite Hiter.
      exact Hst. }
    pose proof (Inf.first_true P n0 Hmono H0 Hpn0) as Hfirst.
    destruct Hfirst as [m [Hm [Hpm Hj]]].
    (* m > 0: P m = true and P 0 = false. *)
    assert (Hmneq0 : m <> 0).
    { intro Hm0. subst m. rewrite H0 in Hpm. discriminate Hpm. }
    assert (Hmpos : 0 < m). { lia. }
    (* Stay: controller in CtlReduce for all steps <= m - 1. *)
    assert (Hdone_false : forall j, j <= m - 1 -> Reducer.done (iter Reducer.step j (Inf.Ctrl.cu_red s)) = false).
    { intros j Hjle.
      assert (Hjlt : j < m). { lia. }
      pose proof (Hj j Hjlt) as HjP.
      unfold P in HjP.
      exact HjP. }
    pose proof (Inf.reduce_stay_when_notdone s (m - 1) Hctl Hproto Hdone_false) as Hstay.
    assert (Hm1le : m - 1 <= m - 1). { lia. }
    pose proof (Hstay (m - 1) Hm1le) as Hstay_m1.
    destruct Hstay_m1 as [Hctl_m1 Hproto_m1].
    (* At step m - 1: the transition fires (P m = true). *)
    exists m.
    split.
    - (* m <= CB_R *)
      lia.
    - split.
      + (* forall k, k < m -> Ctrl.cu_ctl (iter step k s) = CtlReduce *)
        intros k Hk.
        assert (Hkle : k <= m - 1). { lia. }
        exact (proj1 (Hstay k Hkle)).
      + (* cu_ctl (iter step m s) = CtlApply *)
        assert (Hdrive : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive (iter Inf.step (m - 1) s)) = CtlReduce).
        { unfold Inf.Ctrl.cu_drive.
          rewrite Hctl_m1, Hproto_m1.
          cbn. reflexivity. }
        assert (Hdone_true : Inf.Ctrl.ctl_reduce_done (Inf.Ctrl.cu_drive (iter Inf.step (m - 1) s)) = true).
        { unfold Inf.Ctrl.ctl_reduce_done.
          assert (Hred_drive : Inf.Ctrl.cu_red (Inf.Ctrl.cu_drive (iter Inf.step (m - 1) s))
                             = Reducer.step (Inf.Ctrl.cu_red (iter Inf.step (m - 1) s))).
          { unfold Inf.Ctrl.cu_drive.
            rewrite Hctl_m1, Hproto_m1.
            cbn. reflexivity. }
          rewrite Hred_drive.
          pose proof (Inf.reduce_bridge s (m - 1) Hctl Hproto
                     (fun j Hj => proj1 (Hstay j Hj))) as Hbr.
          rewrite Hbr.
          assert (HstepS : Reducer.step (iter Reducer.step (m - 1) (Inf.Ctrl.cu_red s))
                        = iter Reducer.step m (Inf.Ctrl.cu_red s)).
          { assert (HmS : m = S (m - 1)). { lia. }
            assert (Hrhs : iter Reducer.step m (Inf.Ctrl.cu_red s)
                         = iter Reducer.step (S (m - 1)) (Inf.Ctrl.cu_red s)).
            { rewrite HmS at 1. reflexivity. }
            rewrite Hrhs.
            cbn.
            rewrite (iter_comm _ Reducer.step (m - 1) (Inf.Ctrl.cu_red s)).
            reflexivity. }
          rewrite HstepS.
          unfold P in Hpm.
          exact Hpm. }
        (* Normalize iter step m s to step (iter step (m-1) s) (m = S (m-1)). *)
        assert (HmS2 : m = S (m - 1)). { lia. }
        rewrite HmS2 at 1.
        rewrite (iter_S _ Inf.step (m - 1) s).
        rewrite (iter_comm _ Inf.step (m - 1) s).
        rewrite (Inf.step_ctl (iter Inf.step (m - 1) s)).
        unfold Inf.Ctrl.ctl_next_phase.
        rewrite Hdrive.
        cbn.
        rewrite Hdone_true.
        cbn.
        reflexivity.
  Qed.


  (** [reduce_alloc_proc_invariant_lt]: [cu_alloc] and [cu_proc] are preserved
      by [iter step n] when the controller is [CtlReduce] for all k < n (strict).
      This is the variant needed when the phase transitions at step n
      (e.g. CtlReduce -> CtlApply). *)
  Lemma reduce_alloc_proc_invariant_lt (s : t) (n : nat) :
    Inf.Ctrl.cu_ctl s = CtlReduce ->
    (forall k, k < n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlReduce) ->
    Inf.Ctrl.cu_alloc (iter Inf.step n s) = Inf.Ctrl.cu_alloc s /\
    Inf.Ctrl.cu_proc (iter Inf.step n s) = Inf.Ctrl.cu_proc s.
  Proof.
    intros Hctl Hstay.
    induction n as [| n' IH].
    - cbn. split; reflexivity.
    - (* n = S n'. *)
      assert (Hstay' : forall k, k < n' ->
        Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlReduce).
      { intros k Hk.
        apply Hstay. lia. }
      pose proof (IH Hstay') as Halloc_proc'.
      destruct Halloc_proc' as [Halloc' Hproc'].
      (* Halloc' : cu_alloc (iter step n' s) = cu_alloc s. *)
      (* Hproc' : cu_proc (iter step n' s) = cu_proc s. *)
      assert (Hctln' : Inf.Ctrl.cu_ctl (iter Inf.step n' s) = CtlReduce).
      { apply Hstay. lia. }
      pose proof (Inf.step_preserves_alloc_proc_in_reduce (iter Inf.step n' s) Hctln') as Hone.
      destruct Hone as [Halloc_one Hproc_one].
      (* Halloc_one : cu_alloc (step (iter step n' s)) = cu_alloc (iter step n' s). *)
      (* Hproc_one : cu_proc (step (iter step n' s)) = cu_proc (iter step n' s). *)
      (* iter step (S n') s = step (iter step n' s) by iter_S + iter_comm. *)
      assert (Hiter_S : iter Inf.step (S n') s = Inf.step (iter Inf.step n' s)).
      { rewrite (iter_S _ Inf.step n' s).
        rewrite (iter_comm _ Inf.step n' s).
        reflexivity. }
      split.
      + rewrite Hiter_S. rewrite Halloc_one. exact Halloc'.
      + rewrite Hiter_S. rewrite Hproc_one. exact Hproc'.
  Qed.

  (** [reduce_exit_proto_none]: at the **CtlApply entry** reached from a
      [CtlReduce] state (the machine stays in [CtlReduce] for steps [0..n-1]
      and transitions at step [n]), the protocol-local state is [PLNone]. The
      [CtlReduce -> CtlApply] transition of [cu_step] initializes the protocol
      to [PLNone] (see [step_reduce_eval]). *)
  Lemma reduce_exit_proto_none (s : t) (n : nat) :
    Inf.Ctrl.cu_ctl s = CtlReduce ->
    Inf.Ctrl.cu_proto s = Inf.Ctrl.PLNone ->
    (forall k, k < n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlReduce) ->
    Inf.Ctrl.cu_ctl (iter Inf.step n s) = CtlApply ->
    Inf.Ctrl.cu_proto (iter Inf.step n s) = Inf.Ctrl.PLNone.
  Proof.
    intros Hctl Hproto Hstay Hctln.
    induction n as [| n' IH].
    - (* n = 0: Ctrl.cu_ctl (iter step 0 s) = CtlApply and Ctrl.cu_ctl s = CtlReduce. Contradiction. *)
      cbn in Hctln.
      rewrite Hctl in Hctln.
      discriminate Hctln.
    - (* n = S n'. *)
      (* iter step (S n') s = step (iter step n' s). *)
      assert (Hiter_S : iter Inf.step (S n') s = Inf.step (iter Inf.step n' s)).
      { rewrite (iter_S _ Inf.step n' s).
        rewrite (iter_comm _ Inf.step n' s).
        reflexivity. }
      rewrite Hiter_S.
      rewrite Hiter_S in Hctln.
      (* Goal: Ctrl.cu_proto (step (iter step n' s)) = Ctrl.PLNone. *)
      (* Hctln : Ctrl.cu_ctl (step (iter step n' s)) = CtlApply. *)
      (* The previous state is in CtlReduce (stay fact). *)
      assert (Hctln' : Inf.Ctrl.cu_ctl (iter Inf.step n' s) = CtlReduce).
      { apply Hstay. lia. }
      (* cu_drive keeps the phase. *)
      assert (Hctl_drive : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive (iter Inf.step n' s)) = CtlReduce).
      { rewrite <- Hctln'. exact (Inf.cu_drive_preserves_ctl (iter Inf.step n' s)). }
      (* step_reduce_eval: the step is the CtlReduce branch of cu_step. *)
      assert (Hstep_eq : Inf.step (iter Inf.step n' s) =
        if Inf.Ctrl.ctl_reduce_done (Inf.Ctrl.cu_drive (iter Inf.step n' s))
        then Inf.Ctrl.mkCuState CtlApply Inf.Ctrl.PLNone
             (Inf.Ctrl.cu_alloc (Inf.Ctrl.cu_drive (iter Inf.step n' s)))
             (Inf.Ctrl.cu_stor (Inf.Ctrl.cu_drive (iter Inf.step n' s)))
             (Inf.Ctrl.cu_load (Inf.Ctrl.cu_drive (iter Inf.step n' s)))
             (Inf.Ctrl.cu_red (Inf.Ctrl.cu_drive (iter Inf.step n' s)))
             (Inf.Ctrl.cu_proc (Inf.Ctrl.cu_drive (iter Inf.step n' s)))
        else Inf.Ctrl.cu_drive (iter Inf.step n' s)).
      { exact (Inf.step_reduce_eval (iter Inf.step n' s) Hctl_drive). }
      rewrite Hstep_eq.
      rewrite Hstep_eq in Hctln.
      (* Goal: Ctrl.cu_proto (if ctl_reduce_done ... then mkCuState CtlApply PLNone ... else cu_drive ...) = PLNone. *)
      (* Hctln : Ctrl.cu_ctl (if ctl_reduce_done ... then mkCuState CtlApply PLNone ... else cu_drive ...) = CtlApply. *)
      destruct (Inf.Ctrl.ctl_reduce_done (Inf.Ctrl.cu_drive (iter Inf.step n' s))) eqn:Hd.
      + (* Transition fired: the new state is mkCuState CtlApply PLNone ... *)
        cbn. reflexivity.
      + (* No transition: the new state is cu_drive (iter step n' s) (in CtlReduce). Contradiction. *)
        cbn in Hctln.
        rewrite Hctl_drive in Hctln.
        discriminate Hctln.
  Qed.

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
      bounds and [X] is the free-port cycle bound two allocs ahead of the entry
      allocator. This is the tight analogue of [unit_progress_CtlReduce] (whose
      conclusion is the loose [global_cycle_bound s]); it is the reusable suffix
      needed by the early-phase lemmas (CtlAlloc / CtlAlloc / CtlPrepare /
      CtlGet) to sum a tight alloc-prefix bound with the reduce-suffix bound. *)
  Lemma reduce_suffix_tight (s : t) :
    well_configured s ->
    Inf.Ctrl.cu_ctl s = CtlReduce ->
    exists n, n <= (Reducer.cycle_bound (Inf.Ctrl.cu_red s)
                   + Processor.cycle_bound (Inf.Ctrl.cu_proc s)
                   + 2 * Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s) (Some (0, 0))
                   + 7) /\
              completed_reduction s (iter Inf.step n s).
  Proof.
    intros Hwc Hctl.
    (* Keep a copy of Hwc for reduce_progress_stay. *)
    assert (Hwc_orig : well_configured s).
    { exact Hwc. }
    (* Extract the conjuncts from well_configured (CtlReduce case: 7 conjuncts). *)
    unfold well_configured, Inf.Core.well_configured in Hwc.
    rewrite Hctl in Hwc.
    cbn in Hwc.
    destruct Hwc as [Hbusy [Hdone0 [Hproc [Hpf [Hpf2 [Hproto Hpa]]]]]].
    (* reduce_progress_stay: CtlReduce -> CtlApply (with bound + stay). *)
    pose proof (reduce_progress_stay s Hwc_orig Hctl Hproto) as Hr.
    destruct Hr as [n1 Hrest_r].
    destruct Hrest_r as [Hn1 Hrest_r2].
    destruct Hrest_r2 as [Hstay Hctl1].
    (* s1 = iter step n1 s is the CtlApply entry. *)
    set (s1 := iter Inf.step n1 s).
    assert (Hctl_s1 : Inf.Ctrl.cu_ctl s1 = CtlApply).
    { exact Hctl1. }
    (* Carry-through facts at the CtlApply entry. *)
    (* Proto: PLNone at the CtlApply entry. *)
    assert (Hproto_s1 : Inf.Ctrl.cu_proto s1 = Inf.Ctrl.PLNone).
    { exact (reduce_exit_proto_none s n1 Hctl Hproto Hstay Hctl1). }
    (* Alloc + Proc: preserved during CtlReduce. *)
    pose proof (reduce_alloc_proc_invariant_lt s n1 Hctl Hstay) as Halloc_proc.
    destruct Halloc_proc as [Halloc_s1 Hproc_s1].
    (* Processor.done at the CtlApply entry. *)
    assert (Hproc_done_s1 : Processor.done (Inf.Ctrl.cu_proc s1) = false).
    { change (Processor.done (Inf.Ctrl.cu_proc (iter Inf.step n1 s)) = false).
      rewrite Hproc_s1. exact Hproc. }
    (* apply_to_free1: CtlApply -> CtlFree1 (with bound + stay + proto transition). *)
    pose proof (Inf.apply_to_free1 s1 Hctl_s1 Hproto_s1 Hproc_done_s1) as Hatf.
    destruct Hatf as [n2 Hrest_atf].
    destruct Hrest_atf as [Hn2pos Hrest_atf2].
    destruct Hrest_atf2 as [Hn2 Hrest_atf3].
    destruct Hrest_atf3 as [Hstay2 Hrest_atf4].
    destruct Hrest_atf4 as [Hctl2 Hproto_atf].
    (* s2 = iter step n2 s1 is the CtlFree1 entry. *)
    set (s2 := iter Inf.step n2 s1).
    assert (Hctl_s2 : Inf.Ctrl.cu_ctl s2 = CtlFree1).
    { exact Hctl2. }
    (* The allocator is not driven during CtlApply (cu_drive only steps the processor). *)
    assert (Halloc_unchanged : Inf.Ctrl.cu_alloc s2 = Inf.Ctrl.cu_alloc s1).
    { exact (apply_alloc_invariant_lt s1 n2 Hctl_s1 Hstay2). }
    (* cu_alloc s1 = cu_alloc s (the allocator is not driven during CtlReduce). *)
    assert (Halloc_s1_eq : Inf.Ctrl.cu_alloc s1 = Inf.Ctrl.cu_alloc s).
    { exact Halloc_s1. }
    (* Carry-through: well_configured s2 (at the CtlFree1 entry). *)
    assert (Hwc_s2 : well_configured s2).
    { wc_reestablish s2 Hctl_s2. all: wc_close s2 Halloc_unchanged Halloc_s1_eq. }
    (* Keep a copy of Hwc_s2 for free1_progress. *)
    assert (Hwc_s2_orig : well_configured s2).
    { exact Hwc_s2. }
    (* Extract the CtlFree1 conjuncts (proto = PLFree (init_free_proto s2)). *)
    unfold well_configured, Inf.Core.well_configured in Hwc_s2.
    rewrite Hctl_s2 in Hwc_s2.
    cbn in Hwc_s2.
    destruct Hwc_s2 as [Hpa2 [Hpf2_2 [Hpf2_2_2 Hproto2]]].
    (* free1_progress: CtlFree1 -> CtlFree2. *)
    pose proof (Inf.free1_progress s2 Hwc_s2_orig Hctl_s2 Hproto2) as Hf1.
    destruct Hf1 as [n3 Hrest1].
    destruct Hrest1 as [Hn3 Hrest2].
    destruct Hrest2 as [Hctl3 Hrest3].
    destruct Hrest3 as [Hn3pos Hs3_proto].
    destruct Hs3_proto as [frst0' Hrest4].
    destruct Hrest4 as [t Hrest5].
    destruct Hrest5 as [Hproto3 Hrest6].
    destruct Hrest6 as [Haux3 Hrest7].
    destruct Hrest7 as [Hphase3 Hrest8].
    destruct Hrest8 as [Hfrst0_eq Hfirst_pend2].
    (* s3 = iter step n3 s2 is the CtlFree2 entry. *)
    set (s3 := iter Inf.step n3 s2).
    assert (Hctl_s3 : Inf.Ctrl.cu_ctl s3 = CtlFree2).
    { exact Hctl3. }
    (* Machine-level stay: the machine stays in CtlFree1 for every step k < n3. *)
    assert (Hstay_s2 : forall k, k < n3 -> Inf.Ctrl.cu_ctl (iter Inf.step k s2) = CtlFree1).
    {
      assert (Haux_false : forall j, j <= n3 - 1 ->
                 Inf.pf_is_pending2 (fst (Inf.free_traj (Inf.Ctrl.init_free_proto s2) (Inf.Ctrl.cu_alloc s2) j)) = false).
      { intros j Hjle.
        assert (Hjlt : j < n3). { lia. }
        exact (Hfirst_pend2 j Hjlt). }
      pose proof (Inf.free1_stay_when_pending s2 (Inf.Ctrl.init_free_proto s2) (n3 - 1)
                 Hctl_s2 Hproto2 Haux_false) as Hstay_le.
      intros k Hk.
      assert (Hkle : k <= n3 - 1). { lia. }
      exact (Hstay_le k Hkle).
    }
    (* cu_alloc s3 = snd (free_traj (init_free_proto s2) (cu_alloc s2) n3). *)
    assert (Halloc_s3_traj :
      Inf.Ctrl.cu_alloc s3 = snd (Inf.free_traj (Inf.Ctrl.init_free_proto s2) (Inf.Ctrl.cu_alloc s2) n3)).
    {
      pose proof (free1_exit_alloc_eq_traj s2 (Inf.Ctrl.init_free_proto s2) n3
                 Hctl_s2 Hproto2 Hstay_s2 Hn3pos) as Hexit.
      exact Hexit.
    }
    (* Request-held: the free request (free_target s2) is held along the trajectory. *)
    pose proof (req_held_along_free_traj s2 n3 Hfirst_pend2) as Hreq_held.
    (* in_flight_free (cu_alloc s3) = false: the free port is quiescent at the CtlFree2 entry. *)
    assert (Hinflight_s3 : Alloc.in_flight_free (Inf.Ctrl.cu_alloc s3) = false).
    {
      rewrite Halloc_s3_traj.
      set (frst0_s2 := Inf.Ctrl.init_free_proto s2).
      set (A0_s2 := Inf.Ctrl.cu_alloc s2).
      change (Alloc.in_flight_free (snd (Inf.free_traj (Inf.Ctrl.init_free_proto s2) (Inf.Ctrl.cu_alloc s2) n3)))
        with (Alloc.in_flight_free (snd (Inf.free_traj frst0_s2 A0_s2 n3))).
      (* phase@0 = CheckReady (init_free_proto enters at CheckReady). *)
      assert (Hph0 : fst (fst frst0_s2) = Inf.Ctrl.PF.CheckReady).
      { change (frst0_s2) with (Inf.Ctrl.init_free_proto s2).
        cbn.
        reflexivity. }
      (* phase@n3 = CheckReady (the CtlFree2 entry phase, via Hfrst0_eq + Hphase3). *)
      assert (Hph_n3 : fst (fst (fst (Inf.free_traj frst0_s2 A0_s2 n3))) = Inf.Ctrl.PF.CheckReady).
      { change (fst (fst (fst (Inf.free_traj frst0_s2 A0_s2 n3))))
          with (fst (fst (fst (Inf.free_traj (Inf.Ctrl.init_free_proto s2) (Inf.Ctrl.cu_alloc s2) n3)))).
        rewrite <- Hfrst0_eq.
        exact Hphase3. }
      pose proof (Inf.free_traj_phase_inflight (Inf.Ctrl.free_target s2) frst0_s2 A0_s2 n3
                 Hph0 Hpa2 Hpf2_2 Hreq_held) as Hip.
      destruct Hip as [_ Hfree_end].
      rewrite Hph_n3 in Hfree_end.
      cbn in Hfree_end.
      exact Hfree_end.
    }
    (* Carry-through: well_configured s3 (at the CtlFree2 entry). *)
    assert (Hwc_s3 : well_configured s3).
    {
      unfold well_configured, Inf.Core.well_configured.
      rewrite Hctl_s3.
      simpl.
      repeat split.
      - (* PF.Rp.in_flight (cu_alloc s3) = false. *)
        change (Inf.Ctrl.PF.Rp.in_flight (Inf.Ctrl.cu_alloc s3)) with (Alloc.in_flight_free (Inf.Ctrl.cu_alloc s3)).
        exact Hinflight_s3.
      - (* PF.Rp.in_flight (PF.Rp.step (cu_alloc s3) None) = false. *)
        change (Inf.Ctrl.PF.Rp.in_flight (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s3) None))
          with (Alloc.in_flight_free (Alloc.step (Inf.Ctrl.cu_alloc s3) None None)).
        exact (Alloc.idle_free_preserves_quiescence (Inf.Ctrl.cu_alloc s3) None Hinflight_s3).
      - (* exists conjunct. *)
        exists frst0'.
        exists t.
        change (Inf.Ctrl.cu_proto s3) with (Inf.Ctrl.cu_proto (iter Inf.step n3 s2)).
        assert (Hc1 : Inf.Ctrl.cu_proto (iter Inf.step n3 s2) = Inf.Ctrl.PLFree frst0').
        { exact Hproto3. }
        assert (Hc2 : Inf.pf_aux frst0' = FreePending2 t).
        { exact Haux3. }
        assert (Hc3 : fst (fst frst0') = Inf.Ctrl.PF.CheckReady).
        { exact Hphase3. }
        exact (conj Hc1 (conj Hc2 Hc3)).
    }
    (* free2_progress: CtlFree2 -> CtlSave. *)
    pose proof (Inf.free2_progress s3 frst0' t Hwc_s3 Hctl_s3 Hproto3 Haux3 Hphase3) as Hf2.
    destruct Hf2 as [n4 [Hn4 Hctl4]].
    (* save_progress: CtlSave -> CtlIdle. *)
    set (s4 := iter Inf.step n4 s3).
    assert (Hctl_s4 : Inf.Ctrl.cu_ctl s4 = CtlSave).
    { exact Hctl4. }
    assert (Hsave : Inf.Ctrl.cu_ctl (Inf.step s4) = CtlIdle).
    { exact (Inf.save_progress s4 Hctl_s4). }
    (* n = n1 + n2 + n3 + n4 + 1. *)
    exists (n1 + n2 + n3 + n4 + 1).
    split.
    - (* n1 + n2 + n3 + n4 + 1 <= global_cycle_bound s. *)
      cbn.
      set (A0 := Inf.Ctrl.cu_alloc s).
      set (A1 := fst (Alloc.alloc A0 1)).
      set (A2 := fst (Alloc.alloc A1 1)).
      set (CBg := Inf.Ctrl.PG.Rp.cycle_bound (Inf.Ctrl.PG.Rp.step (Inf.Ctrl.cu_stor s) None) (Some tt)).
      set (CBp := Loader.cycle_bound (Inf.Ctrl.cu_load s)).
      set (CBA1 := Inf.Ctrl.PA.Rp.cycle_bound (Inf.Ctrl.PA.Rp.step A0 None) (Some 1)).
      set (CBA2 := Inf.Ctrl.PA.Rp.cycle_bound A1 (Some 1)).
      set (CBr := Reducer.cycle_bound (Inf.Ctrl.cu_red s)).
      set (CBa := Processor.cycle_bound (Inf.Ctrl.cu_proc s)).
      set (X := Inf.Ctrl.PF.Rp.cycle_bound A0 (Some (0, 0))).
      (* T0: free1 bound (at CtlFree1 entry) chains to X. *)
      set (T0 := Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s2) None) (Some (0, 0))).
      assert (Hstep_mono0 :
        Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s2) None) (Some (0, 0))
        <= Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s2) (Some (0, 0))).
      { exact (Alloc.cycle_bound_step_mono (Inf.Ctrl.cu_alloc s2) None None None (Some (0, 0))). }
      (* cu_alloc s2 = A0 (the allocator is not driven during CtlReduce/CtlApply). *)
      assert (Halloc_s2_A0 : Inf.Ctrl.cu_alloc s2 = A0).
      { rewrite Halloc_unchanged. rewrite Halloc_s1_eq. reflexivity. }
      rewrite Halloc_s2_A0 in Hstep_mono0.
      (* cycle_bound (PF.Rp.step A0 None) <= cycle_bound A0 = X (the allocator is
         preserved through CtlReduce/CtlApply, so the free phase is at A0). *)
      assert (HT0 : T0 <= X).
      { unfold T0, X.
        rewrite Halloc_s2_A0.
        exact Hstep_mono0. }
      (* T1: free2 bound (at CtlFree2 entry) chains to X. *)
      set (T1 := Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s3) None) (Some (0, 0))).
      assert (Hstep_mono1 :
        Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s3) None) (Some (0, 0))
        <= Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s3) (Some (0, 0))).
      { exact (Alloc.cycle_bound_step_mono (Inf.Ctrl.cu_alloc s3) None None None (Some (0, 0))). }
      (* cu_alloc s3 = snd (free_traj (init_free_proto s2) (cu_alloc s2) n3) (Halloc_s3_traj);
         the trajectory's cycle_bound decreases to cu_alloc s2, which equals A0. *)
      assert (Hcb_dec :
        Inf.Ctrl.PF.Rp.cycle_bound (snd (Inf.free_traj (Inf.Ctrl.init_free_proto s2) (Inf.Ctrl.cu_alloc s2) n3)) (Some (0, 0))
        <= Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s2) (Some (0, 0))).
      { exact (Inf.free_traj_cb_decreasing (Inf.Ctrl.init_free_proto s2) (Inf.Ctrl.cu_alloc s2) n3 (Some (0, 0))). }
      assert (HT1 : T1 <= X).
      { unfold T1, X.
        apply Nat.le_trans with (Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s3) (Some (0, 0))).
        - exact Hstep_mono1.
        - rewrite Halloc_s3_traj.
          apply Nat.le_trans with (Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s2) (Some (0, 0))).
          + exact Hcb_dec.
          + rewrite Halloc_s2_A0.
            reflexivity. }
      (* Bridge Hn2 to CBa: cu_proc s1 = cu_proc s (processor undriven in CtlReduce). *)
      change (n2 <= Processor.cycle_bound (Inf.Ctrl.cu_proc (iter Inf.step n1 s))) in Hn2.
      rewrite Hproc_s1 in Hn2.
      (* n1 + n2 + n3 + n4 + 1 <= CBr + CBa + T0 + T1 + 7. *)
      assert (Hbound : n1 + n2 + n3 + n4 + 1 <= CBr + CBa + T0 + T1 + 7).
      { lia. }
      (* CBr + CBa + T0 + T1 + 7 <= CBr + CBa + 2*X + 7 (since T0 <= X, T1 <= X). *)
      apply Nat.le_trans with (CBr + CBa + T0 + T1 + 7).
      exact Hbound.
      lia.
    - (* completed_reduction s (iter step (n1 + n2 + n3 + n4 + 1) s). *)
      unfold completed_reduction, Inf.Core.completed_reduction.
      (* iter step (n1 + n2 + n3 + n4 + 1) s = step (iter step (n1 + n2 + n3 + n4) s). *)
      assert (Hiter : iter Inf.step (n1 + n2 + n3 + n4 + 1) s = Inf.step (iter Inf.step (n1 + n2 + n3 + n4) s)).
      { assert (Hadd : n1 + n2 + n3 + n4 + 1 = S (n1 + n2 + n3 + n4)).
        { lia. }
        rewrite Hadd.
        rewrite (iter_S _ Inf.step (n1 + n2 + n3 + n4) s).
        rewrite (iter_comm _ Inf.step (n1 + n2 + n3 + n4) s).
        reflexivity. }
      split.
      + (* cu_ctl (iter step (n1 + n2 + n3 + n4 + 1) s) = CtlIdle. *)
        rewrite Hiter.
        (* iter step (n1 + n2 + n3 + n4) s = iter step n4 (iter step (n1 + n2 + n3) s) = iter step n4 s3 = s4. *)
        assert (Hiter2 : iter Inf.step (n1 + n2 + n3 + n4) s = s4).
        { assert (iter_add : forall (A : Type) (f : A -> A) (m n' : nat) (a : A),
            iter f (m + n') a = iter f n' (iter f m a)).
          { intros A f m n' a.
            revert a. induction m; intros a; cbn; auto. }
          rewrite (iter_add _ Inf.step (n1 + n2 + n3) n4 s).
          rewrite (iter_add _ Inf.step (n1 + n2) n3 s).
          rewrite (iter_add _ Inf.step n1 n2 s).
          change (iter Inf.step n4 (iter Inf.step n3 (iter Inf.step n2 (iter Inf.step n1 s)))) with (iter Inf.step n4 s3).
          change (iter Inf.step n4 s3) with s4.
          reflexivity. }
        rewrite Hiter2.
        exact Hsave.
      + (* s <> iter step (n1 + n2 + n3 + n4 + 1) s. *)
        intro Heq.
        assert (Hctl_eq : Inf.Ctrl.cu_ctl s = Inf.Ctrl.cu_ctl (iter Inf.step (n1 + n2 + n3 + n4 + 1) s)).
        { f_equal. exact Heq. }
        rewrite Hctl in Hctl_eq.
        rewrite Hiter in Hctl_eq.
        assert (Hiter2 : iter Inf.step (n1 + n2 + n3 + n4) s = s4).
        { assert (iter_add : forall (A : Type) (f : A -> A) (m n' : nat) (a : A),
            iter f (m + n') a = iter f n' (iter f m a)).
          { intros A f m n' a.
            revert a. induction m; intros a; cbn; auto. }
          rewrite (iter_add _ Inf.step (n1 + n2 + n3) n4 s).
          rewrite (iter_add _ Inf.step (n1 + n2) n3 s).
          rewrite (iter_add _ Inf.step n1 n2 s).
          change (iter Inf.step n4 (iter Inf.step n3 (iter Inf.step n2 (iter Inf.step n1 s)))) with (iter Inf.step n4 s3).
          change (iter Inf.step n4 s3) with s4.
          reflexivity. }
        rewrite Hiter2 in Hctl_eq.
        rewrite Hsave in Hctl_eq.
        discriminate Hctl_eq.
  Qed.

  Lemma unit_progress_CtlReduce (s : t) :
    well_configured s ->
    Inf.Ctrl.cu_ctl s = CtlReduce ->
    exists n, n <= global_cycle_bound s /\
              completed_reduction s (iter Inf.step n s).
  Proof.
    intros Hwc Hctl.
    (* Keep a copy of Hwc for reduce_progress_stay. *)
    assert (Hwc_orig : well_configured s).
    { exact Hwc. }
    (* Extract the conjuncts from well_configured (CtlReduce case: 7 conjuncts). *)
    unfold well_configured, Inf.Core.well_configured in Hwc.
    rewrite Hctl in Hwc.
    cbn in Hwc.
    destruct Hwc as [Hbusy [Hdone0 [Hproc [Hpf [Hpf2 [Hproto Hpa]]]]]].
    (* reduce_progress_stay: CtlReduce -> CtlApply (with bound + stay). *)
    pose proof (reduce_progress_stay s Hwc_orig Hctl Hproto) as Hr.
    destruct Hr as [n1 Hrest_r].
    destruct Hrest_r as [Hn1 Hrest_r2].
    destruct Hrest_r2 as [Hstay Hctl1].
    (* s1 = iter step n1 s is the CtlApply entry. *)
    set (s1 := iter Inf.step n1 s).
    assert (Hctl_s1 : Inf.Ctrl.cu_ctl s1 = CtlApply).
    { exact Hctl1. }
    (* Carry-through facts at the CtlApply entry. *)
    (* Proto: PLNone at the CtlApply entry. *)
    assert (Hproto_s1 : Inf.Ctrl.cu_proto s1 = Inf.Ctrl.PLNone).
    { exact (reduce_exit_proto_none s n1 Hctl Hproto Hstay Hctl1). }
    (* Alloc + Proc: preserved during CtlReduce. *)
    pose proof (reduce_alloc_proc_invariant_lt s n1 Hctl Hstay) as Halloc_proc.
    destruct Halloc_proc as [Halloc_s1 Hproc_s1].
    (* Processor.done at the CtlApply entry. *)
    assert (Hproc_done_s1 : Processor.done (Inf.Ctrl.cu_proc s1) = false).
    { change (Processor.done (Inf.Ctrl.cu_proc (iter Inf.step n1 s)) = false).
      rewrite Hproc_s1. exact Hproc. }
    (* apply_to_free1: CtlApply -> CtlFree1 (with bound + stay + proto transition). *)
    pose proof (Inf.apply_to_free1 s1 Hctl_s1 Hproto_s1 Hproc_done_s1) as Hatf.
    destruct Hatf as [n2 Hrest_atf].
    destruct Hrest_atf as [Hn2pos Hrest_atf2].
    destruct Hrest_atf2 as [Hn2 Hrest_atf3].
    destruct Hrest_atf3 as [Hstay2 Hrest_atf4].
    destruct Hrest_atf4 as [Hctl2 Hproto_atf].
    (* s2 = iter step n2 s1 is the CtlFree1 entry. *)
    set (s2 := iter Inf.step n2 s1).
    assert (Hctl_s2 : Inf.Ctrl.cu_ctl s2 = CtlFree1).
    { exact Hctl2. }
    (* The allocator is not driven during CtlApply (cu_drive only steps the processor). *)
    assert (Halloc_unchanged : Inf.Ctrl.cu_alloc s2 = Inf.Ctrl.cu_alloc s1).
    { exact (apply_alloc_invariant_lt s1 n2 Hctl_s1 Hstay2). }
    (* cu_alloc s1 = cu_alloc s (the allocator is not driven during CtlReduce). *)
    assert (Halloc_s1_eq : Inf.Ctrl.cu_alloc s1 = Inf.Ctrl.cu_alloc s).
    { exact Halloc_s1. }
    (* Carry-through: well_configured s2 (at the CtlFree1 entry). *)
    assert (Hwc_s2 : well_configured s2).
    { wc_reestablish s2 Hctl_s2. all: wc_close s2 Halloc_unchanged Halloc_s1_eq. }
    (* Keep a copy of Hwc_s2 for free1_progress. *)
    assert (Hwc_s2_orig : well_configured s2).
    { exact Hwc_s2. }
    (* Extract the CtlFree1 conjuncts (proto = PLFree (init_free_proto s2)). *)
    unfold well_configured, Inf.Core.well_configured in Hwc_s2.
    rewrite Hctl_s2 in Hwc_s2.
    cbn in Hwc_s2.
    destruct Hwc_s2 as [Hpa2 [Hpf2_2 [Hpf2_2_2 Hproto2]]].
    (* free1_progress: CtlFree1 -> CtlFree2. *)
    pose proof (Inf.free1_progress s2 Hwc_s2_orig Hctl_s2 Hproto2) as Hf1.
    destruct Hf1 as [n3 Hrest1].
    destruct Hrest1 as [Hn3 Hrest2].
    destruct Hrest2 as [Hctl3 Hrest3].
    destruct Hrest3 as [Hn3pos Hs3_proto].
    destruct Hs3_proto as [frst0' Hrest4].
    destruct Hrest4 as [t Hrest5].
    destruct Hrest5 as [Hproto3 Hrest6].
    destruct Hrest6 as [Haux3 Hrest7].
    destruct Hrest7 as [Hphase3 Hrest8].
    destruct Hrest8 as [Hfrst0_eq Hfirst_pend2].
    (* s3 = iter step n3 s2 is the CtlFree2 entry. *)
    set (s3 := iter Inf.step n3 s2).
    assert (Hctl_s3 : Inf.Ctrl.cu_ctl s3 = CtlFree2).
    { exact Hctl3. }
    (* Machine-level stay: the machine stays in CtlFree1 for every step k < n3. *)
    assert (Hstay_s2 : forall k, k < n3 -> Inf.Ctrl.cu_ctl (iter Inf.step k s2) = CtlFree1).
    {
      assert (Haux_false : forall j, j <= n3 - 1 ->
                 Inf.pf_is_pending2 (fst (Inf.free_traj (Inf.Ctrl.init_free_proto s2) (Inf.Ctrl.cu_alloc s2) j)) = false).
      { intros j Hjle.
        assert (Hjlt : j < n3). { lia. }
        exact (Hfirst_pend2 j Hjlt). }
      pose proof (Inf.free1_stay_when_pending s2 (Inf.Ctrl.init_free_proto s2) (n3 - 1)
                 Hctl_s2 Hproto2 Haux_false) as Hstay_le.
      intros k Hk.
      assert (Hkle : k <= n3 - 1). { lia. }
      exact (Hstay_le k Hkle).
    }
    (* cu_alloc s3 = snd (free_traj (init_free_proto s2) (cu_alloc s2) n3). *)
    assert (Halloc_s3_traj :
      Inf.Ctrl.cu_alloc s3 = snd (Inf.free_traj (Inf.Ctrl.init_free_proto s2) (Inf.Ctrl.cu_alloc s2) n3)).
    {
      pose proof (free1_exit_alloc_eq_traj s2 (Inf.Ctrl.init_free_proto s2) n3
                 Hctl_s2 Hproto2 Hstay_s2 Hn3pos) as Hexit.
      exact Hexit.
    }
    (* Request-held: the free request (free_target s2) is held along the trajectory. *)
    pose proof (req_held_along_free_traj s2 n3 Hfirst_pend2) as Hreq_held.
    (* in_flight_free (cu_alloc s3) = false: the free port is quiescent at the CtlFree2 entry. *)
    assert (Hinflight_s3 : Alloc.in_flight_free (Inf.Ctrl.cu_alloc s3) = false).
    {
      rewrite Halloc_s3_traj.
      set (frst0_s2 := Inf.Ctrl.init_free_proto s2).
      set (A0_s2 := Inf.Ctrl.cu_alloc s2).
      change (Alloc.in_flight_free (snd (Inf.free_traj (Inf.Ctrl.init_free_proto s2) (Inf.Ctrl.cu_alloc s2) n3)))
        with (Alloc.in_flight_free (snd (Inf.free_traj frst0_s2 A0_s2 n3))).
      (* phase@0 = CheckReady (init_free_proto enters at CheckReady). *)
      assert (Hph0 : fst (fst frst0_s2) = Inf.Ctrl.PF.CheckReady).
      { change (frst0_s2) with (Inf.Ctrl.init_free_proto s2).
        cbn.
        reflexivity. }
      (* phase@n3 = CheckReady (the CtlFree2 entry phase, via Hfrst0_eq + Hphase3). *)
      assert (Hph_n3 : fst (fst (fst (Inf.free_traj frst0_s2 A0_s2 n3))) = Inf.Ctrl.PF.CheckReady).
      { change (fst (fst (fst (Inf.free_traj frst0_s2 A0_s2 n3))))
          with (fst (fst (fst (Inf.free_traj (Inf.Ctrl.init_free_proto s2) (Inf.Ctrl.cu_alloc s2) n3)))).
        rewrite <- Hfrst0_eq.
        exact Hphase3. }
      pose proof (Inf.free_traj_phase_inflight (Inf.Ctrl.free_target s2) frst0_s2 A0_s2 n3
                 Hph0 Hpa2 Hpf2_2 Hreq_held) as Hip.
      destruct Hip as [_ Hfree_end].
      rewrite Hph_n3 in Hfree_end.
      cbn in Hfree_end.
      exact Hfree_end.
    }
    (* Carry-through: well_configured s3 (at the CtlFree2 entry). *)
    assert (Hwc_s3 : well_configured s3).
    {
      unfold well_configured, Inf.Core.well_configured.
      rewrite Hctl_s3.
      simpl.
      repeat split.
      - (* PF.Rp.in_flight (cu_alloc s3) = false. *)
        change (Inf.Ctrl.PF.Rp.in_flight (Inf.Ctrl.cu_alloc s3)) with (Alloc.in_flight_free (Inf.Ctrl.cu_alloc s3)).
        exact Hinflight_s3.
      - (* PF.Rp.in_flight (PF.Rp.step (cu_alloc s3) None) = false. *)
        change (Inf.Ctrl.PF.Rp.in_flight (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s3) None))
          with (Alloc.in_flight_free (Alloc.step (Inf.Ctrl.cu_alloc s3) None None)).
        exact (Alloc.idle_free_preserves_quiescence (Inf.Ctrl.cu_alloc s3) None Hinflight_s3).
      - (* exists conjunct. *)
        exists frst0'.
        exists t.
        change (Inf.Ctrl.cu_proto s3) with (Inf.Ctrl.cu_proto (iter Inf.step n3 s2)).
        assert (Hc1 : Inf.Ctrl.cu_proto (iter Inf.step n3 s2) = Inf.Ctrl.PLFree frst0').
        { exact Hproto3. }
        assert (Hc2 : Inf.pf_aux frst0' = FreePending2 t).
        { exact Haux3. }
        assert (Hc3 : fst (fst frst0') = Inf.Ctrl.PF.CheckReady).
        { exact Hphase3. }
        exact (conj Hc1 (conj Hc2 Hc3)).
    }
    (* free2_progress: CtlFree2 -> CtlSave. *)
    pose proof (Inf.free2_progress s3 frst0' t Hwc_s3 Hctl_s3 Hproto3 Haux3 Hphase3) as Hf2.
    destruct Hf2 as [n4 [Hn4 Hctl4]].
    (* save_progress: CtlSave -> CtlIdle. *)
    set (s4 := iter Inf.step n4 s3).
    assert (Hctl_s4 : Inf.Ctrl.cu_ctl s4 = CtlSave).
    { exact Hctl4. }
    assert (Hsave : Inf.Ctrl.cu_ctl (Inf.step s4) = CtlIdle).
    { exact (Inf.save_progress s4 Hctl_s4). }
    (* n = n1 + n2 + n3 + n4 + 1. *)
    exists (n1 + n2 + n3 + n4 + 1).
    split.
    - (* n1 + n2 + n3 + n4 + 1 <= global_cycle_bound s. *)
      unfold global_cycle_bound, Inf.Core.global_cycle_bound.
      cbn.
      set (A0 := Inf.Ctrl.cu_alloc s).
      set (A1 := fst (Alloc.alloc A0 1)).
      set (A2 := fst (Alloc.alloc A1 1)).
      set (CBg := Inf.Ctrl.PG.Rp.cycle_bound (Inf.Ctrl.PG.Rp.step (Inf.Ctrl.cu_stor s) None) (Some tt)).
      set (CBp := Loader.cycle_bound (Inf.Ctrl.cu_load s)).
      set (CBA1 := Inf.Ctrl.PA.Rp.cycle_bound (Inf.Ctrl.PA.Rp.step A0 None) (Some 1)).
      set (CBA2 := Inf.Ctrl.PA.Rp.cycle_bound A1 (Some 1)).
      set (CBr := Reducer.cycle_bound (Inf.Ctrl.cu_red s)).
      set (CBa := Processor.cycle_bound (Inf.Ctrl.cu_proc s)).
      set (X := Inf.Ctrl.PF.Rp.cycle_bound A2 (Some (0, 0))).
      (* T0: free1 bound (at CtlFree1 entry) chains to X. *)
      set (T0 := Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s2) None) (Some (0, 0))).
      assert (Hstep_mono0 :
        Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s2) None) (Some (0, 0))
        <= Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s2) (Some (0, 0))).
      { exact (Alloc.cycle_bound_step_mono (Inf.Ctrl.cu_alloc s2) None None None (Some (0, 0))). }
      (* cu_alloc s2 = A0 (the allocator is not driven during CtlReduce/CtlApply). *)
      assert (Halloc_s2_A0 : Inf.Ctrl.cu_alloc s2 = A0).
      { rewrite Halloc_unchanged. rewrite Halloc_s1_eq. reflexivity. }
      rewrite Halloc_s2_A0 in Hstep_mono0.
      (* cycle_bound A0 <= cycle_bound A1 <= cycle_bound A2 = X. *)
      assert (Halloc_mono0a :
        Inf.Ctrl.PF.Rp.cycle_bound A0 (Some (0, 0))
        <= Inf.Ctrl.PF.Rp.cycle_bound A1 (Some (0, 0))).
      { exact (Alloc.cycle_bound_alloc_free_mono A0 1 (0, 0)). }
      assert (Halloc_mono0b :
        Inf.Ctrl.PF.Rp.cycle_bound A1 (Some (0, 0))
        <= Inf.Ctrl.PF.Rp.cycle_bound A2 (Some (0, 0))).
      { exact (Alloc.cycle_bound_alloc_free_mono A1 1 (0, 0)). }
      assert (HT0 : T0 <= X).
      { unfold T0.
        rewrite Halloc_s2_A0.
        apply Nat.le_trans with (Inf.Ctrl.PF.Rp.cycle_bound A0 (Some (0, 0))).
        exact Hstep_mono0.
        apply Nat.le_trans with (Inf.Ctrl.PF.Rp.cycle_bound A1 (Some (0, 0))).
        exact Halloc_mono0a.
        exact Halloc_mono0b. }
      (* T1: free2 bound (at CtlFree2 entry) chains to X. *)
      set (T1 := Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s3) None) (Some (0, 0))).
      assert (Hstep_mono1 :
        Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s3) None) (Some (0, 0))
        <= Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s3) (Some (0, 0))).
      { exact (Alloc.cycle_bound_step_mono (Inf.Ctrl.cu_alloc s3) None None None (Some (0, 0))). }
      (* cu_alloc s3 = snd (free_traj (init_free_proto s2) (cu_alloc s2) n3) (Halloc_s3_traj);
         the trajectory's cycle_bound decreases to cu_alloc s2, which equals A0. *)
      assert (Hcb_dec :
        Inf.Ctrl.PF.Rp.cycle_bound (snd (Inf.free_traj (Inf.Ctrl.init_free_proto s2) (Inf.Ctrl.cu_alloc s2) n3)) (Some (0, 0))
        <= Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s2) (Some (0, 0))).
      { exact (Inf.free_traj_cb_decreasing (Inf.Ctrl.init_free_proto s2) (Inf.Ctrl.cu_alloc s2) n3 (Some (0, 0))). }
      assert (HT1 : T1 <= X).
      { unfold T1.
        apply Nat.le_trans with (Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s3) (Some (0, 0))).
        - exact Hstep_mono1.
        - rewrite Halloc_s3_traj.
          apply Nat.le_trans with (Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s2) (Some (0, 0))).
          + exact Hcb_dec.
          + rewrite Halloc_s2_A0.
            apply Nat.le_trans with (Inf.Ctrl.PF.Rp.cycle_bound A1 (Some (0, 0))).
            * exact (Alloc.cycle_bound_alloc_free_mono A0 1 (0, 0)).
            * exact (Alloc.cycle_bound_alloc_free_mono A1 1 (0, 0)). }
      (* Bridge Hn2 to CBa: cu_proc s1 = cu_proc s (processor undriven in CtlReduce). *)
      change (n2 <= Processor.cycle_bound (Inf.Ctrl.cu_proc (iter Inf.step n1 s))) in Hn2.
      rewrite Hproc_s1 in Hn2.
      (* n1 + n2 + n3 + n4 + 1 <= CBr + CBa + T0 + T1 + 7. *)
      assert (Hbound : n1 + n2 + n3 + n4 + 1 <= CBr + CBa + T0 + T1 + 7).
      { lia. }
      (* CBr + CBa + T0 + T1 + 7 <= 19 + CBg + CBp + CBA1 + CBA2 + CBr + CBa + X + X. *)
      apply Nat.le_trans with (CBr + CBa + T0 + T1 + 7).
      exact Hbound.
      apply Nat.le_trans with (CBr + CBa + X + X + 7).
      { lia. }
      lia.
    - (* completed_reduction s (iter step (n1 + n2 + n3 + n4 + 1) s). *)
      unfold completed_reduction, Inf.Core.completed_reduction.
      (* iter step (n1 + n2 + n3 + n4 + 1) s = step (iter step (n1 + n2 + n3 + n4) s). *)
      assert (Hiter : iter Inf.step (n1 + n2 + n3 + n4 + 1) s = Inf.step (iter Inf.step (n1 + n2 + n3 + n4) s)).
      { assert (Hadd : n1 + n2 + n3 + n4 + 1 = S (n1 + n2 + n3 + n4)).
        { lia. }
        rewrite Hadd.
        rewrite (iter_S _ Inf.step (n1 + n2 + n3 + n4) s).
        rewrite (iter_comm _ Inf.step (n1 + n2 + n3 + n4) s).
        reflexivity. }
      split.
      + (* cu_ctl (iter step (n1 + n2 + n3 + n4 + 1) s) = CtlIdle. *)
        rewrite Hiter.
        (* iter step (n1 + n2 + n3 + n4) s = iter step n4 (iter step (n1 + n2 + n3) s) = iter step n4 s3 = s4. *)
        assert (Hiter2 : iter Inf.step (n1 + n2 + n3 + n4) s = s4).
        { assert (iter_add : forall (A : Type) (f : A -> A) (m n' : nat) (a : A),
            iter f (m + n') a = iter f n' (iter f m a)).
          { intros A f m n' a.
            revert a. induction m; intros a; cbn; auto. }
          rewrite (iter_add _ Inf.step (n1 + n2 + n3) n4 s).
          rewrite (iter_add _ Inf.step (n1 + n2) n3 s).
          rewrite (iter_add _ Inf.step n1 n2 s).
          change (iter Inf.step n4 (iter Inf.step n3 (iter Inf.step n2 (iter Inf.step n1 s)))) with (iter Inf.step n4 s3).
          change (iter Inf.step n4 s3) with s4.
          reflexivity. }
        rewrite Hiter2.
        exact Hsave.
      + (* s <> iter step (n1 + n2 + n3 + n4 + 1) s. *)
        intro Heq.
        assert (Hctl_eq : Inf.Ctrl.cu_ctl s = Inf.Ctrl.cu_ctl (iter Inf.step (n1 + n2 + n3 + n4 + 1) s)).
        { f_equal. exact Heq. }
        rewrite Hctl in Hctl_eq.
        rewrite Hiter in Hctl_eq.
        assert (Hiter2 : iter Inf.step (n1 + n2 + n3 + n4) s = s4).
        { assert (iter_add : forall (A : Type) (f : A -> A) (m n' : nat) (a : A),
            iter f (m + n') a = iter f n' (iter f m a)).
          { intros A f m n' a.
            revert a. induction m; intros a; cbn; auto. }
          rewrite (iter_add _ Inf.step (n1 + n2 + n3) n4 s).
          rewrite (iter_add _ Inf.step (n1 + n2) n3 s).
          rewrite (iter_add _ Inf.step n1 n2 s).
          change (iter Inf.step n4 (iter Inf.step n3 (iter Inf.step n2 (iter Inf.step n1 s)))) with (iter Inf.step n4 s3).
          change (iter Inf.step n4 s3) with s4.
          reflexivity. }
        rewrite Hiter2 in Hctl_eq.
        rewrite Hsave in Hctl_eq.
        discriminate Hctl_eq.
  Qed.


  (** [alloc2_red_proc_stor_invariant_lt]: [cu_red], [cu_proc] and [cu_stor]
      are preserved by [iter step n] when the controller is [CtlAlloc] for all
      k < n (strict). This is the variant needed when the phase transitions at
      step n (e.g. CtlAlloc -> CtlReduce): the step taken *from* a CtlAlloc
      state carries these parts unchanged, even though the resulting state is
      already in the next phase. Mirrors [reduce_alloc_proc_invariant_lt]. *)
  Lemma alloc2_red_proc_stor_invariant_lt (s : t) (n : nat) :
    Inf.Ctrl.cu_ctl s = CtlAlloc ->
    (forall k, k < n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlAlloc) ->
    Inf.Ctrl.cu_red (iter Inf.step n s) = Inf.Ctrl.cu_red s /\
    Inf.Ctrl.cu_proc (iter Inf.step n s) = Inf.Ctrl.cu_proc s /\
    Inf.Ctrl.cu_stor (iter Inf.step n s) = Inf.Ctrl.cu_stor s.
  Proof.
    intros Hctl Hstay.
    induction n as [| n' IH].
    - cbn. repeat split; reflexivity.
    - (* n = S n'. *)
      assert (Hstay' : forall k, k < n' ->
        Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlAlloc).
      { intros k Hk.
        apply Hstay. lia. }
      pose proof (IH Hstay') as Hrp'.
      destruct Hrp' as [Hred' [Hproc' Hstor']].
      (* Hred' : cu_red (iter step n' s) = cu_red s. *)
      (* Hproc' : cu_proc (iter step n' s) = cu_proc s. *)
      (* Hstor' : cu_stor (iter step n' s) = cu_stor s. *)
      assert (Hctln' : Inf.Ctrl.cu_ctl (iter Inf.step n' s) = CtlAlloc).
      { apply Hstay. lia. }
      pose proof (Inf.step_preserves_red_proc_stor_in_alloc2 (iter Inf.step n' s) Hctln') as Hone.
      destruct Hone as [Hred_one [Hproc_one Hstor_one]].
      (* iter step (S n') s = step (iter step n' s) by iter_S + iter_comm. *)
      assert (Hiter_S : iter Inf.step (S n') s = Inf.step (iter Inf.step n' s)).
      { rewrite (iter_S _ Inf.step n' s).
        rewrite (iter_comm _ Inf.step n' s).
        reflexivity. }
      split.
      + rewrite Hiter_S. rewrite Hred_one. exact Hred'.
      + split.
        * rewrite Hiter_S. rewrite Hproc_one. exact Hproc'.
        * rewrite Hiter_S. rewrite Hstor_one. exact Hstor'.
  Qed.

  (** [alloc2_not_ready_at_1]: one [PA.pstep] from a [CheckReady] state whose
      aux is [Allocating (1, 1 :: nil)] keeps the aux at [Allocating (1, 1 :: nil)] (progress 1),
      so the alloc is not ready at step 1 of the trajectory. This is the fact
      that forces the CtlAlloc -> CtlReduce transition to happen at step >= 2. *)
  Lemma alloc2_not_ready_at_1 (ast0 : Inf.Ctrl.PA.state) (A0 : Alloc.t) (a1 : nat) :
    Inf.pa_aux ast0 = Allocating (1, 1 :: nil) ->
    fst (fst ast0) = Inf.Ctrl.PA.CheckReady ->
    Alloc.in_flight_alloc A0 = false ->
    Inf.pa_is_allocdone (fst (Inf.alloc_traj ast0 A0 1)) = false.
  Proof.
    intros Haux Hphase Hq.
    destruct ast0 as [[phase rq_act] alloc0_in].
    cbn in Haux, Hphase.
    subst phase rq_act.
    unfold Inf.pa_is_allocdone.
    cbn.
    repeat (rewrite let_pair_eq).
    cbn.
    cbn.
    reflexivity.
  Qed.

  (** [alloc2_ready_at_transition]: if the machine transitions from [CtlAlloc]
      to [CtlReduce] at step [n] (staying in [CtlAlloc] for all k < n), then the
      alloc protocol is ready at step [n] of the trajectory. The transition
      requires [ctl_alloc2_done] to be true at the drive of step [n-1], which
      checks [pa_is_allocdone] on the PA state at step [n]. *)
  Lemma alloc2_ready_at_transition (s : t) (ast0 : Inf.Ctrl.PA.state) (n : nat) :
    Inf.Ctrl.cu_ctl s = CtlAlloc ->
    Inf.Ctrl.cu_proto s = Inf.Ctrl.PLAlloc ast0 ->
    (forall k, k < n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlAlloc) ->
    Inf.Ctrl.cu_ctl (iter Inf.step n s) = CtlReduce ->
    n <> 0 ->
    Inf.pa_is_allocdone (fst (Inf.alloc_traj ast0 (Inf.Ctrl.cu_alloc s) n)) = true.
  Proof.
    intros Hctl Hproto_eq Hstay Hctl1 Hnnz.
    set (s1 := iter Inf.step n s).
    (* s1 = step (iter step (n-1) s) (the transition step). *)
    assert (Hs1 : s1 = Inf.step (iter Inf.step (n - 1) s)).
    { change (s1) with (iter Inf.step n s).
      assert (Hadd : S (n - 1) = n). { lia. }
      assert (Hlhs : iter Inf.step n s = iter Inf.step (S (n - 1)) s).
      { f_equal. symmetry. exact Hadd. }
      rewrite Hlhs.
      assert (iter_S : forall (A : Type) (f : A -> A) (n' : nat) (a : A), iter f (S n') a = iter f n' (f a)).
      { intros. reflexivity. }
      assert (iter_comm : forall (A : Type) (g : A -> A) (k : nat) (a : A), iter g k (g a) = g (iter g k a)).
      { intros A g k a. revert a. induction k; intros a; cbn; auto. }
      rewrite (iter_S _ Inf.step (n - 1) s).
      rewrite (iter_comm _ Inf.step (n - 1) s).
      reflexivity. }
    assert (Hprev : Inf.Ctrl.cu_ctl (iter Inf.step (n - 1) s) = CtlAlloc).
    { apply Hstay. lia. }
    assert (Hprev_drive : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive (iter Inf.step (n - 1) s)) = CtlAlloc).
    { rewrite (Inf.cu_drive_preserves_ctl (iter Inf.step (n - 1) s)). exact Hprev. }
    pose proof (Inf.step_alloc_eval (iter Inf.step (n - 1) s) Hprev_drive) as Hsae.
    (* The PA/alloc state at step n-1 (the machine stays in CtlAlloc up to n-1). *)
    assert (Hstay_n1 : forall k, k <= n - 1 -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlAlloc).
    { intros k Hk. apply Hstay. lia. }
    pose proof (Inf.alloc_bridge s ast0 (n - 1) Hctl Hproto_eq Hstay_n1) as HB.
    repeat (rewrite let_pair_eq in HB).
    destruct HB as [Hproto_n1 Halloc_n1].
    (* The PA state in cu_drive (iter step (n-1) s) is fst (alloc_traj ast0 (cu_alloc s) n). *)
    assert (Hproto_drive : Inf.Ctrl.cu_proto (Inf.Ctrl.cu_drive (iter Inf.step (n - 1) s)) = Inf.Ctrl.PLAlloc (fst (Inf.alloc_traj ast0 (Inf.Ctrl.cu_alloc s) n))).
    { unfold Inf.Ctrl.cu_drive.
      rewrite Hprev.
      rewrite Hproto_n1.
      cbn.
      repeat (rewrite let_pair_eq).
      rewrite Halloc_n1.
      cbn.
      repeat (rewrite let_pair_eq).
      f_equal.
      assert (Htraj_n : Inf.alloc_traj ast0 (Inf.Ctrl.cu_alloc s) n = Inf.alloc_traj ast0 (Inf.Ctrl.cu_alloc s) (S (n - 1))).
      { f_equal. lia. }
      rewrite Htraj_n.
      rewrite (Inf.alloc_traj_S ast0 (Inf.Ctrl.cu_alloc s) (n - 1)).
      repeat (rewrite let_pair_eq).
      reflexivity. }
    (* ctl_alloc2_done on the driven state checks pa_is_allocdone on the step-n PA state. *)
    assert (Hlink : Inf.Ctrl.ctl_alloc_done (Inf.Ctrl.cu_drive (iter Inf.step (n - 1) s)) = Inf.pa_is_allocdone (fst (Inf.alloc_traj ast0 (Inf.Ctrl.cu_alloc s) n))).
    { unfold Inf.Ctrl.ctl_alloc_done, Inf.Ctrl.alloc_aux.
      rewrite Hproto_drive.
      cbn.
      unfold Inf.pa_is_allocdone, Inf.pa_aux.
      cbn.
      reflexivity. }
    rewrite <- Hlink.
    (* The transition to CtlReduce requires ctl_alloc2_done = true at the drive of
       step n-1; if it were false we would stay in CtlAlloc (contradiction). *)
    destruct (Inf.Ctrl.ctl_alloc_done (Inf.Ctrl.cu_drive (iter Inf.step (n - 1) s))) eqn:Hd.
    - cbn. reflexivity.
    - exfalso.
      (* In this branch Hsae reduces to step (iter step (n-1) s) = cu_drive (iter step (n-1) s). *)
      assert (Hs1d : s1 = Inf.Ctrl.cu_drive (iter Inf.step (n - 1) s)).
      { rewrite Hs1. exact Hsae. }
      assert (Hctl_s1_alloc2 : Inf.Ctrl.cu_ctl s1 = CtlAlloc).
      { rewrite Hs1d. exact Hprev_drive. }
      change (Inf.Ctrl.cu_ctl (iter Inf.step n s)) with (Inf.Ctrl.cu_ctl s1) in Hctl1.
      rewrite Hctl_s1_alloc2 in Hctl1.
      discriminate Hctl1.
  Qed.

  (** [traj_alloc_shape2]: the **shape** of the [alloc_traj] trajectory from a
      [CheckReady] entry with a [Allocating (1, 1 :: nil)] aux and a quiescent allocator,
      ending in a [Ready] state.
      **Why it holds.** The trajectory is [CheckReady -> Request -> Wait* ->
      Done -> CheckReady]. The aux advances [Allocating (1, 1 :: nil) ->
      AllocDone 2] exactly once
      (on the [Done -> CheckReady] [consume]), and the endpoint is the **first**
      cycle where the aux is [Ready] (the [Haux_pre] premise: the aux is not
      [Ready] at every earlier cycle). Aligning [alloc_traj] with [PA.PQ]
      (via [alloc_traj_from_checkready]) and applying [PA.pprogress] pins the
      first [Done] cycle [c_done]; the OOM guard + [corr_alloc] + [stable_alloc]
      force the response at [c_done] to be [AOk a1'], so the aux is
      [Ready (a1, 1)] at [c_done + 1], which is the first [Ready] cycle;
      hence [n = c_done + 2], the final allocator is the [None]-step after
      [iter f c_done A0], and the response is first observable at
      [iter f (c_done - 1) A0]. The [CtlAlloc] analogue of [traj_alloc_shape]. *)
  Lemma traj_alloc_shape2 (ast0 : Inf.Ctrl.PA.state) (A0 : Alloc.t) (n : nat) (a1 : nat) :
    fst (fst ast0) = Inf.Ctrl.PA.CheckReady ->
    Inf.pa_aux ast0 = Allocating (1, 1 :: nil) ->
    Alloc.in_flight_alloc A0 = false ->
    Alloc.in_flight_free A0 = false ->
    (forall k, k < n -> Inf.pa_is_allocdone (fst (Inf.alloc_traj ast0 A0 k)) = false) ->
    Inf.pa_is_allocdone (fst (Inf.alloc_traj ast0 A0 n)) = true ->
    snd (Alloc.alloc A0 1) <> Allocator.AOom ->
    exists m, n = m + 3
      /\ snd (Inf.alloc_traj ast0 A0 n) = Alloc.step (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) m A0) None None
      /\ Alloc.alloc_out (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) (m - 1) A0) (Some 1) None <> None
      /\ (forall j, j < m - 1 -> Alloc.alloc_out (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) j A0) (Some 1) None = None).
  Proof.
    set (f := fun s' : Alloc.t => Alloc.step s' (Some 1) None).
    intros Hph0 Haux0 Hqa Hqf Haux_pre Hauxn Hoomb.
    destruct ast0 as [[ph aux] snap].
    cbn in Hph0. cbn in Haux0.
    destruct n as [| n'].
    - (* n = 0: the aux at cycle 0 is the entry aux = Allocating (1, 1 :: nil), not Ready. *)
      cbn in Hauxn.
      rewrite Haux0 in Hauxn.
      cbn in Hauxn.
      discriminate Hauxn.
    - (* n = S n'. Bridge alloc_traj to PQ and apply pprogress. *)
      assert (Hreq : Inf.Ctrl.PA.Rq.req (Allocating (1, 1 :: nil)) = Some 1). { cbn. reflexivity. }
      assert (Hidle : Inf.Ctrl.PA.Rp.in_flight A0 = false).
      { change (Inf.Ctrl.PA.Rp.in_flight A0) with (Alloc.in_flight_alloc A0). exact Hqa. }
      assert (Hstep_idle : Inf.Ctrl.PA.Rp.step A0 None = A0).
      { change (Inf.Ctrl.PA.Rp.step A0 None) with (Alloc.step A0 None None).
        apply (Alloc.idle_preserves_alloc_state A0).
        * exact Hqa.
        * exact Hqf. }
      assert (Hbridge : Inf.alloc_traj (ph, aux, snap) A0 (S n')
                 = Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 n').
      { rewrite Hph0. rewrite Haux0.
        transitivity (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap (Inf.Ctrl.PA.Rp.step A0 None) n').
        - apply (Inf.alloc_traj_from_checkready (Allocating (1, 1 :: nil)) 1 snap A0 n' Hreq Hidle).
        - f_equal. exact Hstep_idle. }
      assert (Hauxn_pq : Inf.pa_is_allocdone (fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 n')) = true).
      { rewrite Hbridge in Hauxn. exact Hauxn. }
      assert (Haux_pre_pq : forall k', k' < n' ->
               Inf.pa_is_allocdone (fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 k')) = false).
      { intros k' Hk'lt.
        assert (Hk'S : S k' < S n'). { lia. }
        specialize (Haux_pre (S k') Hk'S).
        assert (Hbr_k' : Inf.alloc_traj (ph, aux, snap) A0 (S k')
                   = Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 k').
        { rewrite Hph0. rewrite Haux0.
          transitivity (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap (Inf.Ctrl.PA.Rp.step A0 None) k').
          - apply (Inf.alloc_traj_from_checkready (Allocating (1, 1 :: nil)) 1 snap A0 k' Hreq Hidle).
          - f_equal. exact Hstep_idle. }
        rewrite Hbr_k' in Haux_pre.
        cbn in Haux_pre.
        exact Haux_pre. }
      pose proof (Inf.Ctrl.PA.pprogress (Allocating (1, 1 :: nil)) snap A0 1 Hreq Hidle) as Hpp.
      destruct Hpp as [c_done [Hcb [Hdone [Hcpos [Hconn [Hph_c' Hfirst]]]]]].
      assert (Hstep_aux : Inf.Ctrl.PA.Rq.step (Allocating (1, 1 :: nil)) = Allocating (1, 1 :: nil)). { cbn. reflexivity. }
      assert (Haux_cdone : Inf.pa_aux (fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 c_done)) = Allocating (1, 1 :: nil)).
      { apply (Inf.pa_pq_no_done_before_impl_initial_aux (Allocating (1, 1 :: nil)) snap A0 c_done Hstep_aux).
        intros c'' Hc''lt.
        apply Hfirst. exact Hc''lt. }
      (* Before the first Done, the phase is always handshake (Request/Wait). *)
      assert (Hhs_before : forall j, j < c_done ->
               Inf.Ctrl.PA.is_handshake_at (Allocating (1, 1 :: nil)) snap A0 j).
      { intros j Hjlt.
        induction j as [| j' IH].
        - unfold Inf.Ctrl.PA.is_handshake_at.
          cbn. repeat (rewrite let_pair_eq). cbn.
          exact I.
        - assert (Hj'lt : j' < c_done). { lia. }
          assert (HIH : Inf.Ctrl.PA.is_handshake_at (Allocating (1, 1 :: nil)) snap A0 j').
          { apply IH. exact Hj'lt. }
          unfold Inf.Ctrl.PA.is_handshake_at in HIH.
          change (match fst (fst (fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 j'))) with
                 | Inf.Ctrl.PA.Request => True
                 | Inf.Ctrl.PA.Wait => True
                 | _ => False end) in HIH.
          unfold Inf.Ctrl.PA.is_handshake_at.
          change (match fst (fst (fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 (S j')))) with
                 | Inf.Ctrl.PA.Request => True
                 | Inf.Ctrl.PA.Wait => True
                 | _ => False end).
          change (match fst (fst (fst (let (st_prev, resp_prev) := Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 j' in
                                       let (st, resp_in) := Inf.Ctrl.PA.pstep st_prev resp_prev in
                                       (st, Inf.Ctrl.PA.Rp.step resp_prev resp_in)))) with
                 | Inf.Ctrl.PA.Request => True
                 | Inf.Ctrl.PA.Wait => True
                 | _ => False end).
          cbn.
          repeat (rewrite let_pair_eq).
          cbn.
          destruct (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 j') as [st_j' live_j'] eqn:Hdestr_hs.
          destruct st_j' as [[ph_j' aux_j'] snap_j'].
          cbn in HIH.
          destruct ph_j'.
          + exfalso. cbn in HIH. inversion HIH.
          + cbn. repeat (rewrite let_pair_eq). cbn.
            destruct (Inf.Ctrl.PA.Rp.out live_j' (Inf.Ctrl.PA.Rq.req aux_j')) as [resp | ] eqn:Hout_j'.
            * exfalso.
              assert (Hdone_j1 : Inf.Ctrl.PA.is_done_at (Allocating (1, 1 :: nil)) snap A0 (S j')).
              { unfold Inf.Ctrl.PA.is_done_at.
                change (match fst (let (st_prev, resp_prev) := Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 j' in
                                     let (st, resp_in) := Inf.Ctrl.PA.pstep st_prev resp_prev in
                                     (st, Inf.Ctrl.PA.Rp.step resp_prev resp_in)) with
                        | (Inf.Ctrl.PA.Done, _, _) => True
                        | _ => False end).
                rewrite Hdestr_hs.
                cbn.
                repeat (rewrite let_pair_eq).
                cbn.
                rewrite Hout_j'.
                cbn.
                exact I. }
              apply (Hfirst (S j')). lia.
              exact Hdone_j1.
            * cbn. repeat (rewrite let_pair_eq). cbn.
              exact I.
          + cbn. repeat (rewrite let_pair_eq). cbn.
            destruct (Inf.Ctrl.PA.Rp.out live_j' (Inf.Ctrl.PA.Rq.req aux_j')) as [resp | ] eqn:Hout_j'.
            * exfalso.
              assert (Hdone_j1 : Inf.Ctrl.PA.is_done_at (Allocating (1, 1 :: nil)) snap A0 (S j')).
              { unfold Inf.Ctrl.PA.is_done_at.
                change (match fst (let (st_prev, resp_prev) := Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 j' in
                                     let (st, resp_in) := Inf.Ctrl.PA.pstep st_prev resp_prev in
                                     (st, Inf.Ctrl.PA.Rp.step resp_prev resp_in)) with
                        | (Inf.Ctrl.PA.Done, _, _) => True
                        | _ => False end).
                rewrite Hdestr_hs.
                cbn.
                repeat (rewrite let_pair_eq).
                cbn.
                rewrite Hout_j'.
                cbn.
                exact I. }
              apply (Hfirst (S j')). lia.
              exact Hdone_j1.
            * cbn. repeat (rewrite let_pair_eq). cbn.
              exact I.
          + exfalso.
            assert (Hdone_j' : Inf.Ctrl.PA.is_done_at (Allocating (1, 1 :: nil)) snap A0 j').
            { unfold Inf.Ctrl.PA.is_done_at.
              rewrite Hdestr_hs. cbn. exact I. }
            apply (Hfirst j'). lia.
            exact Hdone_j'. }
      (* Before the first Done, the PQ allocator threads by f. *)
      assert (Halloc_before : forall j, j < c_done ->
               snd (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 j) = iter f j A0).
      { intros j Hjlt.
        induction j as [| j' IH].
        - cbn. reflexivity.
        - assert (Hj'lt : j' < c_done). { lia. }
          assert (HIH : snd (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 j') = iter f j' A0).
          { apply IH. exact Hj'lt. }
          rewrite (Inf.PA_PQ_S (Allocating (1, 1 :: nil)) snap A0 j').
          cbn.
          repeat (rewrite let_pair_eq).
          cbn.
          (* The phase at j' is handshake (Hhs_before) and the aux is
             [Allocating (1, 1 :: nil)], so the resp_in of the pstep at j' is [Some 1].
             Stated in terms of [PQ j'] so it rewrites the main goal. *)
          assert (Hresp : snd (Inf.Ctrl.PA.pstep (fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 j'))
                                     (snd (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 j')))
                     = Some 1).
          { destruct (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 j') as [st_j' live_j'] eqn:Hdestr.
            destruct st_j' as [ph_aux snap_j'].
            destruct ph_aux as [ph_j' aux_j'].
            (* The phase at j' is handshake (Request or Wait). *)
            assert (Hph_hs : ph_j' = Inf.Ctrl.PA.Request \/ ph_j' = Inf.Ctrl.PA.Wait).
            { assert (HHs : Inf.Ctrl.PA.is_handshake_at (Allocating (1, 1 :: nil)) snap A0 j').
              { apply (Hhs_before j'). exact Hj'lt. }
              unfold Inf.Ctrl.PA.is_handshake_at in HHs.
              change (match fst (fst (fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 j'))) with
                     | Inf.Ctrl.PA.Request => True
                     | Inf.Ctrl.PA.Wait => True
                     | _ => False end) in HHs.
              rewrite Hdestr in HHs.
              cbn in HHs.
              destruct ph_j'.
              + exfalso. cbn in HHs. inversion HHs.
              + left. reflexivity.
              + right. reflexivity.
              + exfalso. cbn in HHs. inversion HHs. }
            (* The aux at j' is [Allocating (1, 1 :: nil)] (no Done before j'). *)
            assert (Haux : aux_j' = Allocating (1, 1 :: nil)).
            { assert (Haux_pq : snd (fst (fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 j'))) = Allocating (1, 1 :: nil)).
              { apply (Inf.pa_pq_no_done_before_impl_initial_aux (Allocating (1, 1 :: nil)) snap A0 j' Hstep_aux).
                intros c'' Hc''lt. apply Hfirst. lia. }
              assert (Haux_proj : snd (fst (fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 j'))) = aux_j').
              { rewrite Hdestr. cbn. reflexivity. }
              rewrite Haux_proj in Haux_pq.
              exact Haux_pq. }
            destruct Hph_hs as [Hph_req | Hph_wait].
            + rewrite Hph_req. rewrite Haux.
              cbn. repeat (rewrite let_pair_eq). cbn.
              reflexivity.
            + rewrite Hph_wait. rewrite Haux.
              cbn. repeat (rewrite let_pair_eq). cbn.
              reflexivity. }
          rewrite Hresp.
          rewrite HIH.
          unfold Inf.Ctrl.PA.Rp.step.
          assert (iter_comm_local : forall (A : Type) (g : A -> A) (k : nat) (a : A),
                   iter g k (g a) = g (iter g k a)).
          { intros A g k a. revert a. induction k; intros a; cbn; auto. }
          rewrite (iter_comm_local _ f j' A0).
          reflexivity. }
      (* The PQ allocator at c_done = iter f c_done A0 (handshake step). *)
       assert (Halloc_cd : snd (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 c_done) = iter f c_done A0).
       { assert (Hcd_S : c_done = S (c_done - 1)). { lia. }
         rewrite Hcd_S.
         rewrite (Inf.PA_PQ_S (Allocating (1, 1 :: nil)) snap A0 (c_done - 1)).
         cbn.
         repeat (rewrite let_pair_eq).
         cbn.
         (* The resp_in at (c_done - 1) is [Some 1] (handshake + aux [Allocating (1, 1 :: nil)]).
            Stated in terms of [PQ (c_done - 1)] so it rewrites the main goal. *)
         assert (Hresp : snd (Inf.Ctrl.PA.pstep (fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 (c_done - 1)))
                                    (snd (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 (c_done - 1))))
                    = Some 1).
         { destruct (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 (c_done - 1)) as [st_c' live_c'] eqn:Hdestr.
           destruct st_c' as [ph_aux snap_c'].
           destruct ph_aux as [ph_c' aux_c'].
           (* The phase at (c_done - 1) is handshake (Request or Wait). *)
           assert (Hph_hs : ph_c' = Inf.Ctrl.PA.Request \/ ph_c' = Inf.Ctrl.PA.Wait).
           { assert (HHs : Inf.Ctrl.PA.is_handshake_at (Allocating (1, 1 :: nil)) snap A0 (c_done - 1)).
             { exact Hph_c'. }
             unfold Inf.Ctrl.PA.is_handshake_at in HHs.
             change (match fst (fst (fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 (c_done - 1)))) with
                    | Inf.Ctrl.PA.Request => True
                    | Inf.Ctrl.PA.Wait => True
                    | _ => False end) in HHs.
             rewrite Hdestr in HHs.
             cbn in HHs.
             destruct ph_c'.
             + exfalso. cbn in HHs. inversion HHs.
             + left. reflexivity.
             + right. reflexivity.
             + exfalso. cbn in HHs. inversion HHs. }
           (* The aux at (c_done - 1) is [Allocating (1, 1 :: nil)] (no Done before c_done). *)
           assert (Haux : aux_c' = Allocating (1, 1 :: nil)).
           { assert (Haux_pq : snd (fst (fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 (c_done - 1)))) = Allocating (1, 1 :: nil)).
             { apply (Inf.pa_pq_no_done_before_impl_initial_aux (Allocating (1, 1 :: nil)) snap A0 (c_done - 1) Hstep_aux).
               intros c'' Hc''lt. apply Hfirst. lia. }
             assert (Haux_proj : snd (fst (fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 (c_done - 1)))) = aux_c').
             { rewrite Hdestr. cbn. reflexivity. }
             rewrite Haux_proj in Haux_pq.
             exact Haux_pq. }
           destruct Hph_hs as [Hph_req | Hph_wait].
           + rewrite Hph_req. rewrite Haux.
             cbn. repeat (rewrite let_pair_eq). cbn.
             reflexivity.
           + rewrite Hph_wait. rewrite Haux.
             cbn. repeat (rewrite let_pair_eq). cbn.
             reflexivity. }
         (* The allocator at (c_done - 1) is [iter f (c_done - 1) A0]. *)
         assert (Halloc_c' : snd (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 (c_done - 1)) = iter f (c_done - 1) A0).
         { apply Halloc_before. lia. }
         rewrite Hresp.
         rewrite Halloc_c'.
         unfold Inf.Ctrl.PA.Rp.step.
         assert (iter_comm_local : forall (A : Type) (g : A -> A) (k : nat) (a : A),
                  iter g k (g a) = g (iter g k a)).
         { intros A g k a. revert a. induction k; intros a; cbn; auto. }
         rewrite (iter_comm_local _ f (c_done - 1) A0).
         reflexivity. }
      (* The response at c_done is AOk a1' (corr_alloc + OOM + stability). *)
      pose proof (Alloc.corr_alloc A0 1) as Hcorr.
      destruct Hcorr as [k [Hkb [r [Hout_k [Hr_eq _]]]]].
      destruct r as [a1' | ].
      + (* r = AOk a1'. *)
        (* The response at c_done - 1 is Some _ (the Done phase at c_done). *)
        assert (Hresp_c1_some : Alloc.alloc_out (iter f (c_done - 1) A0) (Some 1) None <> None).
        { intros Hcontra.
          exfalso.
          unfold Inf.Ctrl.PA.is_done_at in Hdone.
          assert (Hcd_S : c_done = S (c_done - 1)). { lia. }
          rewrite Hcd_S in Hdone.
          cbn in Hdone.
          cbn in Hdone.
          destruct (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 (c_done - 1)) as [st_c' live_c'] eqn:Hdestr2.
          destruct st_c' as [[ph_c' aux_c'] snap_c'].
          cbn in Hdone.
          cbn in Hdone.
          unfold Inf.Ctrl.PA.pstep in Hdone.
          cbn in Hdone.
          cbn in Hdone.
          (* The phase at (c_done - 1) is handshake (Request or Wait). *)
          assert (Hph_hs : ph_c' = Inf.Ctrl.PA.Request \/ ph_c' = Inf.Ctrl.PA.Wait).
          { unfold Inf.Ctrl.PA.is_handshake_at in Hph_c'.
            rewrite Hdestr2 in Hph_c'.
            cbn in Hph_c'.
            destruct ph_c'.
            + exfalso. cbn in Hph_c'. inversion Hph_c'.
            + left. reflexivity.
            + right. reflexivity.
            + exfalso. cbn in Hph_c'. inversion Hph_c'. }
          destruct Hph_hs as [Hph_req | Hph_wait].
          + rewrite Hph_req in Hdone.
            cbn in Hdone.
            destruct (Inf.Ctrl.PA.Rp.out live_c' (Inf.Ctrl.PA.Rq.req aux_c')) as [resp | ] eqn:Hout_destr.
            - cbn in Hdone.
              assert (Hlive_c' : live_c' = iter f (c_done - 1) A0).
              { cbn in Hconn.
                exact Hconn. }
              assert (Haux_c' : aux_c' = Allocating (1, 1 :: nil)).
              { assert (Haux_pq : snd (fst (fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 (c_done - 1)))) = Allocating (1, 1 :: nil)).
                { apply (Inf.pa_pq_no_done_before_impl_initial_aux (Allocating (1, 1 :: nil)) snap A0 (c_done - 1) Hstep_aux).
                  intros c'' Hc''lt. apply Hfirst. lia. }
                assert (Haux_proj : snd (fst (fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 (c_done - 1)))) = aux_c').
                { rewrite Hdestr2. cbn. reflexivity. }
                rewrite Haux_proj in Haux_pq.
                exact Haux_pq. }
              rewrite Hlive_c' in Hout_destr. rewrite Haux_c' in Hout_destr.
              unfold Inf.Ctrl.PA.Rp.out in Hout_destr.
              cbn in Hout_destr.
              rewrite Hcontra in Hout_destr.
              discriminate Hout_destr.
            - cbn in Hdone.
              exact Hdone.
          + rewrite Hph_wait in Hdone.
            cbn in Hdone.
            destruct (Inf.Ctrl.PA.Rp.out live_c' (Inf.Ctrl.PA.Rq.req aux_c')) as [resp | ] eqn:Hout_destr.
            - cbn in Hdone.
              assert (Hlive_c' : live_c' = iter f (c_done - 1) A0).
              { cbn in Hconn.
                exact Hconn. }
              assert (Haux_c' : aux_c' = Allocating (1, 1 :: nil)).
              { assert (Haux_pq : snd (fst (fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 (c_done - 1)))) = Allocating (1, 1 :: nil)).
                { apply (Inf.pa_pq_no_done_before_impl_initial_aux (Allocating (1, 1 :: nil)) snap A0 (c_done - 1) Hstep_aux).
                  intros c'' Hc''lt. apply Hfirst. lia. }
                assert (Haux_proj : snd (fst (fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 (c_done - 1)))) = aux_c').
                { rewrite Hdestr2. cbn. reflexivity. }
                rewrite Haux_proj in Haux_pq.
                exact Haux_pq. }
              rewrite Hlive_c' in Hout_destr. rewrite Haux_c' in Hout_destr.
              unfold Inf.Ctrl.PA.Rp.out in Hout_destr.
              cbn in Hout_destr.
              rewrite Hcontra in Hout_destr.
              discriminate Hout_destr.
            - cbn in Hdone.
              exact Hdone. }
        (* By stability, the response at c_done - 1 is AOk a1'. *)
        assert (Hresp_c1 : Alloc.alloc_out (iter f (c_done - 1) A0) (Some 1) None = Some (Allocator.AOk a1')).
        { destruct (Alloc.alloc_out (iter f (c_done - 1) A0) (Some 1) None) as [r1 | ] eqn:Hdestr_resp.
           + assert (Hord : k <= c_done - 1 \/ c_done - 1 <= k). { lia. }
             destruct Hord as [Hk_le | Hc1_le].
             - pose proof (Alloc.stable_alloc A0 (Some 1) None k (c_done - 1) Hk_le) as Hstable.
               rewrite Hout_k in Hstable.
               simpl in Hstable.
               rewrite <- Hdestr_resp.
               exact Hstable.
             - change (Alloc.alloc_out (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) (c_done - 1) A0) (Some 1) None = Some r1) in Hdestr_resp.
               pose proof (Alloc.stable_alloc A0 (Some 1) None (c_done - 1) k Hc1_le) as Hstable.
               rewrite Hdestr_resp in Hstable.
               simpl in Hstable.
               rewrite Hstable in Hout_k.
               injection Hout_k as Hr1_eq.
               subst r1.
               reflexivity.
           + exfalso.
             apply Hresp_c1_some.
             reflexivity. }
         (* By stability (c_done - 1 <= c_done), the response at c_done is AOk a1'. *)
         assert (Hresp_cd : Alloc.alloc_out (iter f c_done A0) (Some 1) None = Some (Allocator.AOk a1')).
         { assert (Hcd_S2 : c_done = S (c_done - 1)). { lia. }
           pose proof (Alloc.stable_alloc A0 (Some 1) None (c_done - 1) (S (c_done - 1)) (le_S (c_done - 1) (c_done - 1) (le_n (c_done - 1)))) as Hstable.
           change (Alloc.alloc_out (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) (c_done - 1) A0) (Some 1) None = Some (Allocator.AOk a1')) in Hresp_c1.
           rewrite Hresp_c1 in Hstable.
           simpl in Hstable.
           rewrite Hcd_S2.
           exact Hstable. }
        (** The aux at c_done + 2 is AllocDone 2: the consume at c_done gives
            Allocating (2, nil), and the CheckReady step at c_done + 1 finalizes
            it to AllocDone 2. *)
        assert (Haux_cd1 : Inf.pa_is_allocdone (fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 (S (S c_done)))) = true).
          { pose proof (Inf.PA_PQ_S (Allocating (1, 1 :: nil)) snap A0 (S c_done)) as Hpq.
            rewrite Hpq.
            cbn.
            unfold Inf.pa_is_allocdone, Inf.pa_aux.
            cbn.
            repeat (rewrite let_pair_eq).
            cbn.
            destruct (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 c_done) as [st_cd live_cd] eqn:Hdestr_cd.
            destruct st_cd as [[ph_cd aux_cd] snap_cd].
            assert (Hph_cd_done : ph_cd = Inf.Ctrl.PA.Done).
            { unfold Inf.Ctrl.PA.is_done_at in Hdone.
              rewrite Hdestr_cd in Hdone.
              cbn in Hdone.
              destruct ph_cd.
              + exfalso. cbn in Hdone. inversion Hdone.
              + exfalso. cbn in Hdone. inversion Hdone.
              + exfalso. cbn in Hdone. inversion Hdone.
              + reflexivity. }
            assert (Haux_cd : aux_cd = Allocating (1, 1 :: nil)).
            { cbn in Haux_cdone.
              exact Haux_cdone. }
            rewrite Hph_cd_done, Haux_cd.
            unfold Inf.Ctrl.PA.pstep.
            cbn.
            assert (Hlive_cd : live_cd = iter f c_done A0).
            { cbn in Halloc_cd.
              exact Halloc_cd. }
            assert (Hout_cd : Inf.Ctrl.PA.Rp.out live_cd (Some 1) = Some (AOk a1')).
            { unfold Inf.Ctrl.PA.Rp.out.
              rewrite Hlive_cd.
              exact Hresp_cd. }
            rewrite Hout_cd.
            cbn.
            reflexivity. }
        (* The aux is not AllocDone for all k < c_done + 2 (no Done before
           c_done; at c_done the aux is Allocating (1, 1 :: nil); at c_done + 1
           the aux is Allocating (2, nil); neither is AllocDone). *)
        assert (Haux_pre_cd1 : forall k2, k2 < S (S c_done) ->
                 Inf.pa_is_allocdone (fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 k2)) = false).
        { intros k2 Hk2lt.
          assert (Hk2_split : k2 < c_done \/ k2 = c_done \/ k2 = S c_done). { lia. }
          destruct Hk2_split as [Hk2lt_cd | Hk2rest].
          - (* k2 < c_done: aux = Allocating (1, 1 :: nil) (no Done before c_done). *)
            assert (Haux_k2 : snd (fst (fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 k2))) = Allocating (1, 1 :: nil)).
            { apply (Inf.pa_pq_no_done_before_impl_initial_aux (Allocating (1, 1 :: nil)) snap A0 k2 Hstep_aux).
              intros c'' Hc''lt.
              apply Hfirst.
              lia. }
            unfold Inf.pa_is_allocdone, Inf.pa_aux.
            rewrite Haux_k2.
            cbn.
            reflexivity.
          - (* k2 = c_done \/ k2 = S c_done: split. *)
            destruct Hk2rest as [Hk2eq_cd | Hk2eq_sc].
            + (* k2 = c_done: aux = Allocating (1, 1 :: nil) (Haux_cdone). *)
              subst k2.
              unfold Inf.pa_is_allocdone.
              rewrite Haux_cdone.
              cbn.
              reflexivity.
            + (* k2 = S c_done: aux = Allocating (2, nil) (the consume at c_done). *)
              subst k2.
              unfold Inf.pa_is_allocdone, Inf.pa_aux.
              cbn.
              repeat (rewrite let_pair_eq).
              cbn.
              destruct (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 c_done) as [st_cd live_cd] eqn:Hdestr3c.
              cbn.
              destruct st_cd as [[ph_cd aux_cd] snap_cd].
              cbn.
              assert (Hph_cd_done : ph_cd = Inf.Ctrl.PA.Done).
              { unfold Inf.Ctrl.PA.is_done_at in Hdone.
                rewrite Hdestr3c in Hdone.
                cbn in Hdone.
                destruct ph_cd.
                + exfalso. cbn in Hdone. inversion Hdone.
                + exfalso. cbn in Hdone. inversion Hdone.
                + exfalso. cbn in Hdone. inversion Hdone.
                + reflexivity. }
              assert (Haux_cd : aux_cd = Allocating (1, 1 :: nil)).
              { cbn in Haux_cdone.
                exact Haux_cdone. }
              assert (Hlive_cd : live_cd = iter f c_done A0).
              { cbn in Halloc_cd.
                exact Halloc_cd. }
              rewrite Hph_cd_done.
              rewrite Haux_cd.
              unfold Inf.Ctrl.PA.pstep.
              cbn.
              repeat (rewrite let_pair_eq).
              cbn.
              unfold Inf.Ctrl.PA.Rp.out.
              rewrite Hlive_cd.
              rewrite Hresp_cd.
              cbn.
              repeat (rewrite let_pair_eq).
              cbn.
              reflexivity. }
        (* n' is the first cycle where the aux is AllocDone; c_done + 2 is
           such a cycle; so n' = c_done + 2. *)
        assert (Hn'_eq : n' = S (S c_done)).
        { assert (Hn'_ge : S (S c_done) <= n').
          { destruct (classic (S (S c_done) <= n')) as [Hle | Hlt].
            - exact Hle.
            - exfalso.
              assert (Hauxn_notready : Inf.pa_is_allocdone (fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 n')) = false).
              { apply Haux_pre_cd1. lia. }
              rewrite Hauxn_notready in Hauxn_pq.
              discriminate Hauxn_pq. }
          assert (Hn'_le : n' <= S (S c_done)).
          { destruct (classic (n' <= S (S c_done))) as [Hle | Hgt].
            - exact Hle.
            - exfalso.
              assert (Haux_cd1_notready : Inf.pa_is_allocdone (fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 (S (S c_done)))) = false).
              { apply (Haux_pre_pq (S (S c_done))). lia. }
              rewrite Haux_cd1_notready in Haux_cd1.
              discriminate Haux_cd1. }
          lia. }
        (* Set m = c_done. Extract the 4 conjuncts. *)
        exists c_done.
        split.
        rewrite Hn'_eq. lia.
        split.
        (* snd (alloc_traj ast0 A0 n) = Alloc.step (iter f c_done A0) None None. *)
          rewrite Hbridge.
          rewrite Hn'_eq.
          (* The allocator at c_done is quiescent (the response was handled). *)
          assert (Hqa_cd : Alloc.in_flight_alloc (iter f c_done A0) = false).
          { (* The window is open at c_done - 1. *)
            assert (Hm2 : 2 <= c_done).
            { (* c_done = 0 is excluded by Hcpos; c_done = 1 would make the
                 response observable at the quiescent entry A0, contradicting
                 quiescent_no_response. *)
              destruct (classic (2 <= c_done)) as [Hle | Hcontra].
              - exact Hle.
              - exfalso.
                assert (Hc1 : c_done = 1). { lia. }
                subst c_done.
                assert (Hqnr : Alloc.alloc_out A0 (Some 1) None = None).
                { apply (Alloc.quiescent_no_response A0 1). exact Hqa. exact Hqf. }
                cbn in Hresp_c1.
                rewrite Hqnr in Hresp_c1.
                discriminate Hresp_c1. }
            assert (Hfirst_alloc : forall j, j < c_done - 1 ->
                    Alloc.alloc_out (iter f j A0) (Some 1) None = None).
            { intros j Hjlt.
              assert (Hsj_lt : S j < c_done). { lia. }
              assert (Hno_done : ~ Inf.Ctrl.PA.is_done_at (Allocating (1, 1 :: nil)) snap A0 (S j)).
              { apply Hfirst. exact Hsj_lt. }
              assert (Hhs_j : Inf.Ctrl.PA.is_handshake_at (Allocating (1, 1 :: nil)) snap A0 j).
              { apply Hhs_before. lia. }
              assert (Halloc_j : snd (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 j) = iter f j A0).
              { apply Halloc_before. lia. }
              destruct (Alloc.alloc_out (iter f j A0) (Some 1) None) as [r | ] eqn:Hresp.
              * exfalso.
                apply Hno_done.
                assert (Hdone_Sj : Inf.Ctrl.PA.is_done_at (Allocating (1, 1 :: nil)) snap A0 (S j)).
                { unfold Inf.Ctrl.PA.is_done_at.
                  change (match fst (let (st_prev, resp_prev) := Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 j in
                                       let (st, resp_in) := Inf.Ctrl.PA.pstep st_prev resp_prev in
                                       (st, Inf.Ctrl.PA.Rp.step resp_prev resp_in)) with
                         | (Inf.Ctrl.PA.Done, _, _) => True
                         | _ => False end).
                  destruct (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 j) as [st_j live_j] eqn:Hdestr_j.
                  cbn.
                  repeat (rewrite let_pair_eq).
                  cbn.
                  destruct st_j as [[ph_j aux_j] snap_j].
                  cbn in Halloc_j.
                  assert (Haux_j : aux_j = Allocating (1, 1 :: nil)).
                  { assert (Haux_pq : snd (fst (fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 j))) = Allocating (1, 1 :: nil)).
                    { apply (Inf.pa_pq_no_done_before_impl_initial_aux (Allocating (1, 1 :: nil)) snap A0 j Hstep_aux).
                      intros c'' Hc''lt. apply Hfirst. lia. }
                    assert (Haux_proj : snd (fst (fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 j))) = aux_j).
                    { rewrite Hdestr_j. cbn. reflexivity. }
                    rewrite Haux_proj in Haux_pq.
                    exact Haux_pq. }
                  destruct ph_j.
                  + exfalso.
                    unfold Inf.Ctrl.PA.is_handshake_at in Hhs_j.
                    rewrite Hdestr_j in Hhs_j.
                    cbn in Hhs_j.
                    inversion Hhs_j.
                  + cbn.
                    assert (Hreq_j : Inf.Ctrl.PA.Rq.req aux_j = Some 1).
                    { rewrite Haux_j. cbn. reflexivity. }
                    rewrite Hreq_j.
                    unfold Inf.Ctrl.PA.Rp.out.
                    rewrite Halloc_j.
                    rewrite Hresp.
                    cbn.
                    exact I.
                  + cbn.
                    assert (Hreq_j : Inf.Ctrl.PA.Rq.req aux_j = Some 1).
                    { rewrite Haux_j. cbn. reflexivity. }
                    rewrite Hreq_j.
                    unfold Inf.Ctrl.PA.Rp.out.
                    rewrite Halloc_j.
                    rewrite Hresp.
                    cbn.
                    exact I.
                  + exfalso.
                    unfold Inf.Ctrl.PA.is_handshake_at in Hhs_j.
                    rewrite Hdestr_j in Hhs_j.
                    cbn in Hhs_j.
                    inversion Hhs_j. }
                exact Hdone_Sj.
              * reflexivity. }
            assert (Hinflight_c1 : Alloc.in_flight_alloc (iter f (c_done - 1) A0) = true).
            { exact (Inf.in_flight_open_until_handling A0 c_done Hqa Hm2 Hresp_c1_some Hfirst_alloc). }
            pose proof (proj2 (proj2 (Alloc.in_flight_alloc_consistent)
                       (iter f (c_done - 1) A0) (Some 1) None)) as Hcons3.
            assert (Hcd_S : c_done = S (c_done - 1)). { lia. }
            rewrite Hcd_S.
            assert (iter_S_local : forall (A : Type) (g : A -> A) (n' : nat) (a : A),
                     iter g (S n') a = iter g n' (g a)).
            { intros. reflexivity. }
            rewrite (iter_S_local Alloc.t f (c_done - 1) A0).
            assert (Hout_some : Alloc.alloc_out (iter f (c_done - 1) A0) (Some 1) None <> None).
            { exact Hresp_c1_some. }
            (* Bridge iter f (c_done - 1) (f A0) to f (iter f (c_done - 1) A0)
               to match the clearing clause of in_flight_alloc_consistent. *)
            assert (iter_comm : forall (A : Type) (g : A -> A) (n : nat) (x : A),
                     iter g n (g x) = g (iter g n x)).
            { intros A g n x. revert x. induction n; intros x; cbn; auto. }
            rewrite (iter_comm Alloc.t f (c_done - 1) A0).
            cbn.
            apply Hcons3.
            - exact Hinflight_c1.
            - exact Hout_some. }
          assert (Hqf_cd : Alloc.in_flight_free (iter f c_done A0) = false).
          { (* The free port is idle throughout (no free requests are issued). *)
            assert (Hqf_iter : forall kq, Alloc.in_flight_free (iter f kq A0) = false).
            { intros kq.
              induction kq as [| kq' IHkq'].
              + exact Hqf.
              + assert (iter_S : forall (nn : nat) (xx : Alloc.t), iter f (S nn) xx = iter f nn (f xx)).
                { intros nn xx. reflexivity. }
                assert (iter_comm : forall (nn : nat) (xx : Alloc.t), iter f nn (f xx) = f (iter f nn xx)).
                { intros nn xx. revert xx. induction nn; intros xx; cbn; auto. }
                rewrite (iter_S kq' A0).
                rewrite (iter_comm kq' A0).
                cbn.
                apply (Alloc.idle_free_preserves_quiescence (iter f kq' A0) (Some 1)).
                exact IHkq'. }
            exact (Hqf_iter c_done). }
          assert (Hidle_cd : Alloc.step (iter f c_done A0) None None = iter f c_done A0).
          { apply (Alloc.idle_preserves_alloc_state (iter f c_done A0)).
            - exact Hqa_cd.
            - exact Hqf_cd. }
          (* The allocator at S (S c_done) is iter f c_done A0 (idle steps preserve). *)
          assert (Hlhs : snd (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 (S (S c_done))) = iter f c_done A0).
          { rewrite (Inf.PA_PQ_S (Allocating (1, 1 :: nil)) snap A0 (S c_done)).
            cbn.
            repeat (rewrite let_pair_eq).
            cbn.
            (* The cbn above already expanded the recursive PQ ... (S c_done)
               down to PQ ... c_done, so no second PA_PQ_S rewrite is needed. *)
            rewrite Halloc_cd.
            (* The response at c_done is None (Done phase). *)
            assert (Hresp_none_cd : snd (Inf.Ctrl.PA.pstep (fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 c_done)) (iter f c_done A0)) = None).
            { unfold Inf.Ctrl.PA.pstep.
              destruct (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 c_done) as [st_cd live_cd] eqn:Hdestr4.
              destruct st_cd as [[ph_cd aux_cd] snap_cd].
              unfold Inf.Ctrl.PA.is_done_at in Hdone.
              change (match fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 c_done) with
                     | (Inf.Ctrl.PA.Done, _, _) => True
                     | _ => False end) in Hdone.
              rewrite Hdestr4 in Hdone.
              cbn in Hdone.
              destruct ph_cd.
              + exfalso. cbn in Hdone. inversion Hdone.
              + exfalso. cbn in Hdone. inversion Hdone.
              + exfalso. cbn in Hdone. inversion Hdone.
              + cbn.
                destruct (Inf.Ctrl.PA.Rp.out (iter f c_done A0) (Inf.Ctrl.PA.Rq.req aux_cd)) as [resp | ].
                * cbn. reflexivity.
                * cbn. reflexivity. }
            rewrite Hresp_none_cd.
            cbn.
            (* The response at S c_done is None (CheckReady phase). *)
            assert (Hresp_none_sc : snd (Inf.Ctrl.PA.pstep (fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 (S c_done))) (snd (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 (S c_done)))) = None).
            { (* The phase at S c_done is CheckReady (the Done->CheckReady transition). *)
              unfold Inf.Ctrl.PA.pstep.
              destruct (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 (S c_done)) as [st_sc live_sc] eqn:Hdestr_sc3.
              destruct st_sc as [[ph_sc aux_sc] snap_sc].
              assert (Hph_sc_cr : ph_sc = Inf.Ctrl.PA.CheckReady).
              { rewrite (Inf.PA_PQ_S (Allocating (1, 1 :: nil)) snap A0 c_done) in Hdestr_sc3.
                cbn in Hdestr_sc3.
                repeat (rewrite let_pair_eq in Hdestr_sc3).
                cbn in Hdestr_sc3.
                destruct (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 c_done) as [st_cd live_cd] eqn:Hdestr3d.
                destruct st_cd as [[ph_cd aux_cd] snap_cd].
                assert (Hph_cd_done : ph_cd = Inf.Ctrl.PA.Done).
                { unfold Inf.Ctrl.PA.is_done_at in Hdone.
                  rewrite Hdestr3d in Hdone.
                  cbn in Hdone.
                  destruct ph_cd.
                  + exfalso. cbn in Hdone. inversion Hdone.
                  + exfalso. cbn in Hdone. inversion Hdone.
                  + exfalso. cbn in Hdone. inversion Hdone.
                  + reflexivity. }
                (* Extract ph_sc = phase of (pstep (ph_cd, aux_cd, snap_cd) live_cd)
                   from the pair equality Hdestr_sc3 via two f_equal projections. *)
                pose proof (f_equal (fun x => fst (fst x)) Hdestr_sc3) as Htmp.
                cbn in Htmp.
                pose proof (f_equal fst Htmp) as Hph_eq.
                cbn in Hph_eq.
                symmetry in Hph_eq.
                rewrite Hph_eq.
                rewrite Hph_cd_done.
                cbn.
                destruct (Inf.Ctrl.PA.Rp.out live_cd (Inf.Ctrl.PA.Rq.req aux_cd)) as [resp | ].
                + cbn. reflexivity.
                + cbn. reflexivity. }
              rewrite Hph_sc_cr.
              cbn.
              repeat (rewrite let_pair_eq).
              cbn.
              reflexivity. }
            (* The response of the second pstep is None (Done->CheckReady->CheckReady). *)
            unfold Inf.Ctrl.PA.pstep.
            destruct (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 c_done) as [st_cd live_cd] eqn:Hdestr_cd2.
            destruct st_cd as [[ph_cd aux_cd] snap_cd].
            unfold Inf.Ctrl.PA.is_done_at in Hdone.
            rewrite Hdestr_cd2 in Hdone.
            cbn in Hdone.
            destruct ph_cd.
            + exfalso. cbn in Hdone. inversion Hdone.
            + exfalso. cbn in Hdone. inversion Hdone.
            + exfalso. cbn in Hdone. inversion Hdone.
            + cbn.
              repeat (rewrite let_pair_eq).
              cbn.
              destruct (Inf.Ctrl.PA.Rp.out (iter f c_done A0) (Inf.Ctrl.PA.Rq.req aux_cd)) as [resp | ].
              * cbn.
                unfold Inf.Ctrl.PA.Rp.step.
                transitivity (Alloc.step (iter f c_done A0) None None).
                - f_equal. exact Hidle_cd.
                - exact Hidle_cd.
              * cbn.
                unfold Inf.Ctrl.PA.Rp.step.
                transitivity (Alloc.step (iter f c_done A0) None None).
                - f_equal. exact Hidle_cd.
                - exact Hidle_cd. }
          assert (Hrhs : Alloc.step (iter f c_done A0) None None = iter f c_done A0).
          { exact Hidle_cd. }
          rewrite Hlhs.
          rewrite Hrhs.
          reflexivity.
        split.
        (* alloc_out (iter f (c_done - 1) A0) (Some 1) None <> None. *)
          exact Hresp_c1_some.
        (* forall j < c_done - 1, alloc_out (iter f j A0) (Some 1) None = None. *)
          intros j Hjlt.
          assert (Hsj_lt : S j < c_done). { lia. }
          assert (Hno_done : ~ Inf.Ctrl.PA.is_done_at (Allocating (1, 1 :: nil)) snap A0 (S j)).
          { apply Hfirst. exact Hsj_lt. }
          assert (Hhs_j : Inf.Ctrl.PA.is_handshake_at (Allocating (1, 1 :: nil)) snap A0 j).
          { apply Hhs_before. lia. }
          assert (Halloc_j : snd (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 j) = iter f j A0).
          { apply Halloc_before. lia. }
          destruct (Alloc.alloc_out (iter f j A0) (Some 1) None) as [r | ] eqn:Hresp.
          * (* Response at cycle j => Done phase at cycle S j: contradicts Hno_done. *)
            exfalso.
            apply Hno_done.
            assert (Hdone_Sj : Inf.Ctrl.PA.is_done_at (Allocating (1, 1 :: nil)) snap A0 (S j)).
            {
              unfold Inf.Ctrl.PA.is_done_at.
              change (match fst (let (st_prev, resp_prev) := Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 j in
                                   let (st, resp_in) := Inf.Ctrl.PA.pstep st_prev resp_prev in
                                   (st, Inf.Ctrl.PA.Rp.step resp_prev resp_in)) with
                      | (Inf.Ctrl.PA.Done, _, _) => True
                      | _ => False end).
              destruct (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 j) as [st_j live_j] eqn:Hdestr_j.
              cbn.
              repeat (rewrite let_pair_eq).
              cbn.
              destruct st_j as [[ph_j aux_j] snap_j].
              cbn in Halloc_j.
              assert (Haux_j : aux_j = Allocating (1, 1 :: nil)).
              { assert (Haux_pq : snd (fst (fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 j))) = Allocating (1, 1 :: nil)).
                { apply (Inf.pa_pq_no_done_before_impl_initial_aux (Allocating (1, 1 :: nil)) snap A0 j Hstep_aux).
                  intros c'' Hc''lt. apply Hfirst. lia. }
                assert (Haux_proj : snd (fst (fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 j))) = aux_j).
                { rewrite Hdestr_j. cbn. reflexivity. }
                rewrite Haux_proj in Haux_pq.
                exact Haux_pq. }
              destruct ph_j.
              + (* CheckReady: contradicts Hhs_j. *)
                exfalso.
                unfold Inf.Ctrl.PA.is_handshake_at in Hhs_j.
                rewrite Hdestr_j in Hhs_j.
                cbn in Hhs_j.
                inversion Hhs_j.
              + (* Request: out = Some r => phase' = Done. *)
                cbn.
                assert (Hreq_j : Inf.Ctrl.PA.Rq.req aux_j = Some 1).
                { rewrite Haux_j. cbn. reflexivity. }
                rewrite Hreq_j.
                unfold Inf.Ctrl.PA.Rp.out.
                rewrite Halloc_j.
                rewrite Hresp.
                cbn.
                exact I.
              + (* Wait: same. *)
                cbn.
                assert (Hreq_j : Inf.Ctrl.PA.Rq.req aux_j = Some 1).
                { rewrite Haux_j. cbn. reflexivity. }
                rewrite Hreq_j.
                unfold Inf.Ctrl.PA.Rp.out.
                rewrite Halloc_j.
                rewrite Hresp.
                cbn.
                exact I.
              + (* Done: contradicts Hhs_j. *)
                exfalso.
                unfold Inf.Ctrl.PA.is_handshake_at in Hhs_j.
                rewrite Hdestr_j in Hhs_j.
                cbn in Hhs_j.
                inversion Hhs_j.
            }
            exact Hdone_Sj.
          * (* No response at cycle j: the goal is None = None. *)
            reflexivity.
      + (* r = AOom: contradicts the OOM guard. *)
        exfalso.
        rewrite <- Hr_eq in Hoomb.
        apply Hoomb.
        reflexivity.
  Qed.

  (** [alloc2_endpoint_alloc_state]: at the [CtlAlloc -> CtlReduce] exit, the
      allocator is exactly one alloc (of size 1) ahead of the entry allocator.
      The [CtlAlloc] phase performs exactly one size-1 alloc (the aux goes
      [Allocating (1, 1 :: nil)] -> [Ready]). This is the [CtlAlloc] analogue of
      [alloc1_endpoint_alloc_state] and yields the free-budget monotonicity
      ([X' <= X]) needed for the [CtlAlloc] cycle bound. *)
  Lemma alloc2_endpoint_alloc_state (s : t) (n : nat) (ast0 : Inf.Ctrl.PA.state) (a1 : nat) :
    well_configured s ->
    Inf.Ctrl.cu_ctl s = CtlAlloc ->
    Inf.Ctrl.cu_proto s = Inf.Ctrl.PLAlloc ast0 ->
    Inf.pa_aux ast0 = Allocating (1, 1 :: nil) ->
    fst (fst ast0) = Inf.Ctrl.PA.CheckReady ->
    (forall k, k < n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlAlloc) ->
    Inf.Ctrl.cu_ctl (iter Inf.step n s) = CtlReduce ->
    Inf.Ctrl.cu_alloc (iter Inf.step n s) = fst (Alloc.alloc (Inf.Ctrl.cu_alloc s) 1).
  Proof.
    intros Hwc Hctl Hproto Haux0 Hphase Hstay Hctln.
    set (A0 := Inf.Ctrl.cu_alloc s).
    set (A1 := fst (Alloc.alloc A0 1)).
    set (f := fun s' => Alloc.step s' (Some 1) None).
    unfold well_configured, Inf.Core.well_configured in Hwc.
    rewrite Hctl in Hwc.
    cbn in Hwc.
    destruct Hwc as [Hidle Hrest].
    destruct Hrest as [Hidle2 Hrest2].
    destruct Hrest2 as [Hidle_free Ha1ok Hbusy Hpd Hdone Hpf1 Hpf2 _].
    pose proof (alloc2_exit_alloc_eq_traj s ast0 n Hctl Hproto Hstay Hctln) as Hexit_traj.
    rewrite Hexit_traj.
    change (Inf.Ctrl.cu_alloc s) with A0.
    change (fst (Alloc.alloc A0 1)) with A1.
    (* n > 0 *)
    assert (Hnnz : n <> 0).
    { intro Hnz. subst n. cbn in Hctln. rewrite Hctl in Hctln. discriminate Hctln. }
    (* The endpoint is ready *)
    pose proof (alloc2_ready_at_transition s ast0 n Hctl Hproto Hstay Hctln Hnnz) as Hready_raw.
    change (Inf.Ctrl.cu_alloc s) with A0 in Hready_raw.
    rename Hready_raw into Hready.
    (* Generalized link: ctl_alloc2_done at step k' = pa_is_allocdone at step S k' *)
    assert (Hlink_gen : forall k', k' < n ->
      Inf.Ctrl.ctl_alloc_done (Inf.Ctrl.cu_drive (iter Inf.step k' s)) =
      Inf.pa_is_allocdone (fst (Inf.alloc_traj ast0 A0 (S k')))).
    {
      intros k' Hk'lt.
      assert (Hstay_k' : forall kk, kk <= k' -> Inf.Ctrl.cu_ctl (iter Inf.step kk s) = CtlAlloc).
      { intros kk Hkk. apply Hstay. lia. }
      pose proof (Inf.alloc_bridge s ast0 k' Hctl Hproto Hstay_k') as Hbr.
      repeat (rewrite let_pair_eq in Hbr).
      destruct Hbr as [Hproto_k' Halloc_k'].
      change (Inf.Ctrl.cu_alloc s) with A0 in Hproto_k'.
      change (Inf.Ctrl.cu_alloc s) with A0 in Halloc_k'.
      assert (Hproto_drive : Inf.Ctrl.cu_proto (Inf.Ctrl.cu_drive (iter Inf.step k' s)) =
                 Inf.Ctrl.PLAlloc (fst (Inf.alloc_traj ast0 A0 (S k')))).
      { unfold Inf.Ctrl.cu_drive.
        cbn.
        rewrite (Hstay k' Hk'lt).
        rewrite Hproto_k'.
        cbn.
        repeat (rewrite let_pair_eq).
        rewrite Halloc_k'.
        cbn.
        repeat (rewrite let_pair_eq).
        f_equal. }
      unfold Inf.Ctrl.ctl_alloc_done, Inf.Ctrl.alloc_aux.
      rewrite Hproto_drive.
      cbn.
      unfold Inf.pa_is_allocdone, Inf.pa_aux.
      cbn.
      reflexivity.
    }
    (* Not ready before n *)
    assert (Hnotready : forall k, k < n -> Inf.pa_is_allocdone (fst (Inf.alloc_traj ast0 A0 k)) = false).
    {
      intros k Hklt.
      induction k as [| k' IH].
      - (* k = 0: the aux is Allocating (1, 1 :: nil) at step 0 (progress 1 < 2). *)
        assert (Hbase : Inf.alloc_traj ast0 A0 0 = (ast0, A0)).
        { reflexivity. }
        rewrite Hbase.
        cbn.
        simpl in Haux0.
        unfold Inf.pa_is_allocdone.
        rewrite Haux0.
        cbn.
        reflexivity.
      - (* k = S k': the controller is in CtlAlloc at step S k',
             so the transition to CtlReduce did NOT happen at step S k'. *)
        assert (Hk'lt : k' < n). { lia. }
        assert (Hctl_Sk' : Inf.Ctrl.cu_ctl (iter Inf.step (S k') s) = CtlAlloc).
        { exact (Hstay (S k') Hklt). }
        assert (Hph : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive (iter Inf.step k' s)) = CtlAlloc).
        { rewrite (Inf.cu_drive_preserves_ctl (iter Inf.step k' s)).
          exact (Hstay k' Hk'lt). }
        assert (iter_S_local : forall (A : Type) (f : A -> A) (n' : nat) (a : A),
                 iter f (S n') a = iter f n' (f a)).
        { intros. reflexivity. }
        assert (iter_comm_local : forall (A : Type) (g : A -> A) (k2 : nat) (a : A),
                 iter g k2 (g a) = g (iter g k2 a)).
        { intros A g k2 a. revert a. induction k2; intros a; cbn; auto. }
        rewrite (iter_S_local _ Inf.step k' s) in Hctl_Sk'.
        rewrite (iter_comm_local _ Inf.step k' s) in Hctl_Sk'.
        rewrite (Inf.step_alloc_eval (iter Inf.step k' s) Hph) in Hctl_Sk'.
        destruct (Inf.Ctrl.ctl_alloc_done (Inf.Ctrl.cu_drive (iter Inf.step k' s))) eqn:Hdone.
        + exfalso.
          cbn in Hctl_Sk'.
          discriminate Hctl_Sk'.
        + rewrite (Hlink_gen k' Hk'lt) in Hdone.
          cbn in Hdone.
          exact Hdone.
    }
    (* Apply traj_alloc_shape2 *)
    change (Inf.Ctrl.cu_alloc s) with A0 in Hidle.
    change (Inf.Ctrl.cu_alloc s) with A0 in Hidle_free.
    change (Inf.Ctrl.cu_alloc s) with A0 in Ha1ok.
    pose proof (proj1 (proj2 (proj2 Ha1ok))) as Hoomb.
    pose proof (traj_alloc_shape2 ast0 A0 n a1
      Hphase Haux0 Hidle Hidle_free Hnotready Hready Hoomb) as Hshape.
    destruct Hshape as [m [Hnm [Hshape_alloc [Hresp Hfirst]]]].
    rewrite Hshape_alloc.
    (* The response is not observable at the quiescent entry A0 (cycle 0). *)
    assert (Hnoobs0 : Alloc.alloc_out A0 (Some 1) None = None).
    { exact (Alloc.quiescent_no_response A0 1 Hidle Hidle_free). }
    (* m >= 2 (the response is not observable at the quiescent entry A0). *)
    assert (Hm2 : 2 <= m).
    {
      destruct (classic (m - 1 = 0)) as [Hm1_0 | Hm1_ne0].
      - exfalso.
        rewrite Hm1_0 in Hresp.
        cbn in Hresp.
        apply Hresp.
        exact Hnoobs0.
      - lia.
    }
    (* iter f m A0 = step (iter f (m-1) A0) (Some 1) None. *)
    assert (Hiter_m :
             iter f m A0
             = Alloc.step (iter f (m - 1) A0) (Some 1) None).
    {
      assert (HmS : m = S (m - 1)). { lia. }
      rewrite HmS.
      assert (Hsub : S (m - 1) - 1 = m - 1). { lia. }
      rewrite Hsub.
      assert (iter_S_local : forall (A : Type) (g : A -> A) (n : nat) (a : A),
               iter g (S n) a = iter g n (g a)).
      { intros. reflexivity. }
      assert (iter_comm_local : forall (A : Type) (g : A -> A) (k2 : nat) (a : A),
               iter g k2 (g a) = g (iter g k2 a)).
      { intros A g k2 a. revert a. induction k2; intros a; cbn; auto. }
      rewrite (iter_S_local Alloc.t f (m - 1) A0).
      rewrite (iter_comm_local Alloc.t f (m - 1) A0).
      reflexivity.
    }
    (* The window is open at m-1. *)
    assert (Hinflight_m1 : Alloc.in_flight_alloc (iter f (m - 1) A0) = true).
    { exact (Inf.in_flight_open_until_handling A0 m Hidle Hm2 Hresp Hfirst). }
    (* The window clears on the step m-1 -> m. *)
    assert (Hqa_m : Alloc.in_flight_alloc (iter f m A0) = false).
    {
      pose proof (proj2 (proj2 (Alloc.in_flight_alloc_consistent)
                 (iter f (m - 1) A0) (Some 1) None)) as Hcons3.
      rewrite Hiter_m.
      apply Hcons3.
      - exact Hinflight_m1.
      - exact Hresp.
    }
    (* The free port is idle throughout the f-trajectory. *)
    assert (Hqf_all : forall j, Alloc.in_flight_free (iter f j A0) = false).
    {
      intros j.
      induction j as [| j' IH].
      - cbn. exact Hidle_free.
      - cbn.
        assert (iter_comm_local : forall (A : Type) (g : A -> A) (k2 : nat) (a : A),
                 iter g k2 (g a) = g (iter g k2 a)).
        { intros A g k2 a. revert a. induction k2; intros a; cbn; auto. }
        rewrite (iter_comm_local Alloc.t f j' A0).
        exact (Alloc.idle_free_preserves_quiescence (iter f j' A0) (Some 1) IH).
    }
    assert (Hqf_m : Alloc.in_flight_free (iter f m A0) = false).
    { exact (Hqf_all m). }
    (* corr_alloc pins the handling state to A1. *)
    pose proof (Alloc.corr_alloc A0 1) as Hcorr.
    destruct Hcorr as [k [Hkcb [r' [Hout_k [Hr_eq Hstate_k]]]]].
    (* The response is first observable at m-1, so k >= m-1. *)
    assert (Hk_not_lt : ~ (k < m - 1)).
    {
      intros Hklt.
      pose proof (Hfirst k Hklt) as Hfirst_k.
      rewrite Hfirst_k in Hout_k.
      discriminate Hout_k.
    }
    assert (Hk_ge : m - 1 <= k). { lia. }
    (* The handling cycle k is not m-1: the window is open at m-1, but the
         result state A1 is quiescent (alloc_result_quiescent). So k >= m. *)
    assert (Hk_not_m1 : k <> m - 1).
    {
      intros Hk_m1.
      assert (Hm1_A1 : iter f (m - 1) A0 = A1).
      { rewrite Hk_m1 in Hstate_k. exact Hstate_k. }
      assert (Hif_A1 : Alloc.in_flight_alloc A1 = true).
      { rewrite Hm1_A1 in Hinflight_m1. exact Hinflight_m1. }
      assert (Hq_A1 : Alloc.in_flight_alloc A1 = false).
      { exact (proj1 (Alloc.alloc_result_quiescent A0 1)). }
      rewrite Hq_A1 in Hif_A1.
      discriminate Hif_A1.
    }
    assert (Hk_ge_m : S (m - 1) <= k).
    { lia. }
    (* The allocator state is stable from the post-handling cycle onward. *)
    pose proof (Alloc.alloc_state_stable_after_handling A0 1 (m - 1) k Hk_ge_m) as Hstable2.
    destruct (Alloc.alloc_out (iter f (m - 1) A0) (Some 1) None) as [r | ] eqn:Hdestr.
    - (* Some r: the response is observable at m-1. *)
      change (Alloc.alloc_out (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) (m - 1) A0) (Some 1) None)
        with (Alloc.alloc_out (iter f (m - 1) A0) (Some 1) None) in Hstable2.
      rewrite Hdestr in Hstable2.
      simpl in Hstable2.
      (* Hstable2 : iter (fun s' => ...) k A0 = iter (fun s' => ...) (m-1) (f A0)
           (simpl iota-reduced the S (m-1) in the RHS). Rewrite the RHS to
           iter (fun s' => ...) m A0 via iter_comm + Hiter_m_l. *)
      assert (Hiter_m_l :
               iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) m A0
               = Alloc.step
                   (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) (m - 1) A0)
                   (Some 1) None).
      {
        assert (HmS : m = S (m - 1)). { lia. }
        rewrite HmS.
        assert (Hsub : S (m - 1) - 1 = m - 1). { lia. }
        rewrite Hsub.
        assert (iter_S_local : forall (A : Type) (g : A -> A) (n : nat) (a : A),
                 iter g (S n) a = iter g n (g a)).
        { intros. reflexivity. }
        assert (iter_comm_local : forall (A : Type) (g : A -> A) (k2 : nat) (a : A),
                 iter g k2 (g a) = g (iter g k2 a)).
        { intros A g k2 a. revert a. induction k2; intros a; cbn; auto. }
        rewrite (iter_S_local Alloc.t
                   (fun s' : Alloc.t => Alloc.step s' (Some 1) None) (m - 1) A0).
        rewrite (iter_comm_local Alloc.t
                   (fun s' : Alloc.t => Alloc.step s' (Some 1) None) (m - 1) A0).
        reflexivity.
      }
      assert (iter_comm_local2 : forall (A : Type) (g : A -> A) (k2 : nat) (a : A),
               iter g k2 (g a) = g (iter g k2 a)).
      { intros A g k2 a. revert a. induction k2; intros a; cbn; auto. }
      rewrite (iter_comm_local2 Alloc.t
                 (fun s' : Alloc.t => Alloc.step s' (Some 1) None) (m - 1) A0)
        in Hstable2.
      rewrite <- Hiter_m_l in Hstable2.
      rewrite Hstable2 in Hstate_k.
      (* The final None-step collapses (G1): iter f m A0 is quiescent. *)
      pose proof (Alloc.idle_preserves_alloc_state
                 (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) m A0)
                 Hqa_m Hqf_m) as Hg1.
      rewrite Hg1.
      exact Hstate_k.
    - (* None: contradicts Hresp. *)
      exfalso. apply Hresp. exact Hdestr.
  Qed.

  (** [unit_progress_CtlAlloc_suffix]: from a [well_configured] [CtlAlloc] state with
      a reducible pair, the machine completes a reduction within the global
      cycle bound. Structure: the [alloc2_progress] prefix drives the second
      allocation to completion (entering [CtlReduce]), then the
      [unit_progress_CtlReduce] suffix completes the reduction. The carry-through
      to the [CtlReduce] entry establishes [well_configured] (7 conjuncts) and
      [has_reducible_pair]. *)
  Lemma unit_progress_CtlAlloc_suffix (s : t) :
    well_configured s ->
    Inf.Ctrl.cu_ctl s = CtlAlloc ->
    (exists (ast0 : Inf.Ctrl.PA.state),
       Inf.Ctrl.cu_proto s = Inf.Ctrl.PLAlloc ast0 /\
       Inf.pa_aux ast0 = Allocating (1, 1 :: nil) /\
       fst (fst ast0) = Inf.Ctrl.PA.CheckReady) ->
    exists n, n <= global_cycle_bound s /\
              completed_reduction s (iter Inf.step n s).
  Proof.
    intros Hwc Hctl Hadv.
    (* Keep a copy of Hwc for alloc2_progress. *)
    assert (Hwc_orig : well_configured s).
    { exact Hwc. }
    (* Extract the conjuncts from well_configured (CtlAlloc case: 11 conjuncts). *)
    unfold well_configured, Inf.Core.well_configured in Hwc.
    rewrite Hctl in Hwc.
    cbn in Hwc.
    destruct Hwc as [Hpa [Hpa2 [Hpf [Hbusy [Hproc [Ha1ok [Ha2ok_imp [Hdone [Hpf2 [Hpf2_2 Hproto_disj]]]]]]]]]].
    (* Extract the advanced state facts from the 4th premise. *)
    destruct Hadv as [s0 Hadv_rest].
    destruct Hadv_rest as [Hproto Haux].
    destruct Haux as [Haux_eq Hphase].
    (* Hproto : cu_proto s = PLAlloc s0. *)
    (* Haux_eq : pa_aux s0 = Allocating (1, 1 :: nil). *)
    (* Hphase : fst (fst s0) = CheckReady. *)
    (* alloc2_progress: CtlAlloc -> CtlReduce (with bound + stay + first-ready). *)
    pose proof (Inf.alloc2_progress s s0 1 Hwc_orig Hctl Hproto Haux_eq Hphase) as Hp.
    destruct Hp as [n Hrest_p].
    destruct Hrest_p as [Hn Hrest_p2].
    destruct Hrest_p2 as [Hctl1 Hrest_p3].
    destruct Hrest_p3 as [Hstay Hfirst_ready].
    (* s1 = iter step n s is the CtlReduce entry. *)
    set (s1 := iter Inf.step n s).
    assert (Hctl_s1 : Inf.Ctrl.cu_ctl s1 = CtlReduce).
    { exact Hctl1. }
    (* n > 0 (the machine transitions to CtlReduce at step n). *)
    assert (Hnnz : n <> 0).
    { intro Hnz. subst n. cbn in Hctl1. rewrite Hctl in Hctl1. discriminate Hctl1. }
    (* Carry-through: cu_red/cu_proc/cu_stor preserved during CtlAlloc. *)
    pose proof (alloc2_red_proc_stor_invariant_lt s n Hctl Hstay) as Hrp.
    destruct Hrp as [Hred_s1 [Hproc_s1 Hstor_s1]].
    (* Carry-through: well_configured s1 (at the CtlReduce entry, 7 conjuncts). *)
    assert (Hwc_s1 : well_configured s1).
    {
      unfold well_configured, Inf.Core.well_configured.
      rewrite Hctl_s1.
      simpl.
      repeat split.
      - (* Reducer.busy (cu_red s1) = true. *)
        change (Inf.Ctrl.cu_red s1) with (Inf.Ctrl.cu_red (iter Inf.step n s)).
        rewrite Hred_s1. exact Hbusy.
      - (* Reducer.done (cu_red s1) = false. *)
        change (Inf.Ctrl.cu_red s1) with (Inf.Ctrl.cu_red (iter Inf.step n s)).
        rewrite Hred_s1. exact Hdone.
      - (* Processor.done (cu_proc s1) = false. *)
        change (Inf.Ctrl.cu_proc s1) with (Inf.Ctrl.cu_proc (iter Inf.step n s)).
        rewrite Hproc_s1. exact Hproc.
      - (* PF.Rp.in_flight (cu_alloc s1) = false. *)
        change (Inf.Ctrl.PF.Rp.in_flight (Inf.Ctrl.cu_alloc s1)) with (Alloc.in_flight_free (Inf.Ctrl.cu_alloc s1)).
        change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
        pose proof (alloc2_exit_alloc_eq_traj s s0 n Hctl Hproto Hstay Hctl1) as Hexit.
        rewrite Hexit.
        exact (Inf.in_flight_free_idle_alloc_traj s0 (Inf.Ctrl.cu_alloc s) n Hpf).
      - (* PF.Rp.in_flight (PF.Rp.step (cu_alloc s1) None) = false. *)
        change (Inf.Ctrl.PF.Rp.in_flight (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s1) None))
          with (Alloc.in_flight_free (Alloc.step (Inf.Ctrl.cu_alloc s1) None None)).
        change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
        pose proof (alloc2_exit_alloc_eq_traj s s0 n Hctl Hproto Hstay Hctl1) as Hexit.
        rewrite Hexit.
        assert (Hqf : Alloc.in_flight_free (snd (Inf.alloc_traj s0 (Inf.Ctrl.cu_alloc s) n)) = false).
        { exact (Inf.in_flight_free_idle_alloc_traj s0 (Inf.Ctrl.cu_alloc s) n Hpf). }
        exact (Alloc.idle_free_preserves_quiescence (snd (Inf.alloc_traj s0 (Inf.Ctrl.cu_alloc s) n)) None Hqf).
      - (* cu_proto s1 = PLNone (the CtlAlloc -> CtlReduce transition). *)
        exact (alloc2_exit_proto_none s n Hctl Hstay Hctl1).
      - (* PA.Rp.in_flight (cu_alloc s1) = false. The alloc protocol has just
          completed (reached AllocDone) at the CtlReduce entry, so the PA port is
          quiescent. The first-done is at step n: not done before (Hfirst_ready),
          done at n (alloc2_ready_at_transition), and n > 1 (not done at step 1). *)
        change (Inf.Ctrl.PA.Rp.in_flight (Inf.Ctrl.cu_alloc s1)) with (Alloc.in_flight_alloc (Inf.Ctrl.cu_alloc s1)).
        change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
        pose proof (alloc2_exit_alloc_eq_traj s s0 n Hctl Hproto Hstay Hctl1) as Hexit.
        rewrite Hexit.
        apply (alloc_traj_ready_quiescent s0 (Inf.Ctrl.cu_alloc s) n).
        + (* n > 1: n <> 0 (Hnnz) and n <> 1 (done at n contradicts not-done at 1). *)
          assert (Hn_ne_1 : n <> 1).
          { intro Hn1. subst n.
            pose proof (alloc2_ready_at_transition s s0 1 Hctl Hproto Hstay Hctl1 Hnnz) as Hauxn1.
            pose proof (alloc2_not_ready_at_1 s0 (Inf.Ctrl.cu_alloc s) 1 Haux_eq Hphase Hpa) as Hnr1.
            rewrite Hnr1 in Hauxn1.
            discriminate Hauxn1. }
          lia.
        + (* in_flight_free (cu_alloc s) = false. *)
          exact Hpf.
        + (* in_flight_alloc (cu_alloc s) = false. *)
          change (Alloc.in_flight_alloc (Inf.Ctrl.cu_alloc s) = false) with
            (Inf.Ctrl.PA.Rp.in_flight (Inf.Ctrl.cu_alloc s) = false).
          exact Hpa.
        + (* pa_is_allocdone (fst (alloc_traj s0 (cu_alloc s) n)) = true. *)
          pose proof (alloc2_ready_at_transition s s0 n Hctl Hproto Hstay Hctl1 Hnnz) as Hauxn.
          exact Hauxn.
        + (* forall k < n, pa_is_allocdone ... = false. *)
          exact Hfirst_ready.
    }
    (* reduce_suffix_tight: CtlReduce -> completed reduction (tight bound). *)
    pose proof (reduce_suffix_tight s1 Hwc_s1 Hctl_s1) as Hsuf.
    destruct Hsuf as [n2 Hrest_suf].
    destruct Hrest_suf as [Hn2 Hcomp].
    (* n = n + n2. *)
    exists (n + n2).
    split.
    - (* n + n2 <= global_cycle_bound s. *)
      unfold global_cycle_bound, Inf.Core.global_cycle_bound.
      cbn.
      (* Crux: cu_alloc s1 = fst (alloc (cu_alloc s) 1) (one alloc ahead at the
         CtlReduce entry). *)
      assert (Halloc_s1 : Inf.Ctrl.cu_alloc s1 = fst (Alloc.alloc (Inf.Ctrl.cu_alloc s) 1)).
      { pose proof (alloc2_endpoint_alloc_state s n s0 1 Hwc_orig Hctl Hproto Haux_eq Hphase Hstay Hctl1) as Hcrux.
        change (Inf.Ctrl.cu_alloc (iter Inf.step n s)) with (Inf.Ctrl.cu_alloc s1) in Hcrux.
        exact Hcrux. }
      (* Free-budget monotone: the one-alloc-ahead free budget is <= the
         two-alloc-ahead free budget (the A2 proxy in global_cycle_bound). *)
      assert (HXmono :
        Inf.Ctrl.PF.Rp.cycle_bound (fst (Alloc.alloc (Inf.Ctrl.cu_alloc s) 1)) (Some (0, 0))
        <= Inf.Ctrl.PF.Rp.cycle_bound (fst (Alloc.alloc (fst (Alloc.alloc (Inf.Ctrl.cu_alloc s) 1)) 1)) (Some (0, 0))).
      { exact (Alloc.cycle_bound_alloc_free_mono (fst (Alloc.alloc (Inf.Ctrl.cu_alloc s) 1)) 1 (0, 0)). }
      (* Expose the s1 red/proc projections as iter step n s so the carry-through
         rewrites match (the alloc projection stays as s1 for Halloc_s1). *)
      change (Inf.Ctrl.cu_red s1) with (Inf.Ctrl.cu_red (iter Inf.step n s)) in Hn2.
      change (Inf.Ctrl.cu_proc s1) with (Inf.Ctrl.cu_proc (iter Inf.step n s)) in Hn2.
      (* Rewrite the suffix bound to the entry-state parts and the one-alloc-ahead
         proxy. *)
      rewrite Hred_s1 in Hn2.
      rewrite Hproc_s1 in Hn2.
      rewrite Halloc_s1 in Hn2.
      (* n + n2 <= global_cycle_bound s (unfolded): the prefix (Hn) + suffix (Hn2)
         fit, with the free budget bounded by the two-alloc-ahead proxy via HXmono. *)
      lia.
    - (* completed_reduction s (iter step (n + n2) s). *)
      unfold completed_reduction, Inf.Core.completed_reduction.
      split.
      + (* cu_ctl (iter step (n + n2) s) = CtlIdle. *)
        unfold completed_reduction, Inf.Core.completed_reduction in Hcomp.
        destruct Hcomp as [Hidle _].
        assert (Hiter : iter Inf.step (n + n2) s = iter Inf.step n2 s1).
        { assert (iter_add : forall (A : Type) (f : A -> A) (m n' : nat) (a : A),
            iter f (m + n') a = iter f n' (iter f m a)).
          { intros A f m n' a. revert a. induction m; intros a; cbn; auto. }
          rewrite (iter_add _ Inf.step n n2 s).
          change (iter Inf.step n2 (iter Inf.step n s)) with (iter Inf.step n2 s1).
          reflexivity. }
        rewrite Hiter.
        exact Hidle.
      + (* s <> iter step (n + n2) s. *)
        intro Heq.
        unfold completed_reduction, Inf.Core.completed_reduction in Hcomp.
        destruct Hcomp as [Hidle _].
        assert (Hiter : iter Inf.step (n + n2) s = iter Inf.step n2 s1).
        { assert (iter_add : forall (A : Type) (f : A -> A) (m n' : nat) (a : A),
            iter f (m + n') a = iter f n' (iter f m a)).
          { intros A f m n' a. revert a. induction m; intros a; cbn; auto. }
          rewrite (iter_add _ Inf.step n n2 s).
          change (iter Inf.step n2 (iter Inf.step n s)) with (iter Inf.step n2 s1).
          reflexivity. }
        assert (Hctl_s_idle : Inf.Ctrl.cu_ctl s = CtlIdle).
        { rewrite Heq. rewrite Hiter. exact Hidle. }
        rewrite Hctl in Hctl_s_idle.
        discriminate Hctl_s_idle.
  Qed.


  (** [alloc1_red_proc_stor_invariant_lt]: [cu_red], [cu_proc] and [cu_stor]
      are preserved by [iter step n] when the controller is [CtlAlloc] at the
      start and for every step [k < n]. The endpoint phase at step [n] is
      irrelevant to the preservation: each step taken from a [CtlAlloc] state
      carries these parts unchanged, so the invariant holds up to and including
      step [n]. Mirrors [alloc2_red_proc_stor_invariant_lt] (two premises, no
      endpoint). *)
  Lemma alloc1_red_proc_stor_invariant_lt (s : t) (n : nat) :
    Inf.Ctrl.cu_ctl s = CtlAlloc ->
    (forall k, k < n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlAlloc) ->
    Inf.Ctrl.cu_red (iter Inf.step n s) = Inf.Ctrl.cu_red s /\
    Inf.Ctrl.cu_proc (iter Inf.step n s) = Inf.Ctrl.cu_proc s /\
    Inf.Ctrl.cu_stor (iter Inf.step n s) = Inf.Ctrl.cu_stor s.
  Proof.
    intros Hctl Hstay.
    induction n as [| n' IH].
    - cbn. repeat split; reflexivity.
    - (* n = S n'. *)
      assert (Hstay' : forall k, k < n' ->
        Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlAlloc).
      { intros k Hk.
        apply Hstay. lia. }
      pose proof (IH Hstay') as Hrp'.
      destruct Hrp' as [Hred' [Hproc' Hstor']].
      (* Hred' : cu_red (iter step n' s) = cu_red s. *)
      (* Hproc' : cu_proc (iter step n' s) = cu_proc s. *)
      (* Hstor' : cu_stor (iter step n' s) = cu_stor s. *)
      assert (Hctln' : Inf.Ctrl.cu_ctl (iter Inf.step n' s) = CtlAlloc).
      { apply Hstay. lia. }
      pose proof (Inf.step_preserves_red_proc_stor_in_alloc1 (iter Inf.step n' s) Hctln') as Hone.
      destruct Hone as [Hred_one [Hproc_one Hstor_one]].
      (* iter step (S n') s = step (iter step n' s) by iter_S + iter_comm. *)
      assert (Hiter_S : iter Inf.step (S n') s = Inf.step (iter Inf.step n' s)).
      { rewrite (iter_S _ Inf.step n' s).
        rewrite (iter_comm _ Inf.step n' s).
        reflexivity. }
      split.
      + rewrite Hiter_S. rewrite Hred_one. exact Hred'.
      + split.
        * rewrite Hiter_S. rewrite Hproc_one. exact Hproc'.
        * rewrite Hiter_S. rewrite Hstor_one. exact Hstor'.
  Qed.



  (** [prepare_red_proc_stor_alloc_invariant_lt]: while the controller stays in
      [CtlPrepare] for [k < n] steps, the undriven part-states (allocator,
      reducer, processor, storage) are preserved after [n] [step]s. Mirrors
      [alloc1_red_proc_stor_invariant_lt] (which additionally preserves
      [cu_alloc], since the prepare phase does not drive the allocator). *)
  Lemma prepare_red_proc_stor_alloc_invariant_lt (s : t) (n : nat) :
    Inf.Ctrl.cu_ctl s = CtlPrepare ->
    (forall k, k < n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlPrepare) ->
    Inf.Ctrl.cu_alloc (iter Inf.step n s) = Inf.Ctrl.cu_alloc s /\
    Inf.Ctrl.cu_red (iter Inf.step n s) = Inf.Ctrl.cu_red s /\
    Inf.Ctrl.cu_proc (iter Inf.step n s) = Inf.Ctrl.cu_proc s /\
    Inf.Ctrl.cu_stor (iter Inf.step n s) = Inf.Ctrl.cu_stor s.
  Proof.
    intros Hctl Hstay.
    induction n as [| n' IH].
    - cbn. repeat split; reflexivity.
    - (* n = S n'. *)
      assert (Hstay' : forall k, k < n' ->
        Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlPrepare).
      { intros k Hk.
        apply Hstay. lia. }
      pose proof (IH Hstay') as Hrp'.
      destruct Hrp' as [Halloc' [Hred' [Hproc' Hstor']]].
      assert (Hctln' : Inf.Ctrl.cu_ctl (iter Inf.step n' s) = CtlPrepare).
      { apply Hstay. lia. }
      pose proof (Inf.step_preserves_alloc_red_proc_stor_in_prepare (iter Inf.step n' s) Hctln') as Hone.
      destruct Hone as [Halloc_one [Hred_one [Hproc_one Hstor_one]]].
      (* iter step (S n') s = step (iter step n' s) by iter_S + iter_comm. *)
      assert (Hiter_S : iter Inf.step (S n') s = Inf.step (iter Inf.step n' s)).
      { rewrite (iter_S _ Inf.step n' s).
        rewrite (iter_comm _ Inf.step n' s).
        reflexivity. }
      rewrite Hiter_S.
      rewrite Halloc_one.
      rewrite Hred_one.
      rewrite Hproc_one.
      rewrite Hstor_one.
      repeat (split || assumption).
  Qed.

  (** [prepare_exit_proto]: at the [CtlAlloc] entry reached from [CtlPrepare]
      (the transition fires at step [n]), the protocol state is
      [PLAlloc (init_alloc_proto s1)] where [s1 = iter step n s]. The transition
      sets the proto to [PLAlloc (init_alloc_proto (cu_drive sm1))] (the driven
      predecessor); since the transition preserves [cu_alloc] and [cu_load] from
      the driven state, [init_alloc_proto (cu_drive sm1) = init_alloc_proto s1].
      This is the [well_configured] CtlAlloc conjunct [cu_proto s1 =
      PLAlloc (init_alloc_proto s1)]. Mirrors [alloc1_entry_alloc_size]. *)
  Lemma prepare_exit_proto (s : t) (n : nat) :
    n > 0 ->
    Inf.Ctrl.cu_ctl (iter Inf.step (n - 1) s) = CtlPrepare ->
    Inf.Ctrl.cu_ctl (iter Inf.step n s) = CtlAlloc ->
    Inf.Ctrl.cu_proto (iter Inf.step n s) = Inf.Ctrl.PLAlloc (Inf.Ctrl.init_alloc_proto (iter Inf.step n s)).
  Proof.
    intros Hnpos Hprep Halloc1.
    set (sm1 := iter Inf.step (n - 1) s).
    set (s1 := iter Inf.step n s).
    (* s1 = step sm1 (iter regrouping: n = S (n-1)). *)
    assert (Hs1 : s1 = Inf.step sm1).
    { change (s1) with (iter Inf.step n s).
      change (sm1) with (iter Inf.step (n - 1) s).
      assert (Hadd : S (n - 1) = n). { lia. }
      assert (Hlhs : iter Inf.step n s = iter Inf.step (S (n - 1)) s).
      { f_equal. symmetry. exact Hadd. }
      rewrite Hlhs.
      assert (iter_S : forall (A : Type) (f : A -> A) (n' : nat) (a : A),
               iter f (S n') a = iter f n' (f a)).
      { intros. reflexivity. }
      assert (iter_comm : forall (A : Type) (g : A -> A) (k : nat) (a : A),
               iter g k (g a) = g (iter g k a)).
      { intros A g k a. revert a. induction k; intros a; cbn; auto. }
      rewrite (iter_S _ Inf.step (n - 1) s).
      rewrite (iter_comm _ Inf.step (n - 1) s).
      reflexivity. }
    (* cu_ctl (cu_drive sm1) = CtlPrepare. *)
    assert (Hctl_drive : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive sm1) = CtlPrepare).
    { rewrite (Inf.cu_drive_preserves_ctl sm1). exact Hprep. }
    (* The transition fired: ctl_prepare_done (cu_drive sm1) = true. If it were
       false, step sm1 = cu_drive sm1 (still CtlPrepare), contradicting
       cu_ctl s1 = CtlAlloc. *)
    assert (Hdone_true : Inf.Ctrl.ctl_prepare_done (Inf.Ctrl.cu_drive sm1) = true).
    { destruct (Inf.Ctrl.ctl_prepare_done (Inf.Ctrl.cu_drive sm1)) eqn:Hd.
      - reflexivity.
      - exfalso.
        assert (Hstep_sm1 : Inf.step sm1 = Inf.Ctrl.cu_drive sm1).
        { pose proof (Inf.step_prepare_eval sm1 Hctl_drive) as Hsae.
          rewrite Hsae. rewrite Hd. cbn. reflexivity. }
        assert (Hs1_drive : s1 = Inf.Ctrl.cu_drive sm1).
        { rewrite Hs1. exact Hstep_sm1. }
        assert (Hctl_s1_prep : Inf.Ctrl.cu_ctl s1 = CtlPrepare).
        { rewrite Hs1_drive. exact Hctl_drive. }
        change (Inf.Ctrl.cu_ctl (iter Inf.step n s)) with (Inf.Ctrl.cu_ctl s1) in Halloc1.
        rewrite Hctl_s1_prep in Halloc1.
        discriminate Halloc1. }
    (* cu_proto s1 = PLAlloc (init_alloc_proto (cu_drive sm1)) (the transition). *)
    assert (Hproto_raw : Inf.Ctrl.cu_proto s1 = Inf.Ctrl.PLAlloc (Inf.Ctrl.init_alloc_proto (Inf.Ctrl.cu_drive sm1))).
    { rewrite Hs1.
      pose proof (Inf.step_prepare_eval sm1 Hctl_drive) as Hsae.
      rewrite Hsae. rewrite Hdone_true. cbn.
      reflexivity. }
    (* init_alloc_proto (cu_drive sm1) = init_alloc_proto s1 (the transition
       preserves cu_alloc and cu_load from the driven state). *)
    assert (Hinit_eq : Inf.Ctrl.init_alloc_proto (Inf.Ctrl.cu_drive sm1) = Inf.Ctrl.init_alloc_proto s1).
    { unfold Inf.Ctrl.init_alloc_proto.
      assert (Halloc_eq : Inf.Ctrl.cu_alloc (Inf.Ctrl.cu_drive sm1) = Inf.Ctrl.cu_alloc s1).
      { rewrite Hs1.
        pose proof (Inf.step_prepare_eval sm1 Hctl_drive) as Hsae.
        rewrite Hsae. rewrite Hdone_true. cbn.
        reflexivity. }
      assert (Haload_eq : Inf.Ctrl.alloc_size (Inf.Ctrl.cu_drive sm1) = Inf.Ctrl.alloc_size s1).
      { unfold Inf.Ctrl.alloc_size.
        assert (Hload_eq : Inf.Ctrl.cu_load (Inf.Ctrl.cu_drive sm1) = Inf.Ctrl.cu_load s1).
        { rewrite Hs1.
          pose proof (Inf.step_prepare_eval sm1 Hctl_drive) as Hsae.
          rewrite Hsae. rewrite Hdone_true. cbn.
          reflexivity. }
        rewrite Hload_eq.
        reflexivity. }
      rewrite Haload_eq.
      rewrite Halloc_eq.
      reflexivity. }
    rewrite Hproto_raw.
    rewrite Hinit_eq.
    reflexivity.
  Qed.



  (** [unit_progress_CtlAlloc]: from a [well_configured] [CtlAlloc] state with
      a reducible pair, the machine completes a reduction within the global
      cycle bound. Structure: the [alloc1_progress] prefix drives the first
      allocation to completion (entering [CtlAlloc]), then the
      [unit_progress_CtlAlloc_suffix] suffix completes the reduction. The carry-through
      to the [CtlAlloc] entry establishes [well_configured] (10 conjuncts). *)
  (** [unit_progress_CtlAlloc_tight]: the [unit_progress_CtlAlloc] pipeline with the
      ** TIGHT bound (the sum of the per-phase part bounds, no unused-phase slack),
      ** so it can be chained under an earlier phase without double-counting. *)
  Lemma unit_progress_CtlAlloc_tight (s : t) :
    well_configured s ->
    Inf.Ctrl.cu_ctl s = CtlAlloc ->
    Inf.Ctrl.cu_proto s = Inf.Ctrl.PLAlloc (Inf.Ctrl.init_alloc_proto s) ->
    exists n, n <= (Inf.Ctrl.PA.Rp.cycle_bound (Inf.Ctrl.PA.Rp.step (Inf.Ctrl.cu_alloc s) None) (Some 1)
                   + Inf.Ctrl.PA.Rp.cycle_bound (fst (Alloc.alloc (Inf.Ctrl.cu_alloc s) 1)) (Some 1)
                   + Reducer.cycle_bound (Inf.Ctrl.cu_red s)
                   + Processor.cycle_bound (Inf.Ctrl.cu_proc s)
                   + 2 * Inf.Ctrl.PF.Rp.cycle_bound
                       (fst (Alloc.alloc (fst (Alloc.alloc (Inf.Ctrl.cu_alloc s) 1)) 1))
                       (Some (0, 0))
                   + 14) /\
              completed_reduction s (iter Inf.step n s).
  Proof.
    intros Hwc Hctl Hproto_init.
    (* Keep a copy of Hwc for alloc1_progress. *)
    assert (Hwc_orig : well_configured s).
    { exact Hwc. }
    (* Extract the conjuncts from well_configured (CtlAlloc case: 11 conjuncts). *)
    unfold well_configured, Inf.Core.well_configured in Hwc.
    rewrite Hctl in Hwc.
    cbn in Hwc.
    destruct Hwc as [Hpa [Hpa2 [Hpf [Hbusy [Hproc [Ha1ok [Ha2ok_imp [Hdone [Hpf2 [Hpf2_2 Hproto_disj]]]]]]]]]].
    (* Derive alloc_size s = 1 from the disjunction (left branch). *)
    assert (Hsz : Inf.Ctrl.alloc_size s = 1).
    { destruct Hproto_disj as [Hd1 | Hd2].
      - destruct Hd1 as [_ Hsz']. exact Hsz'.
      - exfalso.
        destruct Hd2 as [ast0 Hconj].
        destruct Hconj as [Heq Haux_conj].
        destruct Haux_conj as [Haux_eq _].
        rewrite Hproto_init in Heq.
        injection Heq as Hinj.
        subst ast0.
        unfold Inf.Ctrl.init_alloc_proto in Haux_eq.
        cbn in Haux_eq.
        discriminate Haux_eq. }
    (* alloc1_progress: CtlAlloc -> CtlAlloc (with bound + stay + endpoint). *)
    pose proof (Inf.alloc1_progress s Hwc_orig Hctl Hproto_init Hsz) as Hp.
    destruct Hp as [n Hrest_p].
    destruct Hrest_p as [Hn Hrest_p2].
    destruct Hrest_p2 as [Hctl1 Hrest_p3].
    destruct Hrest_p3 as [Hstay Hrest_p4].
    destruct Hrest_p4 as [Hfirst_ready Hendpoint].
    (* s1 = iter step n s is the CtlAlloc entry. *)
    set (s1 := iter Inf.step n s).
    assert (Hctl_s1 : Inf.Ctrl.cu_ctl s1 = CtlAlloc).
    { exact Hctl1. }
    (* Endpoint: cu_proto s1 = PLAlloc ast0' /\ pa_aux ast0' = Allocating (1, 1 :: nil) /\
       fst (fst ast0') = CheckReady. *)
    destruct Hendpoint as [ast0' Hproto1].
    destruct Hproto1 as [Hproto_eq Hrest_e].
    destruct Hrest_e as [Haux Hphase].
    (* No-full-cycle fact: within n steps the controller is in CtlAlloc (k < n) or
       CtlAlloc (k = n), never CtlReduce. Immediate from Hstay + Hctl1. *)
    assert (Hnofull : forall k, k <= n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) <> CtlReduce).
    { intros k Hk.
      assert (Hcase : k < n \/ k = n). { lia. }
      destruct Hcase as [Hkl|Hke].
      - intro Heq. apply Hstay in Hkl. rewrite Hkl in Heq. discriminate Heq.
      - subst k. intro Heq. rewrite Hctl1 in Heq. discriminate Heq. }
    (* Range fact: within n steps the controller is in CtlAlloc or CtlAlloc. *)
    pose proof (ctl_alloc12_range s n Hctl Hnofull) as Hrange.
    (* Derive the aux-stays-at-initial fact from Hfirst_ready. *)
    assert (Haux_pre : forall k, k < n ->
      Inf.pa_aux (fst (Inf.alloc_traj (Inf.Ctrl.init_alloc_proto s) (Inf.Ctrl.cu_alloc s) k))
      = Allocating (0, 1 :: 1 :: nil)).
    {
      intros k Hk.
      pose proof (Hfirst_ready k Hk) as Hwait.
      unfold Inf.pa_is_waiting2 in Hwait.
      (* The initial aux is Allocating (0, [1, 1]) (alloc_size s = 1). *)
      assert (Haux0 : Inf.pa_aux (Inf.Ctrl.init_alloc_proto s) = Allocating (0, 1 :: 1 :: nil)).
      { unfold Inf.pa_aux, Inf.Ctrl.init_alloc_proto. cbn. rewrite Hsz. reflexivity. }
      assert (Hkle : k <= n). { lia. }
      (* The length-progress and all-sizes-one invariants at step k. Unfold
         Hone so the aux term appears directly (the destruct below inlines it). *)
      pose proof (Inf.pa_aux_len_progress (Inf.Ctrl.init_alloc_proto s) (Inf.Ctrl.cu_alloc s) n Haux0 k Hkle) as Hlen.
      pose proof (Inf.pa_aux_always_one (Inf.Ctrl.init_alloc_proto s) (Inf.Ctrl.cu_alloc s) n Haux0 k Hkle) as Hone.
      unfold Inf.pa_aux_sizes_one in Hone.
      (* Case analysis on the aux state. *)
      destruct (Inf.pa_aux (fst (Inf.alloc_traj (Inf.Ctrl.init_alloc_proto s) (Inf.Ctrl.cu_alloc s) k))) as [Halloc | Hdone_case].
      - (* Allocating (n_sz, szs). Rq.progress = n_sz. Hwait says n_sz = 0. *)
        destruct Halloc as [n_sz szs].
        assert (Hn_sz : n_sz = 0).
        { unfold Inf.Ctrl.PA.Rq.progress in Hwait. simpl in Hwait.
          destruct n_sz; simpl in Hwait; [reflexivity | discriminate Hwait]. }
        subst n_sz.
        (* Hlen (inlined): length szs = 2. Hone (inlined): every element of
           szs is 1. A list of length 2 with all elements 1 is [1, 1]. *)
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
      - (* AllocDone Hdone_case. Hwait says Hdone_case = 0, but Hlen (inlined)
          says Hdone_case = 2. Contradiction. *)
        exfalso.
        assert (Hn_done : Hdone_case = 0).
        { unfold Inf.Ctrl.PA.Rq.progress in Hwait. simpl in Hwait.
          destruct Hdone_case; simpl in Hwait; [reflexivity | discriminate Hwait]. }
        rewrite Hn_done in Hlen.
        discriminate Hlen.
    }
    (* Carry-through: well_configured s1 (at the CtlAlloc entry, 11 conjuncts). *)
    assert (Hwc_s1 : well_configured s1).
    {
      unfold well_configured, Inf.Core.well_configured.
      rewrite Hctl_s1.
      simpl.
      (* Preservation of red/proc/stor along the CtlAlloc trajectory
         (the controller is CtlAlloc at the start and for every k < n). *)
      pose proof (alloc1_red_proc_stor_invariant_lt s n Hctl Hstay) as Hrp_s1.
      destruct Hrp_s1 as [Hred_s1 [Hproc_s1 _]].
      repeat split.
      - (* PA.Rp.in_flight (cu_alloc s1) = false. *)
        change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
        exact (Inf.alloc2_entry_pa_quiescent s n ast0' Hwc_orig Hctl Hproto_init Hsz Hrange Hstay Hctl1 Hproto_eq Haux Hphase Haux_pre).
      - (* PA.Rp.in_flight (PA.Rp.step (cu_alloc s1) None) = false. *)
        change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
        assert (Hpa_q : Inf.Ctrl.PA.Rp.in_flight (Inf.Ctrl.cu_alloc (iter Inf.step n s)) = false).
        { exact (Inf.alloc2_entry_pa_quiescent s n ast0' Hwc_orig Hctl Hproto_init Hsz Hrange Hstay Hctl1 Hproto_eq Haux Hphase Haux_pre). }
        change (Inf.Ctrl.PA.Rp.in_flight (Inf.Ctrl.PA.Rp.step (Inf.Ctrl.cu_alloc (iter Inf.step n s)) None))
          with (Alloc.in_flight_alloc (Alloc.step (Inf.Ctrl.cu_alloc (iter Inf.step n s)) None None)).
        exact (Alloc.idle_alloc_preserves_quiescence (Inf.Ctrl.cu_alloc (iter Inf.step n s)) None Hpa_q).
      - (* Alloc.in_flight_free (cu_alloc s1) = false. *)
        change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
        exact (Inf.alloc2_entry_pf_quiescent s n ast0' Hwc_orig Hctl Hproto_init Hsz Hrange Hstay Hctl1 Hproto_eq Haux Hphase Haux_pre).
      - (* Reducer.busy (cu_red s1) = true. *)
        change (Inf.Ctrl.cu_red s1) with (Inf.Ctrl.cu_red (iter Inf.step n s)).
        rewrite Hred_s1.
         exact Hbusy.
      - (* Processor.done (cu_proc s1) = false. *)
        change (Inf.Ctrl.cu_proc s1) with (Inf.Ctrl.cu_proc (iter Inf.step n s)).
        rewrite Hproc_s1.
        exact Hproc.
      - (* snd (Alloc.alloc (cu_alloc s1) 1) <> AOom. *)
        change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
        exact (Inf.alloc2_entry_oom_guard s n ast0' Hwc_orig Hctl Hproto_init Hsz Hrange Hstay Hctl1 Hproto_eq Haux Hphase Haux_pre).
      - (* a2ok implication: vacuously true (s1 is not the initial state). *)
        intros Hproto_s1_init.
        exfalso.
        (* s1 has aux = Allocating (1, [1]) (Haux), but init_alloc_proto s1
           has aux = Allocating (0, [1, 1]). Contradiction. *)
        unfold Inf.Ctrl.init_alloc_proto in Hproto_s1_init.
        cbn in Hproto_s1_init.
        change (Inf.Core.Ctrl.cu_proto s1) with (Inf.Ctrl.cu_proto (iter Inf.step n s)) in Hproto_s1_init.
        rewrite Hproto_eq in Hproto_s1_init.
        injection Hproto_s1_init as Heq.
        subst ast0'.
        cbn in Haux.
        inversion Haux.
      - (* Reducer.done (cu_red s1) = false. *)
        change (Inf.Ctrl.cu_red s1) with (Inf.Ctrl.cu_red (iter Inf.step n s)).
        rewrite Hred_s1.
        exact Hdone.
      - (* PF.Rp.in_flight (cu_alloc s1) = false. *)
        change (Inf.Ctrl.PF.Rp.in_flight (Inf.Ctrl.cu_alloc s1)) with (Alloc.in_flight_free (Inf.Ctrl.cu_alloc s1)).
        change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
        exact (Inf.alloc2_entry_pf_quiescent s n ast0' Hwc_orig Hctl Hproto_init Hsz Hrange Hstay Hctl1 Hproto_eq Haux Hphase Haux_pre).
      - (* PF.Rp.in_flight (PF.Rp.step (cu_alloc s1) None) = false. *)
        change (Inf.Ctrl.PF.Rp.in_flight (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s1) None))
          with (Alloc.in_flight_free (Alloc.step (Inf.Ctrl.cu_alloc s1) None None)).
        change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
        assert (Hpf_q : Alloc.in_flight_free (Inf.Ctrl.cu_alloc (iter Inf.step n s)) = false).
        { exact (Inf.alloc2_entry_pf_quiescent s n ast0' Hwc_orig Hctl Hproto_init Hsz Hrange Hstay Hctl1 Hproto_eq Haux Hphase Haux_pre). }
        exact (Alloc.idle_free_preserves_quiescence (Inf.Ctrl.cu_alloc (iter Inf.step n s)) None Hpf_q).
      - (* Disjunction: s1 is in the advanced state (right branch). *)
        right.
        exists ast0'.
        repeat split.
        + exact Hproto_eq.
        + change (snd (fst ast0')) with (Inf.pa_aux ast0').
          exact Haux.
        + exact Hphase.
    }
    (* Suffix: from the CtlAlloc entry s1, complete the reduction.
       Chain: CtlAlloc phase (alloc2_progress) -> CtlReduce entry s2 ->
       reduce suffix (reduce_suffix_tight). *)
    pose proof (Inf.alloc2_progress s1 ast0' 1 Hwc_s1 Hctl_s1 Hproto_eq Haux Hphase) as Hp2.
    destruct Hp2 as [n2 Hrest2].
    destruct Hrest2 as [Hn2 Hrest2b].
    destruct Hrest2b as [Hctl2 Hrest2c].
    destruct Hrest2c as [Hstay2 Hfirst_ready2].
    set (s2 := iter Inf.step n2 s1).
    (* Carry-through: cu_red/cu_proc/cu_stor preserved during CtlAlloc (s1 -> s2). *)
    pose proof (alloc2_red_proc_stor_invariant_lt s1 n2 Hctl_s1 Hstay2) as Hrp2.
    destruct Hrp2 as [Hred_s2 [Hproc_s2 Hstor_s2]].
    (* Carry-through: cu_red/cu_proc/cu_stor preserved during CtlAlloc (s -> s1). *)
    pose proof (alloc1_red_proc_stor_invariant_lt s n Hctl Hstay) as Hrp1.
    destruct Hrp1 as [Hred_s1 [Hproc_s1 Hstor_s1]].
    (* Chained storage equality: cu_stor s2 = cu_stor s. *)
    assert (Hstor_s2_s : Inf.Ctrl.cu_stor s2 = Inf.Ctrl.cu_stor s).
    { change (Inf.Ctrl.cu_stor s2) with (Inf.Ctrl.cu_stor (iter Inf.step n2 s1)).
      rewrite Hstor_s2.
      change (Inf.Ctrl.cu_stor s1) with (Inf.Ctrl.cu_stor (iter Inf.step n s)).
      rewrite Hstor_s1.
      reflexivity. }
    (* Chained red/proc equalities: cu_red s2 = cu_red s, cu_proc s2 = cu_proc s. *)
    assert (Hred_s2_s : Inf.Ctrl.cu_red s2 = Inf.Ctrl.cu_red s).
    { change (Inf.Ctrl.cu_red s2) with (Inf.Ctrl.cu_red (iter Inf.step n2 s1)).
      rewrite Hred_s2.
      change (Inf.Ctrl.cu_red s1) with (Inf.Ctrl.cu_red (iter Inf.step n s)).
      rewrite Hred_s1.
      reflexivity. }
    assert (Hproc_s2_s : Inf.Ctrl.cu_proc s2 = Inf.Ctrl.cu_proc s).
    { change (Inf.Ctrl.cu_proc s2) with (Inf.Ctrl.cu_proc (iter Inf.step n2 s1)).
      rewrite Hproc_s2.
      change (Inf.Ctrl.cu_proc s1) with (Inf.Ctrl.cu_proc (iter Inf.step n s)).
      rewrite Hproc_s1.
      reflexivity. }
    (* Extract the quiescence facts from well_configured s1 (CtlAlloc entry). *)
    assert (Hwc_s1_copy : well_configured s1). { exact Hwc_s1. }
    unfold well_configured, Inf.Core.well_configured in Hwc_s1_copy.
    rewrite Hctl_s1 in Hwc_s1_copy.
    cbn in Hwc_s1_copy.
    destruct Hwc_s1_copy as [Hpa_s1 [Hpa2_s1 [Hpf_s1 [Hbusy_s1 [Hproc_s1b [Ha1ok_s1 [Ha2ok_imp_s1 [Hdone_s1 [Hpf2_s1 [Hpf2_2_s1 Hproto_disj_s1]]]]]]]]]].
    (* n2 > 0 (the machine transitions to CtlReduce at step n2). *)
    assert (Hnnz2 : n2 <> 0).
    { intro Hnz. subst n2. cbn in Hctl2. rewrite Hctl_s1 in Hctl2. discriminate Hctl2. }
    (* s2 is the CtlReduce entry. *)
    assert (Hctl_s2 : Inf.Ctrl.cu_ctl s2 = CtlReduce). { exact Hctl2. }
    (* Carry-through: well_configured s2 (at the CtlReduce entry, 7 conjuncts). *)
    assert (Hwc_s2 : well_configured s2).
    {
      unfold well_configured, Inf.Core.well_configured.
      rewrite Hctl_s2.
      simpl.
      repeat split.
      - change (Inf.Ctrl.cu_red s2) with (Inf.Ctrl.cu_red (iter Inf.step n2 s1)).
        rewrite Hred_s2.
        change (Inf.Ctrl.cu_red s1) with (Inf.Ctrl.cu_red (iter Inf.step n s)).
        rewrite Hred_s1. exact Hbusy.
      - change (Inf.Ctrl.cu_red s2) with (Inf.Ctrl.cu_red (iter Inf.step n2 s1)).
        rewrite Hred_s2.
        change (Inf.Ctrl.cu_red s1) with (Inf.Ctrl.cu_red (iter Inf.step n s)).
        rewrite Hred_s1. exact Hdone.
      - change (Inf.Ctrl.cu_proc s2) with (Inf.Ctrl.cu_proc (iter Inf.step n2 s1)).
        rewrite Hproc_s2.
        change (Inf.Ctrl.cu_proc s1) with (Inf.Ctrl.cu_proc (iter Inf.step n s)).
        rewrite Hproc_s1. exact Hproc.
      - change (Inf.Ctrl.PF.Rp.in_flight (Inf.Ctrl.cu_alloc s2)) with (Alloc.in_flight_free (Inf.Ctrl.cu_alloc s2)).
        change (Inf.Ctrl.cu_alloc s2) with (Inf.Ctrl.cu_alloc (iter Inf.step n2 s1)).
        pose proof (alloc2_exit_alloc_eq_traj s1 ast0' n2 Hctl_s1 Hproto_eq Hstay2 Hctl2) as Hexit.
        rewrite Hexit.
        exact (Inf.in_flight_free_idle_alloc_traj ast0' (Inf.Ctrl.cu_alloc s1) n2 Hpf_s1).
      - change (Inf.Ctrl.PF.Rp.in_flight (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s2) None))
          with (Alloc.in_flight_free (Alloc.step (Inf.Ctrl.cu_alloc s2) None None)).
        change (Inf.Ctrl.cu_alloc s2) with (Inf.Ctrl.cu_alloc (iter Inf.step n2 s1)).
        pose proof (alloc2_exit_alloc_eq_traj s1 ast0' n2 Hctl_s1 Hproto_eq Hstay2 Hctl2) as Hexit.
        rewrite Hexit.
        assert (Hqf : Alloc.in_flight_free (snd (Inf.alloc_traj ast0' (Inf.Ctrl.cu_alloc s1) n2)) = false).
        { exact (Inf.in_flight_free_idle_alloc_traj ast0' (Inf.Ctrl.cu_alloc s1) n2 Hpf_s1). }
        exact (Alloc.idle_free_preserves_quiescence (snd (Inf.alloc_traj ast0' (Inf.Ctrl.cu_alloc s1) n2)) None Hqf).
      - (* cu_proto s2 = PLNone (the CtlAlloc -> CtlReduce transition). *)
        exact (alloc2_exit_proto_none s1 n2 Hctl_s1 Hstay2 Hctl_s2).
      - change (Inf.Ctrl.PA.Rp.in_flight (Inf.Ctrl.cu_alloc s2)) with (Alloc.in_flight_alloc (Inf.Ctrl.cu_alloc s2)).
        change (Inf.Ctrl.cu_alloc s2) with (Inf.Ctrl.cu_alloc (iter Inf.step n2 s1)).
        pose proof (alloc2_exit_alloc_eq_traj s1 ast0' n2 Hctl_s1 Hproto_eq Hstay2 Hctl2) as Hexit.
        rewrite Hexit.
        apply (alloc_traj_ready_quiescent ast0' (Inf.Ctrl.cu_alloc s1) n2).
        + assert (Hn2_ne_1 : n2 <> 1).
          { intro Hn1. subst n2.
            pose proof (alloc2_ready_at_transition s1 ast0' 1 Hctl_s1 Hproto_eq Hstay2 Hctl2 Hnnz2) as Hauxn1.
            pose proof (alloc2_not_ready_at_1 ast0' (Inf.Ctrl.cu_alloc s1) 1 Haux Hphase Hpa_s1) as Hnr1.
            rewrite Hnr1 in Hauxn1.
            discriminate Hauxn1. }
          lia.
        + exact Hpf_s1.
        + change (Alloc.in_flight_alloc (Inf.Ctrl.cu_alloc s1) = false) with
            (Inf.Ctrl.PA.Rp.in_flight (Inf.Ctrl.cu_alloc s1) = false).
          exact Hpa_s1.
        + pose proof (alloc2_ready_at_transition s1 ast0' n2 Hctl_s1 Hproto_eq Hstay2 Hctl2 Hnnz2) as Hauxn.
          exact Hauxn.
        + exact Hfirst_ready2.
    }
    (* reduce_suffix_tight: CtlReduce -> completed reduction (tight bound). *)
    pose proof (reduce_suffix_tight s2 Hwc_s2 Hctl_s2) as Hsuf.
    destruct Hsuf as [n3 Hrest_suf].
    destruct Hrest_suf as [Hn3 Hcomp].
    (* Endpoint allocator facts (full-expression form for lia). *)
    assert (Halloc_s1 : Inf.Ctrl.cu_alloc s1 = fst (Alloc.alloc (Inf.Ctrl.cu_alloc s) 1)).
    { pose proof (Inf.alloc1_endpoint_alloc_state s n ast0' Hwc_orig Hctl Hproto_init Hsz Hrange Hstay Hctl1 Hproto_eq Haux Hphase Haux_pre) as Hcrux1.
      change (Inf.Ctrl.cu_alloc (iter Inf.step n s)) with (Inf.Ctrl.cu_alloc s1) in Hcrux1.
      exact Hcrux1. }
    assert (Halloc_s2_raw : Inf.Ctrl.cu_alloc s2 = fst (Alloc.alloc (Inf.Ctrl.cu_alloc s1) 1)).
    { pose proof (alloc2_endpoint_alloc_state s1 n2 ast0' 1 Hwc_s1 Hctl_s1 Hproto_eq Haux Hphase Hstay2 Hctl2) as Hcrux2.
      change (Inf.Ctrl.cu_alloc (iter Inf.step n2 s1)) with (Inf.Ctrl.cu_alloc s2) in Hcrux2.
      exact Hcrux2. }
    assert (Halloc_s2 : Inf.Ctrl.cu_alloc s2 = fst (Alloc.alloc (fst (Alloc.alloc (Inf.Ctrl.cu_alloc s) 1)) 1)).
    { rewrite Halloc_s2_raw.
      rewrite Halloc_s1.
      reflexivity. }
    (* Witness: n (alloc1) + n2 (alloc2) + n3 (reduce suffix). *)
    exists (n + n2 + n3).
    split.
    - (* n + n2 + n3 <= CBA1 + CBA2 + CBr + CBa + 2*X + 13 (tight). *)
      rewrite Halloc_s1 in Hn2.
      rewrite Hred_s2_s in Hn3.
      rewrite Hproc_s2_s in Hn3.
      rewrite Halloc_s2 in Hn3.
      assert (Hmono2 : Inf.Ctrl.PA.Rp.cycle_bound (Inf.Ctrl.PA.Rp.step (fst (Alloc.alloc (Inf.Ctrl.cu_alloc s) 1)) None) (Some 1) <= Inf.Ctrl.PA.Rp.cycle_bound (fst (Alloc.alloc (Inf.Ctrl.cu_alloc s) 1)) (Some 1)).
      { exact (Alloc.cycle_bound_step_mono (fst (Alloc.alloc (Inf.Ctrl.cu_alloc s) 1)) None None (Some 1) None). }
      lia.
    - (* completed_reduction s (iter step (n + n2 + n3) s). *)
      assert (Hiter : iter Inf.step (n + n2 + n3) s = iter Inf.step n3 s2).
      { assert (iter_add : forall (A : Type) (f : A -> A) (m n' : nat) (a : A), iter f (m + n') a = iter f n' (iter f m a)).
        { intros A f m n' a. revert a. induction m; intros a; cbn; auto. }
        rewrite (iter_add _ Inf.step (n + n2) n3 s).
        rewrite (iter_add _ Inf.step n n2 s).
        change (iter Inf.step n s) with s1.
        change (iter Inf.step n2 s1) with s2.
        reflexivity. }
      unfold completed_reduction, Inf.Core.completed_reduction.
      split.
      + rewrite Hiter.
        unfold completed_reduction, Inf.Core.completed_reduction in Hcomp.
        exact (proj1 Hcomp).
      + intro Heq.
        rewrite Hiter in Heq.
        unfold completed_reduction, Inf.Core.completed_reduction in Hcomp.
        assert (Hctl_end : Inf.Ctrl.cu_ctl (iter Inf.step n3 s2) = CtlIdle).
        { exact (proj1 Hcomp). }
        rewrite <- Heq in Hctl_end.
        rewrite Hctl in Hctl_end.
        discriminate Hctl_end.
  Qed.

  (** [unit_progress_CtlPrepare_tight]: the [unit_progress_CtlPrepare] pipeline with the
      ** TIGHT bound (CBp + CBA1 + CBA2 + CBr + CBa + 2*X + 14, no unused-phase slack),
      ** so it can be chained under an earlier phase (CtlGet/CtlIdle) without
      ** double-counting. *)
  (** [unit_progress_CtlPrepare]: from a [well_configured] [CtlPrepare] state with
      a reducible pair, the machine completes a reduction within the global
      cycle bound. Structure: the [prepare_progress] prefix drives the prepare
      phase to the [CtlAlloc] entry, then the [unit_progress_CtlAlloc_tight]
      suffix completes the reduction with the tight bound. The carry-through to
      the [CtlAlloc] entry establishes [well_configured] (12 conjuncts). *)
  Lemma unit_progress_CtlPrepare_tight (s : t) :
    well_configured s ->
    Inf.Ctrl.cu_ctl s = CtlPrepare ->
    exists n, n <= (Loader.cycle_bound (Inf.Ctrl.cu_load s)
                   + Inf.Ctrl.PA.Rp.cycle_bound (Inf.Ctrl.PA.Rp.step (Inf.Ctrl.cu_alloc s) None) (Some 1)
                   + Inf.Ctrl.PA.Rp.cycle_bound (fst (Alloc.alloc (Inf.Ctrl.cu_alloc s) 1)) (Some 1)
                   + Reducer.cycle_bound (Inf.Ctrl.cu_red s)
                   + Processor.cycle_bound (Inf.Ctrl.cu_proc s)
                   + 2 * Inf.Ctrl.PF.Rp.cycle_bound
                       (fst (Alloc.alloc (fst (Alloc.alloc (Inf.Ctrl.cu_alloc s) 1)) 1))
                       (Some (0, 0))
                   + 14) /\
              completed_reduction s (iter Inf.step n s).
  Proof.
    intros Hwc Hctl.
    assert (Hwc_orig : well_configured s). { exact Hwc. }
    unfold well_configured, Inf.Core.well_configured in Hwc.
    rewrite Hctl in Hwc.
    cbn in Hwc.
    destruct Hwc as [Hloadout [Hbusy [Hproc [Hsz1 [Hsz2 [Hpa [Hpa2 [Hpf [Hdone [Hpf2 [Hpf2_2 Hproto]]]]]]]]]]].
    pose proof (Inf.prepare_progress s Hwc_orig Hctl Hproto) as Hp.
    destruct Hp as [n Hrest_p].
    destruct Hrest_p as [Hn Hctl1].
    destruct Hctl1 as [Hctl1a Hstay1].
    set (s1 := iter Inf.step n s).
    assert (Hctl_s1 : Inf.Ctrl.cu_ctl s1 = CtlAlloc). { exact Hctl1a. }
    assert (Hnnz : n <> 0).
    { intro Hn0. subst n. cbn in Hctl1a. rewrite Hctl in Hctl1a. discriminate Hctl1a. }
    assert (Hnpos : n > 0). { lia. }
    assert (Hprep : Inf.Ctrl.cu_ctl (iter Inf.step (n - 1) s) = CtlPrepare).
    { pose proof (Hstay1 (n - 1)) as Hs. apply Hs. lia. }
    pose proof (Inf.alloc1_entry_alloc_size s n Hnpos Hprep Hctl1a) as Halloc_size_s1.
    pose proof (prepare_exit_proto s n Hnpos Hprep Hctl1a) as Hproto_s1.
    pose proof (prepare_red_proc_stor_alloc_invariant_lt s n Hctl Hstay1) as Hrp.
    destruct Hrp as [Halloc_s1 [Hred_s1 [Hproc_s1 Hstor_s1]]].
    assert (Hwc_s1 : well_configured s1).
    { unfold well_configured, Inf.Core.well_configured.
      rewrite Hctl_s1.
      cbn.
      repeat split.
      - change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
        rewrite Halloc_s1. exact Hpa.
      - change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
        rewrite Halloc_s1. exact Hpa2.
      - change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
        rewrite Halloc_s1. exact Hpf.
      - change (Inf.Ctrl.cu_red s1) with (Inf.Ctrl.cu_red (iter Inf.step n s)).
        rewrite Hred_s1. exact Hbusy.
      - change (Inf.Ctrl.cu_proc s1) with (Inf.Ctrl.cu_proc (iter Inf.step n s)).
        rewrite Hproc_s1. exact Hproc.
      - change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
        rewrite Halloc_s1. exact Hsz1.
      - intro Hproto_eq.
        change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
        rewrite Halloc_s1. exact Hsz2.
      - change (Inf.Ctrl.cu_red s1) with (Inf.Ctrl.cu_red (iter Inf.step n s)).
        rewrite Hred_s1. exact Hdone.
      - change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
        rewrite Halloc_s1. exact Hpf2.
      - change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
        rewrite Halloc_s1. exact Hpf2_2.
      - left. split.
        + change (Inf.Core.Ctrl.cu_proto s1) with (Inf.Ctrl.cu_proto (iter Inf.step n s)).
          change (Inf.Core.Ctrl.init_alloc_proto s1) with (Inf.Ctrl.init_alloc_proto (iter Inf.step n s)).
          exact Hproto_s1.
        + change (Inf.Core.Ctrl.alloc_size s1) with (Inf.Ctrl.alloc_size (iter Inf.step n s)).
          exact Halloc_size_s1. }
    pose proof (unit_progress_CtlAlloc_tight s1 Hwc_s1 Hctl_s1 Hproto_s1) as Hpipe.
    destruct Hpipe as [n2 Hrest_pipe].
    destruct Hrest_pipe as [Hn2 Hcomp].
    assert (Hs1_eq : s1 = iter Inf.step n s). { reflexivity. }
    rewrite Hs1_eq in Hn2.
    rewrite Halloc_s1 in Hn2.
    rewrite Hred_s1 in Hn2.
    rewrite Hproc_s1 in Hn2.
    exists (n + n2).
    split.
    - (* n + n2 <= CBp + CBA1 + CBA2 + CBr + CBa + 2*X + 14 (tight) *)
      lia.
    - (* completed_reduction s (iter step (n + n2) s) *)
      assert (Hiter : iter Inf.step (n + n2) s = iter Inf.step n2 s1).
      { assert (iter_add : forall (A : Type) (f : A -> A) (m n' : nat) (a : A), iter f (m + n') a = iter f n' (iter f m a)).
        { intros A f m n' a. revert a. induction m; intros a; cbn; auto. }
        rewrite (iter_add _ Inf.step n n2 s).
        change (iter Inf.step n s) with s1.
        reflexivity. }
      unfold completed_reduction, Inf.Core.completed_reduction.
      split.
      + rewrite Hiter.
        unfold completed_reduction, Inf.Core.completed_reduction in Hcomp.
        exact (proj1 Hcomp).
      + intro Heq.
        rewrite Hiter in Heq.
        unfold completed_reduction, Inf.Core.completed_reduction in Hcomp.
        assert (Hctl_end : Inf.Ctrl.cu_ctl (iter Inf.step n2 s1) = CtlIdle).
        { exact (proj1 Hcomp). }
        rewrite <- Heq in Hctl_end.
        rewrite Hctl in Hctl_end.
        discriminate Hctl_end.
  Qed.

  (** [unit_progress_CtlPrepare]: from a [well_configured] [CtlPrepare] state with
      a reducible pair, the machine completes a reduction within the global
      cycle bound. Structure: the [prepare_progress] prefix drives the prepare
      phase to the [CtlAlloc] entry, then the [unit_progress_CtlAlloc_tight]
      suffix completes the reduction with the tight bound. The carry-through to
      the [CtlAlloc] entry establishes [well_configured] (12 conjuncts). *)
  Lemma unit_progress_CtlPrepare (s : t) :
    well_configured s ->
    Inf.Ctrl.cu_ctl s = CtlPrepare ->
    exists n, n <= global_cycle_bound s /\
              completed_reduction s (iter Inf.step n s).
  Proof.
    intros Hwc Hctl.
    assert (Hwc_orig : well_configured s). { exact Hwc. }
    unfold well_configured, Inf.Core.well_configured in Hwc.
    rewrite Hctl in Hwc.
    cbn in Hwc.
    destruct Hwc as [Hloadout [Hbusy [Hproc [Hsz1 [Hsz2 [Hpa [Hpa2 [Hpf [Hdone [Hpf2 [Hpf2_2 Hproto]]]]]]]]]]].
    pose proof (Inf.prepare_progress s Hwc_orig Hctl Hproto) as Hp.
    destruct Hp as [n Hrest_p].
    destruct Hrest_p as [Hn Hctl1].
    destruct Hctl1 as [Hctl1a Hstay1].
    set (s1 := iter Inf.step n s).
    assert (Hctl_s1 : Inf.Ctrl.cu_ctl s1 = CtlAlloc). { exact Hctl1a. }
    assert (Hnnz : n <> 0).
    { intro Hn0. subst n. cbn in Hctl1a. rewrite Hctl in Hctl1a. discriminate Hctl1a. }
    assert (Hnpos : n > 0). { lia. }
    assert (Hprep : Inf.Ctrl.cu_ctl (iter Inf.step (n - 1) s) = CtlPrepare).
    { pose proof (Hstay1 (n - 1)) as Hs. apply Hs. lia. }
    pose proof (Inf.alloc1_entry_alloc_size s n Hnpos Hprep Hctl1a) as Halloc_size_s1.
    pose proof (prepare_exit_proto s n Hnpos Hprep Hctl1a) as Hproto_s1.
    pose proof (prepare_red_proc_stor_alloc_invariant_lt s n Hctl Hstay1) as Hrp.
    destruct Hrp as [Halloc_s1 [Hred_s1 [Hproc_s1 Hstor_s1]]].
    assert (Hwc_s1 : well_configured s1).
    { unfold well_configured, Inf.Core.well_configured.
      rewrite Hctl_s1.
      cbn.
      repeat split.
      - change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
        rewrite Halloc_s1. exact Hpa.
      - change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
        rewrite Halloc_s1. exact Hpa2.
      - change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
        rewrite Halloc_s1. exact Hpf.
      - change (Inf.Ctrl.cu_red s1) with (Inf.Ctrl.cu_red (iter Inf.step n s)).
        rewrite Hred_s1. exact Hbusy.
      - change (Inf.Ctrl.cu_proc s1) with (Inf.Ctrl.cu_proc (iter Inf.step n s)).
        rewrite Hproc_s1. exact Hproc.
      - change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
        rewrite Halloc_s1. exact Hsz1.
      - intro Hproto_eq.
        change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
        rewrite Halloc_s1. exact Hsz2.
      - change (Inf.Ctrl.cu_red s1) with (Inf.Ctrl.cu_red (iter Inf.step n s)).
        rewrite Hred_s1. exact Hdone.
      - change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
        rewrite Halloc_s1. exact Hpf2.
      - change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
        rewrite Halloc_s1. exact Hpf2_2.
      - left. split.
        + change (Inf.Core.Ctrl.cu_proto s1) with (Inf.Ctrl.cu_proto (iter Inf.step n s)).
          change (Inf.Core.Ctrl.init_alloc_proto s1) with (Inf.Ctrl.init_alloc_proto (iter Inf.step n s)).
          exact Hproto_s1.
        + change (Inf.Core.Ctrl.alloc_size s1) with (Inf.Ctrl.alloc_size (iter Inf.step n s)).
          exact Halloc_size_s1. }
    pose proof (unit_progress_CtlAlloc_tight s1 Hwc_s1 Hctl_s1 Hproto_s1) as Hpipe.
    destruct Hpipe as [n2 Hrest_pipe].
    destruct Hrest_pipe as [Hn2 Hcomp].
    assert (Hs1_eq : s1 = iter Inf.step n s). { reflexivity. }
    rewrite Hs1_eq in Hn2.
    rewrite Halloc_s1 in Hn2.
    rewrite Hred_s1 in Hn2.
    rewrite Hproc_s1 in Hn2.
    exists (n + n2).
    split.
    - (* n + n2 <= global_cycle_bound s *)
      unfold global_cycle_bound, Inf.Core.global_cycle_bound.
      cbn.
      lia.
    - (* completed_reduction s (iter step (n + n2) s) *)
      assert (Hiter : iter Inf.step (n + n2) s = iter Inf.step n2 s1).
      { assert (iter_add : forall (A : Type) (f : A -> A) (m n' : nat) (a : A), iter f (m + n') a = iter f n' (iter f m a)).
        { intros A f m n' a. revert a. induction m; intros a; cbn; auto. }
        rewrite (iter_add _ Inf.step n n2 s).
        change (iter Inf.step n s) with s1.
        reflexivity. }
      unfold completed_reduction, Inf.Core.completed_reduction.
      split.
      + rewrite Hiter.
        unfold completed_reduction, Inf.Core.completed_reduction in Hcomp.
        exact (proj1 Hcomp).
      + intro Heq.
        rewrite Hiter in Heq.
        unfold completed_reduction, Inf.Core.completed_reduction in Hcomp.
        assert (Hctl_end : Inf.Ctrl.cu_ctl (iter Inf.step n2 s1) = CtlIdle).
        { exact (proj1 Hcomp). }
        rewrite <- Heq in Hctl_end.
        rewrite Hctl in Hctl_end.
        discriminate Hctl_end.
  Qed.

  Lemma unit_progress_CtlAlloc (s : t) :
    well_configured s ->
    Inf.Ctrl.cu_ctl s = CtlAlloc ->
    exists n, n <= global_cycle_bound s /\
              completed_reduction s (iter Inf.step n s).
  Proof.
    intros Hwc Hctl.
    (* Keep a copy of Hwc for alloc1_progress. *)
    assert (Hwc_orig : well_configured s).
    { exact Hwc. }
    (* Extract the conjuncts from well_configured (CtlAlloc case: 12 conjuncts). *)
    unfold well_configured, Inf.Core.well_configured in Hwc.
    rewrite Hctl in Hwc.
    cbn in Hwc.
    destruct Hwc as [Hpa [Hpa2 [Hpf [Hbusy [Hproc [Ha1ok [Ha2ok [Hdone [Hpf2 [Hpf2_2 Hproto_disj]]]]]]]]]].
    destruct Hproto_disj as [Hleft | Hright].
    - (* First entry: fresh protocol, alloc_size = 1. *)
      destruct Hleft as [Hproto Hsz].
      set (a1 := 1).
      (* alloc1_progress: CtlAlloc -> CtlAlloc (with bound + stay + endpoint). *)
      pose proof (Inf.alloc1_progress s Hwc_orig Hctl Hproto Hsz) as Hp.
      destruct Hp as [n Hrest_p].
      destruct Hrest_p as [Hn Hrest_p2].
      destruct Hrest_p2 as [Hctl1 Hrest_p3].
      destruct Hrest_p3 as [Hstay Hendpoint].
      (* s1 = iter step n s is the CtlAlloc entry. *)
      set (s1 := iter Inf.step n s).
      assert (Hctl_s1 : Inf.Ctrl.cu_ctl s1 = CtlAlloc).
      { exact Hctl1. }
      (* Endpoint: cu_proto s1 = PLAlloc ast0' /\ pa_aux ast0' = Allocating (1, 1 :: nil) /\
         fst (fst ast0') = CheckReady. *)
      destruct Hendpoint as [Hwaiting Hexists_ast0].
      destruct Hexists_ast0 as [ast0' Hproto1].
      destruct Hproto1 as [Hproto_eq Hrest_e].
      destruct Hrest_e as [Haux Hphase].
      (* No-full-cycle fact: within n steps the controller is in CtlAlloc (k < n) or
         CtlAlloc (k = n), never CtlReduce. Immediate from Hstay + Hctl1. *)
      assert (Hnofull : forall k, k <= n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) <> CtlReduce).
      { intros k Hk.
        assert (Hcase : k < n \/ k = n). { lia. }
        destruct Hcase as [Hkl|Hke].
        - intro Heq. apply Hstay in Hkl. rewrite Hkl in Heq. discriminate Heq.
        - subst k. intro Heq. rewrite Hctl1 in Heq. discriminate Heq. }
      (* Range fact: within n steps the controller is in CtlAlloc or CtlAlloc. *)
      pose proof (ctl_alloc12_range s n Hctl Hnofull) as Hrange.
      (* Aux stays at initial state for all k < n (progress = 0 means no AOk). *)
      assert (Haux_pre : forall k, k < n ->
        Inf.pa_aux (fst (Inf.alloc_traj (Inf.Ctrl.init_alloc_proto s) (Inf.Ctrl.cu_alloc s) k))
        = Allocating (0, 1 :: 1 :: nil)).
      {
        intros k Hk.
        assert (Haux0 : Inf.pa_aux (Inf.Ctrl.init_alloc_proto s) = Allocating (0, 1 :: 1 :: nil)).
        { unfold Inf.pa_aux, Inf.Ctrl.init_alloc_proto. cbn. rewrite Hsz. reflexivity. }
        assert (Hkle : k <= n). { lia. }
        pose proof (Inf.pa_aux_len_progress (Inf.Ctrl.init_alloc_proto s) (Inf.Ctrl.cu_alloc s) n Haux0 k Hkle) as Hlen.
        pose proof (Inf.pa_aux_always_one (Inf.Ctrl.init_alloc_proto s) (Inf.Ctrl.cu_alloc s) n Haux0 k Hkle) as Hone.
        unfold Inf.pa_aux_sizes_one in Hone.
        specialize (Hwaiting k Hk) as Hw.
        unfold Inf.pa_is_waiting2 in Hw.
        destruct (Inf.pa_aux (fst (Inf.alloc_traj (Inf.Ctrl.init_alloc_proto s) (Inf.Ctrl.cu_alloc s) k))) as [Halloc | Hdone_case].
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
      (* Carry-through: well_configured s1 (at the CtlAlloc entry, 10 conjuncts). *)
      assert (Hwc_s1 : well_configured s1).
      {
        unfold well_configured, Inf.Core.well_configured.
        rewrite Hctl_s1.
        simpl.
        (* Preservation of red/proc/stor along the CtlAlloc trajectory
           (the controller is CtlAlloc at the start and for every k < n). *)
        pose proof (alloc1_red_proc_stor_invariant_lt s n Hctl Hstay) as Hrp_s1.
        destruct Hrp_s1 as [Hred_s1 [Hproc_s1 _]].
        repeat split.
        - (* PA.Rp.in_flight (cu_alloc s1) = false. *)
          change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
          exact (Inf.alloc2_entry_pa_quiescent s n ast0' Hwc_orig Hctl Hproto Hsz Hrange Hstay Hctl1 Hproto_eq Haux Hphase Haux_pre).
        - (* PA.Rp.in_flight (PA.Rp.step (cu_alloc s1) None) = false. *)
          change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
          assert (Hpa_q : Inf.Ctrl.PA.Rp.in_flight (Inf.Ctrl.cu_alloc (iter Inf.step n s)) = false).
          { exact (Inf.alloc2_entry_pa_quiescent s n ast0' Hwc_orig Hctl Hproto Hsz Hrange Hstay Hctl1 Hproto_eq Haux Hphase Haux_pre). }
          change (Inf.Ctrl.PA.Rp.in_flight (Inf.Ctrl.PA.Rp.step (Inf.Ctrl.cu_alloc (iter Inf.step n s)) None))
            with (Alloc.in_flight_alloc (Alloc.step (Inf.Ctrl.cu_alloc (iter Inf.step n s)) None None)).
          exact (Alloc.idle_alloc_preserves_quiescence (Inf.Ctrl.cu_alloc (iter Inf.step n s)) None Hpa_q).
        - (* Alloc.in_flight_free (cu_alloc s1) = false. *)
          change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
          exact (Inf.alloc2_entry_pf_quiescent s n ast0' Hwc_orig Hctl Hproto Hsz Hrange Hstay Hctl1 Hproto_eq Haux Hphase Haux_pre).
        - (* Reducer.busy (cu_red s1) = true. *)
          change (Inf.Ctrl.cu_red s1) with (Inf.Ctrl.cu_red (iter Inf.step n s)).
          rewrite Hred_s1.
          exact Hbusy.
        - (* Processor.done (cu_proc s1) = false. *)
          change (Inf.Ctrl.cu_proc s1) with (Inf.Ctrl.cu_proc (iter Inf.step n s)).
          rewrite Hproc_s1.
          exact Hproc.
        - (* a1ok: snd (Alloc.alloc (cu_alloc s1) 1) <> AOom. *)
          change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
          exact (Inf.alloc2_entry_oom_guard s n ast0' Hwc_orig Hctl Hproto Hsz Hrange Hstay Hctl1 Hproto_eq Haux Hphase Haux_pre).
        - (* (cu_proto s1 = PLAlloc (init_alloc_proto s1) -> a2ok): vacuous. *)
          intro Hproto_init.
          exfalso.
          change (Inf.Ctrl.cu_proto s1) with (Inf.Ctrl.cu_proto (iter Inf.step n s)) in Hproto_init.
          rewrite Hproto_eq in Hproto_init.
          change (Inf.Ctrl.init_alloc_proto s1) with (Inf.Ctrl.init_alloc_proto (iter Inf.step n s)) in Hproto_init.
          injection Hproto_init as Hast_eq.
          subst ast0'.
          unfold Inf.pa_aux, Inf.Ctrl.init_alloc_proto in Haux.
          cbn in Haux.
          discriminate Haux.
        - (* Reducer.done (cu_red s1) = false. *)
          change (Inf.Ctrl.cu_red s1) with (Inf.Ctrl.cu_red (iter Inf.step n s)).
          rewrite Hred_s1.
          exact Hdone.
        - (* PF.Rp.in_flight (cu_alloc s1) = false. *)
          change (Inf.Ctrl.PF.Rp.in_flight (Inf.Ctrl.cu_alloc s1)) with (Alloc.in_flight_free (Inf.Ctrl.cu_alloc s1)).
          change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
          exact (Inf.alloc2_entry_pf_quiescent s n ast0' Hwc_orig Hctl Hproto Hsz Hrange Hstay Hctl1 Hproto_eq Haux Hphase Haux_pre).
        - (* PF.Rp.in_flight (PF.Rp.step (cu_alloc s1) None) = false. *)
          change (Inf.Ctrl.PF.Rp.in_flight (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s1) None))
            with (Alloc.in_flight_free (Alloc.step (Inf.Ctrl.cu_alloc s1) None None)).
          change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
          assert (Hpf_q : Alloc.in_flight_free (Inf.Ctrl.cu_alloc (iter Inf.step n s)) = false).
          { exact (Inf.alloc2_entry_pf_quiescent s n ast0' Hwc_orig Hctl Hproto Hsz Hrange Hstay Hctl1 Hproto_eq Haux Hphase Haux_pre). }
          exact (Alloc.idle_free_preserves_quiescence (Inf.Ctrl.cu_alloc (iter Inf.step n s)) None Hpf_q).
        - (* Disjunction: s1 is in the advanced state (right branch). *)
          right.
          exists ast0'.
          repeat split.
          + exact Hproto_eq.
          + change (snd (fst ast0')) with (Inf.pa_aux ast0').
            exact Haux.
          + exact Hphase.
      }
      (* Suffix: from the CtlAlloc entry s1, complete the reduction.
         Chain: CtlAlloc phase (alloc2_progress) -> CtlReduce entry s2 ->
         reduce suffix (reduce_suffix_tight). *)
      pose proof (Inf.alloc2_progress s1 ast0' a1 Hwc_s1 Hctl_s1 Hproto_eq Haux Hphase) as Hp2.
      destruct Hp2 as [n2 Hrest2].
      destruct Hrest2 as [Hn2 Hrest2b].
      destruct Hrest2b as [Hctl2 Hrest2c].
      destruct Hrest2c as [Hstay2 Hfirst_ready2].
      set (s2 := iter Inf.step n2 s1).
      (* Carry-through: cu_red/cu_proc/cu_stor preserved during CtlAlloc (s1 -> s2). *)
      pose proof (alloc2_red_proc_stor_invariant_lt s1 n2 Hctl_s1 Hstay2) as Hrp2.
      destruct Hrp2 as [Hred_s2 [Hproc_s2 Hstor_s2]].
      (* Carry-through: cu_red/cu_proc/cu_stor preserved during CtlAlloc (s -> s1). *)
      pose proof (alloc1_red_proc_stor_invariant_lt s n Hctl Hstay) as Hrp1.
      destruct Hrp1 as [Hred_s1 [Hproc_s1 Hstor_s1]].
      (* Chained storage equality: cu_stor s2 = cu_stor s. *)
      assert (Hstor_s2_s : Inf.Ctrl.cu_stor s2 = Inf.Ctrl.cu_stor s).
      { change (Inf.Ctrl.cu_stor s2) with (Inf.Ctrl.cu_stor (iter Inf.step n2 s1)).
        rewrite Hstor_s2.
        change (Inf.Ctrl.cu_stor s1) with (Inf.Ctrl.cu_stor (iter Inf.step n s)).
        rewrite Hstor_s1.
        reflexivity. }
      (* Chained red/proc equalities: cu_red s2 = cu_red s, cu_proc s2 = cu_proc s. *)
      assert (Hred_s2_s : Inf.Ctrl.cu_red s2 = Inf.Ctrl.cu_red s).
      { change (Inf.Ctrl.cu_red s2) with (Inf.Ctrl.cu_red (iter Inf.step n2 s1)).
        rewrite Hred_s2.
        change (Inf.Ctrl.cu_red s1) with (Inf.Ctrl.cu_red (iter Inf.step n s)).
        rewrite Hred_s1.
        reflexivity. }
      assert (Hproc_s2_s : Inf.Ctrl.cu_proc s2 = Inf.Ctrl.cu_proc s).
      { change (Inf.Ctrl.cu_proc s2) with (Inf.Ctrl.cu_proc (iter Inf.step n2 s1)).
        rewrite Hproc_s2.
        change (Inf.Ctrl.cu_proc s1) with (Inf.Ctrl.cu_proc (iter Inf.step n s)).
        rewrite Hproc_s1.
        reflexivity. }
      (* Extract the quiescence facts from well_configured s1 (CtlAlloc entry). *)
      assert (Hwc_s1_copy : well_configured s1). { exact Hwc_s1. }
      unfold well_configured, Inf.Core.well_configured in Hwc_s1_copy.
      rewrite Hctl_s1 in Hwc_s1_copy.
      cbn in Hwc_s1_copy.
      destruct Hwc_s1_copy as [Hpa_s1 [Hpa2_s1 [Hpf_s1 [Hbusy_s1 [Hproc_s1b [Ha1ok_s1 [Ha2ok_imp_s1 [Hdone_s1 [Hpf2_s1 [Hpf2_2_s1 Hproto_disj_s1]]]]]]]]]].
      (* n2 > 0 (the machine transitions to CtlReduce at step n2). *)
      assert (Hnnz2 : n2 <> 0).
      { intro Hnz. subst n2. cbn in Hctl2. rewrite Hctl_s1 in Hctl2. discriminate Hctl2. }
      (* s2 is the CtlReduce entry. *)
      assert (Hctl_s2 : Inf.Ctrl.cu_ctl s2 = CtlReduce). { exact Hctl2. }
      (* Carry-through: well_configured s2 (at the CtlReduce entry, 7 conjuncts). *)
      assert (Hwc_s2 : well_configured s2).
      {
        unfold well_configured, Inf.Core.well_configured.
        rewrite Hctl_s2.
        simpl.
        repeat split.
        - change (Inf.Ctrl.cu_red s2) with (Inf.Ctrl.cu_red (iter Inf.step n2 s1)).
          rewrite Hred_s2.
          change (Inf.Ctrl.cu_red s1) with (Inf.Ctrl.cu_red (iter Inf.step n s)).
          rewrite Hred_s1. exact Hbusy.
        - change (Inf.Ctrl.cu_red s2) with (Inf.Ctrl.cu_red (iter Inf.step n2 s1)).
          rewrite Hred_s2.
          change (Inf.Ctrl.cu_red s1) with (Inf.Ctrl.cu_red (iter Inf.step n s)).
          rewrite Hred_s1. exact Hdone.
        - change (Inf.Ctrl.cu_proc s2) with (Inf.Ctrl.cu_proc (iter Inf.step n2 s1)).
          rewrite Hproc_s2.
          change (Inf.Ctrl.cu_proc s1) with (Inf.Ctrl.cu_proc (iter Inf.step n s)).
          rewrite Hproc_s1. exact Hproc.
        - change (Inf.Ctrl.PF.Rp.in_flight (Inf.Ctrl.cu_alloc s2)) with (Alloc.in_flight_free (Inf.Ctrl.cu_alloc s2)).
          change (Inf.Ctrl.cu_alloc s2) with (Inf.Ctrl.cu_alloc (iter Inf.step n2 s1)).
          pose proof (alloc2_exit_alloc_eq_traj s1 ast0' n2 Hctl_s1 Hproto_eq Hstay2 Hctl2) as Hexit.
          rewrite Hexit.
          exact (Inf.in_flight_free_idle_alloc_traj ast0' (Inf.Ctrl.cu_alloc s1) n2 Hpf_s1).
        - change (Inf.Ctrl.PF.Rp.in_flight (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s2) None))
            with (Alloc.in_flight_free (Alloc.step (Inf.Ctrl.cu_alloc s2) None None)).
          change (Inf.Ctrl.cu_alloc s2) with (Inf.Ctrl.cu_alloc (iter Inf.step n2 s1)).
          pose proof (alloc2_exit_alloc_eq_traj s1 ast0' n2 Hctl_s1 Hproto_eq Hstay2 Hctl2) as Hexit.
          rewrite Hexit.
          assert (Hqf : Alloc.in_flight_free (snd (Inf.alloc_traj ast0' (Inf.Ctrl.cu_alloc s1) n2)) = false).
          { exact (Inf.in_flight_free_idle_alloc_traj ast0' (Inf.Ctrl.cu_alloc s1) n2 Hpf_s1). }
          exact (Alloc.idle_free_preserves_quiescence (snd (Inf.alloc_traj ast0' (Inf.Ctrl.cu_alloc s1) n2)) None Hqf).
        - (* cu_proto s2 = PLNone (the CtlAlloc -> CtlReduce transition). *)
          exact (alloc2_exit_proto_none s1 n2 Hctl_s1 Hstay2 Hctl_s2).
        - change (Inf.Ctrl.PA.Rp.in_flight (Inf.Ctrl.cu_alloc s2)) with (Alloc.in_flight_alloc (Inf.Ctrl.cu_alloc s2)).
          change (Inf.Ctrl.cu_alloc s2) with (Inf.Ctrl.cu_alloc (iter Inf.step n2 s1)).
          pose proof (alloc2_exit_alloc_eq_traj s1 ast0' n2 Hctl_s1 Hproto_eq Hstay2 Hctl2) as Hexit.
          rewrite Hexit.
          apply (alloc_traj_ready_quiescent ast0' (Inf.Ctrl.cu_alloc s1) n2).
          + assert (Hn2_ne_1 : n2 <> 1).
            { intro Hn1. subst n2.
              pose proof (alloc2_ready_at_transition s1 ast0' 1 Hctl_s1 Hproto_eq Hstay2 Hctl2 Hnnz2) as Hauxn1.
              pose proof (alloc2_not_ready_at_1 ast0' (Inf.Ctrl.cu_alloc s1) a1 Haux Hphase Hpa_s1) as Hnr1.
              rewrite Hnr1 in Hauxn1.
              discriminate Hauxn1. }
            lia.
          + exact Hpf_s1.
          + change (Alloc.in_flight_alloc (Inf.Ctrl.cu_alloc s1) = false) with
              (Inf.Ctrl.PA.Rp.in_flight (Inf.Ctrl.cu_alloc s1) = false).
            exact Hpa_s1.
          + pose proof (alloc2_ready_at_transition s1 ast0' n2 Hctl_s1 Hproto_eq Hstay2 Hctl2 Hnnz2) as Hauxn.
            exact Hauxn.
          + exact Hfirst_ready2.
      }
      (* reduce_suffix_tight: CtlReduce -> completed reduction (tight bound). *)
      pose proof (reduce_suffix_tight s2 Hwc_s2 Hctl_s2) as Hsuf.
      destruct Hsuf as [n3 Hrest_suf].
      destruct Hrest_suf as [Hn3 Hcomp].
      (* Endpoint allocator facts (full-expression form for lia). *)
      assert (Halloc_s1 : Inf.Ctrl.cu_alloc s1 = fst (Alloc.alloc (Inf.Ctrl.cu_alloc s) 1)).
      { pose proof (Inf.alloc1_endpoint_alloc_state s n ast0' Hwc_orig Hctl Hproto Hsz Hrange Hstay Hctl1 Hproto_eq Haux Hphase Haux_pre) as Hcrux1.
        change (Inf.Ctrl.cu_alloc (iter Inf.step n s)) with (Inf.Ctrl.cu_alloc s1) in Hcrux1.
        exact Hcrux1. }
      assert (Halloc_s2_raw : Inf.Ctrl.cu_alloc s2 = fst (Alloc.alloc (Inf.Ctrl.cu_alloc s1) 1)).
      { pose proof (alloc2_endpoint_alloc_state s1 n2 ast0' a1 Hwc_s1 Hctl_s1 Hproto_eq Haux Hphase Hstay2 Hctl2) as Hcrux2.
        change (Inf.Ctrl.cu_alloc (iter Inf.step n2 s1)) with (Inf.Ctrl.cu_alloc s2) in Hcrux2.
        exact Hcrux2. }
      assert (Halloc_s2 : Inf.Ctrl.cu_alloc s2 = fst (Alloc.alloc (fst (Alloc.alloc (Inf.Ctrl.cu_alloc s) 1)) 1)).
      { rewrite Halloc_s2_raw.
        rewrite Halloc_s1.
        reflexivity. }
      (* Witness: n (alloc1) + n2 (alloc2) + n3 (reduce suffix). *)
      exists (n + n2 + n3).
      split.
      + (* n + n2 + n3 <= global_cycle_bound s. *)
        unfold global_cycle_bound, Inf.Core.global_cycle_bound.
        cbn.
        rewrite Halloc_s1 in Hn2.
        rewrite Hred_s2_s in Hn3.
        rewrite Hproc_s2_s in Hn3.
        rewrite Halloc_s2 in Hn3.
        assert (Hmono2 : Inf.Ctrl.PA.Rp.cycle_bound (Inf.Ctrl.PA.Rp.step (fst (Alloc.alloc (Inf.Ctrl.cu_alloc s) 1)) None) (Some 1) <= Inf.Ctrl.PA.Rp.cycle_bound (fst (Alloc.alloc (Inf.Ctrl.cu_alloc s) 1)) (Some 1)).
        { exact (Alloc.cycle_bound_step_mono (fst (Alloc.alloc (Inf.Ctrl.cu_alloc s) 1)) None None (Some 1) None). }
        lia.
      + (* completed_reduction s (iter step (n + n2 + n3) s). *)
        assert (Hiter : iter Inf.step (n + n2 + n3) s = iter Inf.step n3 s2).
        { assert (iter_add : forall (A : Type) (f : A -> A) (m n' : nat) (a : A), iter f (m + n') a = iter f n' (iter f m a)).
          { intros A f m n' a. revert a. induction m; intros a; cbn; auto. }
          rewrite (iter_add _ Inf.step (n + n2) n3 s).
          rewrite (iter_add _ Inf.step n n2 s).
          change (iter Inf.step n s) with s1.
          change (iter Inf.step n2 s1) with s2.
          reflexivity. }
        unfold completed_reduction, Inf.Core.completed_reduction.
        split; [
          rewrite Hiter;
          unfold completed_reduction, Inf.Core.completed_reduction in Hcomp;
          exact (proj1 Hcomp)
        |
          intro Heq;
          rewrite Hiter in Heq;
          unfold completed_reduction, Inf.Core.completed_reduction in Hcomp;
          assert (Hctl_end : Inf.Ctrl.cu_ctl (iter Inf.step n3 s2) = CtlIdle) by (exact (proj1 Hcomp));
          rewrite <- Heq in Hctl_end;
          rewrite Hctl in Hctl_end;
          discriminate Hctl_end
        ].
    - (* Second entry: one agent allocated. Delegate to the suffix lemma. *)
      exact (unit_progress_CtlAlloc_suffix s Hwc_orig Hctl Hright).
  Qed.



  (** [get_preserves_parts]: over [n] [step]s that stay in [CtlGet] (the
      [k < n] premise), the get phase preserves [cu_load] / [cu_alloc] /
      [cu_red] / [cu_proc]. This is what the [unit_progress_CtlGet]
      bound argument needs: the loader is unchanged at the [CtlPrepare] entry
      reached from [CtlGet], so [Loader.cycle_bound] matches the
      [global_cycle_bound] term exactly. *)
  Lemma get_preserves_parts (s : t) (n : nat) :
    Inf.Ctrl.cu_ctl s = CtlGet ->
    (forall k, k < n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlGet) ->
    Inf.Ctrl.cu_load (iter Inf.step n s) = Inf.Ctrl.cu_load s /\
    Inf.Ctrl.cu_alloc (iter Inf.step n s) = Inf.Ctrl.cu_alloc s /\
    Inf.Ctrl.cu_red (iter Inf.step n s) = Inf.Ctrl.cu_red s /\
    Inf.Ctrl.cu_proc (iter Inf.step n s) = Inf.Ctrl.cu_proc s.
  Proof.
    intros Hctl Hstay.
    induction n as [| n' IH].
    - cbn. repeat split; reflexivity.
    - assert (Hstay' : forall k, k < n' -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlGet).
      { intros k Hk. apply Hstay. lia. }
      pose proof (IH Hstay') as Hrp'.
      repeat (rewrite let_pair_eq in Hrp').
      cbn in Hrp'.
      destruct Hrp' as [Hload' [Halloc' [Hred' Hproc']]].
      assert (Hctln' : Inf.Ctrl.cu_ctl (iter Inf.step n' s) = CtlGet).
      { apply Hstay. lia. }
      set (s' := iter Inf.step n' s).
      assert (Hiter : iter Inf.step (S n') s = Inf.step s').
      { assert (iter_S : forall (A : Type) (f : A -> A) (m : nat) (a : A), iter f (S m) a = iter f m (f a)).
        { intros. reflexivity. }
        rewrite (iter_S _ Inf.step n' s).
        assert (iter_comm : forall (A : Type) (f : A -> A) (m : nat) (a : A), iter f m (f a) = f (iter f m a)).
        { intros A f m a. revert a. induction m; intros a; cbn; auto. }
        rewrite (iter_comm _ Inf.step n' s).
        change (iter Inf.step n' s) with s'.
        reflexivity. }
      rewrite Hiter.
      pose proof (Inf.step_preserves_load_alloc_red_proc_mem_in_get s' Hctln') as Hone.
      repeat (rewrite let_pair_eq in Hone).
      cbn in Hone.
      destruct Hone as [Hload1 [Halloc1 [Hred1 Hproc1]]].
      repeat split.
      + rewrite Hload1. exact Hload'.
      + rewrite Halloc1. exact Halloc'.
      + rewrite Hred1. exact Hred'.
      + rewrite Hproc1. exact Hproc'.
  Qed.


  (** [unit_progress_CtlGet]: from a [well_configured] [CtlGet] state with a
      reducible pair, the machine reaches [CtlIdle] within [global_cycle_bound]
      cycles, **leaving one cycle of slack** ([n + 1 <= global_cycle_bound s]).
      The get phase fetches the pair (consuming it from storage) and reaches
      [CtlPrepare]; the get phase does not advance the loader (only [CtlPrepare]
      does), so [cu_load] is unchanged at the [CtlPrepare] entry and the
      [Loader.cycle_bound] term matches [global_cycle_bound] exactly. The rest
      of the pipeline is discharged by [unit_progress_CtlPrepare_tight]. The
      one-cycle slack (the get + prepare-tight constants sum to [18] against the
      [19] in [global_cycle_bound]) is what lets [unit_progress_CtlIdle] prepend
      its single [CtlIdle -> CtlGet] step and still land within the bound. *)
  Lemma unit_progress_CtlGet (s : t) :
    well_configured s ->
    has_reducible_pair s ->
    Inf.Ctrl.cu_ctl s = CtlGet ->
    exists n, n + 1 <= global_cycle_bound s /\
              completed_reduction s (iter Inf.step n s).
  Proof.
    intros Hwc Hred Hctl.
    assert (Hwc_orig : well_configured s). { exact Hwc. }
    unfold well_configured, Inf.Core.well_configured in Hwc.
    rewrite Hctl in Hwc.
    cbn in Hwc.
    destruct Hwc as [Hpg1 [Hpg2 [Hps [Hloadout [Hbusy [Hproc [Hsz1 [Hsz2 [Hpa [Hpa2 [Hpf [Hdone [Hpf2 [Hpf2_2 Hproto]]]]]]]]]]]]]].
    pose proof (Inf.get_progress s Hwc_orig Hctl Hproto Hred) as Hp.
    destruct Hp as [n Hrest].
    destruct Hrest as [Hn Hrest2].
    destruct Hrest2 as [Hstay Hctl1].
    set (s1 := iter Inf.step n s).
    assert (Hctl_s1 : Inf.Ctrl.cu_ctl s1 = CtlPrepare). { exact Hctl1. }
    pose proof (get_preserves_parts s n Hctl Hstay) as Hrp.
    repeat (rewrite let_pair_eq in Hrp).
    cbn in Hrp.
    destruct Hrp as [Hload_s1 [Halloc_s1 [Hred_s1 Hproc_s1]]].
    (* cu_proto s1 = PLNone: the nth step transitions CtlGet -> CtlPrepare,
       which sets cu_proto = PLNone (step_get_eval done branch). *)
    assert (Hproto_s1 : Inf.Ctrl.cu_proto s1 = Inf.Ctrl.PLNone).
    {
      assert (Hnnz : n <> 0).
      { intro Hn0. subst n. cbn in Hctl_s1. rewrite Hctl in Hctl_s1. discriminate Hctl_s1. }
      assert (Hnpos : n > 0). { lia. }
      assert (Hctl_n1 : Inf.Ctrl.cu_ctl (iter Inf.step (n - 1) s) = CtlGet).
      { apply Hstay. lia. }
      assert (Hiter : s1 = Inf.step (iter Inf.step (n - 1) s)).
      { change (s1) with (iter Inf.step n s).
        assert (Hm1 : n = S (n - 1)). { lia. }
        rewrite Hm1 at 1.
        assert (iter_S : forall (A : Type) (f : A -> A) (m : nat) (a : A), iter f (S m) a = iter f m (f a)).
        { intros. reflexivity. }
        rewrite (iter_S _ Inf.step (n - 1) s).
        assert (iter_comm : forall (A : Type) (f : A -> A) (m : nat) (a : A), iter f m (f a) = f (iter f m a)).
        { intros A f m a. revert a. induction m; intros a; cbn; auto. }
        rewrite (iter_comm _ Inf.step (n - 1) s).
        reflexivity. }
      rewrite Hiter in Hctl_s1.
      assert (Hctl_drive_n1 : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive (iter Inf.step (n - 1) s)) = CtlGet).
      { rewrite (Inf.cu_drive_preserves_ctl (iter Inf.step (n - 1) s)). exact Hctl_n1. }
      pose proof (Inf.step_get_eval (iter Inf.step (n - 1) s) Hctl_drive_n1) as Hsge.
      rewrite Hiter.
      rewrite Hsge.
      destruct (Inf.Ctrl.ctl_get_done (Inf.Ctrl.cu_drive (iter Inf.step (n - 1) s))) eqn:Hgetdone.
      - repeat (rewrite let_pair_eq).
        cbn.
        reflexivity.
      - rewrite Hsge in Hctl_s1.
        cbn in Hctl_s1.
        rewrite Hctl_drive_n1 in Hctl_s1.
        discriminate Hctl_s1.
    }
    (* well_configured s1 (CtlPrepare case, 12 conjuncts). *)
    assert (Hwc_s1 : well_configured s1).
    { wc_reestablish s1 Hctl_s1. all: wc_close s1 Hload_s1 Hred_s1 Hproc_s1 Halloc_s1. }
    (* Downstream: the prepare -> ... -> idle pipeline (tight bound). *)
    pose proof (unit_progress_CtlPrepare_tight s1 Hwc_s1 Hctl_s1) as Hpipe.
    destruct Hpipe as [n2 Hrest_pipe].
    destruct Hrest_pipe as [Hn2 Hcomp].
    (* Rewrite the tight bound to be in terms of s's parts (preserved). *)
    assert (Hs1_eq : s1 = iter Inf.step n s). { reflexivity. }
    rewrite Hs1_eq in Hn2.
    rewrite Hload_s1 in Hn2.
    rewrite Halloc_s1 in Hn2.
    rewrite Hred_s1 in Hn2.
    rewrite Hproc_s1 in Hn2.
    exists (n + n2).
    split.
    - (* (n + n2) + 1 <= global_cycle_bound s (5 + 13 + 1 = 19, exact). *)
      unfold global_cycle_bound, Inf.Core.global_cycle_bound.
      cbn.
      lia.
    - (* completed_reduction s (iter step (n+n2) s). *)
      assert (Hiter : iter Inf.step (n + n2) s = iter Inf.step n2 s1).
      { assert (iter_add : forall (A : Type) (f : A -> A) (m n' : nat) (a : A), iter f (m + n') a = iter f n' (iter f m a)).
        { intros A f m n' a. revert a. induction m; intros a; cbn; auto. }
        rewrite (iter_add _ Inf.step n n2 s).
        change (iter Inf.step n s) with s1.
        reflexivity. }
      unfold completed_reduction, Inf.Core.completed_reduction.
      split.
      + rewrite Hiter.
        unfold completed_reduction, Inf.Core.completed_reduction in Hcomp.
        exact (proj1 Hcomp).
      + intro Heq.
        rewrite Hiter in Heq.
        unfold completed_reduction, Inf.Core.completed_reduction in Hcomp.
        assert (Hctl_end : Inf.Ctrl.cu_ctl (iter Inf.step n2 s1) = CtlIdle).
        { exact (proj1 Hcomp). }
        rewrite <- Heq in Hctl_end.
        rewrite Hctl in Hctl_end.
        discriminate Hctl_end.
  Qed.

  (**************************************************************************)
  (** ** CtlIdle phase: the full pipeline (S5d, 10th per-phase lemma) *)

  (** [step_idle_to_get]: from a [CtlIdle] state with a reducible pair, one
      [step] transitions to [CtlGet] (initializing the get protocol) and
      preserves all six part-states. The [CtlIdle] arm of [cu_step] fires the
      [CtlIdle -> CtlGet] transition exactly when [ctl_has_reducible_pair] is
      [true]; the [CtlIdle] drive is a no-op, so the parts are carried. *)
  Lemma step_idle_to_get (s : t) :
    Inf.Ctrl.cu_ctl s = CtlIdle ->
    has_reducible_pair s ->
    Inf.Ctrl.cu_ctl (Inf.step s) = CtlGet /\
    Inf.Ctrl.cu_proto (Inf.step s) = Inf.Ctrl.PLGet (Inf.Ctrl.init_get_proto s) /\
    Inf.Ctrl.cu_stor (Inf.step s) = Inf.Ctrl.cu_stor s /\
    Inf.Ctrl.cu_load (Inf.step s) = Inf.Ctrl.cu_load s /\
    Inf.Ctrl.cu_alloc (Inf.step s) = Inf.Ctrl.cu_alloc s /\
    Inf.Ctrl.cu_red (Inf.step s) = Inf.Ctrl.cu_red s /\
    Inf.Ctrl.cu_proc (Inf.step s) = Inf.Ctrl.cu_proc s.
  Proof.
    intros Hctl Hred.
    unfold has_reducible_pair, Inf.Core.has_reducible_pair in Hred.
    assert (Hdrive : Inf.Ctrl.cu_drive s = s).
    { exact (Inf.cu_drive_idle_noop s Hctl). }
    unfold Inf.step, Inf.Core.step, Inf.Ctrl.cu_step.
    rewrite Hdrive.
    cbn.
    rewrite Hctl.
    cbn.
    destruct (Inf.Ctrl.ctl_has_reducible_pair s) eqn:Hhrp.
    - cbn.
      tauto.
    - discriminate Hred.
  Qed.

  (**************************************************************************)
  (** ** Phase rank + the "reaches CtlAlloc" fact (for the CtlIdle s <> s') *)

  (** [phase_rank] orders the controller phases along the pipeline
      [CtlGet -> CtlPrepare -> CtlAlloc -> ... -> CtlSave -> CtlIdle] (rank
      [0] to [8]). It is the witness that a completed reduction from [CtlGet]
      to [CtlIdle] must pass through every intermediate phase. *)
  Definition phase_rank (p : ctl_phase) : nat :=
    match p with
    | CtlGet => 0
    | CtlPrepare => 1
    | CtlAlloc => 2
    | CtlReduce => 3
    | CtlApply => 4
    | CtlFree1 => 5
    | CtlFree2 => 6
    | CtlSave => 7
    | CtlIdle => 8
    end.

  (** [rank_step_bound]: one [step] raises the phase rank by **at most one**
      (the controller is forward-only: it stays or advances to [phase_next];
      the only "backward" move is the [CtlIdle -> CtlGet] reset, which drops
      the rank to [0] and still satisfies the bound). *)
  Lemma rank_step_bound (s : t) :
    phase_rank (Inf.Ctrl.cu_ctl (Inf.step s)) <= phase_rank (Inf.Ctrl.cu_ctl s) + 1.
  Proof.
    pose proof (ctl_forward s) as Hfwd.
    destruct Hfwd as [Hstay | Hnext].
    - rewrite Hstay. lia.
    - rewrite Hnext.
      destruct (Inf.Ctrl.cu_ctl s) eqn:Hctl.
      + cbn. lia.
      + cbn. lia.
      + cbn. lia.
      + cbn. lia.
      + cbn. lia.
      + cbn. lia.
      + cbn. lia.
      + cbn. lia.
      + cbn. lia.
  Qed.

  (** [rank_step_mono]: one [step] does **not lower** the phase rank, provided
      the current phase is not [CtlIdle] (the only "backward" move is the
      [CtlIdle -> CtlGet] reset). *)
  Lemma rank_step_mono (s : t) :
    Inf.Ctrl.cu_ctl s <> CtlIdle ->
    phase_rank (Inf.Ctrl.cu_ctl (Inf.step s)) >= phase_rank (Inf.Ctrl.cu_ctl s).
  Proof.
    intro Hne_idle.
    pose proof (ctl_forward s) as Hfwd.
    destruct Hfwd as [Hstay | Hnext].
    - rewrite Hstay. lia.
    - rewrite Hnext.
      destruct (Inf.Ctrl.cu_ctl s) eqn:Hctl.
      + exfalso. apply Hne_idle. reflexivity.
      + cbn. lia.
      + cbn. lia.
      + cbn. lia.
      + cbn. lia.
      + cbn. lia.
      + cbn. lia.
      + cbn. lia.
      + cbn. lia.
  Qed.

  (** [mono_le]: a non-decreasing function satisfies [r j <= r n'] for
      [j <= n']. *)
  Lemma mono_le (r : nat -> nat) (j n' : nat) :
    (forall k, k < n' -> r (k + 1) >= r k) ->
    j <= n' -> r j <= r n'.
  Proof.
    intros Hmono.
    induction n' as [| n'' IHn'].
    - intros Hjle.
      assert (Hj0 : j = 0). { lia. }
      rewrite Hj0.
      reflexivity.
    - intros Hjle.
      assert (Hcase : j <= n'' \/ j = S n''). { lia. }
      destruct Hcase as [Hjle' | HjS].
      + assert (Hih : r j <= r n'').
        { apply IHn'.
          - intros k Hk. apply Hmono. lia.
          - exact Hjle'. }
        assert (Hmono_s : r n'' <= r (S n'')).
        { assert (Hlt : n'' < S n''). { lia. }
          pose proof (Hmono n'' Hlt) as Hms.
          assert (Heq : n'' + 1 = S n''). { lia. }
          rewrite Heq in Hms.
          exact Hms. }
        exact (Nat.le_trans _ (r n'') _ Hih Hmono_s).
      + rewrite HjS.
        reflexivity.
  Qed.

  (** [rank_ivt]: a discrete intermediate-value fact. A rank trajectory that
      starts at [0], ends at [>= 2], and rises by **at most one** per step must
      hit [2] at some step in [1, n]. (The [CtlIdle -> CtlGet] reset drops the
      rank to [0], but the bound [r (j+1) <= r j + 1] still holds, so the
      argument is unaffected.) *)
  Lemma rank_ivt (r : nat -> nat) (n : nat) :
    r 0 = 0 ->
    r n >= 2 ->
    (forall j, j < n -> r (j + 1) <= r j + 1) ->
    (forall j, j < n -> r (j + 1) >= r j) ->
    exists q, 0 < q /\ q <= n /\ r q = 2 /\ (forall j, j < q -> r j <> 2).
  Proof.
    intros Hr0 Hr2 Hstep Hmono.
    induction n as [| n' IH].
    - rewrite Hr0 in Hr2. lia.
    - assert (Hcase : r n' >= 2 \/ r n' < 2). { lia. }
      destruct Hcase as [Hge | Hlt].
      + (* r n' >= 2: the IH hits 2 in [1, n'], which is within [1, S n']. *)
        assert (lt_n_S : forall j, j < n' -> j < S n'). { intros j Hj. lia. }
        pose proof (IH Hge (fun j Hj => Hstep j (lt_n_S j Hj))
          (fun j Hj => Hmono j (lt_n_S j Hj))) as HIH.
        destruct HIH as [q Hq].
        exists q.
        now (repeat split;
          [exact (proj1 Hq) | lia | exact (proj1 (proj2 (proj2 Hq))) |
           exact (proj2 (proj2 (proj2 Hq)))]).
      + (* r n' < 2 (i.e. r n' <= 1): the last step lands exactly on 2. *)
        assert (Hrn : r (S n') = 2).
        { assert (Hle : r (S n') <= r n' + 1).
          { assert (HltS : n' < S n'). { lia. }
            pose proof (Hstep n' HltS) as Htmp.
            assert (Heq : n' + 1 = S n'). { lia. }
            rewrite Heq in Htmp.
            exact Htmp. }
          assert (Hlt2 : r n' <= 1). { lia. }
          lia. }
        assert (Hmono_j_all : forall j, j < S n' -> r j <> 2).
        { intros j Hj Hcontra.
          assert (Hjle : j <= n'). { lia. }
          assert (Hmono_weak : forall k, k < n' -> r (k + 1) >= r k).
          { intros k Hk. apply Hmono. lia. }
          assert (Hmono_j : r j <= r n').
          { exact (mono_le r j n' Hmono_weak Hjle). }
          lia. }
        exists (S n').
        now (repeat split; [lia | lia | exact Hrn | exact Hmono_j_all]).
  Qed.

  (** [phase_rank_2_is_alloc1]: [CtlAlloc] is the unique phase of rank [2]. *)
  Lemma phase_rank_2_is_alloc1 (p : ctl_phase) :
    phase_rank p = 2 -> p = CtlAlloc.
  Proof.
    intro H.
    destruct p; cbn in H; try discriminate; auto.
  Qed.

  (** [first_of]: a generic "first witness" fact. If [P] holds somewhere in
      [0, n], then there is a **least** [k <= n] with [P k] (no [P j] for
      [j < k]). Used to isolate the first [CtlIdle] of a trajectory so the
      phase-rank IVT runs on a segment with no [CtlIdle -> CtlGet] reset. *)
  Lemma first_of (P : nat -> Prop) (n : nat) :
    (exists k, k <= n /\ P k) ->
    exists k, k <= n /\ P k /\ (forall j, j < k -> ~ P j).
  Proof.
    intro H.
    induction n as [| n' IH].
    - destruct H as [k Hk].
      destruct k as [| k'].
      + exists 0.
        now (repeat split; [lia | exact (proj2 Hk) | intros j Hj; lia]).
      + exfalso.
        destruct Hk as [Hkle _].
        lia.
    - destruct H as [k Hk].
      destruct k as [| k'].
      + exists 0.
        now (repeat split; [lia | exact (proj2 Hk) | intros j Hj; lia]).
      + destruct Hk as [Hkle Hp].
        assert (Hk'le : k' <= n'). { lia. }
        destruct (classic (exists k, k <= n' /\ P k)) as [Hexists | Hnexists].
        * pose proof (IH Hexists) as HIH.
          destruct HIH as [k Hk].
          exists k.
          now (repeat split; [lia | exact (proj1 (proj2 Hk)) | exact (proj2 (proj2 Hk))]).
        * exists (S n').
          assert (HPsn' : P (S n')).
          {
            assert (Hnot : ~(S k' <= n')).
            {
              intro Hle.
              apply Hnexists.
              exists (S k').
              split; auto.
            }
            assert (Hk'Sn' : S k' = S n'). { lia. }
            rewrite <- Hk'Sn'.
            exact Hp.
          }
          assert (HnoP : forall j, j < S n' -> ~ P j).
          {
            intros j Hj Hcontra.
            assert (Hjle : j <= n'). { lia. }
            apply Hnexists.
            exists j.
            split; auto.
          }
          now (repeat split; [lia | exact HPsn' | exact HnoP]).
  Qed.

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
  Lemma reaches_alloc1 (s1 : t) (n : nat) :
    Inf.Ctrl.cu_ctl s1 = CtlGet ->
    Inf.Ctrl.cu_ctl (iter Inf.step n s1) = CtlIdle ->
    exists q, 0 < q /\ q <= n /\ Inf.Ctrl.cu_ctl (iter Inf.step q s1) = CtlAlloc /\
      (forall j, j < q -> Inf.Ctrl.cu_ctl (iter Inf.step j s1) <> CtlAlloc).
  Proof.
    intros Hctl Hidle.
    (* Isolate the first CtlIdle k <= n. *)
    set (P := fun j : nat => Inf.Ctrl.cu_ctl (iter Inf.step j s1) = CtlIdle).
    assert (Hexists_idle : exists k, k <= n /\ P k).
    { exists n. split; auto. }
    pose proof (first_of P n Hexists_idle) as Hfirst.
    destruct Hfirst as [k Hk].
    destruct Hk as [Hkle Hkrest].
    destruct Hkrest as [Hkidle Hkmin].
    set (r := fun j : nat => phase_rank (Inf.Ctrl.cu_ctl (iter Inf.step j s1))).
    assert (Hr0 : r 0 = 0).
    {
      unfold r.
      change (phase_rank (Inf.Ctrl.cu_ctl (iter Inf.step 0 s1)) = 0).
      change (iter Inf.step 0 s1) with s1.
      rewrite Hctl.
      cbn.
      reflexivity.
    }
    assert (Hrk : r k >= 2).
    {
      unfold r.
      change (phase_rank (Inf.Ctrl.cu_ctl (iter Inf.step k s1)) >= 2).
      assert (Hkidle' : Inf.Ctrl.cu_ctl (iter Inf.step k s1) = CtlIdle).
      { exact Hkidle. }
      rewrite Hkidle'.
      cbn.
      lia.
    }
    assert (Hstep : forall j, j < k -> r (j + 1) <= r j + 1).
    {
      intros j Hj.
      unfold r.
      assert (Hiter : iter Inf.step (j + 1) s1 = Inf.step (iter Inf.step j s1)).
      {
        assert (HjS : j + 1 = S j). { lia. }
        rewrite HjS.
        rewrite (iter_S _ Inf.step j s1).
        rewrite (iter_comm _ Inf.step j s1).
        reflexivity.
      }
      rewrite Hiter.
      exact (rank_step_bound (iter Inf.step j s1)).
    }
    assert (Hmono : forall j, j < k -> r (j + 1) >= r j).
    {
      intros j Hj.
      unfold r.
      assert (Hiter : iter Inf.step (j + 1) s1 = Inf.step (iter Inf.step j s1)).
      {
        assert (HjS : j + 1 = S j). { lia. }
        rewrite HjS.
        rewrite (iter_S _ Inf.step j s1).
        rewrite (iter_comm _ Inf.step j s1).
        reflexivity.
      }
      rewrite Hiter.
      assert (Hne_idle : Inf.Ctrl.cu_ctl (iter Inf.step j s1) <> CtlIdle).
      { exact (Hkmin j Hj). }
      exact (rank_step_mono (iter Inf.step j s1) Hne_idle).
    }
    pose proof (rank_ivt r k Hr0 Hrk Hstep Hmono) as Hir.
    destruct Hir as [q Hq].
    assert (Hq2 : r q = 2). { exact (proj1 (proj2 (proj2 Hq))). }
    unfold r in Hq2.
    cbn in Hq2.
    assert (Hqmin : forall j, j < q -> Inf.Ctrl.cu_ctl (iter Inf.step j s1) <> CtlAlloc).
    {
      intros j Hj Hcontra.
      assert (Hrj : r j <> 2). { exact (proj2 (proj2 (proj2 Hq)) j Hj). }
      apply Hrj.
      unfold r.
      rewrite Hcontra.
      cbn.
      reflexivity.
    }
    exists q.
    now (repeat split;
      [exact (proj1 Hq) | lia |
       exact (phase_rank_2_is_alloc1 (Inf.Ctrl.cu_ctl (iter Inf.step q s1)) Hq2) |
       exact Hqmin]).
  Qed.

  (** [step_to_alloc1_from_prepare]: [CtlAlloc] is entered **only** from
      [CtlPrepare] (the [CtlPrepare] arm of [cu_step] is the sole producer of
      [CtlAlloc]). Hence the step before a [CtlAlloc] **entry** (i.e. when
      the controller was **not** already in [CtlAlloc]) is [CtlPrepare]. *)
  Lemma step_to_alloc1_from_prepare (st : t) :
    Inf.Ctrl.cu_ctl (Inf.step st) = CtlAlloc ->
    Inf.Ctrl.cu_ctl st <> CtlAlloc ->
    Inf.Ctrl.cu_ctl st = CtlPrepare.
  Proof.
    intros Halloc1 Hne.
    unfold Inf.step, Inf.Core.step, Inf.Ctrl.cu_step in *.
    cbv zeta in *.
    destruct (Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive st)) eqn:Hctl_drive.
    - destruct (Inf.Ctrl.ctl_has_reducible_pair (Inf.Ctrl.cu_drive st)); simpl in Halloc1.
      + discriminate Halloc1.
      + assert (Hh : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive st) = CtlAlloc). { exact Halloc1. }
        rewrite Hctl_drive in Hh. discriminate Hh.
    - destruct (Inf.Ctrl.ctl_get_done (Inf.Ctrl.cu_drive st)); simpl in Halloc1.
      + discriminate Halloc1.
      + assert (Hh : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive st) = CtlAlloc). { exact Halloc1. }
        rewrite Hctl_drive in Hh. discriminate Hh.
    - destruct (Inf.Ctrl.ctl_prepare_done (Inf.Ctrl.cu_drive st)) eqn:Hdone.
      + simpl in Halloc1.
        rewrite <- (Inf.cu_drive_preserves_ctl st).
        exact Hctl_drive.
      + simpl in Halloc1.
        assert (Hh : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive st) = CtlAlloc). { exact Halloc1. }
        rewrite Hctl_drive in Hh. discriminate Hh.
    - destruct (Inf.Ctrl.ctl_alloc_done (Inf.Ctrl.cu_drive st)); simpl in Halloc1.
      + discriminate Halloc1.
      + assert (Hctl_st : Inf.Ctrl.cu_ctl st = CtlAlloc).
        { rewrite <- (Inf.cu_drive_preserves_ctl st). exact Hctl_drive. }
        exfalso. apply Hne. exact Hctl_st.
    - destruct (Inf.Ctrl.ctl_reduce_done (Inf.Ctrl.cu_drive st)); simpl in Halloc1.
      + discriminate Halloc1.
      + assert (Hh : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive st) = CtlAlloc). { exact Halloc1. }
        rewrite Hctl_drive in Hh. discriminate Hh.
    - destruct (Inf.Ctrl.ctl_apply_done (Inf.Ctrl.cu_drive st)); simpl in Halloc1.
      + discriminate Halloc1.
      + assert (Hh : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive st) = CtlAlloc). { exact Halloc1. }
        rewrite Hctl_drive in Hh. discriminate Hh.
    - destruct (Inf.Ctrl.ctl_free1_done (Inf.Ctrl.cu_drive st)); simpl in Halloc1.
      + discriminate Halloc1.
      + assert (Hh : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive st) = CtlAlloc). { exact Halloc1. }
        rewrite Hctl_drive in Hh. discriminate Hh.
    - destruct (Inf.Ctrl.ctl_free2_done (Inf.Ctrl.cu_drive st)); simpl in Halloc1.
      + discriminate Halloc1.
      + assert (Hh : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive st) = CtlAlloc). { exact Halloc1. }
        rewrite Hctl_drive in Hh. discriminate Hh.
    - simpl in Halloc1. discriminate Halloc1.
  Qed.

  (**************************************************************************)
  (** ** Loader.out stickiness through the composite step *)

  (** [loader_out_sticky_through_step]: the loader's [out] window, once
      populated, stays populated after one composite [step]. In every phase
      except [CtlPrepare] the loader part-state is carried unchanged; in
      [CtlPrepare] it is advanced by [Loader.step], and [Loader.out_sticky]
      preserves the populated window. *)
  Lemma loader_out_sticky_through_step (st : t) :
    Loader.out (Inf.Ctrl.cu_load st) <> None ->
    Loader.out (Inf.Ctrl.cu_load (Inf.step st)) <> None.
  Proof.
    intro Hout.
    assert (H1 : Inf.Ctrl.cu_load (Inf.step st) = Inf.Ctrl.cu_load (Inf.Ctrl.cu_drive st)).
    {
      unfold Inf.step, Inf.Core.step, Inf.Ctrl.cu_step.
      cbv zeta.
      destruct (Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive st)); cbn.
      - destruct (Inf.Ctrl.ctl_has_reducible_pair (Inf.Ctrl.cu_drive st)); cbn.
        + repeat (rewrite let_pair_eq). cbn. reflexivity.
        + reflexivity.
      - destruct (Inf.Ctrl.ctl_get_done (Inf.Ctrl.cu_drive st)); cbn.
        + repeat (rewrite let_pair_eq). cbn. reflexivity.
        + reflexivity.
      - destruct (Inf.Ctrl.ctl_prepare_done (Inf.Ctrl.cu_drive st)); cbn.
        + repeat (rewrite let_pair_eq). cbn. reflexivity.
        + reflexivity.
      - destruct (Inf.Ctrl.ctl_alloc_done (Inf.Ctrl.cu_drive st)); cbn.
        + repeat (rewrite let_pair_eq). cbn. reflexivity.
        + reflexivity.
      - destruct (Inf.Ctrl.ctl_reduce_done (Inf.Ctrl.cu_drive st)); cbn.
        + repeat (rewrite let_pair_eq). cbn. reflexivity.
        + reflexivity.
      - destruct (Inf.Ctrl.ctl_apply_done (Inf.Ctrl.cu_drive st)); cbn.
        + repeat (rewrite let_pair_eq). cbn. reflexivity.
        + reflexivity.
      - destruct (Inf.Ctrl.ctl_free1_done (Inf.Ctrl.cu_drive st)); cbn.
        + repeat (rewrite let_pair_eq). cbn. reflexivity.
        + reflexivity.
      - destruct (Inf.Ctrl.ctl_free2_done (Inf.Ctrl.cu_drive st)); cbn.
        + repeat (rewrite let_pair_eq). cbn. reflexivity.
        + reflexivity.
      - repeat (rewrite let_pair_eq). cbn. reflexivity.
    }
    rewrite H1.
    destruct (Inf.Ctrl.cu_ctl st) eqn:Hctl.
    - (* CtlIdle: cu_drive is a no-op, cu_load preserved. *)
      assert (Heq : Inf.Ctrl.cu_load (Inf.Ctrl.cu_drive st) = Inf.Ctrl.cu_load st).
      { unfold Inf.Ctrl.cu_drive. cbn. rewrite Hctl. cbn.
        destruct (Inf.Ctrl.cu_proto st); cbn.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity. }
      rewrite Heq. exact Hout.
    - (* CtlGet: cu_load carried. *)
      assert (Heq : Inf.Ctrl.cu_load (Inf.Ctrl.cu_drive st) = Inf.Ctrl.cu_load st).
      { unfold Inf.Ctrl.cu_drive. cbn. rewrite Hctl. cbn.
        destruct (Inf.Ctrl.cu_proto st); cbn.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity. }
      rewrite Heq. exact Hout.
    - (* CtlPrepare: the loader is stepped (PLNone) or carried (others). *)
      destruct (Inf.Ctrl.cu_proto st) eqn:Hproto.
      + (* PLNone: cu_load (cu_drive st) = Loader.step (cu_load st). *)
        assert (Heq : Inf.Ctrl.cu_load (Inf.Ctrl.cu_drive st) = Loader.step (Inf.Ctrl.cu_load st)).
        { unfold Inf.Ctrl.cu_drive. cbn. rewrite Hctl. cbn.
          rewrite Hproto. cbn.
          repeat (rewrite let_pair_eq). cbn. reflexivity. }
        rewrite Heq.
        exact (Loader.out_sticky (Inf.Ctrl.cu_load st) Hout).
      + (* PLGet: cu_load carried. *)
        assert (Heq : Inf.Ctrl.cu_load (Inf.Ctrl.cu_drive st) = Inf.Ctrl.cu_load st).
        { unfold Inf.Ctrl.cu_drive. cbn. rewrite Hctl. cbn.
          rewrite Hproto. cbn. reflexivity. }
        rewrite Heq. exact Hout.
      + (* PLAlloc: cu_load carried. *)
        assert (Heq : Inf.Ctrl.cu_load (Inf.Ctrl.cu_drive st) = Inf.Ctrl.cu_load st).
        { unfold Inf.Ctrl.cu_drive. cbn. rewrite Hctl. cbn.
          rewrite Hproto. cbn. reflexivity. }
        rewrite Heq. exact Hout.
      + (* PLFree: cu_load carried. *)
        assert (Heq : Inf.Ctrl.cu_load (Inf.Ctrl.cu_drive st) = Inf.Ctrl.cu_load st).
        { unfold Inf.Ctrl.cu_drive. cbn. rewrite Hctl. cbn.
          rewrite Hproto. cbn. reflexivity. }
        rewrite Heq. exact Hout.
      + (* PLSave: cu_load carried. *)
        assert (Heq : Inf.Ctrl.cu_load (Inf.Ctrl.cu_drive st) = Inf.Ctrl.cu_load st).
        { unfold Inf.Ctrl.cu_drive. cbn. rewrite Hctl. cbn.
          rewrite Hproto. cbn. reflexivity. }
        rewrite Heq. exact Hout.
    - (* CtlAlloc: cu_load carried. *)
      assert (Heq : Inf.Ctrl.cu_load (Inf.Ctrl.cu_drive st) = Inf.Ctrl.cu_load st).
      { unfold Inf.Ctrl.cu_drive. cbn. rewrite Hctl. cbn.
        destruct (Inf.Ctrl.cu_proto st); cbn.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity. }
      rewrite Heq. exact Hout.
    - (* CtlReduce: cu_load carried. *)
      assert (Heq : Inf.Ctrl.cu_load (Inf.Ctrl.cu_drive st) = Inf.Ctrl.cu_load st).
      { unfold Inf.Ctrl.cu_drive. cbn. rewrite Hctl. cbn.
        destruct (Inf.Ctrl.cu_proto st); cbn.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity. }
      rewrite Heq. exact Hout.
    - (* CtlApply: cu_load carried. *)
      assert (Heq : Inf.Ctrl.cu_load (Inf.Ctrl.cu_drive st) = Inf.Ctrl.cu_load st).
      { unfold Inf.Ctrl.cu_drive. cbn. rewrite Hctl. cbn.
        destruct (Inf.Ctrl.cu_proto st); cbn.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity. }
      rewrite Heq. exact Hout.
    - (* CtlFree1: cu_load carried. *)
      assert (Heq : Inf.Ctrl.cu_load (Inf.Ctrl.cu_drive st) = Inf.Ctrl.cu_load st).
      { unfold Inf.Ctrl.cu_drive. cbn. rewrite Hctl. cbn.
        destruct (Inf.Ctrl.cu_proto st); cbn.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity. }
      rewrite Heq. exact Hout.
    - (* CtlFree2: cu_load carried. *)
      assert (Heq : Inf.Ctrl.cu_load (Inf.Ctrl.cu_drive st) = Inf.Ctrl.cu_load st).
      { unfold Inf.Ctrl.cu_drive. cbn. rewrite Hctl. cbn.
        destruct (Inf.Ctrl.cu_proto st); cbn.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity. }
      rewrite Heq. exact Hout.
    - (* CtlSave: cu_load carried. *)
      assert (Heq : Inf.Ctrl.cu_load (Inf.Ctrl.cu_drive st) = Inf.Ctrl.cu_load st).
      { unfold Inf.Ctrl.cu_drive. cbn. rewrite Hctl. cbn.
        destruct (Inf.Ctrl.cu_proto st); cbn.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity.
        - repeat (rewrite let_pair_eq). cbn. reflexivity. }
      rewrite Heq. exact Hout.
  Qed.

  (** [iter_sticky]: a predicate preserved by [f] is preserved by [iter f n]. *)
  Lemma iter_sticky (f : t -> t) (P : t -> Prop) (a : t) (n : nat) :
    P a -> (forall x, P x -> P (f x)) -> P (iter f n a).
  Proof.
    intros HP Hstep.
    induction n as [| n' IH].
    - cbn. exact HP.
    - cbn.
      rewrite (iter_comm _ f n' a).
      apply (Hstep (iter f n' a)).
      exact IH.
  Qed.

  (** [loader_out_sticky_iter]: the loader's [out] window, once populated at
      step [q], stays populated at every later step [n >= q]. *)
  Lemma loader_out_sticky_iter (s1 : t) (q n : nat) :
    q <= n ->
    Loader.out (Inf.Ctrl.cu_load (iter Inf.step q s1)) <> None ->
    Loader.out (Inf.Ctrl.cu_load (iter Inf.step n s1)) <> None.
  Proof.
    intros Hle Hout.
    assert (Hiter : iter Inf.step n s1 = iter Inf.step (n - q) (iter Inf.step q s1)).
    { assert (iter_add : forall (A : Type) (f : A -> A) (m n' : nat) (a : A), iter f (m + n') a = iter f n' (iter f m a)).
      { intros A f m n' a. revert a. induction m; intros a; cbn; auto. }
      assert (Hn : n = q + (n - q)). { lia. }
      rewrite Hn at 1.
      rewrite (iter_add _ Inf.step q (n - q) s1).
      reflexivity. }
    rewrite Hiter.
    apply (iter_sticky Inf.step (fun x => Loader.out (Inf.Ctrl.cu_load x) <> None) (iter Inf.step q s1) (n - q)).
    - exact Hout.
    - intros x Hx. exact (loader_out_sticky_through_step x Hx).
  Qed.

  (** [reduction_terminal_loader_populated]: the terminal of a completed
      reduction from [CtlGet] has a **populated** loader [out] window. The
      reduction passes through [CtlAlloc] ([reaches_alloc1]); at the
      [CtlPrepare -> CtlAlloc] transition the loader's [out] is populated
      ([alloc1_entry_alloc_size], since [alloc_size = 1] iff [out = Some _]);
      and the populated window is sticky through every later step
      ([loader_out_sticky_iter]). *)
  Lemma reduction_terminal_loader_populated (s1 : t) (n : nat) :
    Inf.Ctrl.cu_ctl s1 = CtlGet ->
    completed_reduction s1 (iter Inf.step n s1) ->
    Loader.out (Inf.Ctrl.cu_load (iter Inf.step n s1)) <> None.
  Proof.
    intros Hctl Hcomp.
    assert (Hctl_end : Inf.Ctrl.cu_ctl (iter Inf.step n s1) = CtlIdle).
    { unfold completed_reduction, Inf.Core.completed_reduction in Hcomp. exact (proj1 Hcomp). }
    pose proof (reaches_alloc1 s1 n Hctl Hctl_end) as Hra.
    destruct Hra as [q Hq].
    destruct Hq as [Hqpos Hqrest].
    destruct Hqrest as [Hqle Hqrest2].
    destruct Hqrest2 as [Hqalloc1 Hqmin].
    (* At the CtlAlloc entry q, the previous step is CtlPrepare. *)
    assert (Hiter_q : iter Inf.step q s1 = Inf.step (iter Inf.step (q - 1) s1)).
    { assert (HqS : q = S (q - 1)). { lia. }
      rewrite HqS at 1.
      transitivity (iter Inf.step (q - 1) (Inf.step s1)).
      - exact (Inf.iter_S _ Inf.step (q - 1) s1).
      - exact (Inf.iter_comm _ Inf.step (q - 1) s1). }
    (* Minimality of q gives the previous step is not CtlAlloc. *)
    assert (Hqminus1_lt_q : q - 1 < q). { lia. }
    assert (Hne_alloc1 : Inf.Ctrl.cu_ctl (iter Inf.step (q - 1) s1) <> CtlAlloc).
    { exact (Hqmin (q - 1) Hqminus1_lt_q). }
    (* The CtlAlloc fact in "step form" for step_to_alloc1_from_prepare. *)
    assert (Hqalloc1_step : Inf.Ctrl.cu_ctl (Inf.step (iter Inf.step (q - 1) s1)) = CtlAlloc).
    { rewrite <- Hiter_q. exact Hqalloc1. }
    assert (Hprep : Inf.Ctrl.cu_ctl (iter Inf.step (q - 1) s1) = CtlPrepare).
    { exact (step_to_alloc1_from_prepare (iter Inf.step (q - 1) s1) Hqalloc1_step Hne_alloc1). }
    (* At the CtlAlloc entry, alloc_size = 1, i.e. Loader.out = Some _. *)
    pose proof (Inf.alloc1_entry_alloc_size s1 q Hqpos Hprep Hqalloc1) as Hasz.
    unfold Inf.Ctrl.alloc_size.
    cbn in Hasz.
    destruct (Loader.out (Inf.Ctrl.cu_load (iter Inf.step q s1))) eqn:Houtq.
    + (* out = Some _: the goal is out (iter step n s1) <> None by stickiness. *)
      apply (loader_out_sticky_iter s1 q n Hqle).
      intro Heq.
      rewrite Houtq in Heq.
      inversion Heq.
    + (* out = None: alloc_size = 0, contradicting Hasz (= 1). *)
      unfold Inf.Ctrl.alloc_size in Hasz.
      rewrite Houtq in Hasz.
      cbn in Hasz.
      discriminate Hasz.
  Qed.

  (**************************************************************************)
  (** ** unit_progress_CtlIdle (10th per-phase lemma) *)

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
  Lemma unit_progress_CtlIdle (s : t) :
    well_configured s ->
    Inf.Ctrl.cu_ctl s = CtlIdle ->
    has_reducible_pair s ->
    exists n, n <= global_cycle_bound s /\
              completed_reduction s (iter Inf.step n s).
  Proof.
    intros Hwc Hctl Hred.
    assert (Hwc_orig : well_configured s). { exact Hwc. }
    unfold well_configured, Inf.Core.well_configured in Hwc.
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
    pose proof (step_idle_to_get s Hctl Hred) as Htrans.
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
    assert (Hwc_s1 : well_configured s1).
    { wc_reestablish s1 Hctl_s1. all: wc_close s1 Hstor_s1 Hload_s1 Hred_s1 Hproc_s1 Halloc_s1 Hinit_eq. }
    (* has_reducible_pair s1: the storage is preserved, and
       ctl_has_reducible_pair is a function of the storage alone. *)
    assert (Hred_s1' : has_reducible_pair s1).
    {
      unfold has_reducible_pair, Inf.Core.has_reducible_pair.
      unfold has_reducible_pair, Inf.Core.has_reducible_pair in Hred.
      assert (Hhrp_eq : Inf.Ctrl.ctl_has_reducible_pair s1 = Inf.Ctrl.ctl_has_reducible_pair s).
      {
        unfold Inf.Ctrl.ctl_has_reducible_pair, s1.
        cbn.
        rewrite Hstor_s1.
        reflexivity.
      }
      rewrite Hhrp_eq.
      exact Hred.
    }
    (* Downstream: the CtlGet -> ... -> CtlIdle pipeline (one cycle of slack). *)
    pose proof (unit_progress_CtlGet s1 Hwc_s1 Hred_s1' Hctl_s1) as Hpipe.
    destruct Hpipe as [n Hrest].
    destruct Hrest as [Hn Hcomp].
    (* global_cycle_bound s1 = global_cycle_bound s (the 5 bound-relevant parts
       are preserved by the CtlIdle -> CtlGet step). *)
    assert (Hgcb : global_cycle_bound s1 = global_cycle_bound s).
    {
      unfold global_cycle_bound, Inf.Core.global_cycle_bound, s1.
      cbn.
      rewrite Hstor_s1.
      rewrite Hload_s1.
      rewrite Halloc_s1.
      rewrite Hred_s1.
      rewrite Hproc_s1.
      reflexivity.
    }
    exists (1 + n).
    split.
    - (* 1 + n <= global_cycle_bound s. *)
      rewrite Hgcb in Hn.
      lia.
    - (* completed_reduction s (iter step (1+n) s). *)
      assert (Hiter : iter Inf.step (1 + n) s = iter Inf.step n s1).
      { cbn.
        change (Inf.step s) with s1.
        reflexivity. }
      unfold completed_reduction, Inf.Core.completed_reduction.
      split.
      + (* cu_ctl (iter step (1+n) s) = CtlIdle. *)
        rewrite Hiter.
        unfold completed_reduction, Inf.Core.completed_reduction in Hcomp.
        exact (proj1 Hcomp).
      + (* s <> iter step (1+n) s: the loader distinguishes the two CtlIdle
           endpoints (out = None at the entry, populated at the terminal). *)
        intro Heq.
        assert (Hout_term : Loader.out (Inf.Ctrl.cu_load (iter Inf.step (1 + n) s)) <> None).
        {
          rewrite Hiter.
          pose proof (reduction_terminal_loader_populated s1 n Hctl_s1 Hcomp) as Hpop.
          exact Hpop.
        }
        (* From Heq, cu_load s = cu_load (iter step (1+n) s), so out agrees. *)
        assert (Hload_eq : Inf.Ctrl.cu_load s = Inf.Ctrl.cu_load (iter Inf.step (1 + n) s)).
        { rewrite <- Heq. reflexivity. }
        assert (Hout_same : Loader.out (Inf.Ctrl.cu_load s) = Loader.out (Inf.Ctrl.cu_load (iter Inf.step (1 + n) s))).
        { rewrite Hload_eq. reflexivity. }
        rewrite Hloadout in Hout_same.
        change (None = Loader.out (Inf.Ctrl.cu_load (iter Inf.step (1 + n) s))) in Hout_same.
        exact (Hout_term (eq_sym Hout_same)).
  Qed.

  (**************************************************************************)
  (** ** [unit_progress] (10-case assembly) *)

  (** [unit_progress]: from a well-configured state with a reducible pair,
      one completed reduction lands within [global_cycle_bound s]. The proof
      splits on the current phase and dispatches to the per-phase lemma.
      The [CtlGet] case carries one cycle of slack ([n + 1 <= gcb]), which
      is weakened to [n <= gcb] via [lia]. The [CtlIdle] case prepends the
      single [CtlIdle -> CtlGet] step to the [CtlGet] progress. *)
  Lemma unit_progress (s : t) :
    well_configured s ->
    has_reducible_pair s ->
    exists n, n <= global_cycle_bound s /\
              completed_reduction s (iter Inf.step n s).
  Proof.
    intros Hwc Hred.
    destruct (Inf.Ctrl.cu_ctl s) eqn:Hctl.
    - (* CtlIdle *)
      exact (unit_progress_CtlIdle s Hwc Hctl Hred).
    - (* CtlGet: n + 1 <= gcb implies n <= gcb. *)
      pose proof (unit_progress_CtlGet s Hwc Hred Hctl) as Hres.
      destruct Hres as [n Hrest].
      destruct Hrest as [Hn Hcomp].
      exists n.
      split.
      + lia.
      + exact Hcomp.
    - (* CtlPrepare *)
      exact (unit_progress_CtlPrepare s Hwc Hctl).
    - (* CtlAlloc *)
      exact (unit_progress_CtlAlloc s Hwc Hctl).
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

End MakeComputeUnit.
