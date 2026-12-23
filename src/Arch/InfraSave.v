(**
 * InfraSave — the SAVE + eval-concern sub-functor of the Organization phase
 * (issue #92).
 *
 * Extracted from [Infra] (which is rewritten as a thin composition in S18):
 * concern **C5 (SAVE + eval)** — the save-protocol trajectory ([save_traj]),
 * the per-phase [step_*_eval] lemmas (the [CtlAlloc] / [CtlFree1] / [CtlFree2]
 * / [CtlSave] branches of [Ctrl.cu_step], isolated so the bridge proofs can
 * [rewrite] with them robustly), and the held-request in-flight-window lemma
 * ([in_flight_open_until_handling]).
 *
 * **Why a separate module.** [MakeInfraSave] re-establishes the *identical*
 * local aliases from its *own* [Core.MakeCore] instantiation, so the C5
 * lemmas move here **verbatim** (their statements and proof bodies are
 * unchanged): the aliases are definitionally equal to [Infra]'s (same
 * [MakeCore] functor, same parameters). It is a self-contained functor over
 * the part Sigs (the same parameters as [MakeInfra]) and depends only on
 * [Core] — a node in the Organization-phase dependency graph.
 *
 * **[traj_alloc_shape] moved to [InfraAlloc] (C4 home).** The alloc-trajectory
 * shape lemma ([traj_alloc_shape]) is a C4 (alloc) lemma, not a C5 lemma: it
 * references the C4 alloc-protocol trajectory and its laws ([alloc_traj],
 * [pa_aux], [alloc_traj_from_checkready], [pa_pq_no_done_before_impl_initial_aux],
 * [PA_PQ_S]). It was originally proved here (instantiating [MakeInfraAlloc] as
 * the [IA] module) but has been moved to [InfraAlloc.v], where it is stated
 * over [InfraAlloc]'s own local aliases (unqualified). Its sole consumer is
 * the C6 bridge [alloc1_endpoint_alloc_state] (in [InfraBridge]), which
 * references it via its own [IA] module alias.
 *
 * **No [InfraCore] dependency.** The C5 lemmas do not use the shared
 * iteration helpers ([iter_S] / [iter_comm] / [iter_add]) or the C1 basic
 * props ([step_ctl] / [cu_drive_preserves_consistent] /
 * [proto_consistent_preserved]) as top-level references: the [iter_S] /
 * [iter_comm] occurrences in [in_flight_open_until_handling] are *local*
 * [assert] blocks (self-contained, re-proven in place), not references to the
 * [InfraCore] lemmas. So no [InfraCore] instantiation ([IC] module) is needed.
 *
 * **Temporary duplication.** This subtask is *additive*: the C5 content
 * still lives in [Infra] until S18 deletes it. The two copies are in distinct
 * modules (no name collision) and the build stays green throughout.
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Logic.Classical_Prop.
Require Import LamaGraph.Basics.
Require Import ClockDomain.
Require Import Util.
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

Open Scope nat_scope.
Open Scope bool_scope.

 Module MakeInfraSave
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
     (agent_size : AgentSizeSig) (agent_tag : AgentTag agent_size)
     (Core : Core.CoreSig clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
       ap_mem_cfg ApMem Stor
       loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr Processor
       agent_size agent_tag).

   (** [Core] is the **shared** core (issue #92 S18): the controller FSM alias
       ([Ctrl]), the opaque composite state ([t]), the initial state ([init]),
       the per-cycle transition ([step]), the status window ([status]), the
       auxiliary predicates ([has_reducible_pair], [completed_reduction]), the
       global bound ([global_cycle_bound]), the representation invariant
       ([rep_inv]), and the phase-aware entry condition ([well_configured]).
       It is **threaded as a [CoreSig] parameter** (the same [Core.MakeCore]
       instance as [Infra]'s local aliases, passed in by [Infra]), so this
       sub-functor's [Ctrl] / [t] / [step] references are the *same* module
       instance as [Infra]'s — the re-export [rewrite]s in [MakeComputeUnit]
       match syntactically. The local aliases below re-establish the same
       names from the parameter. *)

   Module Ctrl := Core.Ctrl.

   Definition t := Core.t.
   Definition init : t := Core.init.
   Definition step (s : t) : t := Core.step s.
   Definition status (s : t) : cu_status := Core.status s.
   Definition has_reducible_pair (s : t) : Prop := Core.has_reducible_pair s.
   Definition completed_reduction (s s' : t) : Prop := Core.completed_reduction s s'.
   Definition global_cycle_bound (s : t) : nat := Core.global_cycle_bound s.
   Definition rep_inv (s : t) (N : Net ctx.A) : Prop := Core.rep_inv s N.
   Definition well_configured (s : t) : Prop := Core.well_configured s.


   (** [save_traj sst0 stor0 n] is the **save-protocol trajectory**: the
       joint state + live storage after [n] iterations of one [PS.pstep] +
       one [PS.Rp.step], starting from the entry joint state [sst0] and entry
       storage [stor0]. This is the **generalized** [PS.PQ] trajectory:
       unlike [PS.PQ] (which starts in [PS.Request] at [c = 0]), [save_traj]
       starts in **any** phase (the entry phase of the composite machine's
       save protocol), so it models the composite trajectory from an
       arbitrary entry state. The storage is threaded by [PS.Rp.step]
       (= [Stor.step _ None _], the save port driven, the get port held
       idle), the same step the composite drive applies to the storage in
       [CtlSave]. *)
   Fixpoint save_traj (sst0 : Ctrl.PS.state) (stor0 : Stor.t) (n : nat)
     : Ctrl.PS.state * Stor.t :=
     match n with
     | 0 => (sst0, stor0)
     | S n' =>
         let (sst, stor) := save_traj sst0 stor0 n' in
         let (sst', resp_in) := Ctrl.PS.pstep sst stor in
         (sst', Ctrl.PS.Rp.step stor resp_in)
     end.

    (** [step_alloc_eval]: in [CtlAlloc], [step st] (= [Ctrl.cu_step st]) is
        the [CtlReduce] state (the protocol-local state reset to [PLNone]) if
        the alloc protocol is done ([ctl_alloc_done], i.e. the alloc requester
        aux is [AllocDone]), else the driven state. This is the [CtlAlloc]
        branch of [Ctrl.cu_step], isolated as a lemma so the bridge proof can
        [rewrite] with it robustly (the [step]/[cu_step] unfolding + let-zeta
        in the bridge goal is fragile). *)
    Lemma step_alloc_eval (st : t) :
      Ctrl.cu_ctl (Ctrl.cu_drive st) = CtlAlloc ->
      step st =
        if Ctrl.ctl_alloc_done (Ctrl.cu_drive st)
        then Ctrl.mkCuState CtlReduce Ctrl.PLNone
             (Ctrl.cu_alloc (Ctrl.cu_drive st)) (Ctrl.cu_stor (Ctrl.cu_drive st))
             (Ctrl.cu_load (Ctrl.cu_drive st)) (Ctrl.cu_red (Ctrl.cu_drive st))
             (Ctrl.cu_proc (Ctrl.cu_drive st))
        else Ctrl.cu_drive st.
    Proof.
      intro Hph.
      unfold step, Core.step.
      unfold Ctrl.cu_step.
      cbv zeta.
      rewrite Hph.
      cbn.
      reflexivity.
    Qed.

   (** [step_free1_eval]: in [CtlFree1], [step st] (= [Ctrl.cu_step st]) is
       the [CtlFree2] state (the joint state carried) if the first free
       protocol is done, else the driven state. This is the [CtlFree1]
       branch of [Ctrl.cu_step], isolated as a lemma so the bridge proof can
       [rewrite] with it robustly (the [step]/[cu_step] unfolding + let-zeta
       in the bridge goal is fragile). *)
   Lemma step_free1_eval (st : t) :
     Ctrl.cu_ctl (Ctrl.cu_drive st) = CtlFree1 ->
     step st =
       if Ctrl.ctl_free1_done (Ctrl.cu_drive st)
       then Ctrl.mkCuState CtlFree2 (Ctrl.cu_proto (Ctrl.cu_drive st))
            (Ctrl.cu_alloc (Ctrl.cu_drive st)) (Ctrl.cu_stor (Ctrl.cu_drive st))
            (Ctrl.cu_load (Ctrl.cu_drive st)) (Ctrl.cu_red (Ctrl.cu_drive st))
            (Ctrl.cu_proc (Ctrl.cu_drive st))
       else Ctrl.cu_drive st.
   Proof.
     intro Hph.
     unfold step, Core.step.
     unfold Ctrl.cu_step.
     cbv zeta.
     rewrite Hph.
     cbn.
     reflexivity.
   Qed.

   (** [step_free2_eval]: in [CtlFree2], [step st] (= [Ctrl.cu_step st]) is
       the [CtlSave] state (the save protocol freshly initialized) if the
       second free protocol is done, else the driven state. This is the
       [CtlFree2] branch of [Ctrl.cu_step], isolated as a lemma so the
       bridge proof can [rewrite] with it robustly (the [step]/[cu_step]
       unfolding + let-zeta in the bridge goal is fragile). *)
   Lemma step_free2_eval (st : t) :
     Ctrl.cu_ctl (Ctrl.cu_drive st) = CtlFree2 ->
     step st =
       if Ctrl.ctl_free2_done (Ctrl.cu_drive st)
       then Ctrl.mkCuState CtlSave
            (Ctrl.PLSave (Ctrl.init_save_proto (Ctrl.cu_drive st)))
            (Ctrl.cu_alloc (Ctrl.cu_drive st)) (Ctrl.cu_stor (Ctrl.cu_drive st))
            (Ctrl.cu_load (Ctrl.cu_drive st)) (Ctrl.cu_red (Ctrl.cu_drive st))
            (Ctrl.cu_proc (Ctrl.cu_drive st))
       else Ctrl.cu_drive st.
   Proof.
     intro Hph.
     unfold step, Core.step.
     unfold Ctrl.cu_step.
     cbv zeta.
     rewrite Hph.
     cbn.
     reflexivity.
   Qed.

   (** [step_save_eval]: in [CtlSave], [step st] (= [Ctrl.cu_step st]) is
       **always** the [CtlIdle] state (the save transaction completes
       unconditionally — the [CtlSave → CtlIdle] transition has no completion
       predicate), so the controller never stays in [CtlSave] for a full
       step. This is the [CtlSave] branch of [Ctrl.cu_step], isolated as a
       lemma so the bridge proof can [rewrite] with it robustly (the
       [step]/[cu_step] unfolding + let-zeta in the bridge goal is fragile). *)
   Lemma step_save_eval (st : t) :
     Ctrl.cu_ctl (Ctrl.cu_drive st) = CtlSave ->
     step st =
       Ctrl.mkCuState CtlIdle Ctrl.PLNone
         (Ctrl.cu_alloc (Ctrl.cu_drive st)) (Ctrl.cu_stor (Ctrl.cu_drive st))
         (Ctrl.cu_load (Ctrl.cu_drive st)) (Ctrl.cu_red (Ctrl.cu_drive st))
         (Ctrl.cu_proc (Ctrl.cu_drive st)).
   Proof.
     intro Hph.
     unfold step, Core.step.
     unfold Ctrl.cu_step.
     cbv zeta.
     rewrite Hph.
     cbn.
     reflexivity.
   Qed.

   (** [in_flight_open_until_handling]: along the held-request [f]-trajectory
       from a quiescent [A0] (where [f s = Alloc.step s (Some 1) None]), the
       alloc in-flight window is [true] at the **handling cycle** [iter f (m-1)
       A0] — the first cycle at which the response becomes observable.
       **Why it holds.** The window opens on the first [Some 1] step
       ([in_flight_alloc_consistent], 2nd conjunct: quiescent + request =>
       in-flight) and stays open while the response is not yet observable
       ([in_flight_alloc_held], G5). Since [m-1] is the first observable
       cycle (the response is observable at [iter f (m-1) A0] but not at any
       earlier [iter f j A0]) and [m-1 >= 1] (the [2 <= m] premise: the
       response is not observable at the quiescent entry [A0]), the window is
       still open there (it clears one step *after* the response is produced,
       by the 3rd conjunct). *)
   Lemma in_flight_open_until_handling (A0 : Alloc.t) (m : nat) :
     Alloc.in_flight_alloc A0 = false ->
     2 <= m ->
     Alloc.alloc_out (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) (m - 1) A0) (Some 1) None <> None ->
     (forall j, j < m - 1 -> Alloc.alloc_out (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) j A0) (Some 1) None = None) ->
     Alloc.in_flight_alloc (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) (m - 1) A0) = true.
   Proof.
     set (f := fun s' : Alloc.t => Alloc.step s' (Some 1) None).
     change (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) (m - 1) A0) with (iter f (m - 1) A0) in *.
     intros Hq Hmpos Hobs Hnotobs.
     (* The window is open at every cycle [1..r] whenever the response is not
        observable at any cycle [< r] (it opens at cycle 1 and is held open by
        G5 until the response appears; at [r] itself it is still open). *)
     assert (Hopen : forall r,
              (forall j, j < r -> Alloc.alloc_out (iter f j A0) (Some 1) None = None) ->
              forall j, 1 <= j -> j <= r -> Alloc.in_flight_alloc (iter f j A0) = true).
     { intros r Hnot j Hj1 Hjr.
       (* Local iter laws (the global ones are defined later in the file). *)
       assert (iter_S : forall (A : Type) (g : A -> A) (n : nat) (a : A),
                iter g (S n) a = iter g n (g a)).
       { intros. reflexivity. }
       assert (iter_comm : forall (A : Type) (g : A -> A) (k : nat) (a : A),
                iter g k (g a) = g (iter g k a)).
       { intros A g k a. revert a. induction k; intros a; cbn; auto. }
       induction j as [| j' IHj]; intros.
       - (* j = 0: contradicts Hj1 : 1 <= 0. *)
         exfalso. lia.
       - (* j = S j'. *)
         destruct j' as [| j''].
         + (* j = 1: the window opens on the first Some-1 step (2nd conjunct). *)
           refine (proj1 (proj2 (Alloc.in_flight_alloc_consistent) A0 (Some 1) None) Hq _).
           cbn. intros. discriminate.
         + (* j = S (S j''): held open by G5 (in-flight + response not yet
              observable at the predecessor). Bridge the nested iter to the
              single-step form G5 expects. *)
           rewrite (iter_S _ f (S j'') A0).
           rewrite (iter_comm _ f (S j'') A0).
           apply (Alloc.in_flight_alloc_held (iter f (S j'') A0) 1).
           apply IHj. lia. lia.
           apply Hnot. lia. }
     (* m >= 2, so m - 1 >= 1. Apply Hopen at r = m - 1, j = m - 1 (the first
        observable cycle). *)
     apply (Hopen (m - 1) Hnotobs (m - 1)).
     - lia.
     - lia.
   Qed.

End MakeInfraSave.
