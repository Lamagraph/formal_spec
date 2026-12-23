(**
 * InfraSave — the SAVE + eval-concern sub-functor of the Organization phase
 * (issue #92).
 *
 * Extracted from [Infra] (which is rewritten as a thin composition in S18):
 * concern **C5 (SAVE + eval)** — the save-protocol trajectory ([save_traj]),
 * the per-phase [step_*_eval] lemmas (the [CtlAlloc] / [CtlFree1] / [CtlFree2]
 * / [CtlSave] branches of [Ctrl.cu_step], isolated so the bridge proofs can
 * [rewrite] with them robustly), the held-request in-flight-window lemma
 * ([in_flight_open_until_handling]), and the alloc-trajectory shape lemma
 * ([traj_alloc_shape]).
 *
 * **Why a separate module.** [MakeInfraSave] re-establishes the *identical*
 * local aliases from its *own* [Core.MakeCore] instantiation, so the C5
 * lemmas move here **verbatim** (their statements and proof bodies are
 * unchanged): the aliases are definitionally equal to [Infra]'s (same
 * [MakeCore] functor, same parameters). It is a self-contained functor over
 * the part Sigs (the same parameters as [MakeInfra]) and depends on [Core]
 * and, for the cross-concern references below, on [InfraAlloc] — a node in
 * the Organization-phase dependency graph.
 *
 * **Cross-concern dependency on [InfraAlloc] (C4).** [traj_alloc_shape]
 * references the C4 alloc-protocol trajectory and its laws: [alloc_traj],
 * [pa_aux], [alloc_traj_from_checkready], [pa_pq_no_done_before_impl_initial_aux],
 * and [PA_PQ_S]. Those are re-established here by instantiating
 * [MakeInfraAlloc] once as the [IA] module, and the references are qualified
 * [IA.] accordingly (a mechanical reference qualification — the proof content
 * is unchanged).
 *
 * **The [Ctrl.PA.*] references are also qualified [IA.].** Because [IA] is a
 * *separate* [Core.MakeCore] instantiation, its [IA.Ctrl.PA.state] is **not
 * convertible** to this module's local [Ctrl.PA.state] (two module-functor
 * applications of [Core.MakeCore] yield non-convertible module projections).
 * Since [traj_alloc_shape] passes its [ast0] to the [IA]-qualified C4
 * definitions ([IA.pa_aux], [IA.alloc_traj]), the lemma must be stated and
 * proved entirely over [IA.Ctrl.PA.*] — so every [Ctrl.PA.*] reference in
 * [traj_alloc_shape] (statement + proof) is qualified [IA.Ctrl.PA.*]. This is
 * a mechanical module-qualifier change (the tactics are unchanged), not a
 * proof-content edit. The other C5 lemmas ([save_traj], the [step_*_eval]
 * lemmas, [in_flight_open_until_handling]) are self-contained (local aliases +
 * the part Sigs + C5-local names only) and keep the local [Ctrl.*]
 * unqualified. **S18's thin composition must wire this [InfraSave] ←
 * [InfraAlloc] edge.**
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
Require Import InfraAlloc.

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
     (agent_size : AgentSizeSig) (agent_tag : AgentTag agent_size).

   (** [Core] is the shared core (issue #71): the controller FSM alias
       ([Ctrl]), the opaque composite state ([t]), the initial state ([init]),
       the per-cycle transition ([step]), the status window ([status]), the
       auxiliary predicates ([has_reducible_pair], [completed_reduction]), the
       global bound ([global_cycle_bound]), the representation invariant
       ([rep_inv]), and the phase-aware entry condition ([well_configured]).
       It is factored into [Core] so the per-phase [unit_progress]
       modules can share it without duplication; the local aliases below keep
       the phase lemmas' references unchanged. *)
   Module Core := Core.MakeCore clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
     ap_mem_cfg ApMem Stor
     loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr Processor
     agent_size agent_tag.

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


   (** [IA] is the ALLOC/PA sub-functor ([MakeInfraAlloc]) instantiated over
       the *same* parameters, re-establishing the C4 alloc-protocol trajectory
       ([alloc_traj]) and its laws. [traj_alloc_shape] references those C4
       definitions, qualified [IA.] (a mechanical reference qualification —
       see the module header). The [IA] aliases are definitionally equal to
       [Infra]'s (same [MakeCore] functor, same parameters). *)
   Module IA := MakeInfraAlloc clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
     ap_mem_cfg ApMem Stor
     loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr Processor
     agent_size agent_tag.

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
   (** [traj_alloc_shape]: the **shape** of the [alloc_traj] trajectory from a
       [CheckReady] entry with a [Allocating (0, 1 :: 1 :: nil)] aux and a quiescent allocator,
       ending in a [CheckReady] / [Allocating (1, 1 :: nil)] state.
       **Why it holds.** The trajectory is [CheckReady -> Request -> Wait* ->
       Done -> CheckReady]. The aux advances [Waiting1 -> Waiting2] exactly once
       (on the [Done -> CheckReady] [consume]), and the endpoint is the **first**
       cycle where the aux is [Waiting2] (the [Haux_pre] premise: the aux is
       [Waiting1] at every earlier cycle). Aligning [alloc_traj] with [PA.PQ]
       (via [alloc_traj_from_checkready]) and applying [PA.pprogress] pins the
       first [Done] cycle [c_done]; the OOM guard + [corr_alloc] + [stable_alloc]
       force the response at [c_done] to be [AOk a1'], so the aux is
       [Allocating (1, 1 :: nil)] at [c_done + 1], which is the first [Waiting2] cycle;
       hence [n = c_done + 2], the final allocator is the [None]-step after
       [iter f c_done A0], and the response is first observable at
       [iter f (c_done - 1) A0]. *)
   Lemma traj_alloc_shape (ast0 : IA.Ctrl.PA.state) (A0 : Alloc.t) (n : nat) :
     fst (fst ast0) = IA.Ctrl.PA.CheckReady ->
     IA.pa_aux ast0 = Allocating (0, 1 :: 1 :: nil) ->
     Alloc.in_flight_alloc A0 = false ->
     Alloc.in_flight_free A0 = false ->
     (forall k, k < n -> IA.pa_aux (fst (IA.alloc_traj ast0 A0 k)) = Allocating (0, 1 :: 1 :: nil)) ->
     IA.pa_aux (fst (IA.alloc_traj ast0 A0 n)) = Allocating (1, 1 :: nil) ->
     fst (fst (fst (IA.alloc_traj ast0 A0 n))) = IA.Ctrl.PA.CheckReady ->
     snd (Alloc.alloc A0 1) <> Allocator.AOom ->
     exists m, n = m + 2
       /\ snd (IA.alloc_traj ast0 A0 n) = Alloc.step (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) m A0) None None
       /\ Alloc.alloc_out (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) (m - 1) A0) (Some 1) None <> None
       /\ (forall j, j < m - 1 -> Alloc.alloc_out (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) j A0) (Some 1) None = None).
   Proof.
     set (f := fun s' : Alloc.t => Alloc.step s' (Some 1) None).
     intros Hph0 Haux0 Hqa Hqf Haux_pre Hauxn Hphn Hoomb.
     destruct ast0 as [[ph aux] snap].
     cbn in Hph0. cbn in Haux0.
     destruct n as [| n'].
     - (* n = 0: the aux at cycle 0 is the entry aux = Allocating (0, 1 :: 1 :: nil), not Waiting2. *)
       cbn in Hauxn.
       rewrite Haux0 in Hauxn.
       cbn in Hauxn.
       inversion Hauxn.
     - (* n = S n'. Bridge alloc_traj to PQ and apply pprogress. *)
       assert (Hreq : IA.Ctrl.PA.Rq.req (Allocating (0, 1 :: 1 :: nil)) = Some 1). { cbn. reflexivity. }
        assert (Hstep_aux : IA.Ctrl.PA.Rq.step (Allocating (0, 1 :: 1 :: nil)) = Allocating (0, 1 :: 1 :: nil)). { cbn. reflexivity. }
       assert (Hidle : IA.Ctrl.PA.Rp.in_flight A0 = false).
       { change (IA.Ctrl.PA.Rp.in_flight A0) with (Alloc.in_flight_alloc A0). exact Hqa. }
       assert (Hstep_idle : IA.Ctrl.PA.Rp.step A0 None = A0).
       { change (IA.Ctrl.PA.Rp.step A0 None) with (Alloc.step A0 None None).
         apply (Alloc.idle_preserves_alloc_state A0).
         * exact Hqa.
         * exact Hqf. }
       assert (Hbridge : IA.alloc_traj (ph, aux, snap) A0 (S n')
                  = IA.Ctrl.PA.PQ (Allocating (0, 1 :: 1 :: nil)) snap A0 n').
       { rewrite Hph0. rewrite Haux0.
         transitivity (IA.Ctrl.PA.PQ (Allocating (0, 1 :: 1 :: nil)) snap (IA.Ctrl.PA.Rp.step A0 None) n').
         - apply (IA.alloc_traj_from_checkready (Allocating (0, 1 :: 1 :: nil)) 1 snap A0 n' Hreq Hidle).
         - f_equal. exact Hstep_idle. }
       assert (Hauxn_pq : IA.pa_aux (fst (IA.Ctrl.PA.PQ (Allocating (0, 1 :: 1 :: nil)) snap A0 n')) = Allocating (1, 1 :: nil)).
       { rewrite Hbridge in Hauxn. exact Hauxn. }
       assert (Hphn_pq : fst (fst (fst (IA.Ctrl.PA.PQ (Allocating (0, 1 :: 1 :: nil)) snap A0 n'))) = IA.Ctrl.PA.CheckReady).
       { rewrite Hbridge in Hphn. exact Hphn. }
       assert (Haux_pre_pq : forall k', k' < n' ->
                IA.pa_aux (fst (IA.Ctrl.PA.PQ (Allocating (0, 1 :: 1 :: nil)) snap A0 k')) = Allocating (0, 1 :: 1 :: nil)).
       { intros k' Hk'lt.
         assert (Hk'S : S k' < S n'). { lia. }
         specialize (Haux_pre (S k') Hk'S).
         assert (Hbr_k' : IA.alloc_traj (ph, aux, snap) A0 (S k')
                    = IA.Ctrl.PA.PQ (Allocating (0, 1 :: 1 :: nil)) snap A0 k').
         { rewrite Hph0. rewrite Haux0.
           transitivity (IA.Ctrl.PA.PQ (Allocating (0, 1 :: 1 :: nil)) snap (IA.Ctrl.PA.Rp.step A0 None) k').
           - apply (IA.alloc_traj_from_checkready (Allocating (0, 1 :: 1 :: nil)) 1 snap A0 k' Hreq Hidle).
           - f_equal. exact Hstep_idle. }
         rewrite Hbr_k' in Haux_pre.
         cbn in Haux_pre.
         exact Haux_pre. }
       pose proof (IA.Ctrl.PA.pprogress (Allocating (0, 1 :: 1 :: nil)) snap A0 1 Hreq Hidle) as Hpp.
       destruct Hpp as [c_done [Hcb [Hdone [Hcpos [Hconn [Hph_c' Hfirst]]]]]].
       assert (Haux_cdone : IA.pa_aux (fst (IA.Ctrl.PA.PQ (Allocating (0, 1 :: 1 :: nil)) snap A0 c_done)) = Allocating (0, 1 :: 1 :: nil)).
       { apply (IA.pa_pq_no_done_before_impl_initial_aux (Allocating (0, 1 :: 1 :: nil)) snap A0 c_done Hstep_aux).
         intros c'' Hc''lt.
         apply Hfirst. exact Hc''lt. }
       (* Before the first Done, the phase is always handshake (Request/Wait). *)
       assert (Hhs_before : forall j, j < c_done ->
                IA.Ctrl.PA.is_handshake_at (Allocating (0, 1 :: 1 :: nil)) snap A0 j).
       { intros j Hjlt.
         induction j as [| j' IH].
         - unfold IA.Ctrl.PA.is_handshake_at.
           cbn. repeat (rewrite let_pair_eq). cbn.
           exact I.
         - assert (Hj'lt : j' < c_done). { lia. }
           assert (HIH : IA.Ctrl.PA.is_handshake_at (Allocating (0, 1 :: 1 :: nil)) snap A0 j').
           { apply IH. exact Hj'lt. }
           unfold IA.Ctrl.PA.is_handshake_at in HIH.
           change (match fst (fst (fst (IA.Ctrl.PA.PQ (Allocating (0, 1 :: 1 :: nil)) snap A0 j'))) with
                  | IA.Ctrl.PA.Request => True
                  | IA.Ctrl.PA.Wait => True
                  | _ => False end) in HIH.
           unfold IA.Ctrl.PA.is_handshake_at.
           change (match fst (fst (fst (IA.Ctrl.PA.PQ (Allocating (0, 1 :: 1 :: nil)) snap A0 (S j')))) with
                  | IA.Ctrl.PA.Request => True
                  | IA.Ctrl.PA.Wait => True
                  | _ => False end).
           change (match fst (fst (fst (let (st_prev, resp_prev) := IA.Ctrl.PA.PQ (Allocating (0, 1 :: 1 :: nil)) snap A0 j' in
                                        let (st, resp_in) := IA.Ctrl.PA.pstep st_prev resp_prev in
                                        (st, IA.Ctrl.PA.Rp.step resp_prev resp_in)))) with
                  | IA.Ctrl.PA.Request => True
                  | IA.Ctrl.PA.Wait => True
                  | _ => False end).
           cbn.
           repeat (rewrite let_pair_eq).
           cbn.
           destruct (IA.Ctrl.PA.PQ (Allocating (0, 1 :: 1 :: nil)) snap A0 j') as [st_j' live_j'] eqn:Hdestr_hs.
           destruct st_j' as [[ph_j' aux_j'] snap_j'].
           cbn in HIH.
           destruct ph_j'.
           + exfalso. cbn in HIH. inversion HIH.
           + cbn. repeat (rewrite let_pair_eq). cbn.
             destruct (IA.Ctrl.PA.Rp.out live_j' (IA.Ctrl.PA.Rq.req aux_j')) as [resp | ] eqn:Hout_j'.
             * exfalso.
               assert (Hdone_j1 : IA.Ctrl.PA.is_done_at (Allocating (0, 1 :: 1 :: nil)) snap A0 (S j')).
               { unfold IA.Ctrl.PA.is_done_at.
                 change (match fst (let (st_prev, resp_prev) := IA.Ctrl.PA.PQ (Allocating (0, 1 :: 1 :: nil)) snap A0 j' in
                                    let (st, resp_in) := IA.Ctrl.PA.pstep st_prev resp_prev in
                                    (st, IA.Ctrl.PA.Rp.step resp_prev resp_in)) with
                         | (IA.Ctrl.PA.Done, _, _) => True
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
             destruct (IA.Ctrl.PA.Rp.out live_j' (IA.Ctrl.PA.Rq.req aux_j')) as [resp | ] eqn:Hout_j'.
             * exfalso.
               assert (Hdone_j1 : IA.Ctrl.PA.is_done_at (Allocating (0, 1 :: 1 :: nil)) snap A0 (S j')).
               { unfold IA.Ctrl.PA.is_done_at.
                 change (match fst (let (st_prev, resp_prev) := IA.Ctrl.PA.PQ (Allocating (0, 1 :: 1 :: nil)) snap A0 j' in
                                    let (st, resp_in) := IA.Ctrl.PA.pstep st_prev resp_prev in
                                    (st, IA.Ctrl.PA.Rp.step resp_prev resp_in)) with
                         | (IA.Ctrl.PA.Done, _, _) => True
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
             assert (Hdone_j' : IA.Ctrl.PA.is_done_at (Allocating (0, 1 :: 1 :: nil)) snap A0 j').
             { unfold IA.Ctrl.PA.is_done_at.
               rewrite Hdestr_hs. cbn. exact I. }
             apply (Hfirst j'). lia.
             exact Hdone_j'. }
       (* Before the first Done, the PQ allocator threads by f. *)
       assert (Halloc_before : forall j, j < c_done ->
                snd (IA.Ctrl.PA.PQ (Allocating (0, 1 :: 1 :: nil)) snap A0 j) = iter f j A0).
       { intros j Hjlt.
         induction j as [| j' IH].
         - cbn. reflexivity.
         - assert (Hj'lt : j' < c_done). { lia. }
           assert (HIH : snd (IA.Ctrl.PA.PQ (Allocating (0, 1 :: 1 :: nil)) snap A0 j') = iter f j' A0).
           { apply IH. exact Hj'lt. }
           rewrite (IA.PA_PQ_S (Allocating (0, 1 :: 1 :: nil)) snap A0 j').
           cbn.
           repeat (rewrite let_pair_eq).
           cbn.
           (* The phase at j' is handshake (Hhs_before) and the aux is
              [Allocating (0, 1 :: 1 :: nil)], so the resp_in of the pstep at j' is [Some 1].
              Stated in terms of [PQ j'] so it rewrites the main goal. *)
           assert (Hresp : snd (IA.Ctrl.PA.pstep (fst (IA.Ctrl.PA.PQ (Allocating (0, 1 :: 1 :: nil)) snap A0 j'))
                                      (snd (IA.Ctrl.PA.PQ (Allocating (0, 1 :: 1 :: nil)) snap A0 j')))
                     = Some 1).
           { destruct (IA.Ctrl.PA.PQ (Allocating (0, 1 :: 1 :: nil)) snap A0 j') as [st_j' live_j'] eqn:Hdestr.
             destruct st_j' as [ph_aux snap_j'].
             destruct ph_aux as [ph_j' aux_j'].
             (* The phase at j' is handshake (Request or Wait). *)
             assert (Hph_hs : ph_j' = IA.Ctrl.PA.Request \/ ph_j' = IA.Ctrl.PA.Wait).
             { assert (HHs : IA.Ctrl.PA.is_handshake_at (Allocating (0, 1 :: 1 :: nil)) snap A0 j').
               { apply (Hhs_before j'). exact Hj'lt. }
               unfold IA.Ctrl.PA.is_handshake_at in HHs.
               change (match fst (fst (fst (IA.Ctrl.PA.PQ (Allocating (0, 1 :: 1 :: nil)) snap A0 j'))) with
                      | IA.Ctrl.PA.Request => True
                      | IA.Ctrl.PA.Wait => True
                      | _ => False end) in HHs.
               rewrite Hdestr in HHs.
               cbn in HHs.
               destruct ph_j'.
               + exfalso. cbn in HHs. inversion HHs.
               + left. reflexivity.
               + right. reflexivity.
               + exfalso. cbn in HHs. inversion HHs. }
             (* The aux at j' is [Allocating (0, 1 :: 1 :: nil)] (no Done before j'). *)
             assert (Haux : aux_j' = Allocating (0, 1 :: 1 :: nil)).
             { assert (Haux_pq : snd (fst (fst (IA.Ctrl.PA.PQ (Allocating (0, 1 :: 1 :: nil)) snap A0 j'))) = Allocating (0, 1 :: 1 :: nil)).
               { apply (IA.pa_pq_no_done_before_impl_initial_aux (Allocating (0, 1 :: 1 :: nil)) snap A0 j' Hstep_aux).
                 intros c'' Hc''lt. apply Hfirst. lia. }
               assert (Haux_proj : snd (fst (fst (IA.Ctrl.PA.PQ (Allocating (0, 1 :: 1 :: nil)) snap A0 j'))) = aux_j').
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
           unfold IA.Ctrl.PA.Rp.step.
           assert (iter_comm_local : forall (A : Type) (g : A -> A) (k : nat) (a : A),
                    iter g k (g a) = g (iter g k a)).
           { intros A g k a. revert a. induction k; intros a; cbn; auto. }
           rewrite (iter_comm_local _ f j' A0).
           reflexivity. }
       (* The PQ allocator at c_done = iter f c_done A0 (handshake step). *)
        assert (Halloc_cd : snd (IA.Ctrl.PA.PQ (Allocating (0, 1 :: 1 :: nil)) snap A0 c_done) = iter f c_done A0).
        { assert (Hcd_S : c_done = S (c_done - 1)). { lia. }
          rewrite Hcd_S.
          rewrite (IA.PA_PQ_S (Allocating (0, 1 :: 1 :: nil)) snap A0 (c_done - 1)).
          cbn.
          repeat (rewrite let_pair_eq).
          cbn.
          (* The resp_in at (c_done - 1) is [Some 1] (handshake + aux [Allocating (0, 1 :: 1 :: nil)]).
             Stated in terms of [PQ (c_done - 1)] so it rewrites the main goal. *)
          assert (Hresp : snd (IA.Ctrl.PA.pstep (fst (IA.Ctrl.PA.PQ (Allocating (0, 1 :: 1 :: nil)) snap A0 (c_done - 1)))
                                     (snd (IA.Ctrl.PA.PQ (Allocating (0, 1 :: 1 :: nil)) snap A0 (c_done - 1))))
                     = Some 1).
          { destruct (IA.Ctrl.PA.PQ (Allocating (0, 1 :: 1 :: nil)) snap A0 (c_done - 1)) as [st_c' live_c'] eqn:Hdestr.
            destruct st_c' as [ph_aux snap_c'].
            destruct ph_aux as [ph_c' aux_c'].
            (* The phase at (c_done - 1) is handshake (Request or Wait). *)
            assert (Hph_hs : ph_c' = IA.Ctrl.PA.Request \/ ph_c' = IA.Ctrl.PA.Wait).
            { assert (HHs : IA.Ctrl.PA.is_handshake_at (Allocating (0, 1 :: 1 :: nil)) snap A0 (c_done - 1)).
              { exact Hph_c'. }
              unfold IA.Ctrl.PA.is_handshake_at in HHs.
              change (match fst (fst (fst (IA.Ctrl.PA.PQ (Allocating (0, 1 :: 1 :: nil)) snap A0 (c_done - 1)))) with
                     | IA.Ctrl.PA.Request => True
                     | IA.Ctrl.PA.Wait => True
                     | _ => False end) in HHs.
              rewrite Hdestr in HHs.
              cbn in HHs.
              destruct ph_c'.
              + exfalso. cbn in HHs. inversion HHs.
              + left. reflexivity.
              + right. reflexivity.
              + exfalso. cbn in HHs. inversion HHs. }
            (* The aux at (c_done - 1) is [Allocating (0, 1 :: 1 :: nil)] (no Done before c_done). *)
            assert (Haux : aux_c' = Allocating (0, 1 :: 1 :: nil)).
            { assert (Haux_pq : snd (fst (fst (IA.Ctrl.PA.PQ (Allocating (0, 1 :: 1 :: nil)) snap A0 (c_done - 1)))) = Allocating (0, 1 :: 1 :: nil)).
              { apply (IA.pa_pq_no_done_before_impl_initial_aux (Allocating (0, 1 :: 1 :: nil)) snap A0 (c_done - 1) Hstep_aux).
                intros c'' Hc''lt. apply Hfirst. lia. }
              assert (Haux_proj : snd (fst (fst (IA.Ctrl.PA.PQ (Allocating (0, 1 :: 1 :: nil)) snap A0 (c_done - 1)))) = aux_c').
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
          assert (Halloc_c' : snd (IA.Ctrl.PA.PQ (Allocating (0, 1 :: 1 :: nil)) snap A0 (c_done - 1)) = iter f (c_done - 1) A0).
          { apply Halloc_before. lia. }
          rewrite Hresp.
          rewrite Halloc_c'.
          unfold IA.Ctrl.PA.Rp.step.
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
           unfold IA.Ctrl.PA.is_done_at in Hdone.
           assert (Hcd_S : c_done = S (c_done - 1)). { lia. }
           rewrite Hcd_S in Hdone.
           cbn in Hdone.
           cbn in Hdone.
           destruct (IA.Ctrl.PA.PQ (Allocating (0, 1 :: 1 :: nil)) snap A0 (c_done - 1)) as [st_c' live_c'] eqn:Hdestr2.
           destruct st_c' as [[ph_c' aux_c'] snap_c'].
           cbn in Hdone.
           cbn in Hdone.
           unfold IA.Ctrl.PA.pstep in Hdone.
           cbn in Hdone.
           cbn in Hdone.
           (* The phase at (c_done - 1) is handshake (Request or Wait). *)
           assert (Hph_hs : ph_c' = IA.Ctrl.PA.Request \/ ph_c' = IA.Ctrl.PA.Wait).
           { unfold IA.Ctrl.PA.is_handshake_at in Hph_c'.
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
             destruct (IA.Ctrl.PA.Rp.out live_c' (IA.Ctrl.PA.Rq.req aux_c')) as [resp | ] eqn:Hout_destr.
             - cbn in Hdone.
               assert (Hlive_c' : live_c' = iter f (c_done - 1) A0).
               { cbn in Hconn.
                 exact Hconn. }
               assert (Haux_c' : aux_c' = Allocating (0, 1 :: 1 :: nil)).
               { assert (Haux_pq : snd (fst (fst (IA.Ctrl.PA.PQ (Allocating (0, 1 :: 1 :: nil)) snap A0 (c_done - 1)))) = Allocating (0, 1 :: 1 :: nil)).
                 { apply (IA.pa_pq_no_done_before_impl_initial_aux (Allocating (0, 1 :: 1 :: nil)) snap A0 (c_done - 1) Hstep_aux).
                   intros c'' Hc''lt. apply Hfirst. lia. }
                 assert (Haux_proj : snd (fst (fst (IA.Ctrl.PA.PQ (Allocating (0, 1 :: 1 :: nil)) snap A0 (c_done - 1)))) = aux_c').
                 { rewrite Hdestr2. cbn. reflexivity. }
                 rewrite Haux_proj in Haux_pq.
                 exact Haux_pq. }
               rewrite Hlive_c' in Hout_destr. rewrite Haux_c' in Hout_destr.
               unfold IA.Ctrl.PA.Rp.out in Hout_destr.
               cbn in Hout_destr.
               rewrite Hcontra in Hout_destr.
               discriminate Hout_destr.
             - cbn in Hdone.
               exact Hdone.
           + rewrite Hph_wait in Hdone.
             cbn in Hdone.
             destruct (IA.Ctrl.PA.Rp.out live_c' (IA.Ctrl.PA.Rq.req aux_c')) as [resp | ] eqn:Hout_destr.
             - cbn in Hdone.
               assert (Hlive_c' : live_c' = iter f (c_done - 1) A0).
               { cbn in Hconn.
                 exact Hconn. }
               assert (Haux_c' : aux_c' = Allocating (0, 1 :: 1 :: nil)).
               { assert (Haux_pq : snd (fst (fst (IA.Ctrl.PA.PQ (Allocating (0, 1 :: 1 :: nil)) snap A0 (c_done - 1)))) = Allocating (0, 1 :: 1 :: nil)).
                 { apply (IA.pa_pq_no_done_before_impl_initial_aux (Allocating (0, 1 :: 1 :: nil)) snap A0 (c_done - 1) Hstep_aux).
                   intros c'' Hc''lt. apply Hfirst. lia. }
                 assert (Haux_proj : snd (fst (fst (IA.Ctrl.PA.PQ (Allocating (0, 1 :: 1 :: nil)) snap A0 (c_done - 1)))) = aux_c').
                 { rewrite Hdestr2. cbn. reflexivity. }
                 rewrite Haux_proj in Haux_pq.
                 exact Haux_pq. }
               rewrite Hlive_c' in Hout_destr. rewrite Haux_c' in Hout_destr.
               unfold IA.Ctrl.PA.Rp.out in Hout_destr.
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
         (* The aux at c_done + 1 is Allocating (1, 1 :: nil) (the consume at c_done). *)
         assert (Haux_cd1 : IA.pa_aux (fst (IA.Ctrl.PA.PQ (Allocating (0, 1 :: 1 :: nil)) snap A0 (S c_done))) = Allocating (1, 1 :: nil)).
          { rewrite (IA.PA_PQ_S (Allocating (0, 1 :: 1 :: nil)) snap A0 c_done).
            cbn.
            repeat (rewrite let_pair_eq).
            cbn.
            destruct (IA.Ctrl.PA.PQ (Allocating (0, 1 :: 1 :: nil)) snap A0 c_done) as [st_cd live_cd] eqn:Hdestr3.
            destruct st_cd as [[ph_cd aux_cd] snap_cd].
            (* The phase at c_done is Done (Hdone). *)
            assert (Hph_cd_done : ph_cd = IA.Ctrl.PA.Done).
            { unfold IA.Ctrl.PA.is_done_at in Hdone.
              change (match fst (IA.Ctrl.PA.PQ (Allocating (0, 1 :: 1 :: nil)) snap A0 c_done) with
                     | (IA.Ctrl.PA.Done, _, _) => True
                     | _ => False end) in Hdone.
              rewrite Hdestr3 in Hdone.
              cbn in Hdone.
              destruct ph_cd.
              + exfalso. cbn in Hdone. inversion Hdone.
              + exfalso. cbn in Hdone. inversion Hdone.
              + exfalso. cbn in Hdone. inversion Hdone.
              + reflexivity. }
            (* The aux at c_done is Allocating (0, 1 :: 1 :: nil) (Haux_cdone). *)
            assert (Haux_cd : aux_cd = Allocating (0, 1 :: 1 :: nil)).
            { cbn in Haux_cdone.
              exact Haux_cdone. }
            (* The allocator at c_done is iter f c_done A0 (Halloc_cd). *)
            assert (Hlive_cd : live_cd = iter f c_done A0).
            { cbn in Halloc_cd.
              exact Halloc_cd. }
            rewrite Hph_cd_done.
            rewrite Haux_cd.
            rewrite Hlive_cd.
            unfold IA.pa_aux.
            cbn.
            repeat (rewrite let_pair_eq).
            cbn.
            unfold IA.Ctrl.PA.pstep.
            cbn.
            repeat (rewrite let_pair_eq).
            cbn.
            unfold IA.Ctrl.PA.Rp.out.
            rewrite Hresp_cd.
            cbn.
            repeat (rewrite let_pair_eq).
            cbn.
            reflexivity. }         (* The aux is Waiting1 for all k < c_done + 1 (no Done before c_done). *)
         assert (Haux_pre_cd1 : forall k2, k2 < S c_done ->
                  IA.pa_aux (fst (IA.Ctrl.PA.PQ (Allocating (0, 1 :: 1 :: nil)) snap A0 k2)) = Allocating (0, 1 :: 1 :: nil)).
         { intros k2 Hk2lt.
           apply (IA.pa_pq_no_done_before_impl_initial_aux (Allocating (0, 1 :: 1 :: nil)) snap A0 k2 Hstep_aux).
           intros c'' Hc''lt.
           apply Hfirst.
           lia. }
         (* n' is the first cycle where the aux is Waiting2; c_done + 1 is
            such a cycle; so n' = c_done + 1. *)
         assert (Hn'_eq : n' = S c_done).
         { assert (Hn'_ge : S c_done <= n').
           { destruct (classic (S c_done <= n')) as [Hle | Hlt].
             - exact Hle.
             - exfalso.
               assert (Hauxn_w1 : IA.pa_aux (fst (IA.Ctrl.PA.PQ (Allocating (0, 1 :: 1 :: nil)) snap A0 n')) = Allocating (0, 1 :: 1 :: nil)).
               { apply Haux_pre_cd1. lia. }
               rewrite Hauxn_w1 in Hauxn_pq.
               cbn in Hauxn_pq.
               inversion Hauxn_pq. }
           assert (Hn'_le : n' <= S c_done).
           { destruct (classic (n' <= S c_done)) as [Hle | Hgt].
             - exact Hle.
             - exfalso.
               assert (Haux_cd1_w1 : IA.pa_aux (fst (IA.Ctrl.PA.PQ (Allocating (0, 1 :: 1 :: nil)) snap A0 (S c_done))) = Allocating (0, 1 :: 1 :: nil)).
               { apply (Haux_pre_pq (S c_done)). lia. }
               rewrite Haux_cd1_w1 in Haux_cd1.
               cbn in Haux_cd1.
               inversion Haux_cd1. }
           lia. }
         (* Set m = c_done. Extract the 4 conjuncts. *)
         exists c_done.
         split.
         rewrite Hn'_eq. lia.
         split.
         (* snd (alloc_traj ast0 A0 n) = Alloc.step (iter f c_done A0) None None. *)
           rewrite Hbridge.
           rewrite Hn'_eq.
           rewrite (IA.PA_PQ_S (Allocating (0, 1 :: 1 :: nil)) snap A0 c_done).
           cbn.
           repeat (rewrite let_pair_eq).
           cbn.
           rewrite Halloc_cd.
           (* The state at [c_done] is in the [Done] phase ([Hdone]); the [Done]
              branch of [pstep] returns [None] as resp_in. *)
           assert (Hresp_none : snd (IA.Ctrl.PA.pstep (fst (IA.Ctrl.PA.PQ (Allocating (0, 1 :: 1 :: nil)) snap A0 c_done)) (iter f c_done A0)) = None).
           { unfold IA.Ctrl.PA.pstep.
             destruct (IA.Ctrl.PA.PQ (Allocating (0, 1 :: 1 :: nil)) snap A0 c_done) as [st_cd live_cd] eqn:Hdestr4.
             destruct st_cd as [[ph_cd aux_cd] snap_cd].
             unfold IA.Ctrl.PA.is_done_at in Hdone.
             change (match fst (IA.Ctrl.PA.PQ (Allocating (0, 1 :: 1 :: nil)) snap A0 c_done) with
                    | (IA.Ctrl.PA.Done, _, _) => True
                    | _ => False end) in Hdone.
             rewrite Hdestr4 in Hdone.
             cbn in Hdone.
             destruct ph_cd.
             + exfalso. cbn in Hdone. inversion Hdone.
             + exfalso. cbn in Hdone. inversion Hdone.
             + exfalso. cbn in Hdone. inversion Hdone.
             + cbn.
               destruct (IA.Ctrl.PA.Rp.out (iter f c_done A0) (IA.Ctrl.PA.Rq.req aux_cd)) as [resp | ].
               * cbn. reflexivity.
               * cbn. reflexivity. }
           rewrite Hresp_none.
           cbn.
           reflexivity.
         split.
         (* alloc_out (iter f (c_done - 1) A0) (Some 1) None <> None. *)
           exact Hresp_c1_some.
         (* forall j < c_done - 1, alloc_out (iter f j A0) (Some 1) None = None. *)
           intros j Hjlt.
           assert (Hsj_lt : S j < c_done). { lia. }
           assert (Hno_done : ~ IA.Ctrl.PA.is_done_at (Allocating (0, 1 :: 1 :: nil)) snap A0 (S j)).
           { apply Hfirst. exact Hsj_lt. }
           assert (Hhs_j : IA.Ctrl.PA.is_handshake_at (Allocating (0, 1 :: 1 :: nil)) snap A0 j).
           { apply Hhs_before. lia. }
           assert (Halloc_j : snd (IA.Ctrl.PA.PQ (Allocating (0, 1 :: 1 :: nil)) snap A0 j) = iter f j A0).
           { apply Halloc_before. lia. }
           destruct (Alloc.alloc_out (iter f j A0) (Some 1) None) as [r | ] eqn:Hresp.
           * (* Response at cycle j => Done phase at cycle S j: contradicts Hno_done. *)
             exfalso.
             apply Hno_done.
             assert (Hdone_Sj : IA.Ctrl.PA.is_done_at (Allocating (0, 1 :: 1 :: nil)) snap A0 (S j)).
             {
               unfold IA.Ctrl.PA.is_done_at.
               change (match fst (let (st_prev, resp_prev) := IA.Ctrl.PA.PQ (Allocating (0, 1 :: 1 :: nil)) snap A0 j in
                                    let (st, resp_in) := IA.Ctrl.PA.pstep st_prev resp_prev in
                                    (st, IA.Ctrl.PA.Rp.step resp_prev resp_in)) with
                       | (IA.Ctrl.PA.Done, _, _) => True
                       | _ => False end).
               destruct (IA.Ctrl.PA.PQ (Allocating (0, 1 :: 1 :: nil)) snap A0 j) as [st_j live_j] eqn:Hdestr_j.
               cbn.
               repeat (rewrite let_pair_eq).
               cbn.
               destruct st_j as [[ph_j aux_j] snap_j].
               cbn in Halloc_j.
               assert (Hjn' : j < n'). { lia. }
               assert (Haux_j : aux_j = Allocating (0, 1 :: 1 :: nil)).
               { specialize (Haux_pre_pq j Hjn').
                 rewrite Hdestr_j in Haux_pre_pq.
                 cbn in Haux_pre_pq.
                 exact Haux_pre_pq. }
               destruct ph_j.
               + (* CheckReady: contradicts Hhs_j. *)
                 exfalso.
                 unfold IA.Ctrl.PA.is_handshake_at in Hhs_j.
                 rewrite Hdestr_j in Hhs_j.
                 cbn in Hhs_j.
                 inversion Hhs_j.
               + (* Request: out = Some r => phase' = Done. *)
                 cbn.
                 assert (Hreq_j : IA.Ctrl.PA.Rq.req aux_j = Some 1).
                 { rewrite Haux_j. cbn. reflexivity. }
                 rewrite Hreq_j.
                 unfold IA.Ctrl.PA.Rp.out.
                 rewrite Halloc_j.
                 rewrite Hresp.
                 cbn.
                 exact I.
               + (* Wait: same. *)
                 cbn.
                 assert (Hreq_j : IA.Ctrl.PA.Rq.req aux_j = Some 1).
                 { rewrite Haux_j. cbn. reflexivity. }
                 rewrite Hreq_j.
                 unfold IA.Ctrl.PA.Rp.out.
                 rewrite Halloc_j.
                 rewrite Hresp.
                 cbn.
                 exact I.
               + (* Done: contradicts Hhs_j. *)
                 exfalso.
                 unfold IA.Ctrl.PA.is_handshake_at in Hhs_j.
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

End MakeInfraSave.
