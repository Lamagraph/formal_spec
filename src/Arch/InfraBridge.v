(**
 * InfraBridge — the endpoint / step-evaluation / invariant sub-functor of the
 * Organization phase (issue #92).
 *
 * Extracted from [Infra] (rewritten as a thin composition in S18). It holds
 * the lemmas that are **not** part of the per-phase progress core:
 * - the **C6 endpoint lemmas** ([alloc1_endpoint_alloc_state],
 *   [alloc2_entry_oom_guard]) — the alloc-protocol entry/exit endpoint facts;
 * - the **C5 step-evaluation lemmas** over the protocol trajectories
 *   ([step_alloc_eval] over [IA], [step_free1_eval] / [step_free2_eval] over
 *   [IF]) — the [cu_step] branch for each protocol phase;
 * - the **C7 invariant + direct-drive step-evaluation** — the
 *   representation-invariant preservation lemma ([inv_preservation]) and its
 *   [Ltl.Always] corollary over the composite trace ([inv_preservation_sig],
 *   S29d), plus the Prepare / Reduce / Apply phase step-evaluation lemmas
 *   ([step_prepare_eval], [step_reduce_eval], [step_apply_eval]).
 *
 * **The bridges are gone (S29b / S29c).** The per-phase *bridge* lemmas that
 * once lived here are no longer in this module: the five channel bridges were
 * restated as the connector **joint wiring laws** ([Core.joint_wiring_get] /
 * [_alloc] / [_free1] / [_free2] / [_save]) in S29b, and the three
 * direct-drive bridges ([prepare_bridge] / [reduce_bridge] / [apply_bridge])
 * were deleted in S29c (subsumed by the [Core.wiring_*] laws + the
 * [Core.wiring_all_true_*] corollaries). Only the endpoint lemmas, the
 * step-evaluation lemmas, and the invariant lemmas remain.
 *
 * **Why a separate module.** [MakeInfraBridge] re-establishes the *identical*
 * local aliases from its *own* [Core.MakeCore] instantiation, so the C7
 * lemmas are stated **verbatim** (their statements and proof bodies are
 * unchanged): the aliases are definitionally equal to [Infra]'s (same
 * [MakeCore] functor, same parameters). It is a self-contained functor over
 * the part Sigs (the same parameters as [MakeInfra]) and depends on [Core]
 * and, for the cross-concern references below, on [InfraFree] /
 * [InfraAlloc] / [InfraSave] — nodes in the Organization-phase dependency
 * graph.
 *
 * **Cross-concern dependencies.** The C6 endpoint lemmas and the C5
 * step-evaluation lemmas reference the C2–C5 protocol trajectories and their
 * laws: [free_traj] (C3, [IF]), [alloc_traj] / [pa_aux] (C4, [IA]), and
 * [save_traj] (C5, [IS]), plus the C4 shape lemma ([traj_alloc_shape], [IA])
 * and the C5 in-flight lemma ([in_flight_open_until_handling], [IS]). Those
 * are re-established here by instantiating [MakeInfraFree] /
 * [MakeInfraAlloc] / [MakeInfraSave] as the [IF] / [IA] / [IS] modules, and
 * the references are qualified accordingly (a mechanical reference
 * qualification — the proof content is unchanged).
 *
 * **Non-convertible module projections.** Because [IF] / [IA] / [IS] are
 * *separate* [Core.MakeCore] instantiations, their [*.Ctrl.*] / [*.t] /
 * [*.step] projections are **not convertible** to this module's local
 * [Ctrl.*] / [t] / [step] (two module-functor applications of
 * [Core.MakeCore] yield non-convertible module projections). So a lemma that
 * references a sub-functor's trajectory is stated and proved entirely over
 * that sub-functor's projections (e.g. [step_alloc_eval] over [IA.*],
 * [step_free1_eval] / [step_free2_eval] over [IF.*]) — a mechanical
 * module-qualifier change (the tactics are unchanged), not a proof-content
 * edit. The C7 lemmas are self-contained (local aliases + the part Sigs +
 * C7-local names only) and keep the local [Ctrl.*] unqualified.
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Lists.List.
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
Require Import LamaGraph.Arch.RhsShape.
Require Import ReductionResultProcessor.
Require Import Mem.
Require Import AgentSizeSig.
Require Import Protocol.
Require Import ChannelSig.
Require Import ComputeUnit.
Require Import LamaGraph.INet.Net.
Require Import LamaGraph.INet.Agent.
Require Import LamaGraph.INet.RawSplice.
Require Import LamaGraph.INet.Freshen.
Require Import LamaGraph.INet.SpliceLookup.
Require Import ComputeUnitProto.
Require Import Core.
Require Import Ltl.
Require Import InfraFree.
Require Import InfraAlloc.
Require Import InfraSave.

Open Scope nat_scope.
Open Scope bool_scope.

Module MakeInfraBridge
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
     (Bridge : MemoryBridge clk ctx loader_cfg proc_cfg Rd Wr)
     (Processor : ReductionResultProcessorSig clk ctx proc_cfg Wr
                  ap_alloc_cfg ApAlloc ap_mem_cfg ApMem Stor)
     (Rhs : RhsShapeSig clk ctx)
     (agent_size : AgentSizeSig) (agent_tag : AgentTag ctx agent_size)
     (Core : Core.CoreSig clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
       ap_mem_cfg ApMem Stor
       loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr Bridge Processor
       Rhs agent_size agent_tag).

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

   (**************************************************************************)
   (** ** Phase-aware representation invariant infrastructure (65-S1) *)

   (** [rep_inv_phase] is the phase-aware representation invariant (65-S1),
       re-aliased from the shared core (pattern of the aliases above). *)
   Definition rep_inv_phase (s : t) (N : Net ctx.A) : Prop :=
     Core.rep_inv_phase s N.

   (** [rep_inv_wf]: the leading [well_formed] conjunct of
       [rep_inv_phase], in every arm. *)
   Lemma rep_inv_wf (s : t) (N : Net ctx.A) :
     rep_inv_phase s N -> well_formed ctx.A (sys_arity reducer_cfg.S) N.
   Proof.
     unfold rep_inv_phase, Core.rep_inv_phase.
     intros [H _]. exact H.
   Qed.

   (** [get_traj] / [save_traj] are the shared-core protocol trajectories,
       re-aliased here (pattern of [InfraGet]). *)
   Definition get_traj := Core.get_traj.
   Definition save_traj := Core.save_traj.

   (** [get_traj_S]: one-level expansion of [get_traj]. *)
   Lemma get_traj_S (gst0 : Ctrl.PG.state) (stor0 : Stor.t) (n : nat) :
     get_traj gst0 stor0 (S n) =
       let (gst, stor) := get_traj gst0 stor0 n in
       let (gst', resp_in) := Ctrl.PG.pstep gst stor in
       (gst', Ctrl.PG.Rp.step stor resp_in).
   Proof. reflexivity. Qed.

   (** [save_traj_S]: one-level expansion of [save_traj]. *)
   Lemma save_traj_S (sst0 : Ctrl.PS.state) (stor0 : Stor.t) (n : nat) :
     save_traj sst0 stor0 (S n) =
       let (sst, stor) := save_traj sst0 stor0 n in
       let (sst', resp_in) := Ctrl.PS.pstep sst stor in
       (sst', Ctrl.PS.Rp.step stor resp_in).
   Proof. reflexivity. Qed.

   (** [step_idle_eval]: the [CtlIdle] branch of [Ctrl.cu_step]: [step st]
       advances to [CtlGet] (initializing the get protocol) when the driven
       state has a reducible pair, else it is the driven state. *)
   Lemma step_idle_eval (st : t) :
     Ctrl.cu_ctl (Ctrl.cu_drive st) = CtlIdle ->
     step st =
       if Ctrl.ctl_has_reducible_pair (Ctrl.cu_drive st)
       then Ctrl.mkCuState CtlGet (Ctrl.PLGet (Ctrl.init_get_proto (Ctrl.cu_drive st)))
            (Ctrl.cu_alloc (Ctrl.cu_drive st)) (Ctrl.cu_stor (Ctrl.cu_drive st))
            (Ctrl.cu_load (Ctrl.cu_drive st)) (Ctrl.cu_red (Ctrl.cu_drive st))
            (Ctrl.cu_proc (Ctrl.cu_drive st)) (Ctrl.cu_rhs (Ctrl.cu_drive st))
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

   (** [step_get_eval] is the [CtlGet] branch of [Ctrl.cu_step], delegating
       to the shared-core lemma ([Core.step_get_eval]). *)
   Lemma step_get_eval (st : t) :
     Ctrl.cu_ctl (Ctrl.cu_drive st) = CtlGet ->
     step st =
       if Ctrl.ctl_get_done (Ctrl.cu_drive st)
       then Ctrl.mkCuState CtlPrepare Ctrl.PLNone
            (Ctrl.cu_alloc (Ctrl.cu_drive st)) (Ctrl.cu_stor (Ctrl.cu_drive st))
            (Ctrl.seed_load (Ctrl.cu_drive st)) (Ctrl.cu_red (Ctrl.cu_drive st))
            (Ctrl.cu_proc (Ctrl.cu_drive st)) (Ctrl.cu_rhs (Ctrl.cu_drive st))
       else Ctrl.cu_drive st.
   Proof.
     intro Hph.
     change (step st) with (Core.step st).
     exact (Core.step_get_eval st Hph).
   Qed.

   (** [step_save_eval] is the [CtlSave] branch of [Ctrl.cu_step] (always
       advances to [CtlIdle]), delegating to [Core.step_save_eval]. *)
   Lemma step_save_eval (st : t) :
     Ctrl.cu_ctl (Ctrl.cu_drive st) = CtlSave ->
     step st =
       Ctrl.mkCuState CtlIdle Ctrl.PLNone
         (Ctrl.cu_alloc (Ctrl.cu_drive st)) (Ctrl.cu_stor (Ctrl.cu_drive st))
         (Ctrl.cu_load (Ctrl.cu_drive st)) (Ctrl.cu_red (Ctrl.cu_drive st))
         (Ctrl.cu_proc (Ctrl.cu_drive st)) (Ctrl.cu_rhs (Ctrl.cu_drive st)).
   Proof.
     intro Hph.
     change (step st) with (Core.step st).
     exact (Core.step_save_eval st Hph).
   Qed.

   (** [mem_iter_pres]: the memory representation over the seed reader
       state [rs] is preserved along the loader trajectory from
       [Loader.init p rs]: a loader step never changes the reader's
       memory view ([Loader.rd_state_mem_stable]) and the seed holds
       [rs] ([Loader.init_rd_state]), so every clause of
       [Core.mem_represents_rd0] transfers by [Rd.mem] equality. *)
   Lemma mem_iter_pres (p : nat * nat) (rs : Rd.t) (k : nat) (N : Net ctx.A) :
     Core.mem_represents_rd0 rs N ->
     Core.mem_represents_rd0 (Loader.rd_state (iter Loader.step k (Loader.init p rs))) N.
   Proof.
     induction k as [| k IH]; intros H.
     - cbn. rewrite Loader.init_rd_state. exact H.
     - rewrite (iter_S _ Loader.step k (Loader.init p rs)).
       rewrite (iter_comm _ Loader.step k (Loader.init p rs)).
       pose proof (IH H) as [H1 [H2 H3]].
       repeat split.
       + intros a la Hin.
         destruct (H1 a la Hin) as [pa [Hdec Hlab]].
         exists pa. split; [| exact Hlab].
         rewrite (Loader.rd_state_mem_stable (iter Loader.step k (Loader.init p rs)) a).
         exact Hdec.
       + intros a pa Hdec.
         rewrite (Loader.rd_state_mem_stable (iter Loader.step k (Loader.init p rs)) a) in Hdec.
         destruct (H2 a pa Hdec) as [la [Hin Hlab]].
         exists la. split; assumption.
       + intros a pa pf i b q Hdec Hnth Hi Haux.
         rewrite (Loader.rd_state_mem_stable (iter Loader.step k (Loader.init p rs)) a) in Hdec.
         eapply H3; eassumption.
   Qed.

   (** [mem_represents_rd0_ext]: [Core.mem_represents_rd0] transfers
       along pointwise [Rd.mem] equality — every clause only uses
       [Rd.decode (Rd.mem rs a)]. *)
   Lemma mem_represents_rd0_ext (rs1 rs2 : Rd.t) (N : Net ctx.A) :
     (forall a, Rd.mem rs1 a = Rd.mem rs2 a) ->
     Core.mem_represents_rd0 rs1 N -> Core.mem_represents_rd0 rs2 N.
   Proof.
     intros Heq H. destruct H as [H1 [H2 H3]]. repeat split.
     - intros a la Hin.
       destruct (H1 a la Hin) as [pa [Hdec Hlab]].
       exists pa. split; [| exact Hlab].
       rewrite <- (Heq a). exact Hdec.
     - intros a pa Hdec.
       rewrite <- (Heq a) in Hdec.
       destruct (H2 a pa Hdec) as [la [Hin Hlab]].
       exists la. split; assumption.
     - intros a pa pf i b q Hdec Hnth Hi Haux.
       rewrite <- (Heq a) in Hdec.
       eapply H3; eassumption.
   Qed.


   (** [IF] is the FREE/PF sub-functor ([MakeInfraFree]) instantiated over the
       *same* parameters, re-establishing the C3 free-protocol trajectory
       ([free_traj]) and its laws. The [step_free1_eval] / [step_free2_eval]
       lemmas reference those C3 definitions, qualified [IF.] (a mechanical
       reference qualification — see the module header). *)
   Module IF := MakeInfraFree clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
     ap_mem_cfg ApMem Stor
     loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr Bridge Processor
     Rhs agent_size agent_tag Core.

   (** [IA] is the ALLOC/PA sub-functor ([MakeInfraAlloc]) instantiated over
       the *same* parameters, re-establishing the C4 alloc-protocol trajectory
       ([alloc_traj]) and its laws. The [step_alloc_eval] /
       [alloc1_endpoint_alloc_state] / [alloc2_entry_oom_guard] lemmas
       reference those C4 definitions, qualified [IA.] (a mechanical reference
       qualification — see the module header). *)
   Module IA := MakeInfraAlloc clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
     ap_mem_cfg ApMem Stor
     loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr Bridge Processor
     Rhs agent_size agent_tag Core.

   (** [IS] is the SAVE/PS sub-functor ([MakeInfraSave]) instantiated over the
       *same* parameters, re-establishing the C5 save-protocol trajectory
       ([save_traj]), the C5 [step_*_eval] lemmas, and the C5 shape / in-flight
       lemmas ([traj_alloc_shape], [in_flight_open_until_handling]). The
       [alloc2_entry_oom_guard] lemma references the C5 in-flight lemma
       ([in_flight_open_until_handling]), qualified [IS.] (a mechanical
       reference qualification — see the module header). *)
   Module IS := MakeInfraSave clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
     ap_mem_cfg ApMem Stor
     loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr Bridge Processor
     Rhs agent_size agent_tag Core.


 (**************************************************************************)
 (** ** Endpoint / bridge facts (allocator state at phase exits) *)

   (** [step_alloc_eval] is the [CtlAlloc] branch of [Ctrl.cu_step] (the
       [step] evaluation in [CtlAlloc]), restated over the [IA] sub-functor's
       projections so the [Core.joint_wiring_alloc] proof's [rewrite]s match. The proof
       delegates to the shared-core definition ([Core.step_alloc_eval], issue
       #92 S29b). (The [IA.t] / [IS.t] / [IF.t] spellings are all
       definitionally the shared [Core.t] — issue #92 S18.) *)
   Lemma step_alloc_eval (st : IA.t) :
     IA.Ctrl.cu_ctl (IA.Ctrl.cu_drive st) = CtlAlloc ->
     IA.step st =
       if IA.Ctrl.ctl_alloc_done (IA.Ctrl.cu_drive st)
       then IA.Ctrl.mkCuState CtlReduce IA.Ctrl.PLNone
            (IA.Ctrl.cu_alloc (IA.Ctrl.cu_drive st)) (IA.Ctrl.cu_stor (IA.Ctrl.cu_drive st))
            (IA.Ctrl.cu_load (IA.Ctrl.cu_drive st)) (IA.Ctrl.seed_red (IA.Ctrl.cu_drive st))
            (IA.Ctrl.cu_proc (IA.Ctrl.cu_drive st)) (IA.Ctrl.cu_rhs (IA.Ctrl.cu_drive st))
       else IA.Ctrl.cu_drive st.
   Proof.
     intro Hph.
     change (IA.step st) with (Core.step st).
     exact (Core.step_alloc_eval st Hph).
   Qed.


   Lemma alloc1_endpoint_alloc_state (s : IA.t) (n : nat)
       (ast0' : IA.Ctrl.PA.state) (a : nat) (rest : list nat) :
     IA.well_configured s ->
     IA.Ctrl.cu_ctl s = CtlAlloc ->
     IA.Ctrl.cu_proto s = IA.Ctrl.PLAlloc (IA.Ctrl.init_alloc_proto s) ->
     IA.Ctrl.alloc_sizes s = a :: rest ->
     snd (Alloc.alloc (IA.Ctrl.cu_alloc s) a) <> Allocator.AOom ->
     (forall k, k <= n -> IA.Ctrl.cu_ctl (iter IA.step k s) = CtlAlloc \/
                         IA.Ctrl.cu_ctl (iter IA.step k s) = CtlAlloc) ->
     (forall k, k < n -> IA.Ctrl.cu_ctl (iter IA.step k s) = CtlAlloc) ->
     IA.Ctrl.cu_ctl (iter IA.step n s) = CtlAlloc ->
     IA.Ctrl.cu_proto (iter IA.step n s) = IA.Ctrl.PLAlloc ast0' ->
     (exists b, IA.pa_aux ast0' = Allocating (1, rest, keep_first None b)) ->
     fst (fst ast0') = CheckReady ->
     (forall k, k < n ->
        IA.pa_aux (fst (IA.alloc_traj (IA.Ctrl.init_alloc_proto s) (IA.Ctrl.cu_alloc s) k))
        = Allocating (0, a :: rest, None)) ->
     IA.Ctrl.cu_alloc (iter IA.step n s) = fst (Alloc.alloc (IA.Ctrl.cu_alloc s) a).
   Proof.
     set (A0 := IA.Ctrl.cu_alloc s).
     set (A1 := fst (Alloc.alloc A0 a)).
     set (f := fun s' : Alloc.t => Alloc.step s' (Some a) None).
     set (ast0 := IA.Ctrl.init_alloc_proto s).
     intros Hwc Hctl Hproto Halloc_sizes Ha1ok Hrange Hentry Hctln Hproto_n Hauxn Hphn Haux_pre.
     unfold IA.well_configured, Core.well_configured in Hwc.
     cbn in Hwc.
     rewrite Hctl in Hwc.
     cbn in Hwc.
     destruct Hwc as [Hidle [Hidle2 [Hidle_free _]]].
     (* ast0 = (CheckReady, Waiting1 1, A0). *)
     assert (Hast0 : ast0 = (CheckReady, Allocating (0, a :: rest, None), A0)).
     { unfold ast0, IA.Ctrl.init_alloc_proto. rewrite Halloc_sizes. reflexivity. }
     (* The bridge pins the endpoint proto + allocator to the alloc_traj. *)
     assert (Hrange_single : forall k, k <= n -> IA.Ctrl.cu_ctl (iter IA.step k s) = CtlAlloc).
     { intros k Hk. destruct (Hrange k Hk) as [H | H]; [exact H | exact H]. }
     pose proof (Core.joint_wiring_alloc s ast0 n Hctl Hproto Hrange_single) as Hbridge.
     repeat (rewrite let_pair_eq in Hbridge).
     destruct Hbridge as [Hproto_n' Halloc_n].
     change (Core.cu_sig s n) with (iter IA.step n s) in Hproto_n'.
     change (Core.cu_sig s n) with (iter IA.step n s) in Halloc_n.
     change (IA.Ctrl.cu_alloc s) with A0 in Hproto_n'.
     change (IA.Ctrl.cu_alloc s) with A0 in Halloc_n.
     change (Core.Ctrl.PLAlloc (fst (Core.alloc_traj ast0 A0 n)))
       with (IA.Ctrl.PLAlloc (fst (IA.alloc_traj ast0 A0 n))) in Hproto_n'.
     change (snd (Core.alloc_traj ast0 A0 n))
       with (snd (IA.alloc_traj ast0 A0 n)) in Halloc_n.
     (* Derive the alloc_traj endpoint joint state = ast0'. *)
     assert (Hast_n : fst (IA.alloc_traj ast0 A0 n) = ast0').
     {
       assert (Heq : IA.Ctrl.PLAlloc (fst (IA.alloc_traj ast0 A0 n)) = IA.Ctrl.PLAlloc ast0').
       { rewrite <- Hproto_n'. exact Hproto_n. }
       injection Heq as Hx.
       exact Hx.
     }
     assert (Hauxn_traj : exists b, IA.pa_aux (fst (IA.alloc_traj ast0 A0 n)) = Allocating (1, rest, keep_first None b)).
     { destruct Hauxn as [b Hb]. exists b. rewrite Hast_n. exact Hb. }
     assert (Hphn_traj : fst (fst (fst (IA.alloc_traj ast0 A0 n))) = CheckReady).
     { rewrite Hast_n. exact Hphn. }
     (* Apply traj_alloc_shape. *)
     assert (Hph0 : fst (fst ast0) = CheckReady).
     { rewrite Hast0. cbn. reflexivity. }
     assert (Haux0 : IA.pa_aux ast0 = Allocating (0, a :: rest, None)).
     { rewrite Hast0. cbn. reflexivity. }
     pose proof (IA.traj_alloc_shape ast0 A0 n 0 a rest None
               Hph0 Haux0 Hidle Hidle_free Haux_pre Hauxn_traj Hphn_traj Ha1ok) as Hshape.
     destruct Hshape as [m [Hnm [Hshape_alloc [Hresp Hfirst]]]].
     (* The endpoint allocator is Alloc.step (iter f m A0) None None. *)
     rewrite Halloc_n.
     rewrite Hshape_alloc.
     (* The response is not observable at the quiescent entry A0 (cycle 0), so
          the first observable cycle m-1 is at least 1, i.e. m >= 2. *)
     assert (Hnoobs0 : Alloc.alloc_out A0 (Some a) None = None).
     { exact (Alloc.quiescent_no_response A0 a Hidle Hidle_free). }
     assert (Hm2 : 2 <= m).
     {
       destruct (classic (m - 1 = 0)) as [Hm1_0 | Hm1_ne0].
       - (* m - 1 = 0: iter f (m-1) A0 = A0, so the response is observable at
            A0, contradicting Hnoobs0. *)
         exfalso.
         rewrite Hm1_0 in Hresp.
         cbn in Hresp.
         apply Hresp.
         exact Hnoobs0.
       - (* m - 1 <> 0: m - 1 >= 1, so m >= 2. *)
         lia.
     }
     (* iter f m A0 = step (iter f (m-1) A0) (Some a) None (m = S (m-1)). *)
     assert (Hiter_m :
              iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) m A0
              = Alloc.step
                  (iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) (m - 1) A0)
                  (Some a) None).
     {
       assert (HmS : m = S (m - 1)). { lia. }
       rewrite HmS.
       (* rewrite HmS also rewrote m inside m-1 on the RHS; fix it. *)
       assert (Hsub : S (m - 1) - 1 = m - 1). { lia. }
       rewrite Hsub.
       rewrite (iter_S Alloc.t
                  (fun s' : Alloc.t => Alloc.step s' (Some a) None) (m - 1) A0).
       rewrite (iter_comm Alloc.t
                  (fun s' : Alloc.t => Alloc.step s' (Some a) None) (m - 1) A0).
       reflexivity.
     }
     (* The window is open at m-1 (the first observable cycle, m-1 >= 1). *)
     assert (Hinflight_m1 : Alloc.in_flight_alloc
              (iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) (m - 1) A0)
              = true).
     {
       exact (IS.in_flight_open_until_handling A0 m a Hidle Hm2 Hresp Hfirst).
     }
     (* The window clears on the step m-1 -> m (3rd conjunct of
          in_flight_alloc_consistent): in-flight at m-1 + response observable
          at m-1 -> quiescent at m. *)
     assert (Hqa_m : Alloc.in_flight_alloc
              (iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) m A0)
              = false).
     {
       pose proof (proj2 (proj2 (Alloc.in_flight_alloc_consistent)
                  (iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) (m - 1) A0)
                  (Some a) None)) as Hcons3.
       rewrite Hiter_m.
       apply Hcons3.
       - exact Hinflight_m1.
       - exact Hresp.
     }
     (* The free port is idle throughout the f-trajectory, so the free
          in-flight stays false (G3). *)
     assert (Hqf_all : forall j, Alloc.in_flight_free
              (iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) j A0)
              = false).
     {
       intros j.
       induction j as [| j' IH].
       - cbn. exact Hidle_free.
       - cbn.
         rewrite (iter_comm Alloc.t
                    (fun s' : Alloc.t => Alloc.step s' (Some a) None) j' A0).
         exact (Alloc.idle_free_preserves_quiescence
                  (iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) j' A0)
                  (Some a) IH).
     }
     assert (Hqf_m : Alloc.in_flight_free
              (iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) m A0)
              = false).
     { exact (Hqf_all m). }
     (* corr_alloc pins the handling state to A1. *)
     pose proof (Alloc.corr_alloc A0 a) as Hcorr.
     destruct Hcorr as [k [Hkcb [r' [Hout_k [Hr_eq Hstate_k]]]]].
     (* The response is first observable at m-1, so the handling cycle k
          satisfies k >= m-1. *)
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
       assert (Hm1_A1 : iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) (m - 1) A0 = A1).
       {
         rewrite Hk_m1 in Hstate_k.
         exact Hstate_k.
       }
       assert (Hif_A1 : Alloc.in_flight_alloc A1 = true).
       {
         rewrite Hm1_A1 in Hinflight_m1.
         exact Hinflight_m1.
       }
       assert (Hq_A1 : Alloc.in_flight_alloc A1 = false).
       { exact (proj1 (Alloc.alloc_result_quiescent A0 a)). }
       rewrite Hq_A1 in Hif_A1.
       discriminate Hif_A1.
     }
     assert (Hk_ge_m : S (m - 1) <= k).
     { lia. }
     destruct (Alloc.alloc_out
                (iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) (m - 1) A0)
                (Some a) None) as [r | ] eqn:Hdestr.
     - (* Some r: the response is observable at m-1. *)
       pose proof (Alloc.alloc_state_stable_after_handling A0 a (m - 1) k Hk_ge_m)
          as Hstable2.
       rewrite Hdestr in Hstable2.
       simpl in Hstable2.
       (* Hstable2 : iter f k A0 = iter f (S (m-1)) A0 = iter f m A0. *)
       assert (Hm_A1 : iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) m A0 = A1).
       {
         (* Hstable2 : iter f k A0 = iter f (m-1) (f A0) (simpl iota-reduced the
              S (m-1) in the RHS). Rewrite the RHS to iter f m A0 via iter_comm
              + Hiter_m. *)
         rewrite (iter_comm Alloc.t
                    (fun s' : Alloc.t => Alloc.step s' (Some a) None) (m - 1) A0)
           in Hstable2.
         rewrite <- Hiter_m in Hstable2.
         rewrite <- Hstable2.
         exact Hstate_k.
       }
       (* The final None-step collapses (G1): iter f m A0 is quiescent. *)
       pose proof (Alloc.idle_preserves_alloc_state
                (iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) m A0)
                Hqa_m Hqf_m) as Hg1.
       rewrite Hg1.
       exact Hm_A1.
     - (* None: contradicts Hresp. *)
       exfalso. apply Hresp. reflexivity.
   Qed.
   (** [alloc_suffix_endpoint_alloc_state]: the **suffix endpoint pin**. At a
       [CtlAlloc] state whose proto is [PLAlloc (CheckReady, Allocating (i,
       a :: rest, first), snap)], after [n] steps the machine is still in [CtlAlloc]
       with proto [PLAlloc ast0'] whose aux is [Allocating (S i, rest, first')] for some retained [first'] in
       [CheckReady] (and the aux stayed [Allocating (i, a :: rest, first)] for all
       [k < n]), the live allocator is pinned to the pure-core result
       [fst (Alloc.alloc (cu_alloc s) a)]. Generalization of
       [alloc1_endpoint_alloc_state] from the first entry ([i = 0], fresh
       protocol) to any suffix entry. *)
   Lemma alloc_suffix_endpoint_alloc_state (s : IA.t) (n : nat)
       (ast0' : IA.Ctrl.PA.state) (i : nat) (snap : Alloc.t)
       (a : nat) (rest : list nat) (first : option nat) :
     IA.well_configured s ->
     IA.Ctrl.cu_ctl s = CtlAlloc ->
     IA.Ctrl.cu_proto s = IA.Ctrl.PLAlloc (CheckReady, Allocating (i, a :: rest, first), snap) ->
     snd (Alloc.alloc (IA.Ctrl.cu_alloc s) a) <> Allocator.AOom ->
     (forall k, k <= n -> IA.Ctrl.cu_ctl (iter IA.step k s) = CtlAlloc \/
                         IA.Ctrl.cu_ctl (iter IA.step k s) = CtlAlloc) ->
     (forall k, k < n -> IA.Ctrl.cu_ctl (iter IA.step k s) = CtlAlloc) ->
     IA.Ctrl.cu_ctl (iter IA.step n s) = CtlAlloc ->
     IA.Ctrl.cu_proto (iter IA.step n s) = IA.Ctrl.PLAlloc ast0' ->
     (exists b, IA.pa_aux ast0' = Allocating (S i, rest, keep_first first b)) ->
     fst (fst ast0') = CheckReady ->
     (forall k, k < n ->
        IA.pa_aux (fst (IA.alloc_traj (CheckReady, Allocating (i, a :: rest, first), snap) (IA.Ctrl.cu_alloc s) k))
        = Allocating (i, a :: rest, first)) ->
     IA.Ctrl.cu_alloc (iter IA.step n s) = fst (Alloc.alloc (IA.Ctrl.cu_alloc s) a).
   Proof.
     set (A0 := IA.Ctrl.cu_alloc s).
     set (A1 := fst (Alloc.alloc A0 a)).
     set (f := fun s' : Alloc.t => Alloc.step s' (Some a) None).
     set (ast0 := (CheckReady, Allocating (i, a :: rest, first), snap)).
     intros Hwc Hctl Hproto Ha1ok Hrange Hentry Hctln Hproto_n Hauxn Hphn Haux_pre.
     unfold IA.well_configured, Core.well_configured in Hwc.
     cbn in Hwc.
     rewrite Hctl in Hwc.
     cbn in Hwc.
     destruct Hwc as [Hidle [Hidle2 [Hidle_free _]]].
     (* The bridge pins the endpoint proto + allocator to the alloc_traj. *)
     assert (Hrange_single : forall k, k <= n -> IA.Ctrl.cu_ctl (iter IA.step k s) = CtlAlloc).
     { intros k Hk. destruct (Hrange k Hk) as [H | H]; [exact H | exact H]. }
     pose proof (Core.joint_wiring_alloc s ast0 n Hctl Hproto Hrange_single) as Hbridge.
     repeat (rewrite let_pair_eq in Hbridge).
     destruct Hbridge as [Hproto_n' Halloc_n].
     change (Core.cu_sig s n) with (iter IA.step n s) in Hproto_n'.
     change (Core.cu_sig s n) with (iter IA.step n s) in Halloc_n.
     change (IA.Ctrl.cu_alloc s) with A0 in Hproto_n'.
     change (IA.Ctrl.cu_alloc s) with A0 in Halloc_n.
     change (Core.Ctrl.PLAlloc (fst (Core.alloc_traj ast0 A0 n)))
       with (IA.Ctrl.PLAlloc (fst (IA.alloc_traj ast0 A0 n))) in Hproto_n'.
     change (snd (Core.alloc_traj ast0 A0 n))
       with (snd (IA.alloc_traj ast0 A0 n)) in Halloc_n.
     (* Derive the alloc_traj endpoint joint state = ast0'. *)
     assert (Hast_n : fst (IA.alloc_traj ast0 A0 n) = ast0').
     {
       assert (Heq : IA.Ctrl.PLAlloc (fst (IA.alloc_traj ast0 A0 n)) = IA.Ctrl.PLAlloc ast0').
       { rewrite <- Hproto_n'. exact Hproto_n. }
       injection Heq as Hx.
       exact Hx.
     }
     assert (Hauxn_traj : exists b, IA.pa_aux (fst (IA.alloc_traj ast0 A0 n)) = Allocating (S i, rest, keep_first first b)).
     { destruct Hauxn as [b Hb]. exists b. rewrite Hast_n. exact Hb. }
     assert (Hphn_traj : fst (fst (fst (IA.alloc_traj ast0 A0 n))) = CheckReady).
     { rewrite Hast_n. exact Hphn. }
     (* Apply traj_alloc_shape. *)
     assert (Hph0 : fst (fst ast0) = CheckReady).
     { unfold ast0. cbn. reflexivity. }
     assert (Haux0 : IA.pa_aux ast0 = Allocating (i, a :: rest, first)).
     { unfold ast0. cbn. reflexivity. }
     pose proof (IA.traj_alloc_shape ast0 A0 n i a rest first
               Hph0 Haux0 Hidle Hidle_free Haux_pre Hauxn_traj Hphn_traj Ha1ok) as Hshape.
     destruct Hshape as [m [Hnm [Hshape_alloc [Hresp Hfirst]]]].
     (* The endpoint allocator is Alloc.step (iter f m A0) None None. *)
     rewrite Halloc_n.
     rewrite Hshape_alloc.
     (* The response is not observable at the quiescent entry A0 (cycle 0), so
          the first observable cycle m-1 is at least 1, i.e. m >= 2. *)
     assert (Hnoobs0 : Alloc.alloc_out A0 (Some a) None = None).
     { exact (Alloc.quiescent_no_response A0 a Hidle Hidle_free). }
     assert (Hm2 : 2 <= m).
     {
       destruct (classic (m - 1 = 0)) as [Hm1_0 | Hm1_ne0].
       - (* m - 1 = 0: iter f (m-1) A0 = A0, so the response is observable at
            A0, contradicting Hnoobs0. *)
         exfalso.
         rewrite Hm1_0 in Hresp.
         cbn in Hresp.
         apply Hresp.
         exact Hnoobs0.
       - (* m - 1 <> 0: m - 1 >= 1, so m >= 2. *)
         lia.
     }
     (* iter f m A0 = step (iter f (m-1) A0) (Some a) None (m = S (m-1)). *)
     assert (Hiter_m :
              iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) m A0
              = Alloc.step
                  (iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) (m - 1) A0)
                  (Some a) None).
     {
       assert (HmS : m = S (m - 1)). { lia. }
       rewrite HmS.
       (* rewrite HmS also rewrote m inside m-1 on the RHS; fix it. *)
       assert (Hsub : S (m - 1) - 1 = m - 1). { lia. }
       rewrite Hsub.
       rewrite (iter_S Alloc.t
                  (fun s' : Alloc.t => Alloc.step s' (Some a) None) (m - 1) A0).
       rewrite (iter_comm Alloc.t
                  (fun s' : Alloc.t => Alloc.step s' (Some a) None) (m - 1) A0).
       reflexivity.
     }
     (* The window is open at m-1 (the first observable cycle, m-1 >= 1). *)
     assert (Hinflight_m1 : Alloc.in_flight_alloc
              (iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) (m - 1) A0)
              = true).
     {
       exact (IS.in_flight_open_until_handling A0 m a Hidle Hm2 Hresp Hfirst).
     }
     (* The window clears on the step m-1 -> m (3rd conjunct of
          in_flight_alloc_consistent): in-flight at m-1 + response observable
          at m-1 -> quiescent at m. *)
     assert (Hqa_m : Alloc.in_flight_alloc
              (iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) m A0)
              = false).
     {
       pose proof (proj2 (proj2 (Alloc.in_flight_alloc_consistent)
                  (iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) (m - 1) A0)
                  (Some a) None)) as Hcons3.
       rewrite Hiter_m.
       apply Hcons3.
       - exact Hinflight_m1.
       - exact Hresp.
     }
     (* The free port is idle throughout the f-trajectory, so the free
          in-flight stays false (G3). *)
     assert (Hqf_all : forall j, Alloc.in_flight_free
              (iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) j A0)
              = false).
     {
       intros j.
       induction j as [| j' IH].
       - cbn. exact Hidle_free.
       - cbn.
         rewrite (iter_comm Alloc.t
                    (fun s' : Alloc.t => Alloc.step s' (Some a) None) j' A0).
         exact (Alloc.idle_free_preserves_quiescence
                  (iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) j' A0)
                  (Some a) IH).
     }
     assert (Hqf_m : Alloc.in_flight_free
              (iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) m A0)
              = false).
     { exact (Hqf_all m). }
     (* corr_alloc pins the handling state to A1. *)
     pose proof (Alloc.corr_alloc A0 a) as Hcorr.
     destruct Hcorr as [k [Hkcb [r' [Hout_k [Hr_eq Hstate_k]]]]].
     (* The response is first observable at m-1, so the handling cycle k
          satisfies k >= m-1. *)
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
       assert (Hm1_A1 : iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) (m - 1) A0 = A1).
       {
         rewrite Hk_m1 in Hstate_k.
         exact Hstate_k.
       }
       assert (Hif_A1 : Alloc.in_flight_alloc A1 = true).
       {
         rewrite Hm1_A1 in Hinflight_m1.
         exact Hinflight_m1.
       }
       assert (Hq_A1 : Alloc.in_flight_alloc A1 = false).
       { exact (proj1 (Alloc.alloc_result_quiescent A0 a)). }
       rewrite Hq_A1 in Hif_A1.
       discriminate Hif_A1.
     }
     assert (Hk_ge_m : S (m - 1) <= k).
     { lia. }
     destruct (Alloc.alloc_out
                (iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) (m - 1) A0)
                (Some a) None) as [r | ] eqn:Hdestr.
     - (* Some r: the response is observable at m-1. *)
       pose proof (Alloc.alloc_state_stable_after_handling A0 a (m - 1) k Hk_ge_m)
          as Hstable2.
       rewrite Hdestr in Hstable2.
       simpl in Hstable2.
       (* Hstable2 : iter f k A0 = iter f (S (m-1)) A0 = iter f m A0. *)
       assert (Hm_A1 : iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) m A0 = A1).
       {
         (* Hstable2 : iter f k A0 = iter f (m-1) (f A0) (simpl iota-reduced the
              S (m-1) in the RHS). Rewrite the RHS to iter f m A0 via iter_comm
              + Hiter_m. *)
         rewrite (iter_comm Alloc.t
                    (fun s' : Alloc.t => Alloc.step s' (Some a) None) (m - 1) A0)
           in Hstable2.
         rewrite <- Hiter_m in Hstable2.
         rewrite <- Hstable2.
         exact Hstate_k.
       }
       (* The final None-step collapses (G1): iter f m A0 is quiescent. *)
       pose proof (Alloc.idle_preserves_alloc_state
                (iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) m A0)
                Hqa_m Hqf_m) as Hg1.
       rewrite Hg1.
       exact Hm_A1.
     - (* None: contradicts Hresp. *)
       exfalso. apply Hresp. reflexivity.
   Qed.
   (** [alloc2_entry_oom_guard]: the **Alloc2-entry OOM guard**. At the
       [CtlAlloc] entry (size 1, [CheckReady] phase, [Allocating (0, 1 :: 1 ::
       nil)] aux), the second alloc request (the [1] in [Alloc.alloc _ 1])
       never returns [AOom]: the entry allocator is pinned to [A1] (the result
       of the first alloc, by [alloc1_endpoint_alloc_state]), and [Ha2ok]
       (the [well_configured] premise) guarantees the second alloc from [A1]
       is not [AOom]. *)
   Lemma alloc2_entry_oom_guard (s : IA.t) (n : nat) (ast0' : IA.Ctrl.PA.state)
       (a a2 : nat) (rest : list nat) :
     IA.well_configured s ->
     IA.Ctrl.cu_ctl s = CtlAlloc ->
     IA.Ctrl.cu_proto s = IA.Ctrl.PLAlloc (IA.Ctrl.init_alloc_proto s) ->
     IA.Ctrl.alloc_sizes s = a :: a2 :: rest ->
     IA.alloc_chain_ok (IA.Ctrl.cu_alloc s) (a :: a2 :: rest) ->
     (forall k, k <= n -> IA.Ctrl.cu_ctl (iter IA.step k s) = CtlAlloc \/
                         IA.Ctrl.cu_ctl (iter IA.step k s) = CtlAlloc) ->
     (forall k, k < n -> IA.Ctrl.cu_ctl (iter IA.step k s) = CtlAlloc) ->
     IA.Ctrl.cu_ctl (iter IA.step n s) = CtlAlloc ->
     IA.Ctrl.cu_proto (iter IA.step n s) = IA.Ctrl.PLAlloc ast0' ->
     (exists b, IA.pa_aux ast0' = Allocating (1, a2 :: rest, keep_first None b)) ->
     fst (fst ast0') = CheckReady ->
     (forall k, k < n ->
        IA.pa_aux (fst (IA.alloc_traj (IA.Ctrl.init_alloc_proto s) (IA.Ctrl.cu_alloc s) k))
        = Allocating (0, a :: a2 :: rest, None)) ->
     IA.alloc_chain_ok (IA.Ctrl.cu_alloc (iter IA.step n s)) (a2 :: rest).
   Proof.
     intros Hwc Hctl Hproto Halloc_sizes Hchain Hrange Hentry Hctl2 Hproto2 Haux Hphase Haux_pre.
     (* The first agent's endpoint pins the allocator to A1. *)
     assert (Halloc_eq : IA.Ctrl.cu_alloc (iter IA.step n s) = fst (Alloc.alloc (IA.Ctrl.cu_alloc s) a)).
     { cbn in Hchain.
       pose proof (alloc1_endpoint_alloc_state s n ast0' a (a2 :: rest)
                  Hwc Hctl Hproto Halloc_sizes (proj1 Hchain) Hrange Hentry Hctl2
                  Hproto2 Haux Hphase Haux_pre) as Hcrux.
       exact Hcrux. }
     rewrite Halloc_eq.
     cbn in Hchain.
     exact (proj2 Hchain).
   Qed.


   (** [step_free1_eval] is the [CtlFree1] branch of [Ctrl.cu_step] (the
       [step] evaluation in [CtlFree1]), restated over the [IF] sub-functor's
       projections (the [IF.t] spelling is not convertible to the local [t] —
       non-convertible module projections, issue #92 S18). The proof delegates
       to the shared-core definition ([Core.step_free1_eval], issue #92 S29b). *)
   Lemma step_free1_eval (st : IF.t) :
     IF.Ctrl.cu_ctl (IF.Ctrl.cu_drive st) = CtlFree1 ->
     IF.step st =
       if IF.Ctrl.ctl_free1_done (IF.Ctrl.cu_drive st)
       then IF.Ctrl.mkCuState CtlFree2 (IF.Ctrl.cu_proto (IF.Ctrl.cu_drive st))
            (IF.Ctrl.cu_alloc (IF.Ctrl.cu_drive st)) (IF.Ctrl.cu_stor (IF.Ctrl.cu_drive st))
            (IF.Ctrl.cu_load (IF.Ctrl.cu_drive st)) (IF.Ctrl.cu_red (IF.Ctrl.cu_drive st))
            (IF.Ctrl.cu_proc (IF.Ctrl.cu_drive st)) (IF.Ctrl.cu_rhs (IF.Ctrl.cu_drive st))
       else IF.Ctrl.cu_drive st.
   Proof.
     intro Hph.
     change (IF.step st) with (Core.step st).
     exact (Core.step_free1_eval st Hph).
   Qed.

   (** [step_free2_eval] is the [CtlFree2] branch of [Ctrl.cu_step] (the
       [step] evaluation in [CtlFree2]), restated over the [IF] sub-functor's
       projections (the [IF.t] spelling is not convertible to the local [t] —
       non-convertible module projections, issue #92 S18). The proof delegates
       to the shared-core definition ([Core.step_free2_eval], issue #92 S29b). *)
   Lemma step_free2_eval (st : IF.t) :
     IF.Ctrl.cu_ctl (IF.Ctrl.cu_drive st) = CtlFree2 ->
     IF.step st =
       if IF.Ctrl.ctl_free2_done (IF.Ctrl.cu_drive st)
       then IF.Ctrl.mkCuState CtlSave
            (IF.Ctrl.PLSave (IF.Ctrl.init_save_proto (IF.Ctrl.cu_drive st)))
            (IF.Ctrl.cu_alloc (IF.Ctrl.cu_drive st)) (IF.Ctrl.cu_stor (IF.Ctrl.cu_drive st))
            (IF.Ctrl.cu_load (IF.Ctrl.cu_drive st)) (IF.Ctrl.cu_red (IF.Ctrl.cu_drive st))
            (IF.Ctrl.cu_proc (IF.Ctrl.cu_drive st)) (IF.Ctrl.cu_rhs (IF.Ctrl.cu_drive st))
       else IF.Ctrl.cu_drive st.
   Proof.
     intro Hph.
     change (IF.step st) with (Core.step st).
     exact (Core.step_free2_eval st Hph).
   Qed.

   (**************************************************************************)
   (** ** The representation invariant (S7) *)

   (** **inv_preservation (invariant preservation).** The representation
       invariant is preserved by every [step] (including error paths): from a
       state [s] representing [N], the next state [step s] represents some net
       [N']. This is the guardrail that ensures the composition never violates
       the representation invariant.
       **Proof strategy.** The [rep_inv] predicate (D3, simplified) depends
       only on the net [N] (the well-formedness condition), not on the
       composite state [s]. The [step] function is a placeholder that does not
       change the net (the part states are carried unchanged), so the
       well-formedness of [N] is preserved. We choose [N' = N] and use the
       hypothesis directly. (When [rep_inv] is refined to include the
       allocator/storage consistency conditions, this proof will require
       showing that those conditions are preserved by [step].) *)
   Lemma inv_preservation (s : t) (N : Net ctx.A) :
     rep_inv s N -> exists (N' : Net ctx.A), rep_inv (step s) N'.
   Proof.
     intros Href. exists N. exact Href.
   Qed.

   (** **inv_preservation_sig (the [Ltl.Always] corollary, issue #92 S29d).**
       The [Ltl.Always] (safety) form of [inv_preservation] over the composite
       trace [Core.cu_sig s]: if [s] represents [N], then **at every cycle**
       [k] of the trace, the state [Core.cu_sig s k] (= [iter step k s])
       represents some net [N']. This is the folded temporal form of the
       one-step [inv_preservation] law — the [Ltl.Always] operator
       ([Ltl.v:100]) quantifies the one-step preservation over the whole
       trace. **Why it is trivial.** [rep_inv] (D3, simplified) depends only
       on the net [N] (the well-formedness condition), not on the composite
       state, so [rep_inv (Core.cu_sig s k) N] is the *same* proposition as
       [rep_inv s N] for every [k]; the witness is [N' = N] and the hypothesis
       is reused directly. (When [rep_inv] is refined to include the
       allocator/storage consistency conditions, this proof will require
       showing those conditions are preserved along the trace — the
       [Ltl.Always] form is the statement that must then be re-proved.)
       [Ltl.Always_BAlways] ([Ltl.v:190]) derives the bounded
       [Ltl.BAlways n] form from this one. *)
   Lemma inv_preservation_sig (s : t) (N : Net ctx.A) :
     rep_inv s N ->
     Ltl.Always (fun k => exists (N' : Net ctx.A), rep_inv (Core.cu_sig s k) N').
   Proof.
     intros Href k. exists N. exact Href.
   Qed.

   (** [step_prepare_eval]: the [step] evaluation in the [CtlPrepare] phase.
       When the driven state's controller is in [CtlPrepare], [step st] is the
       [cu_step] [CtlPrepare] branch: advance to [CtlAlloc] (initializing the
       alloc protocol) if the loader's [out] window is populated
       ([ctl_prepare_done]), else the driven state. Mirrors [step_get_eval]. *)
   Lemma step_prepare_eval (st : t) :
     Ctrl.cu_ctl (Ctrl.cu_drive st) = CtlPrepare ->
     step st =
       if Ctrl.ctl_prepare_done (Ctrl.cu_drive st)
       then Ctrl.mkCuState CtlAlloc (Ctrl.PLAlloc (Ctrl.init_alloc_proto (Ctrl.cu_drive st)))
            (Ctrl.cu_alloc (Ctrl.cu_drive st)) (Ctrl.cu_stor (Ctrl.cu_drive st))
            (Ctrl.cu_load (Ctrl.cu_drive st)) (Ctrl.cu_red (Ctrl.cu_drive st))
            (Ctrl.cu_proc (Ctrl.cu_drive st)) (Ctrl.cu_rhs (Ctrl.cu_drive st))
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

   (** [step_reduce_eval]: the [step] evaluation in the [CtlReduce] phase.
       When the driven state's controller is in [CtlReduce], [step st] is the
       [cu_step] [CtlReduce] branch: advance to [CtlApply] if the reducer's
       [done] window is [true] ([ctl_reduce_done]), else the driven state.
       Mirrors [step_get_eval]. *)
   Lemma step_reduce_eval (st : t) :
     Ctrl.cu_ctl (Ctrl.cu_drive st) = CtlReduce ->
     step st =
       if Ctrl.ctl_reduce_done (Ctrl.cu_drive st)
       then Ctrl.mkCuState CtlApply Ctrl.PLNone
            (Ctrl.cu_alloc (Ctrl.cu_drive st)) (Ctrl.cu_stor (Ctrl.cu_drive st))
            (Ctrl.cu_load (Ctrl.cu_drive st)) (Ctrl.cu_red (Ctrl.cu_drive st))
            (Ctrl.seed_proc (Ctrl.cu_drive st)) (Ctrl.cu_rhs (Ctrl.cu_drive st))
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

   (** [step_apply_eval]: the [step] evaluation in the [CtlApply] phase.
       When the driven state's controller is in [CtlApply], [step st] is the
       [cu_step] [CtlApply] branch: advance to [CtlFree1] (initializing the
       free protocol) if the processor's [done] window is [true]
       ([ctl_apply_done]), else the driven state. Mirrors [step_get_eval]. *)
   Lemma step_apply_eval (st : t) :
     Ctrl.cu_ctl (Ctrl.cu_drive st) = CtlApply ->
     step st =
       if Ctrl.ctl_apply_done (Ctrl.cu_drive st)
       then Ctrl.mkCuState CtlFree1 (Ctrl.PLFree (Ctrl.init_free_proto (Ctrl.cu_drive st)))
            (Ctrl.cu_alloc (Ctrl.cu_drive st)) (Ctrl.cu_stor (Ctrl.cu_drive st))
            (Ctrl.cu_load (Ctrl.cu_drive st)) (Ctrl.cu_red (Ctrl.cu_drive st))
            (Ctrl.cu_proc (Ctrl.cu_drive st)) (Ctrl.cu_rhs (Ctrl.cu_drive st))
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

  (**************************************************************************)
  (** ** Terminal-pinning lemmas (65-S1) *)

  (** [reduce_terminal]: at a done [CtlReduce] state, the reducer state is an
      iterate from [init], its [result] is the pure-core [reduce], and when
      [reduce] succeeds a rule exists for the pair's labels. The [None] case
      is retained as a disjunct: [corr_reduce_done] alone does not imply
      [reduce = Some _] (no law in [ReducerSig] forces a rule). *)
  Lemma reduce_terminal (s : t) (N : Net ctx.A) :
    rep_inv_phase s N ->
    Ctrl.cu_ctl s = CtlReduce ->
    Ctrl.ctl_reduce_done s = true ->
    exists (pa1 pa2 : PreparedAgent ctx.A ctx.P) (ba : nat) (k : nat),
      Ctrl.cu_red s = iter Reducer.step k (Reducer.init pa1 pa2 ba) /\
      Reducer.result (Ctrl.cu_red s) = Reducer.reduce pa1 pa2 ba /\
      ((exists res r, Reducer.reduce pa1 pa2 ba = Some res /\
                      sys_rules reducer_cfg.S (pa_label pa1) (pa_label pa2) = Some r) \/
       Reducer.reduce pa1 pa2 ba = None).
  Proof.
    intros Hinv Hctl Hdone.
    unfold rep_inv_phase, Core.rep_inv_phase in Hinv.
    rewrite Hctl in Hinv.
    destruct Hinv as [_ H].
    destruct H as [pa1 [pa2 [ba [k [p [Hnet [fired [Hred [Hpend Hrest]]]]]]]]].
    unfold Core.pending_splice_static in Hred. destruct Hred as [Hred _].
    exists pa1, pa2, ba, k.
    split; [exact Hred|].
    split.
    { unfold Ctrl.ctl_reduce_done in Hdone. rewrite Hred in Hdone.
      rewrite Hred. exact (Reducer.corr_reduce_done pa1 pa2 ba k Hdone). }
    destruct (Reducer.reduce pa1 pa2 ba) as [res|] eqn:Hr.
    - left. exists res. destruct (Reducer.reduce_rule pa1 pa2 ba res Hr) as [r Hr2].
      exists r. split; [reflexivity | exact Hr2].
    - right. reflexivity.
  Qed.

  (** [loader_terminal]: at a done [CtlPrepare] state, the loader's [out]
      is a [PPair] (via [Loader.init_out_ppair] on the [iter ... init] pin). *)
  Lemma loader_terminal (s : t) (N : Net ctx.A) :
    rep_inv_phase s N ->
    Ctrl.cu_ctl s = CtlPrepare ->
    Ctrl.ctl_prepare_done s = true ->
    exists (pa1 pa2 : PreparedAgent ctx.A ctx.P),
      Loader.out (Ctrl.cu_load s) = Some (PPair ctx.A ctx.P pa1 pa2).
  Proof.
    intros Hinv Hctl Hdone.
    unfold rep_inv_phase, Core.rep_inv_phase in Hinv.
    rewrite Hctl in Hinv.
    destruct Hinv as [_ H].
    destruct H as [p [rd0 [k [Hload Hrest]]]].
    unfold Ctrl.ctl_prepare_done in Hdone.
    destruct (Loader.out (Ctrl.cu_load s)) as [r|] eqn:Hout; [| discriminate Hdone].
    destruct (Rhs.out (Ctrl.cu_rhs s)) as [info|] eqn:Hrhs; [| discriminate Hdone].
    rewrite Hload in Hout.
    destruct (Loader.init_out_ppair p rd0 k r Hout) as [pa1 [pa2 Hr]].
    exists pa1, pa2. rewrite Hr. reflexivity.
  Qed.

  (** [alloc_traj_allocdone_shape]: along an [alloc_traj] from a
      [CheckReady] entry, the snapshot component is frozen and an
      [AllocDone] aux occurs only in the [CheckReady] phase. *)
  Lemma alloc_traj_allocdone_shape (ast0 : Ctrl.PA.state) (alloc0 : Alloc.t)
      (n : nat) :
    fst (fst ast0) = CheckReady ->
    snd ast0 = alloc0 ->
    let (ast, _) := Core.alloc_traj ast0 alloc0 n in
      snd ast = alloc0 /\
      (match snd (fst ast) with
       | AllocDone _ => fst (fst ast) = CheckReady
       | _ => True end) /\
      (Ctrl.PA.Rq.req (snd (fst ast)) = None -> fst (fst ast) = CheckReady).
  Proof.
    intros Hph0 Hsnap0. induction n as [| n IH].
    - cbn. repeat split.
      + exact Hsnap0.
      + destruct (snd (fst ast0)) as [[[? ?] ?] | [? ?]]; [exact I | exact Hph0].
      + intros _. exact Hph0.
    - cbn [Core.alloc_traj].
      destruct (Core.alloc_traj ast0 alloc0 n) as [ast live] eqn:Htraj.
      destruct ast as [[ph aux] snap].
      cbn in IH.
      destruct IH as [Hsnap [Haux Hreq]].
      destruct ph as [| | |]; destruct aux as [[[cnt sizes] first] | [cnt b]].
      all: cbn [Ctrl.PA.pstep].
      all: cbn.
      + destruct sizes as [| size sizes0]; cbn.
        * split; [exact Hsnap|].
          split; [reflexivity|intros _; reflexivity].
        * split; [exact Hsnap|].
          split; [exact I|intros H; discriminate H].
      + split; [exact Hsnap|].
        split; [reflexivity|intros _; reflexivity].
      + destruct sizes as [| size sizes0].
        * exfalso. pose proof (Hreq eq_refl) as Hc. discriminate Hc.
        * split; [exact Hsnap|].
          split; [exact I|intros H; discriminate H].
      + exfalso. discriminate Haux.
      + destruct sizes as [| size sizes0].
        * exfalso. pose proof (Hreq eq_refl) as Hc. discriminate Hc.
        * split; [exact Hsnap|].
          split; [exact I|intros H; discriminate H].
      + exfalso. discriminate Haux.
      + destruct (Ctrl.PA.Rp.out live (match sizes with | nil => None | hd :: _ => Some hd end)) as [s|].
        * destruct sizes as [| size sizes0]; cbn.
          -- split; [exact Hsnap|].
             split; [reflexivity|intros _; reflexivity].
          -- destruct s as [base|]; cbn.
             ++ split; [exact Hsnap|].
                split; [exact I|intros _; reflexivity].
             ++ split; [exact Hsnap|].
                split; [exact I|intros H; discriminate H].
        * split; [exact Hsnap|].
          destruct sizes as [| size sizes0]; cbn.
          -- split; [exact I|intros _; reflexivity].
          -- split; [exact I|intros H; discriminate H].
      + exfalso. discriminate Haux.
  Qed.

  (** [alloc_terminal] (trajectory-terminal fallback): at a done
      [CtlAlloc] state, the protocol state is the [alloc_traj] endpoint in
      [AllocDone] and the allocator is quiescent. The stronger
      [alloc_chain] form was not proved; see the report. *)
  Lemma alloc_terminal (s : t) (N : Net ctx.A) :
    rep_inv_phase s N ->
    Ctrl.cu_ctl s = CtlAlloc ->
    Ctrl.ctl_alloc_done s = true ->
    exists (ast0 : Ctrl.PA.state) (alloc0 : Alloc.t) (sizes : list nat)
           (n n0 ba : nat),
      ast0 = (CheckReady, Allocating (0, sizes, None), alloc0) /\
      Ctrl.cu_proto s = Ctrl.PLAlloc (fst (Core.alloc_traj ast0 alloc0 n)) /\
      Ctrl.cu_alloc s = snd (Core.alloc_traj ast0 alloc0 n) /\
      fst (Core.alloc_traj ast0 alloc0 n) = (CheckReady, AllocDone (n0, ba), alloc0) /\
      Core.alloc_quiescent (Ctrl.cu_alloc s).
  Proof.
    intros Hinv Hctl Hdone.
    unfold rep_inv_phase, Core.rep_inv_phase in Hinv.
    rewrite Hctl in Hinv.
    destruct Hinv as [_ H].
    destruct H as [ast0 [alloc0 [sizes [n [Hproto [Halloc [Hast0 [Hq0 Hrest]]]]]]]].
    destruct (Ctrl.ctl_alloc_done_allocdone s Hdone) as [n0 [ba Haux0]].
    unfold Ctrl.alloc_aux in Haux0.
    rewrite Hproto in Haux0.
    cbn in Haux0.
    assert (Hsnap0 : snd ast0 = alloc0) by (rewrite Hast0; reflexivity).
    pose proof (alloc_traj_allocdone_shape ast0 alloc0 n ltac:(rewrite Hast0; reflexivity) Hsnap0) as Hshape.
    destruct (Core.alloc_traj ast0 alloc0 n) as [[ [ph aux] snap] live] eqn:Htraj.
    cbn in Hshape.
    cbn in Haux0.
    destruct Hshape as [Hsnap [Hph Hreq]].
    injection Haux0 as HauxEq.
    subst aux.
    cbn in Hph.
    cbn in Hreq.
    exists ast0, alloc0, sizes, n, n0, ba.
    repeat split.
    - exact Hast0.
    - rewrite Htraj. exact Hproto.
    - rewrite Htraj. exact Halloc.
    - rewrite Htraj. cbn. rewrite Hph, Hsnap. reflexivity.
    - unfold Core.alloc_quiescent in *.
      destruct Hq0 as [Hqa0 Hqf0].
      rewrite Halloc. cbn.
      change (Core.alloc_traj ast0 alloc0 n) with (IA.alloc_traj ast0 alloc0 n) in Htraj.
      pose proof (IA.alloc_traj_phase_inflight ast0 alloc0 n Hqa0 Hqf0 n (le_n n)) as Hinfl.
      rewrite Htraj in Hinfl. cbn in Hinfl.
      apply Hinfl. left. exact Hph.
    - rewrite Halloc. cbn.
      change (Core.alloc_traj ast0 alloc0 n) with (IA.alloc_traj ast0 alloc0 n) in Htraj.
      unfold Core.alloc_quiescent in Hq0.
      destruct Hq0 as [_ Hqf0].
      pose proof (IA.in_flight_free_idle_alloc_traj ast0 alloc0 n Hqf0) as Hfree.
      rewrite Htraj in Hfree. cbn in Hfree. exact Hfree.
  Qed.

  (** [free_traj_inflight_inv]: along a [free_traj] from a quiescent
      [CheckReady] / [FreePending] entry, the alloc window stays closed,
      the free window is open exactly in [Wait], and [Freed] occurs only
      in [CheckReady]. *)
  Lemma free_traj_inflight_inv (frst0 : Ctrl.PF.state) (alloc0 : Alloc.t)
      (n : nat) :
    (exists tg, frst0 = (CheckReady, FreePending tg, alloc0)) ->
    Core.alloc_quiescent alloc0 ->
    Alloc.in_flight_alloc (snd (Core.free_traj frst0 alloc0 n)) = false /\
    (match fst (fst (fst (Core.free_traj frst0 alloc0 n))) with
     | ChannelSig.Wait => Alloc.in_flight_free (snd (Core.free_traj frst0 alloc0 n)) = true
     | _ => Alloc.in_flight_free (snd (Core.free_traj frst0 alloc0 n)) = false end) /\
    (match snd (fst (fst (Core.free_traj frst0 alloc0 n))) with
     | Freed => fst (fst (fst (Core.free_traj frst0 alloc0 n))) = CheckReady
     | _ => True end).
  Proof.
    intros Hentry Hq0. induction n as [| n IH].
    - cbn. destruct Hentry as [tg ->]. cbn.
      unfold Core.alloc_quiescent in Hq0. destruct Hq0 as [Hqa Hqf].
      repeat split; assumption.
    - cbn [Core.free_traj].
      destruct (Core.free_traj frst0 alloc0 n) as [[ [ph rq] snap] live] eqn:Htraj.
      cbn in IH.
      destruct IH as [Hqa [Hfree Hfreed]].
      destruct ph as [| | |]; destruct rq as [tg | tg |].
      all: cbn [Ctrl.PF.pstep].
      all: cbn.
      + destruct tg as [b sz]. cbn.
        change (Core.Ctrl.PF.Rp.in_flight live) with (Alloc.in_flight_free live).
        rewrite Hfree. cbn.
        split; [| split].
        * unfold Ctrl.PF.Rp.step. cbn.
          exact (Alloc.idle_alloc_preserves_quiescence live None Hqa).
        * unfold Ctrl.PF.Rp.step. cbn.
          exact (Alloc.idle_free_preserves_quiescence live None Hfree).
        * exact I.
      + destruct tg as [b sz]. cbn.
        change (Core.Ctrl.PF.Rp.in_flight live) with (Alloc.in_flight_free live).
        rewrite Hfree. cbn.
        split; [| split].
        * unfold Ctrl.PF.Rp.step. cbn.
          exact (Alloc.idle_alloc_preserves_quiescence live None Hqa).
        * unfold Ctrl.PF.Rp.step. cbn.
          exact (Alloc.idle_free_preserves_quiescence live None Hfree).
        * exact I.
      + split; [| split].
        * unfold Ctrl.PF.Rp.step. cbn.
          exact (Alloc.idle_alloc_preserves_quiescence live None Hqa).
        * unfold Ctrl.PF.Rp.step. cbn.
          exact (Alloc.idle_free_preserves_quiescence live None Hfree).
        * reflexivity.
      + assert (Hout : Alloc.free_out live None (Some tg) = false).
        { apply Alloc.quiescent_no_free_response; assumption. }
        unfold Ctrl.PF.Rp.out.
        destruct tg as [b sz]. cbn. rewrite Hout. cbn.
        split; [| split].
        * unfold Ctrl.PF.Rp.step. cbn.
          exact (Alloc.idle_alloc_preserves_quiescence live (Some (b, sz)) Hqa).
        * unfold Ctrl.PF.Rp.step. cbn.
          pose proof (Alloc.in_flight_free_consistent) as Hcons.
          destruct Hcons as [_ Hforall].
          pose proof (Hforall live None (Some (b, sz))) as [HB _].
          apply HB; [exact Hfree | discriminate].
        * exact I.
      + assert (Hout : Alloc.free_out live None (Some tg) = false).
        { apply Alloc.quiescent_no_free_response; assumption. }
        destruct tg as [b sz]. cbn. unfold Ctrl.PF.Rp.out. rewrite Hout. cbn.
        split; [| split].
        * unfold Ctrl.PF.Rp.step. cbn.
          exact (Alloc.idle_alloc_preserves_quiescence live (Some (b, sz)) Hqa).
        * unfold Ctrl.PF.Rp.step. cbn.
          pose proof (Alloc.in_flight_free_consistent) as Hcons.
          destruct Hcons as [_ Hforall].
          pose proof (Hforall live None (Some (b, sz))) as [HB _].
          apply HB; [exact Hfree | discriminate].
        * exact I.
      + exfalso. discriminate Hfreed.
      + destruct (Alloc.free_out live None (Some tg)) eqn:Hout.
        * destruct tg as [b sz]. cbn. unfold Ctrl.PF.Rp.out. rewrite Hout. cbn.
          split; [| split].
          -- unfold Ctrl.PF.Rp.step. cbn.
             exact (Alloc.idle_alloc_preserves_quiescence live (Some (b, sz)) Hqa).
          -- unfold Ctrl.PF.Rp.step. cbn.
             pose proof (Alloc.in_flight_free_consistent) as Hcons.
             destruct Hcons as [_ Hforall].
             pose proof (Hforall live None (Some (b, sz))) as [_ HC].
             exact (HC Hfree Hout).
          -- exact I.
        * destruct tg as [b sz]. cbn. unfold Ctrl.PF.Rp.out. rewrite Hout. cbn.
          split; [| split].
          -- unfold Ctrl.PF.Rp.step. cbn.
             exact (Alloc.idle_alloc_preserves_quiescence live (Some (b, sz)) Hqa).
          -- unfold Ctrl.PF.Rp.step. cbn.
             exact (Alloc.in_flight_free_held live (b, sz) Hfree Hout).
          -- exact I.
      + destruct (Alloc.free_out live None (Some tg)) eqn:Hout.
        * destruct tg as [b sz]. cbn. unfold Ctrl.PF.Rp.out. rewrite Hout. cbn.
          split; [| split].
          -- unfold Ctrl.PF.Rp.step. cbn.
             exact (Alloc.idle_alloc_preserves_quiescence live (Some (b, sz)) Hqa).
          -- unfold Ctrl.PF.Rp.step. cbn.
             pose proof (Alloc.in_flight_free_consistent) as Hcons.
             destruct Hcons as [_ Hforall].
             pose proof (Hforall live None (Some (b, sz))) as [_ HC].
             exact (HC Hfree Hout).
          -- exact I.
        * destruct tg as [b sz]. cbn. unfold Ctrl.PF.Rp.out. rewrite Hout. cbn.
          split; [| split].
          -- unfold Ctrl.PF.Rp.step. cbn.
             exact (Alloc.idle_alloc_preserves_quiescence live (Some (b, sz)) Hqa).
          -- unfold Ctrl.PF.Rp.step. cbn.
             exact (Alloc.in_flight_free_held live (b, sz) Hfree Hout).
          -- exact I.
      + exfalso. discriminate Hfreed.
      + destruct (Alloc.free_out live None (Some tg)) eqn:Hout.
        * destruct tg as [b sz]. cbn. unfold Ctrl.PF.Rp.out. rewrite Hout. cbn.
          split; [| split].
          -- unfold Ctrl.PF.Rp.step. cbn.
             exact (Alloc.idle_alloc_preserves_quiescence live None Hqa).
          -- unfold Ctrl.PF.Rp.step. cbn.
             exact (Alloc.idle_free_preserves_quiescence live None Hfree).
          -- exact I.
        * destruct tg as [b sz]. cbn. unfold Ctrl.PF.Rp.out. rewrite Hout. cbn.
          split; [| split].
          -- unfold Ctrl.PF.Rp.step. cbn.
             exact (Alloc.idle_alloc_preserves_quiescence live None Hqa).
          -- unfold Ctrl.PF.Rp.step. cbn.
             exact (Alloc.idle_free_preserves_quiescence live None Hfree).
          -- exact I.
      + destruct (Alloc.free_out live None (Some tg)) eqn:Hout.
        * destruct tg as [b sz]. cbn. unfold Ctrl.PF.Rp.out. rewrite Hout. cbn.
          split; [| split].
          -- unfold Ctrl.PF.Rp.step. cbn.
             exact (Alloc.idle_alloc_preserves_quiescence live None Hqa).
          -- unfold Ctrl.PF.Rp.step. cbn.
             exact (Alloc.idle_free_preserves_quiescence live None Hfree).
          -- reflexivity.
        * destruct tg as [b sz]. cbn. unfold Ctrl.PF.Rp.out. rewrite Hout. cbn.
          split; [| split].
          -- unfold Ctrl.PF.Rp.step. cbn.
             exact (Alloc.idle_alloc_preserves_quiescence live None Hqa).
          -- unfold Ctrl.PF.Rp.step. cbn.
             exact (Alloc.idle_free_preserves_quiescence live None Hfree).
          -- exact I.
      + exfalso. discriminate Hfreed.
  Qed.

  (** [free_traj_quiescent_of_freed]: a [free_traj] endpoint whose aux is
      [Freed] has a quiescent allocator. *)
  Lemma free_traj_quiescent_of_freed (frst0 : Ctrl.PF.state) (alloc0 : Alloc.t)
      (n : nat) :
    (exists tg, frst0 = (CheckReady, FreePending tg, alloc0)) ->
    Core.alloc_quiescent alloc0 ->
    snd (fst (fst (Core.free_traj frst0 alloc0 n))) = Freed ->
    Core.alloc_quiescent (snd (Core.free_traj frst0 alloc0 n)).
  Proof.
    intros Hentry Hq0 Hfreed.
    pose proof (free_traj_inflight_inv frst0 alloc0 n Hentry Hq0) as [Hqa [Hfree Hph]].
    unfold Core.alloc_quiescent. split; [exact Hqa|].
    destruct (fst (fst (fst (Core.free_traj frst0 alloc0 n)))) eqn:HphE.
    - exact Hfree.
    - exact Hfree.
    - rewrite Hfreed in Hph. discriminate Hph.
    - exact Hfree.
  Qed.

  (** [free_quiescent_at_freed]: in a [CtlFree1]/[CtlFree2] state whose
      protocol aux is [Freed], the allocator is quiescent. *)
  Lemma free_quiescent_at_freed (s : t) (N : Net ctx.A) :
    rep_inv_phase s N ->
    (Ctrl.cu_ctl s = CtlFree1 \/ Ctrl.cu_ctl s = CtlFree2) ->
    (exists (phase : ChannelPhase) (alloc0 : Alloc.t),
       Ctrl.cu_proto s = Ctrl.PLFree (phase, Freed, alloc0)) ->
    Core.alloc_quiescent (Ctrl.cu_alloc s).
  Proof.
    intros Hinv Hctl [phase [alloc0' Hproto']].
    unfold rep_inv_phase, Core.rep_inv_phase in Hinv.
    destruct Hctl as [Hc | Hc].
    - rewrite Hc in Hinv. destruct Hinv as [_ H].
      destruct H as [tg H]. destruct H as [frst0 H]. destruct H as [alloc0 H].
      destruct H as [n H].
      destruct H as [Hproto H]. destruct H as [Halloc H].
      destruct H as [Hfrst0 H]. destruct H as [Hq0 Hrest].
      rewrite Hproto in Hproto'. injection Hproto' as Haux.
      assert (Hex : exists tg0, frst0 = (CheckReady, FreePending tg0, alloc0))
        by (exists tg; exact Hfrst0).
      assert (Hfreed : snd (fst (fst (Core.free_traj frst0 alloc0 n))) = Freed).
      { rewrite Haux. reflexivity. }
      rewrite Halloc. eapply free_traj_quiescent_of_freed; eauto.
    - rewrite Hc in Hinv. destruct Hinv as [_ H].
      destruct H as [tg H]. destruct H as [frst0 H]. destruct H as [alloc0 H].
      destruct H as [n H].
      destruct H as [Hproto H]. destruct H as [Halloc H].
      destruct H as [Hfrst0 H]. destruct H as [Hq0 Hrest].
      rewrite Hproto in Hproto'. injection Hproto' as Haux.
      assert (Hex : exists tg0, frst0 = (CheckReady, FreePending tg0, alloc0))
        by (exists tg; exact Hfrst0).
      assert (Hfreed : snd (fst (fst (Core.free_traj frst0 alloc0 n))) = Freed).
      { rewrite Haux. reflexivity. }
      rewrite Halloc. eapply free_traj_quiescent_of_freed; eauto.
  Qed.

  (** [get_traj_rd]: the reader-state component of a [get_traj] endpoint is
      the entry state's (every [PG.pstep] preserves it). *)
  Lemma get_traj_rd (gst0 : Ctrl.PG.state) (stor0 : Stor.t) (n : nat) :
    snd (fst (Core.get_traj gst0 stor0 n)) = snd gst0.
  Proof.
    induction n as [| n IH].
    - reflexivity.
    - cbn [Core.get_traj].
      destruct (Core.get_traj gst0 stor0 n) as [gst live] eqn:Htraj.
      destruct gst as [a b].
      destruct a as [[ph rq] stor].
      cbn in IH. rewrite IH.
      destruct ph as [| | |]; cbn [Ctrl.PG.pstep]; cbn.
      all: try reflexivity.
      destruct (Ctrl.PG.Rp.out live (Ctrl.PG.Rq.req rq)); reflexivity.
  Qed.

  (** [canon_pair_cases]: [canon_pair] equality means the two pairs are
      equal up to swapping. *)
  Lemma canon_pair_cases (p q : nat * nat) :
    Core.canon_pair q = Core.canon_pair p -> q = p \/ q = (snd p, fst p).
  Proof.
    destruct p as [c d]; destruct q as [a b]; intros H.
    unfold Core.canon_pair in H. cbn in H. injection H as Hmin Hmax.
    destruct (Nat.le_ge_cases a b) as [Hab|Hab];
    destruct (Nat.le_ge_cases c d) as [Hcd|Hcd].
    - rewrite Nat.min_l in Hmin by exact Hab. rewrite Nat.max_r in Hmax by exact Hab.
      rewrite Nat.min_l in Hmin by exact Hcd. rewrite Nat.max_r in Hmax by exact Hcd.
      left. cbn. rewrite Hmin, Hmax. reflexivity.
    - rewrite Nat.min_l in Hmin by exact Hab. rewrite Nat.max_r in Hmax by exact Hab.
      rewrite Nat.min_r in Hmin by exact Hcd. rewrite Nat.max_l in Hmax by exact Hcd.
      right. cbn. rewrite Hmin, Hmax. reflexivity.
    - rewrite Nat.min_r in Hmin by exact Hab. rewrite Nat.max_l in Hmax by exact Hab.
      rewrite Nat.min_l in Hmin by exact Hcd. rewrite Nat.max_r in Hmax by exact Hcd.
      right. cbn. rewrite Hmin, Hmax. reflexivity.
    - rewrite Nat.min_r in Hmin by exact Hab. rewrite Nat.max_l in Hmax by exact Hab.
      rewrite Nat.min_r in Hmin by exact Hcd. rewrite Nat.max_l in Hmax by exact Hcd.
      left. cbn. rewrite Hmin, Hmax. reflexivity.
  Qed.

  (** [canon_excl]: exclusion of both orientations of [p] from [l]
      implies exclusion of [canon_pair p] from the canonicalized [l]. *)
  Lemma canon_excl (p : nat * nat) (l : list (nat * nat)) :
    ~ In p l -> ~ In (snd p, fst p) l ->
    ~ In (Core.canon_pair p) (map Core.canon_pair l).
  Proof.
    intros Hp Hswap Hin.
    apply in_map_iff in Hin.
    destruct Hin as [q [Hq Hqin]].
    destruct (canon_pair_cases p q Hq) as [->|Hqswap].
    - exact (Hp Hqin).
    - apply Hswap. rewrite <- Hqswap. exact Hqin.
  Qed.

  (** [get_traj_loaded_excl]: along a [get_traj] from the entry joint
      state, once the aux state is [Loaded p], the live storage stores
      neither [p] nor its swapped orientation, and is quiescent on
      both ports. The [Loaded] transition is the [Done] step, whose
      successor is the idle step [Stor.step live None None] pinned by
      [Stor.get_out_removes]; subsequent steps from a [Loaded] aux
      take [resp_in = None] and are idle no-ops by [Stor.idle_noop]. *)
  Lemma get_traj_loaded_excl (stor0 : Stor.t) (rd0 : Rd.t) (n : nat) :
    forall (gst : Ctrl.PG.state) (live : Stor.t),
      Core.get_traj (CheckReady, NotLoaded, stor0, rd0) stor0 n = (gst, live) ->
      forall p, snd (fst (fst gst)) = Loaded p ->
        ~ In p (Stor.stored live) /\ ~ In (snd p, fst p) (Stor.stored live) /\
        Stor.in_flight_get live = false /\ Stor.in_flight_save live = false.
  Proof.
    induction n as [| n IH]; intros gst live Htraj p Hloaded.
    - injection Htraj as Hgst _. subst gst. cbn in Hloaded. discriminate Hloaded.
    - cbn [Core.get_traj] in Htraj.
      destruct (Core.get_traj (CheckReady, NotLoaded, stor0, rd0) stor0 n)
        as [gst0 live0] eqn:Hrec.
      destruct gst0 as [a b]. destruct a as [[ph rq] snap].
      destruct ph as [| | |]; destruct rq as [| lp]; cbn [Ctrl.PG.pstep] in Htraj.
      all: cbn in Htraj.
      all: cbn in Hloaded.
      7: destruct (Ctrl.PG.Rp.out live0 (Some tt)) as [resp|] eqn:Hout.
      7: destruct resp as [a1 a2 |].
      10: destruct (Ctrl.PG.Rp.out live0 None) as [resp|] eqn:Hout.
      all: cbn in Htraj.
      all: apply pair_equal_spec in Htraj.
      all: destruct Htraj as [Hgst Hlive].
      all: subst gst live.
      all: unfold Ctrl.PG.Rq.step in Hloaded.
      all: cbn in Hloaded.
      all: try discriminate Hloaded.
      all: injection Hloaded as Hpl.
      all: subst p.
      all: change (Ctrl.PG.Rp.step live0 None) with (Stor.step live0 None None).
      all: try (pose proof (IH _ _ eq_refl lp eq_refl) as [H1 [H2 [Hqg Hqs]]];
                rewrite (Stor.idle_noop live0 Hqg Hqs); repeat split; assumption).
      change (Ctrl.PG.Rp.out live0 (Some tt)) with (Stor.get_out live0 (Some tt) None) in Hout.
      pose proof (Stor.get_out_removes live0 a1 a2 Hout) as [H1 [H2 [Hqg Hqs]]].
      cbn.
      repeat split; assumption.
  Qed.

  (** [get_terminal]: at a done [CtlGet] state, the fetched pair is
      recorded in the [Loaded] protocol state, the protocol and storage are
      the [get_traj] endpoint, the loader's reader state is the frozen
      [rd0], and the fetched pair is excluded (in canonical form) from
      the live storage [Ctrl.cu_stor s] — the exclusion conjunct of
      [Core.stored_sub_excl]. Note the [stor'] in the [Loaded] joint
      state is the snapshot component, not the live storage; the
      exclusion is about the live endpoint [snd (get_traj ...)], via
      [get_traj_loaded_excl]. *)
  Lemma get_terminal (s : t) (N : Net ctx.A) :
    rep_inv_phase s N ->
    Ctrl.cu_ctl s = CtlGet ->
    Ctrl.ctl_get_done s = true ->
    exists (phase : ChannelPhase) (p : nat * nat) (stor' : Stor.t)
           (rd0 : Rd.t),
      Ctrl.cu_proto s = Ctrl.PLGet (phase, Loaded p, stor', rd0) /\
      Loader.rd_state (Ctrl.cu_load s) = rd0 /\
      ~ In (Core.canon_pair p) (map Core.canon_pair (Stor.stored (Ctrl.cu_stor s))) /\
      exists (gst0 : Ctrl.PG.state) (stor0 : Stor.t) (n : nat),
        gst0 = (CheckReady, NotLoaded, stor0, rd0) /\
        Ctrl.cu_proto s = Ctrl.PLGet (fst (Core.get_traj gst0 stor0 n)) /\
        Ctrl.cu_stor s = snd (Core.get_traj gst0 stor0 n).
  Proof.
    intros Hinv Hctl Hdone.
    destruct (Ctrl.ctl_get_done_loaded s Hdone) as [phase [stor' [rd [p Hproto']]]].
    unfold rep_inv_phase, Core.rep_inv_phase in Hinv.
    rewrite Hctl in Hinv. destruct Hinv as [_ H].
    destruct H as [gst0 H]. destruct H as [stor0 H]. destruct H as [rd0 H].
    destruct H as [n H].
    destruct H as [Hproto H]. destruct H as [Hstor H]. destruct H as [Hgst0 H].
    destruct H as [Hsub H]. destruct H as [Hq H]. destruct H as [Ha H].
    destruct H as [Hnet H]. destruct H as [Hfired H]. destruct H as [_ Hrd _].
    assert (Hrd_eq : rd = rd0).
    { assert (Heq : fst (Core.get_traj gst0 stor0 n) = (phase, Loaded p, stor', rd)).
      { rewrite Hproto in Hproto'. injection Hproto' as Heq. exact Heq. }
      pose proof (get_traj_rd gst0 stor0 n) as Hrdtr.
      rewrite Heq in Hrdtr. rewrite Hgst0 in Hrdtr. cbn in Hrdtr. exact Hrdtr. }
    rewrite Hrd_eq in Hproto'.
    exists phase, p, stor', rd0.
    split; [exact Hproto'|].
    destruct Hrd as [Hrd _].
    split; [exact Hrd|].
    assert (Htraj : Core.get_traj gst0 stor0 n = ((phase, Loaded p, stor', rd0), Ctrl.cu_stor s)).
    { destruct (Core.get_traj gst0 stor0 n) as [gst' live'] eqn:E.
      cbn in Hproto, Hstor.
      rewrite Hproto in Hproto'. injection Hproto' as Hg'.
      rewrite Hg'. rewrite <- Hstor. reflexivity. }
    rewrite Hgst0 in Htraj.
    pose proof (get_traj_loaded_excl stor0 rd0 n _ _ Htraj p eq_refl) as [Hp [Hswap _]].
    split.
    { apply (canon_excl p (Stor.stored (Ctrl.cu_stor s)) Hp Hswap). }
    exists gst0, stor0, n. repeat split; assumption.
  Qed.

  (**************************************************************************)
  (** ** Entry lemmas (65-S1) *)

  Lemma idle_entry (s : t) (N : Net ctx.A) :
    rep_inv_phase s N ->
    Ctrl.cu_ctl s = CtlIdle ->
    Ctrl.ctl_has_reducible_pair s = true ->
    rep_inv_phase (step s) N.
  Proof.
    intros Hinv Hctl Hpair.
    assert (Hdrive : Ctrl.cu_drive s = s).
    { unfold Ctrl.cu_drive. rewrite Hctl. destruct (Ctrl.cu_proto s); reflexivity. }
    assert (Hctl_drive : Ctrl.cu_ctl (Ctrl.cu_drive s) = CtlIdle)
      by (rewrite Hdrive; exact Hctl).
    pose proof (step_idle_eval s Hctl_drive) as Hstep.
    rewrite Hstep, Hdrive, Hpair.
    unfold rep_inv_phase, Core.rep_inv_phase in Hinv |- *.
    rewrite Hctl in Hinv. cbn in Hinv |- *.
    destruct Hinv as [Hwf [Hsub [Haq [Hsq [H [fired [Hmem Hlab]]]]]]].
    split; [exact Hwf|].
    exists (Ctrl.init_get_proto s), (Ctrl.cu_stor s),
           (Loader.rd_state (Ctrl.cu_load s)), 0.
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact Hsub|]. split; [exact Hsq|].
    split; [exact Haq|].
    exists H, fired. split; [exact Hmem|]. split; [reflexivity|]. exact Hlab.
  Qed.

  Lemma apply_entry (s : t) (N : Net ctx.A) :
    rep_inv_phase s N ->
    Ctrl.cu_ctl s = CtlApply ->
    Ctrl.ctl_apply_done s = true ->
    rep_inv_phase (step s) N.
  Proof.
    intros Hinv Hctl Hdone.
    assert (Hdrive_carry : Ctrl.cu_alloc (Ctrl.cu_drive s) = Ctrl.cu_alloc s /\
      Ctrl.cu_stor (Ctrl.cu_drive s) = Ctrl.cu_stor s /\
      Ctrl.cu_load (Ctrl.cu_drive s) = Ctrl.cu_load s /\
      Ctrl.cu_red (Ctrl.cu_drive s) = Ctrl.cu_red s /\
      Ctrl.cu_rhs (Ctrl.cu_drive s) = Ctrl.cu_rhs s /\
      Ctrl.ctl_apply_done (Ctrl.cu_drive s) = true).
    { unfold Ctrl.cu_drive. rewrite Hctl.
      destruct (Ctrl.cu_proto s) eqn:E.
      - cbn. repeat split; try reflexivity.
        unfold Ctrl.ctl_apply_done in *. exact (Processor.done_sticky _ Hdone).
      - repeat split; try reflexivity. exact Hdone.
      - repeat split; try reflexivity. exact Hdone.
      - repeat split; try reflexivity. exact Hdone.
      - repeat split; try reflexivity. exact Hdone. }
    destruct Hdrive_carry as [Hd_alloc [Hd_stor [Hd_load [Hd_red [Hd_rhs Hd_done]]]]].
    assert (Hctl_drive : Ctrl.cu_ctl (Ctrl.cu_drive s) = CtlApply).
    { unfold Ctrl.cu_drive. rewrite Hctl.
      destruct (Ctrl.cu_proto s) eqn:E; cbn; try reflexivity.
      - exact Hctl.
      - exact Hctl.
      - exact Hctl.
      - exact Hctl. }
    pose proof (step_apply_eval s Hctl_drive) as Hstep.
    rewrite Hstep, Hd_done.
    unfold rep_inv_phase, Core.rep_inv_phase in Hinv |- *.
    rewrite Hctl in Hinv. cbn in Hinv |- *.
    destruct Hinv as [Hwf [d [wr0 [st0 [k [Hproc [Hpost [Hsub [Hsq Haq]]]]]]]]].
    split; [exact Hwf|].
    exists (Ctrl.free_target (Ctrl.cu_drive s)),
           (Ctrl.init_free_proto (Ctrl.cu_drive s)), (Ctrl.cu_alloc s), 0.
    split; [reflexivity|].
    split; [rewrite Hd_alloc; reflexivity|].
    split; [unfold Ctrl.init_free_proto; rewrite Hd_alloc; reflexivity|].
    split; [exact Haq|].
    assert (Hpost' : Core.post_history
      {| IS.Ctrl.cu_ctl := CtlFree1;
         IS.Ctrl.cu_proto := Ctrl.PLFree (Ctrl.init_free_proto (Ctrl.cu_drive s));
         IS.Ctrl.cu_alloc := Ctrl.cu_alloc (Ctrl.cu_drive s);
         IS.Ctrl.cu_stor := Ctrl.cu_stor (Ctrl.cu_drive s);
         IS.Ctrl.cu_load := Ctrl.cu_load (Ctrl.cu_drive s);
         IS.Ctrl.cu_red := Ctrl.cu_red (Ctrl.cu_drive s);
         IS.Ctrl.cu_proc := Ctrl.cu_proc (Ctrl.cu_drive s);
         IS.Ctrl.cu_rhs := Ctrl.cu_rhs (Ctrl.cu_drive s) |} N).
    { unfold Core.post_history in Hpost |- *.
      destruct Hpost as [Hpost|Hpost].
      - destruct Hpost as [Npre [H [fired_pre [fired_hist [a1 [a2 [r [pa1 [pa2 [alpha [beta Hc]]]]]]]]]]].
        destruct Hc as [Hsplice [Hla [Hlb [Hap [Hmem [Hlab1 Hlab2]]]]]].
        left. exists Npre, H, fired_pre, fired_hist, a1, a2, r, pa1, pa2, alpha, beta.
        split; [exact Hsplice|]. split; [exact Hla|]. split; [exact Hlb|]. split; [exact Hap|].
        split; [unfold Core.mem_represents_rd in Hmem |- *; cbn; rewrite Hd_load; exact Hmem|].
        split; [exact Hlab1|exact Hlab2].
      - destruct Hpost as [H [fired [Hmem Hlab]]].
        right. exists H, fired.
        split; [unfold Core.mem_represents_rd in Hmem |- *; cbn; rewrite Hd_load; exact Hmem|].
        exact Hlab. }
    split; [exact Hpost'|].
    split; [unfold Core.stored_sub in Hsub |- *; cbn; rewrite Hd_stor; exact Hsub|].
    rewrite Hd_stor. exact Hsq.
  Qed.

  Lemma free_traj_pending2_mono (frst0 : Ctrl.PF.state) (alloc0 : Alloc.t)
      (n : nat) :
    1 <=? Ctrl.PF.Rq.progress (snd (fst (fst (Core.free_traj frst0 alloc0 n)))) = true ->
    1 <=? Ctrl.PF.Rq.progress
           (snd (fst (fst (Core.free_traj frst0 alloc0 (S n))))) = true.
  Proof.
    intros H.
    cbn [Core.free_traj].
    destruct (Core.free_traj frst0 alloc0 n) as [[ [ph rq] snap] live] eqn:E.
    cbn [Ctrl.PF.Rq.progress] in H.
    destruct ph as [| | |]; destruct rq as [t | t |].
    all: try (cbn in H; discriminate H).
    all: try (destruct t as [b sz]).
    all: cbn [Ctrl.PF.pstep Ctrl.PF.Rq.step Ctrl.PF.Rq.req
              Ctrl.PF.Rq.progress Ctrl.PF.Rq.consume].
    all: try reflexivity.
    - destruct (Ctrl.PF.Rp.out live (Some (b, sz))); reflexivity.
    - destruct (Ctrl.PF.Rp.out live None); reflexivity.
  Qed.

  Lemma free1_entry (s : t) (N : Net ctx.A) :
    rep_inv_phase s N ->
    Ctrl.cu_ctl s = CtlFree1 ->
    Ctrl.ctl_free1_done s = true ->
    rep_inv_phase (step s) N.
  Proof.
    intros Hinv Hctl Hdone.
    unfold rep_inv_phase, Core.rep_inv_phase in Hinv.
    rewrite Hctl in Hinv. cbn in Hinv.
    destruct Hinv as [Hwf Hrest].
    destruct Hrest as [tg [frst0 [alloc0 [n [Hproto [Halloc [Hfrst0 [Hq0 [Hpost [Hsub Hsq]]]]]]]]]].
    destruct (Core.free_traj frst0 alloc0 n) as [frst live] eqn:Etraj.
    assert (Hdrive : Ctrl.cu_proto (Ctrl.cu_drive s)
                       = Ctrl.PLFree (fst (Core.free_traj frst0 alloc0 (S n))) /\
                     Ctrl.cu_alloc (Ctrl.cu_drive s)
                       = snd (Core.free_traj frst0 alloc0 (S n)) /\
                     Ctrl.cu_stor (Ctrl.cu_drive s) = Ctrl.cu_stor s /\
                     Ctrl.cu_load (Ctrl.cu_drive s) = Ctrl.cu_load s /\
                     Ctrl.cu_red (Ctrl.cu_drive s) = Ctrl.cu_red s /\
                     Ctrl.cu_proc (Ctrl.cu_drive s) = Ctrl.cu_proc s /\
                     Ctrl.cu_rhs (Ctrl.cu_drive s) = Ctrl.cu_rhs s).
    { unfold Ctrl.cu_drive. rewrite Hctl, Hproto. cbn [Core.free_traj].
      rewrite Etraj. repeat (rewrite let_pair_eq). cbn [Ctrl.PF.Rp.step].
      cbn in Hproto, Halloc. rewrite Halloc. cbn [Ctrl.PF.Rp.step].
      repeat split; reflexivity. }
    destruct Hdrive as [Hdp [Hda [Hdst [Hdl [Hdr [Hdc Hdrh]]]]]].
    assert (Haux_n : 1 <=? Ctrl.PF.Rq.progress
                       (snd (fst (fst (Core.free_traj frst0 alloc0 n)))) = true).
    { rewrite Etraj. unfold Ctrl.ctl_free1_done, Ctrl.free_aux in Hdone.
      rewrite Hproto in Hdone. cbn in Hdone. exact Hdone. }
    pose proof (free_traj_pending2_mono frst0 alloc0 n Haux_n) as Hmono.
    assert (Hdone_drive : Ctrl.ctl_free1_done (Ctrl.cu_drive s) = true).
    { unfold Ctrl.ctl_free1_done, Ctrl.free_aux. rewrite Hdp. exact Hmono. }
    assert (Hctl_drive : Ctrl.cu_ctl (Ctrl.cu_drive s) = CtlFree1)
      by (unfold Ctrl.cu_drive; rewrite Hctl;
          destruct (Ctrl.cu_proto s) as [| | | frst' |];
          [exact Hctl|exact Hctl|exact Hctl|
           destruct (Ctrl.PF.pstep frst' (Ctrl.cu_alloc s)); reflexivity|
           exact Hctl]).
    unfold step, Core.step, Ctrl.cu_step. cbv zeta.
    rewrite Hctl_drive, Hdone_drive. cbn.
    unfold rep_inv_phase, Core.rep_inv_phase. cbn.
    split; [exact Hwf|].
    exists tg, frst0, alloc0, (S n).
    split; [exact Hdp|]. split; [exact Hda|]. split; [exact Hfrst0|].
    split; [exact Hq0|].
    assert (Hpost' : Core.post_history
      {| IS.Ctrl.cu_ctl := CtlFree2;
         IS.Ctrl.cu_proto := Ctrl.cu_proto (Ctrl.cu_drive s);
         IS.Ctrl.cu_alloc := Ctrl.cu_alloc (Ctrl.cu_drive s);
         IS.Ctrl.cu_stor := Ctrl.cu_stor (Ctrl.cu_drive s);
         IS.Ctrl.cu_load := Ctrl.cu_load (Ctrl.cu_drive s);
         IS.Ctrl.cu_red := Ctrl.cu_red (Ctrl.cu_drive s);
         IS.Ctrl.cu_proc := Ctrl.cu_proc (Ctrl.cu_drive s);
         IS.Ctrl.cu_rhs := Ctrl.cu_rhs (Ctrl.cu_drive s) |} N).
    { unfold Core.post_history in Hpost |- *.
      destruct Hpost as [Hpost|Hpost].
      - destruct Hpost as [Npre [H [fired_pre [fired_hist [a1 [a2 [r [pa1 [pa2 [alpha [beta Hc]]]]]]]]]]].
        destruct Hc as [Hsplice [Hla [Hlb [Hap [Hmem [Hlab1 Hlab2]]]]]].
        left. exists Npre, H, fired_pre, fired_hist, a1, a2, r, pa1, pa2, alpha, beta.
        split; [exact Hsplice|]. split; [exact Hla|]. split; [exact Hlb|]. split; [exact Hap|].
        split; [unfold Core.mem_represents_rd in Hmem |- *; cbn; rewrite Hdl; exact Hmem|].
        split; [exact Hlab1|exact Hlab2].
      - destruct Hpost as [H [fired [Hmem Hlab]]].
        right. exists H, fired.
        split; [unfold Core.mem_represents_rd in Hmem |- *; cbn; rewrite Hdl; exact Hmem|].
        exact Hlab. }
    split; [exact Hpost'|].
    split; [unfold Core.stored_sub in Hsub |- *; cbn; rewrite Hdst; exact Hsub|].
    rewrite Hdst. exact Hsq.
  Qed.

  Lemma free_traj_freed_mono (frst0 : Ctrl.PF.state) (alloc0 : Alloc.t)
      (n : nat) :
    snd (fst (fst (Core.free_traj frst0 alloc0 n))) = Freed ->
    snd (fst (fst (Core.free_traj frst0 alloc0 (S n)))) = Freed.
  Proof.
    intros H.
    cbn [Core.free_traj].
    destruct (Core.free_traj frst0 alloc0 n) as [[ [ph rq] snap] live] eqn:E.
    cbn in H.
    destruct ph as [| | |]; destruct rq as [t | t |].
    all: try discriminate H.
    all: try (destruct t as [b sz]).
    all: cbn [Ctrl.PF.pstep Ctrl.PF.Rq.step Ctrl.PF.Rq.req
              Ctrl.PF.Rq.progress Ctrl.PF.Rq.consume].
    all: try reflexivity.
    all: destruct (Ctrl.PF.Rp.out live None); reflexivity.
  Qed.

  Lemma free2_entry (s : t) (N : Net ctx.A) :
    rep_inv_phase s N ->
    Ctrl.cu_ctl s = CtlFree2 ->
    Ctrl.ctl_free2_done s = true ->
    rep_inv_phase (step s) N.
  Proof.
    intros Hinv Hctl Hdone.
    unfold rep_inv_phase, Core.rep_inv_phase in Hinv.
    rewrite Hctl in Hinv. cbn in Hinv.
    destruct Hinv as [Hwf Hrest].
    destruct Hrest as [tg [frst0 [alloc0 [n [Hproto [Halloc [Hfrst0 [Hq0 [Hpost [Hsub Hsq]]]]]]]]]].
    destruct (Core.free_traj frst0 alloc0 n) as [frst live] eqn:Etraj.
    assert (Hdrive : Ctrl.cu_proto (Ctrl.cu_drive s)
                       = Ctrl.PLFree (fst (Core.free_traj frst0 alloc0 (S n))) /\
                     Ctrl.cu_alloc (Ctrl.cu_drive s)
                       = snd (Core.free_traj frst0 alloc0 (S n)) /\
                     Ctrl.cu_stor (Ctrl.cu_drive s) = Ctrl.cu_stor s /\
                     Ctrl.cu_load (Ctrl.cu_drive s) = Ctrl.cu_load s /\
                     Ctrl.cu_red (Ctrl.cu_drive s) = Ctrl.cu_red s /\
                     Ctrl.cu_proc (Ctrl.cu_drive s) = Ctrl.cu_proc s /\
                     Ctrl.cu_rhs (Ctrl.cu_drive s) = Ctrl.cu_rhs s).
    { unfold Ctrl.cu_drive. rewrite Hctl, Hproto. cbn [Core.free_traj].
      rewrite Etraj. repeat (rewrite let_pair_eq). cbn [Ctrl.PF.Rp.step].
      cbn in Hproto, Halloc. rewrite Halloc. cbn [Ctrl.PF.Rp.step].
      repeat split; reflexivity. }
    destruct Hdrive as [Hdp [Hda [Hdst [Hdl [Hdr [Hdc Hdrh]]]]]].
    assert (Hfreed_n : snd (fst (fst (Core.free_traj frst0 alloc0 n))) = Freed).
    { rewrite Etraj. unfold Ctrl.ctl_free2_done, Ctrl.free_aux in Hdone.
      rewrite Hproto in Hdone. cbn in Hdone.
      destruct frst as [[ph rq] snap]; destruct rq as [t | t |]; cbn in Hdone;
      try discriminate Hdone; reflexivity. }
    pose proof (free_traj_freed_mono frst0 alloc0 n Hfreed_n) as Hfreed_S.
    assert (Haq_drive : Core.alloc_quiescent (Ctrl.cu_alloc (Ctrl.cu_drive s))).
    { rewrite Hda. eapply free_traj_quiescent_of_freed;
        [exists tg; exact Hfrst0 | exact Hq0 | exact Hfreed_S]. }
    assert (Hdone_drive : Ctrl.ctl_free2_done (Ctrl.cu_drive s) = true).
    { unfold Ctrl.ctl_free2_done, Ctrl.free_aux. rewrite Hdp. cbn.
      cbv zeta. rewrite Etraj. cbn [fst snd].
      rewrite Etraj in Hfreed_n. cbn in Hfreed_n.
      destruct frst as [[ph rq] snap]. cbn in Hfreed_n.
      destruct rq as [t | t |]; try discriminate Hfreed_n.
      cbn [Ctrl.PF.pstep Ctrl.PF.Rq.req Ctrl.PF.Rq.consume Ctrl.PF.Rq.progress].
      destruct ph as [| | |]; cbn [Ctrl.PF.Rq.step Ctrl.PF.Rq.progress];
        try reflexivity.
      destruct (Ctrl.PF.Rp.out live None); reflexivity. }
    assert (Hctl_drive : Ctrl.cu_ctl (Ctrl.cu_drive s) = CtlFree2)
      by (unfold Ctrl.cu_drive; rewrite Hctl;
          destruct (Ctrl.cu_proto s) as [| | | frst' |];
          [exact Hctl|exact Hctl|exact Hctl|
           destruct (Ctrl.PF.pstep frst' (Ctrl.cu_alloc s)); reflexivity|
           exact Hctl]).
    unfold step, Core.step, Ctrl.cu_step. cbv zeta.
    rewrite Hctl_drive, Hdone_drive. cbn.
    unfold rep_inv_phase, Core.rep_inv_phase. cbn.
    split; [exact Hwf|].
    exists (Ctrl.cu_stor s).
    split; [unfold Ctrl.init_save_proto, Ctrl.save_pair; cbn; reflexivity|].
    split; [rewrite Hdst; reflexivity|].
    split; [exact Hsq|].
    split; [exact Haq_drive|].
    assert (Hpost' : Core.post_history
      {| IS.Ctrl.cu_ctl := CtlSave;
         IS.Ctrl.cu_proto := Ctrl.PLSave (Ctrl.init_save_proto (Ctrl.cu_drive s));
         IS.Ctrl.cu_alloc := Ctrl.cu_alloc (Ctrl.cu_drive s);
         IS.Ctrl.cu_stor := Ctrl.cu_stor (Ctrl.cu_drive s);
         IS.Ctrl.cu_load := Ctrl.cu_load (Ctrl.cu_drive s);
         IS.Ctrl.cu_red := Ctrl.cu_red (Ctrl.cu_drive s);
         IS.Ctrl.cu_proc := Ctrl.cu_proc (Ctrl.cu_drive s);
         IS.Ctrl.cu_rhs := Ctrl.cu_rhs (Ctrl.cu_drive s) |} N).
    { unfold Core.post_history in Hpost |- *.
      destruct Hpost as [Hpost|Hpost].
      - destruct Hpost as [Npre [H [fired_pre [fired_hist [a1 [a2 [r [pa1 [pa2 [alpha [beta Hc]]]]]]]]]]].
        destruct Hc as [Hsplice [Hla [Hlb [Hap [Hmem [Hlab1 Hlab2]]]]]].
        left. exists Npre, H, fired_pre, fired_hist, a1, a2, r, pa1, pa2, alpha, beta.
        split; [exact Hsplice|]. split; [exact Hla|]. split; [exact Hlb|]. split; [exact Hap|].
        split; [unfold Core.mem_represents_rd in Hmem |- *; cbn; rewrite Hdl; exact Hmem|].
        split; [exact Hlab1|exact Hlab2].
      - destruct Hpost as [H [fired [Hmem Hlab]]].
        right. exists H, fired.
        split; [unfold Core.mem_represents_rd in Hmem |- *; cbn; rewrite Hdl; exact Hmem|].
        exact Hlab. }
    split; [exact Hpost'|].
    unfold Core.stored_sub in Hsub |- *; cbn; rewrite Hdst; exact Hsub.
  Qed.

  Lemma filter_lookup_none (P : (nat * ctx.A) -> bool) (l : list (nat * ctx.A)) (a : nat) :
    agent_label_lookup ctx.A a l = None ->
    agent_label_lookup ctx.A a (filter P l) = None.
  Proof.
    induction l as [| (id, la) l IH]; intros H; simpl in *.
    - reflexivity.
    - destruct (Nat.eqb id a) eqn:Heq; [discriminate H|].
      cbn [agent_label_lookup].
      destruct (P (id, la)).
      + cbn [agent_label_lookup]. rewrite Heq. apply IH. exact H.
      + apply IH. exact H.
  Qed.

  Lemma fresh_lookup_none (Npre : Net ctx.A) (l : list (nat * ctx.A)) (a : nat) :
    (forall x la, In (x, la) l -> fresh_id ctx.A Npre x <> a) ->
    agent_label_lookup ctx.A a
      (map (fun p => (fresh_id ctx.A Npre (fst p), snd p)) l) = None.
  Proof.
    induction l as [| (x, la) rest IH]; intros Hfresh; simpl.
    - reflexivity.
    - destruct (Nat.eqb (fresh_id ctx.A Npre x) a) eqn:Heq.
      + exfalso. apply (proj1 (Nat.eqb_eq _ _)) in Heq.
        exact (Hfresh x la (or_introl eq_refl) Heq).
      + apply IH. intros y lb Hy. apply (Hfresh y lb). right. exact Hy.
  Qed.

  Lemma raw_splice_agent_label_none_transfer (Npre : Net ctx.A) (a1 a2 : nat)
      (r : Rule ctx.A) (a : nat) :
    agent_label ctx.A Npre a = None ->
    a <> a1 -> a <> a2 ->
    (forall x la, In (x, la) (nt_agents (ru_rhs r)) -> fresh_id ctx.A Npre x <> a) ->
    agent_label ctx.A (raw_splice ctx.A (sys_arity reducer_cfg.S) Npre a1 a2 r) a = None.
  Proof.
    intros Hnone Ha1 Ha2 Hfresh.
    unfold agent_label, raw_splice, splice_agents.
    cbn [nt_agents].
    rewrite agent_label_lookup_app.
    assert (Hfilt : agent_label_lookup ctx.A a
        (filter (fun p => negb (Nat.eqb (fst p) a1) && negb (Nat.eqb (fst p) a2))
           (nt_agents Npre)) = None).
    { apply (filter_lookup_none _ (nt_agents Npre) a). unfold agent_label in Hnone. exact Hnone. }
    rewrite Hfilt. simpl.
    apply (fresh_lookup_none Npre (nt_agents (ru_rhs r)) a Hfresh).
  Qed.

  Lemma filter_lookup_none_all (P : (nat * ctx.A) -> bool) (l : list (nat * ctx.A)) (a : nat) :
    (forall la, P (a, la) = false) ->
    agent_label_lookup ctx.A a (filter P l) = None.
  Proof.
    induction l as [| (id, la) l IH]; intros HP; simpl.
    - reflexivity.
    - destruct (Nat.eqb id a) eqn:Heq.
      + apply (proj1 (Nat.eqb_eq id a)) in Heq. subst id.
        rewrite (HP la). apply IH. exact HP.
      + destruct (P (id, la)).
        * cbn [agent_label_lookup]. rewrite Heq. apply IH. exact HP.
        * apply IH. exact HP.
  Qed.

  Lemma raw_splice_agent_label_fired (Npre : Net ctx.A) (a1 a2 : nat) (r : Rule ctx.A) :
    has_agent ctx.A Npre a1 -> has_agent ctx.A Npre a2 ->
    agent_label ctx.A (raw_splice ctx.A (sys_arity reducer_cfg.S) Npre a1 a2 r) a1 = None /\
    agent_label ctx.A (raw_splice ctx.A (sys_arity reducer_cfg.S) Npre a1 a2 r) a2 = None.
  Proof.
    intros Ha1 Ha2.
    assert (Hle1 : a1 <= max_agent_id ctx.A Npre)
      by (apply (agent_id_le_max_agent_id ctx.A Npre a1 Ha1)).
    assert (Hle2 : a2 <= max_agent_id ctx.A Npre)
      by (apply (agent_id_le_max_agent_id ctx.A Npre a2 Ha2)).
    assert (Hf1 : agent_label ctx.A (raw_splice ctx.A (sys_arity reducer_cfg.S) Npre a1 a2 r) a1 = None).
    { unfold agent_label, raw_splice, splice_agents. cbn [nt_agents].
      rewrite agent_label_lookup_app.
      assert (Hfilt : agent_label_lookup ctx.A a1
          (filter (fun p => negb (Nat.eqb (fst p) a1) && negb (Nat.eqb (fst p) a2))
             (nt_agents Npre)) = None).
      { apply (filter_lookup_none_all _ (nt_agents Npre) a1).
        intros la. cbn. rewrite (proj2 (Nat.eqb_eq a1 a1) eq_refl). reflexivity. }
      rewrite Hfilt. simpl.
      apply (fresh_lookup_none Npre (nt_agents (ru_rhs r)) a1).
      intros x la _. pose proof (fresh_id_gt_max ctx.A Npre x). lia. }
    assert (Hf2 : agent_label ctx.A (raw_splice ctx.A (sys_arity reducer_cfg.S) Npre a1 a2 r) a2 = None).
    { unfold agent_label, raw_splice, splice_agents. cbn [nt_agents].
      rewrite agent_label_lookup_app.
      assert (Hfilt : agent_label_lookup ctx.A a2
          (filter (fun p => negb (Nat.eqb (fst p) a1) && negb (Nat.eqb (fst p) a2))
             (nt_agents Npre)) = None).
      { apply (filter_lookup_none_all _ (nt_agents Npre) a2).
        intros la. cbn. rewrite (proj2 (Nat.eqb_eq a2 a2) eq_refl).
        apply andb_false_r. }
      rewrite Hfilt. simpl.
      apply (fresh_lookup_none Npre (nt_agents (ru_rhs r)) a2).
      intros x la _. pose proof (fresh_id_gt_max ctx.A Npre x). lia. }
    split; assumption.
  Qed.

  Lemma save_entry (s : t) (N : Net ctx.A) :
    rep_inv_phase s N ->
    Ctrl.cu_ctl s = CtlSave ->
    rep_inv_phase (step s) N.
  Proof.
    intros Hinv Hctl.
    unfold rep_inv_phase, Core.rep_inv_phase in Hinv.
    rewrite Hctl in Hinv. cbn in Hinv.
    destruct Hinv as [Hwf Hrest].
    destruct Hrest as [stor0 [Hproto [Hstor [Hsq [Haq Hpost]]]]].
    assert (Hdrive : Ctrl.cu_stor (Ctrl.cu_drive s) = Ctrl.cu_stor s /\
                     Ctrl.cu_alloc (Ctrl.cu_drive s) = Ctrl.cu_alloc s /\
                     Ctrl.cu_load (Ctrl.cu_drive s) = Ctrl.cu_load s /\
                     Ctrl.cu_red (Ctrl.cu_drive s) = Ctrl.cu_red s /\
                     Ctrl.cu_proc (Ctrl.cu_drive s) = Ctrl.cu_proc s /\
                     Ctrl.cu_rhs (Ctrl.cu_drive s) = Ctrl.cu_rhs s).
    { unfold Ctrl.cu_drive. rewrite Hctl, Hproto.
      unfold Ctrl.init_save_proto. cbn [Ctrl.PS.pstep].
      rewrite Hstor. unfold Core.stor_quiescent in Hsq. cbn.
      pose proof (Stor.idle_noop stor0 (proj1 Hsq) (proj2 Hsq)) as Hidle.
      split; [exact Hidle|]. repeat split; reflexivity. }
    destruct Hdrive as [Hdst [Hda [Hdl [Hdr [Hdc Hdrh]]]]].
    assert (Hctl_drive : Ctrl.cu_ctl (Ctrl.cu_drive s) = CtlSave)
      by (unfold Ctrl.cu_drive; rewrite Hctl;
          destruct (Ctrl.cu_proto s) as [| | | | sst];
          [exact Hctl|exact Hctl|exact Hctl|exact Hctl|
           destruct (Ctrl.PS.pstep sst (Ctrl.cu_stor s)); reflexivity]).
    pose proof (step_save_eval s Hctl_drive) as Hstep.
    rewrite Hstep.
    unfold rep_inv_phase, Core.rep_inv_phase. cbn.
    destruct Hpost as [Hpost Hsub].
    split; [exact Hwf|].
    split; [unfold Core.stored_sub; cbn; rewrite Hdst; exact Hsub|].
    split; [rewrite Hda; exact Haq|].
    split; [rewrite Hdst; rewrite Hstor; exact Hsq|].
    unfold Core.post_history in Hpost.
    destruct Hpost as [Hpost|Hpost].
    - destruct Hpost as [Npre [H [fired_pre [fired_hist [a1 [a2 [r [pa1 [pa2 [alpha [beta Hc]]]]]]]]]]].
      destruct Hc as [Hsplice [Hla [Hlb [Hap [Hmem [Hlab1 Hlab2]]]]]].
      assert (Hlab : Core.label_pres H N (fired_hist ++ fired_pre)).
      { intros a la Hin Hnotin.
        assert (Hn1 : ~ In a fired_hist).
        { intro Hx. apply Hnotin. apply in_or_app. left. exact Hx. }
        assert (Hn2 : ~ In a fired_pre).
        { intro Hx. apply Hnotin. apply in_or_app. right. exact Hx. }
        apply Hlab2. apply agent_label_Some_In. apply Hlab1.
        exact Hin. exact Hn1. exact Hn2. }
      exists H, (fired_hist ++ fired_pre).
      split; [unfold Core.mem_represents_rd in Hmem |- *; cbn; rewrite Hdl; exact Hmem|].
      exact Hlab.
    - destruct Hpost as [H [fired [Hmem Hlab]]].
      exists H, fired.
      split; [unfold Core.mem_represents_rd in Hmem |- *; cbn; rewrite Hdl; exact Hmem|].
      exact Hlab.
  Qed.

  Lemma get_traj_stored_sub (stor0 : Stor.t) (rd0 : Rd.t) (n : nat) (N : Net ctx.A) :
    Core.stored_sub_stor stor0 N ->
    forall (gst : Ctrl.PG.state) (live : Stor.t),
      Core.get_traj (CheckReady, NotLoaded, stor0, rd0) stor0 n = (gst, live) ->
      Core.stored_sub_stor live N.
  Proof.
    induction n as [| n IH]; intros Hsub gst live Htraj.
    - injection Htraj as Hgst Hlive. subst gst live. exact Hsub.
    - cbn [Core.get_traj] in Htraj.
      destruct (Core.get_traj (CheckReady, NotLoaded, stor0, rd0) stor0 n)
        as [gst0 live0] eqn:Hrec.
      assert (IHsub : Core.stored_sub_stor live0 N) by (apply (IH Hsub gst0 live0); exact eq_refl).
      destruct gst0 as [a b]. destruct a as [[ph rq] snap].
      destruct ph as [| | |]; destruct rq as [| lp]; cbn [Ctrl.PG.pstep] in Htraj.
      all: destruct (Ctrl.PG.Rp.out live0 (Some tt)) eqn:HoutS.
      all: destruct (Ctrl.PG.Rp.out live0 None) eqn:HoutN.
      all: try rewrite HoutS in Htraj.
      all: try rewrite HoutN in Htraj.
      all: cbn in Htraj.
      all: repeat (rewrite let_pair_eq in Htraj).
      all: cbn in Htraj.
      all: apply pair_equal_spec in Htraj.
      all: destruct Htraj as [Hgst Hlive].
      all: subst gst live.
      all: unfold Core.stored_sub_stor in IHsub |- *.
      all: intros p Hp.
      all: try first [ change (Ctrl.PG.Rp.step live0 None) with (Stor.step live0 None None) in Hp;
                         exact (IHsub p (Stor.step_none_stored_sub live0 p Hp))
                     | change (Ctrl.PG.Rp.step live0 (Some tt)) with (Stor.step live0 (Some tt) None) in Hp;
                         exact (IHsub p (Stor.step_get_stored_sub live0 p Hp)) ].
      all: try rewrite HoutS in Hp.
      all: try rewrite HoutN in Hp.
      all: cbn in Hp.
      all: first [ change (Ctrl.PG.Rp.step live0 None) with (Stor.step live0 None None) in Hp;
                     exact (IHsub p (Stor.step_none_stored_sub live0 p Hp))
                 | change (Ctrl.PG.Rp.step live0 (Some tt)) with (Stor.step live0 (Some tt) None) in Hp;
                     exact (IHsub p (Stor.step_get_stored_sub live0 p Hp)) ].
  Qed.

  Lemma get_out_gpair_stored (s : Stor.t) (a1 a2 : nat) :
    Stor.get_out s (Some tt) None = Some (GPair a1 a2) ->
    In (a1, a2) (Stor.stored s).
  Proof.
    intros Hout.
    destruct (Stor.corr_get s) as [k [Hkb Hmatch]].
    destruct (Stor.get_pair s) as [s' res] eqn:Hgp.
    - destruct res as [[g1 g2] |].
      + assert (Houtk : Stor.get_out (iter (fun s' => Stor.step s' (Some tt) None) k s) (Some tt) None
                          = Some (GPair a1 a2)).
        { pose proof (Stor.stable_get s (Some tt) None 0 k (Nat.le_0_l k)) as Hs.
          cbn in Hs. rewrite Hout in Hs. exact Hs. }
        destruct Hmatch as [Houtk' _].
        rewrite Houtk' in Houtk. injection Houtk as H2 H1. subst g1 g2.
        pose proof (Stor.get_some_removes s s' a1 a2 ltac:(rewrite Hgp; reflexivity)) as Hperm.
        assert (Hin : In (a1, a2) (Stor.stored s' ++ (a1, a2) :: nil)).
        { rewrite in_app_iff. right. simpl. left. reflexivity. }
        exact (Permutation.Permutation_in (a1, a2) Hperm Hin).
      + assert (Houtk : Stor.get_out (iter (fun s' => Stor.step s' (Some tt) None) k s) (Some tt) None
                          = Some (GPair a1 a2)).
        { pose proof (Stor.stable_get s (Some tt) None 0 k (Nat.le_0_l k)) as Hs.
          cbn in Hs. rewrite Hout in Hs. exact Hs. }
        destruct Hmatch as [Houtk' _]. rewrite Houtk' in Houtk. discriminate Houtk.
  Qed.

  Lemma active_pair_canon (N : Net ctx.A) (p : nat * nat) :
    In (Core.canon_pair p) (active_pairs_list ctx.A (sys_arity reducer_cfg.S) N) ->
    is_active_pair ctx.A (sys_arity reducer_cfg.S) N (fst p) (snd p).
  Proof.
    intros Hin. destruct p as [a b].
    destruct (active_pairs_list_sound ctx.A (sys_arity reducer_cfg.S) N _ Hin)
      as [Hlt [Hne [Ha [Hb Hl]]]].
    unfold Core.canon_pair in Hlt, Ha, Hb, Hl. cbn in Hlt, Ha, Hb, Hl.
    unfold is_active_pair. repeat split.
    - cbn. lia.
    - destruct (Nat.le_ge_cases a b).
      + cbn. rewrite (Nat.min_l a b) in Ha by lia. exact Ha.
      + cbn. rewrite (Nat.max_l a b) in Hb by lia. exact Hb.
    - destruct (Nat.le_ge_cases a b).
      + cbn. rewrite (Nat.max_r a b) in Hb by lia. exact Hb.
      + cbn. rewrite (Nat.min_r a b) in Ha by lia. exact Ha.
    - destruct (Nat.le_ge_cases a b).
      + cbn. rewrite (Nat.min_l a b) in Hl by lia. rewrite (Nat.max_r a b) in Hl by lia. exact Hl.
      + cbn. rewrite (Nat.min_r a b) in Hl by lia. rewrite (Nat.max_l a b) in Hl by lia.
        apply (proj1 (has_link_sym ctx.A N (b, 0) (a, 0)) Hl).
  Qed.

  Lemma get_traj_loaded_active (stor0 : Stor.t) (rd0 : Rd.t) (n : nat) (N : Net ctx.A) :
    Core.stored_sub_stor stor0 N ->
    forall (gst : Ctrl.PG.state) (live : Stor.t),
      Core.get_traj (CheckReady, NotLoaded, stor0, rd0) stor0 n = (gst, live) ->
      forall p, snd (fst (fst gst)) = Loaded p ->
        is_active_pair ctx.A (sys_arity reducer_cfg.S) N (fst p) (snd p).
  Proof.
    induction n as [| n IH]; intros Hsub gst live Htraj p Hloaded.
    - injection Htraj as Hgst _. subst gst. cbn in Hloaded. discriminate Hloaded.
    - cbn [Core.get_traj] in Htraj.
      destruct (Core.get_traj (CheckReady, NotLoaded, stor0, rd0) stor0 n)
        as [gst0 live0] eqn:Hrec.
      assert (IHsub : Core.stored_sub_stor live0 N)
        by (exact (get_traj_stored_sub stor0 rd0 n N Hsub gst0 live0 Hrec)).
      destruct gst0 as [a b]. destruct a as [[ph rq] snap].
      destruct ph as [| | |]; destruct rq as [| lp]; cbn [Ctrl.PG.pstep] in Htraj.
      all: cbn in Htraj. all: cbn in Hloaded.
      all: destruct (Ctrl.PG.Rp.out live0 (Some tt)) eqn:HoutS.
      all: destruct (Ctrl.PG.Rp.out live0 None) eqn:HoutN.
      all: try rewrite HoutS in Htraj. all: try rewrite HoutN in Htraj.
      all: cbn in Htraj. all: repeat (rewrite let_pair_eq in Htraj). all: cbn in Htraj.
      all: apply pair_equal_spec in Htraj. all: destruct Htraj as [Hgst Hlive].
      all: subst gst live.
      all: cbn in Hloaded.
      all: try rewrite HoutS in Hloaded. all: try rewrite HoutN in Hloaded.
      all: cbn in Hloaded.
      all: try discriminate Hloaded.
      all: unfold Ctrl.PG.Rq.step in Hloaded.
      all: cbn in Hloaded.
      all: try discriminate Hloaded.
      all: inversion Hloaded; subst.
      all: try (exact (IH Hsub _ _ eq_refl p eq_refl)).
      (* remaining: Done / NotLoaded with out = Some (GPair a1 a2) *)
      all: destruct g as [a1 a2 |]; [| discriminate Hloaded].
      all: inversion Hloaded; subst.
      all: cbn.
      all: apply (active_pair_canon N (a1, a2)).
      all: apply IHsub.
      all: change (Ctrl.PG.Rp.out live0 (Some tt)) with (Stor.get_out live0 (Some tt) None) in HoutS.
      all: exact (get_out_gpair_stored live0 a1 a2 HoutS).
  Qed.

  (** [get_entry]: the [CtlGet -> CtlPrepare] advance. The [CtlPrepare]
      arm's seed is now [Bridge.rd_of_wr] of the driven processor, so a
      premise tying the driven writer memory (transported along
      [Bridge.D_eq]) to the current loader reader state — the [CtlGet]
      arm's snapshot [rd0], via [Loader.rd_state (Ctrl.cu_load s) = rd0] —
      is needed to transfer [Hmem] to the bridged reader state. *)
  Lemma get_entry (s : t) (N : Net ctx.A) :
    rep_inv_phase s N ->
    Ctrl.cu_ctl s = CtlGet ->
    Ctrl.ctl_get_done s = true ->
    (forall a, Rd.mem (Loader.rd_state (Ctrl.cu_load s)) a =
               Bridge.transport_wr
                 (Wr.mem (Processor.wr_state (Ctrl.cu_proc (Ctrl.cu_drive s))) a)) ->
    rep_inv_phase (step s) N.
  Proof.
    intros Hinv Hctl Hdone Hlink.
    destruct (Ctrl.ctl_get_done_loaded s Hdone) as [phase [stor' [rd [p Hproto']]]].
    unfold rep_inv_phase, Core.rep_inv_phase in Hinv.
    rewrite Hctl in Hinv. cbn in Hinv.
    destruct Hinv as [Hwf [gst0 [stor0 [rd0 [n [Hproto [Hstor [Hgst0 [Hsub [Hq [Haq [H [fired [Hmem [Hrd Hlab]]]]]]]]]]]]]]].
    assert (Hrd_eq : rd = rd0).
    { assert (Heq : fst (Core.get_traj gst0 stor0 n) = (phase, Loaded p, stor', rd)).
      { rewrite Hproto in Hproto'. injection Hproto' as Heq. exact Heq. }
      pose proof (get_traj_rd gst0 stor0 n) as Hrdtr.
      rewrite Heq in Hrdtr. rewrite Hgst0 in Hrdtr. cbn in Hrdtr. exact Hrdtr. }
    rewrite Hrd in Hlink.
    assert (Hmem_bridge :
      Core.mem_represents_rd0
        (Bridge.rd_of_wr (Processor.wr_state (Ctrl.cu_proc (Ctrl.cu_drive s)))) H).
    { apply (mem_represents_rd0_ext rd0
               (Bridge.rd_of_wr (Processor.wr_state (Ctrl.cu_proc (Ctrl.cu_drive s)))) H).
      - intros a. rewrite (Bridge.rd_of_wr_mem
                             (Processor.wr_state (Ctrl.cu_proc (Ctrl.cu_drive s))) a).
        exact (Hlink a).
      - exact Hmem. }
    rewrite Hrd_eq in Hproto'.
    assert (Htraj : Core.get_traj gst0 stor0 n = ((phase, Loaded p, stor', rd0), Ctrl.cu_stor s)).
    { destruct (Core.get_traj gst0 stor0 n) as [gst' live'] eqn:E.
      cbn in Hproto, Hstor.
      rewrite Hproto in Hproto'. injection Hproto' as Hg'.
      rewrite Hg'. rewrite <- Hstor. reflexivity. }
    rewrite Hgst0 in Htraj.
    pose proof (get_traj_loaded_excl stor0 rd0 n _ _ Htraj p eq_refl) as [Hp [Hswap [Hqg Hqs]]].
    assert (HExcl : ~ In (Core.canon_pair p) (map Core.canon_pair (Stor.stored (Ctrl.cu_stor s)))).
    { apply (canon_excl p (Stor.stored (Ctrl.cu_stor s)) Hp Hswap). }
    assert (Hdrive_proto : exists phase',
      Ctrl.cu_proto (Ctrl.cu_drive s) = Ctrl.PLGet (phase', Loaded p, stor', rd0)).
    { unfold Ctrl.cu_drive. rewrite Hctl, Hproto'.
      destruct phase; cbn [Ctrl.PG.pstep Ctrl.PG.Rq.step Ctrl.PG.Rq.req].
      - destruct (Ctrl.PG.Rp.in_flight (Ctrl.cu_stor s)); exists CheckReady; cbn; reflexivity.
      - destruct (Ctrl.PG.Rp.out (Ctrl.cu_stor s) None); [exists Done | exists ChannelSig.Wait]; reflexivity.
      - destruct (Ctrl.PG.Rp.out (Ctrl.cu_stor s) None); [exists Done | exists ChannelSig.Wait]; reflexivity.
      - destruct (Ctrl.PG.Rp.out (Ctrl.cu_stor s) None) as [resp|]; [destruct resp; cbn [Ctrl.PG.Rq.consume] |]; exists CheckReady; reflexivity. }
    assert (Hdrive_stor : Ctrl.cu_stor (Ctrl.cu_drive s) = Ctrl.cu_stor s).
    { unfold Ctrl.cu_drive. rewrite Hctl, Hproto'.
      destruct phase; cbn [Ctrl.PG.pstep Ctrl.PG.Rq.req].
      all: try destruct (Ctrl.PG.Rp.out (Ctrl.cu_stor s) None).
      all: exact (Stor.idle_noop (Ctrl.cu_stor s) Hqg Hqs). }
    assert (Hdrive_alloc : Ctrl.cu_alloc (Ctrl.cu_drive s) = Ctrl.cu_alloc s).
    { unfold Ctrl.cu_drive. rewrite Hctl, Hproto'.
      destruct (Ctrl.PG.pstep (phase, Loaded p, stor', rd0) (Ctrl.cu_stor s)) as [gst' resp_in]; reflexivity. }
    assert (Hdone_drive : Ctrl.ctl_get_done (Ctrl.cu_drive s) = true).
    { destruct Hdrive_proto as [phase' Hdp].
      unfold Ctrl.ctl_get_done, Ctrl.get_aux. rewrite Hdp. reflexivity. }
    assert (Hctl_drive : Ctrl.cu_ctl (Ctrl.cu_drive s) = CtlGet).
    { unfold Ctrl.cu_drive. rewrite Hctl, Hproto'.
      destruct (Ctrl.PG.pstep (phase, Loaded p, stor', rd0) (Ctrl.cu_stor s)) as [gst' resp_in]; reflexivity. }
    pose proof (step_get_eval s Hctl_drive) as Hstep.
    rewrite Hstep, Hdone_drive.
    unfold rep_inv_phase, Core.rep_inv_phase. cbn [Ctrl.cu_ctl].
    split; [exact Hwf|].
    exists p,
      (Bridge.rd_of_wr (Processor.wr_state (Ctrl.cu_proc (Ctrl.cu_drive s)))), 0.
    split.
    { destruct Hdrive_proto as [phase' Hdp]. cbn.
      exact (Ctrl.seed_load_loaded (Ctrl.cu_drive s) phase' stor' p rd0 Hdp). }
    exists H, fired.
    split; [exact Hmem_bridge|]. split; [exact Hlab|].
    split.
    { unfold Core.stored_sub_excl, Core.stored_sub.
      split.
      - rewrite Hdrive_stor. cbn [Ctrl.cu_stor].
        exact (get_traj_stored_sub stor0 rd0 n N Hsub (phase, Loaded p, stor', rd0) (Ctrl.cu_stor s) Htraj).
      - rewrite Hdrive_stor. exact HExcl. }
    split.
    { exact (get_traj_loaded_active stor0 rd0 n N Hsub _ _ Htraj p eq_refl). }
    split.
    { rewrite Hdrive_alloc. exact Haq. }
    rewrite Hdrive_stor. unfold Core.stor_quiescent. split; assumption.
  Qed.

  (** BLOCKED (65-S1 design gap): the [CtlAlloc] arm's
      [pending_splice_static] requires an [iter Reducer.step _ (Reducer.init ..)]
      pin on [cu_red], but [cu_red] is unseeded until [CtlAlloc -> CtlReduce]. *)
  Lemma out_iter_stable (s : Loader.state) (d : nat) :
    Loader.out s <> None -> Loader.out (iter Loader.step d s) = Loader.out s.
  Proof.
    induction d as [| d IH]; intros Hne.
    - reflexivity.
    - assert (Hd : Loader.out (iter Loader.step d s) = Loader.out s)
        by (apply IH; exact Hne).
      assert (Hne_d : Loader.out (iter Loader.step d s) <> None)
        by (rewrite Hd; exact Hne).
      cbn [iter]. rewrite (iter_comm _ Loader.step d s).
      rewrite (Loader.out_stable _ Hne_d). exact Hd.
  Qed.

  Lemma prepare_entry (s : t) (N : Net ctx.A) :
    rep_inv_phase s N ->
    Ctrl.cu_ctl s = CtlPrepare ->
    Ctrl.ctl_prepare_done (Ctrl.cu_drive s) = true ->
    rep_inv_phase (step s) N.
  Proof.
    intros Hinv Hctl Hdone.
    unfold rep_inv_phase, Core.rep_inv_phase in Hinv.
    rewrite Hctl in Hinv. cbn in Hinv.
    destruct Hinv as [Hwf Hrest].
    destruct Hrest as [p [rd0 [k [Hload Hrest]]]].
    destruct Hrest as [H [fired [Hmem [Hlab [Hsub [Hact [Haq Hsq]]]]]]].
    assert (Hctl_drive : Ctrl.cu_ctl (Ctrl.cu_drive s) = CtlPrepare).
    { unfold Ctrl.cu_drive. rewrite Hctl.
      destruct (Ctrl.cu_proto s); try reflexivity; exact Hctl. }
    pose proof (step_prepare_eval s Hctl_drive) as Hstep.
    rewrite Hstep, Hdone.
    unfold rep_inv_phase, Core.rep_inv_phase. cbn [Ctrl.cu_ctl].
    split; [exact Hwf|].
    exists (Ctrl.init_alloc_proto (Ctrl.cu_drive s)), (Ctrl.cu_alloc (Ctrl.cu_drive s)), (Ctrl.alloc_sizes (Ctrl.cu_drive s)), 0.
    cbn [Ctrl.cu_proto Ctrl.cu_alloc Ctrl.cu_stor Ctrl.cu_load Ctrl.cu_rhs Core.alloc_traj].
    assert (Hdrive : exists K, Ctrl.cu_load (Ctrl.cu_drive s) = iter Loader.step K (Loader.init p rd0) /\
                       Ctrl.cu_alloc (Ctrl.cu_drive s) = Ctrl.cu_alloc s /\
                       Ctrl.cu_stor (Ctrl.cu_drive s) = Ctrl.cu_stor s).
    { unfold Ctrl.cu_drive. rewrite Hctl.
      destruct (Ctrl.cu_proto s) as [| gst| ast| frst| sst].
      - exists (S k). rewrite Hload. split; [| split; reflexivity].
        cbn [Ctrl.cu_load].
        rewrite <- (iter_comm _ Loader.step k (Loader.init p rd0)). reflexivity.
      - exists k. split; [exact Hload | split; reflexivity].
      - exists k. split; [exact Hload | split; reflexivity].
      - exists k. split; [exact Hload | split; reflexivity].
      - exists k. split; [exact Hload | split; reflexivity]. }
    destruct Hdrive as [K [HloadK [HallocK HstorK]]].
    unfold Ctrl.ctl_prepare_done in Hdone.
    destruct (Loader.out (Ctrl.cu_load (Ctrl.cu_drive s))) as [r|] eqn:Hout; [| discriminate Hdone].
    destruct (Rhs.out (Ctrl.cu_rhs (Ctrl.cu_drive s))) as [info|] eqn:Hrhs; [| discriminate Hdone].
    destruct (Loader.init_out_ppair p rd0 K r) as [pa1 [pa2 Hpp]]; [rewrite HloadK in Hout; exact Hout |].
    rewrite Hpp in Hout.
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [rewrite HallocK; exact Haq|].
    exists info. split; [reflexivity|]. split.
    { unfold Ctrl.alloc_sizes. rewrite Hrhs. reflexivity. }
    exists pa1, pa2. split; [rewrite Hpp; reflexivity|].
    destruct p as [a1 a2].
    assert (Hpend : Core.pending_splice pa1 pa2 0 N fired (a1, a2)).
    { unfold Core.pending_splice.
      destruct Hact as [Hne [Hag1 [Hag2 Hlink]]].
      cbn in Hne, Hag1, Hag2, Hlink.
      unfold has_agent in Hag1, Hag2.
      destruct (agent_label ctx.A N a1) as [alpha|] eqn:Hla1; [| exfalso; apply Hag1; reflexivity].
      destruct (agent_label ctx.A N a2) as [beta|] eqn:Hla2; [| exfalso; apply Hag2; reflexivity].
      exists a1, a2, alpha, beta.
      split; [reflexivity|]. split; [exact Hla1|]. split; [exact Hla2|].
      unfold is_active_pair. split; [exact Hne|]. split.
      { unfold has_agent. rewrite Hla1. discriminate. }
      split; [unfold has_agent; rewrite Hla2; discriminate | exact Hlink]. }
    exists 0, (a1, a2), H, fired.
    split; [exact Hpend|].
    split.
    { unfold Core.stored_sub_excl, Core.stored_sub. cbn [Ctrl.cu_stor].
      rewrite HstorK. unfold Core.stored_sub in Hsub. exact Hsub. }
    split; [rewrite HstorK; exact Hsq|].
    split; [rewrite HloadK; apply (mem_iter_pres (a1, a2) rd0 K H); exact Hmem|].
    exact Hlab.
  Qed.

  (** BLOCKED (65-S1 design gap): the [CtlReduce] arm needs one
      [(pa1, pa2, ba)] for both [seed_red] (from [Loader.out]) and
      [pending_splice_static] (its own existentials); no law links the two
      prepared-agent pairs, and [Reducer.init] is opaque. *)
  Lemma alloc_entry (s : t) (N : Net ctx.A) :
    rep_inv_phase s N ->
    Ctrl.cu_ctl s = CtlAlloc ->
    Ctrl.ctl_alloc_done s = true ->
    rep_inv_phase (step s) N.
  Proof.
    intros Hinv Hctl Hdone. pose proof Hinv as Hinv0.
    unfold rep_inv_phase, Core.rep_inv_phase in Hinv.
    rewrite Hctl in Hinv. cbn in Hinv.
    destruct Hinv as [Hwf Hrest].
    destruct Hrest as [ast0 [alloc0 [sizes [n [Hproto [Halloc [Hast0 [Hq0 Hrest]]]]]]]].
    destruct Hrest as [info [Hrhs [Hsizes Hrest]]].
    destruct Hrest as [pa1 [pa2 [Hout Hrest]]].
    destruct Hrest as [ba0 [p [H [fired [Hpend [Hsub [Hsq [Hmem Hlab]]]]]]]].
    destruct (alloc_terminal s N Hinv0 Hctl Hdone) as [A0 [L0 [Sz [M [N0 [B Rst]]]]]].
    destruct Rst as [HA0 [HP0 [HL0 [HEnd HQ]]]].
    assert (HprotoS : Ctrl.cu_proto s = Ctrl.PLAlloc (CheckReady, AllocDone (N0, B), L0))
      by (rewrite HP0; rewrite HEnd; reflexivity).
    assert (Hdrive : Ctrl.cu_ctl (Ctrl.cu_drive s) = CtlAlloc /\
                     Ctrl.ctl_alloc_done (Ctrl.cu_drive s) = true /\
                     Ctrl.cu_alloc (Ctrl.cu_drive s) = Ctrl.cu_alloc s /\
                     Ctrl.cu_stor (Ctrl.cu_drive s) = Ctrl.cu_stor s /\
                     Ctrl.cu_load (Ctrl.cu_drive s) = Ctrl.cu_load s /\
                     Ctrl.alloc_aux (Ctrl.cu_drive s) = Some (AllocDone (N0, B))).
    { unfold Ctrl.cu_drive. rewrite Hctl, HprotoS.
      cbn [Ctrl.PA.pstep].
      cbn [Ctrl.PA.Rq.req Ctrl.PA.Rq.step Ctrl.ctl_alloc_done Ctrl.alloc_aux Ctrl.cu_ctl Ctrl.cu_alloc Ctrl.cu_stor Ctrl.cu_load].
      split; [reflexivity|]. split; [reflexivity|]. split.
      { destruct HQ as [HQa HQf].
        exact (Alloc.idle_preserves_alloc_state (Ctrl.cu_alloc s) HQa HQf). }
      split; [reflexivity|]. split; [reflexivity|reflexivity]. }
    destruct Hdrive as [HctlD [HdoneD [HallocD [HstorD [HloadD HauxD]]]]].
    pose proof (Core.step_alloc_eval s HctlD) as Hstep.
    change (step s) with (Core.step s).
    rewrite Hstep, HdoneD.
    unfold rep_inv_phase, Core.rep_inv_phase. cbn [Ctrl.cu_ctl].
    split; [exact Hwf|].
    exists pa1, pa2, B, 0, p, H, fired.
    split.
    { unfold Core.pending_splice_static. split.
      - cbn [Ctrl.cu_red]. rewrite (Ctrl.seed_red_ppair_allocdone (Ctrl.cu_drive s) pa1 pa2 N0 B).
        + reflexivity.
        + rewrite HloadD. exact Hout.
        + exact HauxD.
      - exact Hpend. }
    split; [rewrite HallocD; exact HQ|].
    split.
    { unfold Core.stored_sub_excl, Core.stored_sub. cbn [Ctrl.cu_stor].
      rewrite HstorD. unfold Core.stored_sub in Hsub. exact Hsub. }
    split; [rewrite HstorD; exact Hsq|].
    split; [rewrite HloadD; exact Hmem|].
    exact Hlab.
  Qed.

  (** BLOCKED (65-S1 design gap): [reduce_terminal]'s [None] branch has no
      splice witness, and the [CtlReduce] arm's memory clause is stated
      against the history net [H], while the [CtlApply] arm needs
      [mem_represents_rd _ N0] for the pre-net [N0]. *)
  Lemma reduce_entry (s : t) (N : Net ctx.A) :
    rep_inv_phase s N ->
    Ctrl.cu_ctl s = CtlReduce ->
    Ctrl.ctl_reduce_done s = true ->
    exists N', rep_inv_phase (step s) N'.
  Proof.
    intros Hinv Hctl Hdone. pose proof Hinv as Hinv0.
    unfold rep_inv_phase, Core.rep_inv_phase in Hinv.
    rewrite Hctl in Hinv. cbn in Hinv.
    destruct Hinv as [Hwf Hrest].
    destruct Hrest as [pa1 [pa2 [ba [k [p [H [fired [Hred [Haq [Hsub [Hsq [Hmem Hlab]]]]]]]]]]]].
    destruct (reduce_terminal s N Hinv0 Hctl Hdone) as [pat [pat2 [bat [kt [Hrediter [Hres Hcase]]]]]].
    assert (Hdrive : Ctrl.cu_ctl (Ctrl.cu_drive s) = CtlReduce /\
                     Ctrl.ctl_reduce_done (Ctrl.cu_drive s) = true /\
                     Ctrl.cu_alloc (Ctrl.cu_drive s) = Ctrl.cu_alloc s /\
                     Ctrl.cu_stor (Ctrl.cu_drive s) = Ctrl.cu_stor s /\
                     Ctrl.cu_load (Ctrl.cu_drive s) = Ctrl.cu_load s /\
                     Ctrl.cu_proc (Ctrl.cu_drive s) = Ctrl.cu_proc s /\
                     Reducer.result (Ctrl.cu_red (Ctrl.cu_drive s)) = Reducer.reduce pat pat2 bat).
    { unfold Ctrl.cu_drive. rewrite Hctl.
      destruct (Ctrl.cu_proto s) as [| gst| ast| frst| sst].
      - cbn [Ctrl.cu_ctl Ctrl.cu_alloc Ctrl.cu_stor Ctrl.cu_load Ctrl.cu_proc Ctrl.ctl_reduce_done Ctrl.cu_red].
        split; [reflexivity|]. split.
        { unfold Ctrl.ctl_reduce_done in Hdone |- *. apply (Reducer.done_sticky _ Hdone). }
        split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        rewrite (Reducer.result_stable (Ctrl.cu_red s)). exact Hres. exact Hdone.
      - repeat split. all: first [reflexivity | exact Hctl | exact Hdone | exact Hres].
      - repeat split. all: first [reflexivity | exact Hctl | exact Hdone | exact Hres].
      - repeat split. all: first [reflexivity | exact Hctl | exact Hdone | exact Hres].
      - repeat split. all: first [reflexivity | exact Hctl | exact Hdone | exact Hres]. }
    destruct Hdrive as [Hdc [Hdd [Hda [Hds [Hdl [Hdp Hresd]]]]]].
    pose proof (step_reduce_eval s Hdc) as Hstep.
    rewrite Hstep, Hdd.
    exists N.
    unfold rep_inv_phase, Core.rep_inv_phase. cbn.
    split; [exact Hwf|].
    destruct Hcase as [[res [r [HredSome _]]] | HredNone].
    - exists (Ctrl.result_to_apply_desc res),
             (Processor.wr_state (Ctrl.cu_proc (Ctrl.cu_drive s))),
             (Ctrl.cu_stor (Ctrl.cu_drive s)), 0.
      split.
      { rewrite (Ctrl.seed_proc_result (Ctrl.cu_drive s) res).
        - reflexivity.
        - rewrite Hresd. exact HredSome. }
      split.
      { unfold Core.post_history. right. exists H, fired.
        split.
        - unfold Core.mem_represents_rd. cbn [Ctrl.cu_load]. rewrite Hdl. exact Hmem.
        - exact Hlab. }
      split.
      { destruct Hsub as [Hsub _]. unfold Core.stored_sub. cbn [Ctrl.cu_stor].
        rewrite Hds. exact Hsub. }
      split; [rewrite Hds; exact Hsq | rewrite Hda; exact Haq].
    - exists (mkApplyDesc nil nil),
             (Processor.wr_state (Ctrl.cu_proc (Ctrl.cu_drive s))),
             (Ctrl.cu_stor (Ctrl.cu_drive s)), 0.
      split.
      { rewrite (Ctrl.seed_proc_none (Ctrl.cu_drive s)).
        - reflexivity.
        - rewrite Hresd. exact HredNone. }
      split.
      { unfold Core.post_history. right. exists H, fired.
        split.
        - unfold Core.mem_represents_rd. cbn [Ctrl.cu_load]. rewrite Hdl. exact Hmem.
        - exact Hlab. }
      split.
      { destruct Hsub as [Hsub _]. unfold Core.stored_sub. cbn [Ctrl.cu_stor].
        rewrite Hds. exact Hsub. }
      split; [rewrite Hds; exact Hsq | rewrite Hda; exact Haq].
  Qed.

End MakeInfraBridge.
