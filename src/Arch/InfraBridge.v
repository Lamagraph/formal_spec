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
Require Import LamaGraph.Arch.ClockDomain.
Require Import LamaGraph.Arch.Util.
Require Import LamaGraph.Arch.Agent.
Require Import LamaGraph.Arch.Allocator.
Require Import LamaGraph.Arch.ActivePairsStorage.
Require Import LamaGraph.Arch.ActivePairsLoader.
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
Require Import LamaGraph.INet.Step.
Require Import LamaGraph.INet.SpliceWf.
Require Import LamaGraph.INet.SpliceProps.
Require Import LamaGraph.INet.NetIso.
Require Import LamaGraph.INet.Freshen.
Require Import LamaGraph.INet.SpliceLookup.
Require Import LamaGraph.Arch.ComputeUnitProto.
Require Import Core.
Require Import LamaGraph.Arch.Ltl.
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
     (align : RhsSizeAlignment clk ctx reducer_cfg agent_size agent_tag Rhs)
     (Core : Core.CoreSig clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
       ap_mem_cfg ApMem Stor
       loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr Bridge Processor
       Rhs agent_size agent_tag align).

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

   (** [IF] is the FREE/PF sub-functor ([MakeInfraFree]) instantiated over the
       *same* parameters. *)
   Module IF := MakeInfraFree clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
     ap_mem_cfg ApMem Stor
     loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr Bridge Processor
     Rhs agent_size agent_tag align Core.

   (** [IA] is the ALLOC/PA sub-functor ([MakeInfraAlloc]) instantiated over
       the *same* parameters. *)
   Module IA := MakeInfraAlloc clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
     ap_mem_cfg ApMem Stor
     loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr Bridge Processor
     Rhs agent_size agent_tag align Core.

   (** [IS] is the SAVE/PS sub-functor ([MakeInfraSave]) instantiated over the
       *same* parameters. *)
   Module IS := MakeInfraSave clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
     ap_mem_cfg ApMem Stor
     loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr Bridge Processor
     Rhs agent_size agent_tag align Core.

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
     (exists b, IA.pa_aux ast0' = Allocating (1, rest, b :: nil)) ->
     fst (fst ast0') = CheckReady ->
     (forall k, k < n ->
        IA.pa_aux (fst (IA.alloc_traj (IA.Ctrl.init_alloc_proto s) (IA.Ctrl.cu_alloc s) k))
        = Allocating (0, a :: rest, nil)) ->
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
     assert (Hast0 : ast0 = (CheckReady, Allocating (0, a :: rest, nil), A0)).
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
     assert (Hauxn_traj : exists b, IA.pa_aux (fst (IA.alloc_traj ast0 A0 n)) = Allocating (1, rest, b :: nil)).
     { destruct Hauxn as [b Hb]. exists b. rewrite Hast_n. exact Hb. }
     assert (Hphn_traj : fst (fst (fst (IA.alloc_traj ast0 A0 n))) = CheckReady).
     { rewrite Hast_n. exact Hphn. }
     (* Apply traj_alloc_shape. *)
     assert (Hph0 : fst (fst ast0) = CheckReady).
     { rewrite Hast0. cbn. reflexivity. }
     assert (Haux0 : IA.pa_aux ast0 = Allocating (0, a :: rest, nil)).
     { rewrite Hast0. cbn. reflexivity. }
     pose proof (IA.traj_alloc_shape ast0 A0 n 0 a rest nil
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
       a :: rest, bases_rev), snap)], after [n] steps the machine is still in [CtlAlloc]
       with proto [PLAlloc ast0'] whose aux is [Allocating (S i, rest, b :: bases_rev)] for some granted [b] in
       [CheckReady] (and the aux stayed [Allocating (i, a :: rest, bases_rev)] for all
       [k < n]), the live allocator is pinned to the pure-core result
       [fst (Alloc.alloc (cu_alloc s) a)]. Generalization of
       [alloc1_endpoint_alloc_state] from the first entry ([i = 0], fresh
       protocol) to any suffix entry. *)
   Lemma alloc_suffix_endpoint_alloc_state (s : IA.t) (n : nat)
       (ast0' : IA.Ctrl.PA.state) (i : nat) (snap : Alloc.t)
       (a : nat) (rest : list nat) (bases_rev : list nat) :
     IA.well_configured s ->
     IA.Ctrl.cu_ctl s = CtlAlloc ->
     IA.Ctrl.cu_proto s = IA.Ctrl.PLAlloc (CheckReady, Allocating (i, a :: rest, bases_rev), snap) ->
     snd (Alloc.alloc (IA.Ctrl.cu_alloc s) a) <> Allocator.AOom ->
     (forall k, k <= n -> IA.Ctrl.cu_ctl (iter IA.step k s) = CtlAlloc \/
                         IA.Ctrl.cu_ctl (iter IA.step k s) = CtlAlloc) ->
     (forall k, k < n -> IA.Ctrl.cu_ctl (iter IA.step k s) = CtlAlloc) ->
     IA.Ctrl.cu_ctl (iter IA.step n s) = CtlAlloc ->
     IA.Ctrl.cu_proto (iter IA.step n s) = IA.Ctrl.PLAlloc ast0' ->
     (exists b, IA.pa_aux ast0' = Allocating (S i, rest, b :: bases_rev)) ->
     fst (fst ast0') = CheckReady ->
     (forall k, k < n ->
        IA.pa_aux (fst (IA.alloc_traj (CheckReady, Allocating (i, a :: rest, bases_rev), snap) (IA.Ctrl.cu_alloc s) k))
        = Allocating (i, a :: rest, bases_rev)) ->
     IA.Ctrl.cu_alloc (iter IA.step n s) = fst (Alloc.alloc (IA.Ctrl.cu_alloc s) a).
   Proof.
     set (A0 := IA.Ctrl.cu_alloc s).
     set (A1 := fst (Alloc.alloc A0 a)).
     set (f := fun s' : Alloc.t => Alloc.step s' (Some a) None).
     set (ast0 := (CheckReady, Allocating (i, a :: rest, bases_rev), snap)).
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
     assert (Hauxn_traj : exists b, IA.pa_aux (fst (IA.alloc_traj ast0 A0 n)) = Allocating (S i, rest, b :: bases_rev)).
     { destruct Hauxn as [b Hb]. exists b. rewrite Hast_n. exact Hb. }
     assert (Hphn_traj : fst (fst (fst (IA.alloc_traj ast0 A0 n))) = CheckReady).
     { rewrite Hast_n. exact Hphn. }
     (* Apply traj_alloc_shape. *)
     assert (Hph0 : fst (fst ast0) = CheckReady).
     { unfold ast0. cbn. reflexivity. }
     assert (Haux0 : IA.pa_aux ast0 = Allocating (i, a :: rest, bases_rev)).
     { unfold ast0. cbn. reflexivity. }
     pose proof (IA.traj_alloc_shape ast0 A0 n i a rest bases_rev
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
     (exists b, IA.pa_aux ast0' = Allocating (1, a2 :: rest, b :: nil)) ->
     fst (fst ast0') = CheckReady ->
     (forall k, k < n ->
        IA.pa_aux (fst (IA.alloc_traj (IA.Ctrl.init_alloc_proto s) (IA.Ctrl.cu_alloc s) k))
        = Allocating (0, a :: a2 :: rest, nil)) ->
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


  Lemma cu_ctl_drive (s : t) : Ctrl.cu_ctl (Ctrl.cu_drive s) = Ctrl.cu_ctl s.
Proof. unfold Ctrl.cu_drive. destruct (Ctrl.cu_ctl s) eqn:Hc; destruct (Ctrl.cu_proto s); try destruct (Ctrl.PG.pstep _ _); try destruct (Ctrl.PA.pstep _ _); try destruct (Ctrl.PF.pstep _ _); try destruct (Ctrl.PS.pstep _ _); cbn [Ctrl.cu_ctl]; rewrite <- Hc; reflexivity. Qed.

Lemma idle_stay (s : t) (N : Net ctx.A) :
  rep_inv_phase s N -> Ctrl.cu_ctl s = CtlIdle ->
  rep_inv_phase (Ctrl.cu_drive s) N.
Proof.
  intros Hinv Hctl.
  assert (Hd : Ctrl.cu_drive s = s).
  { unfold Ctrl.cu_drive. rewrite Hctl. destruct (Ctrl.cu_proto s); reflexivity. }
  rewrite Hd. exact Hinv.
Qed.

Lemma get_stay (s : t) (N : Net ctx.A) :
  rep_inv_phase s N -> Ctrl.cu_ctl s = CtlGet ->
  rep_inv_phase (Ctrl.cu_drive s) N.
Proof.
  intros Hinv Hctl.
  assert (HctlD : Ctrl.cu_ctl (Ctrl.cu_drive s) = CtlGet)
    by (rewrite cu_ctl_drive; exact Hctl).
  unfold rep_inv_phase, Core.rep_inv_phase in Hinv.
  rewrite Hctl in Hinv. cbn in Hinv.
  destruct Hinv as [Hwf [gst0 [stor0 [rd0 [n [Hproto [Hstor [Hgst0 [Hsub [Hq [Haq [Hmem [Halive [Hblocks Hliveblock]]]]]]]]]]]]]].
  assert (Hdrive : Ctrl.cu_proto (Ctrl.cu_drive s) = Ctrl.PLGet (fst (get_traj gst0 stor0 (S n))) /\
                   Ctrl.cu_stor (Ctrl.cu_drive s) = snd (get_traj gst0 stor0 (S n))).
  { destruct (get_traj gst0 stor0 n) as [gst live] eqn:E.
    cbn in Hproto, Hstor.
    unfold Ctrl.cu_drive.
    unfold get_traj in E.
    rewrite E in Hproto, Hstor.
    cbn in Hproto, Hstor.
    unfold Ctrl.cu_drive.
    rewrite Hctl, Hproto, Hstor.
    rewrite get_traj_S. unfold get_traj.
    rewrite E.
    destruct (Ctrl.PG.pstep gst live) as [gst' resp_in]; cbn; split; reflexivity. }
  assert (Halloc : Ctrl.cu_alloc (Ctrl.cu_drive s) = Ctrl.cu_alloc s).
  { unfold Ctrl.cu_drive. rewrite Hctl.
    destruct (Ctrl.cu_proto s); try reflexivity.
    destruct (Ctrl.PG.pstep _ _) as [? ?]; reflexivity. }
  assert (Hproc : Processor.wr_state (Ctrl.cu_proc (Ctrl.cu_drive s))
                  = Processor.wr_state (Ctrl.cu_proc s))
    by (apply (Ctrl.cu_drive_cu_proc_carry s); intro HC; rewrite Hctl in HC; discriminate HC).
  unfold rep_inv_phase, Core.rep_inv_phase. rewrite HctlD. cbn.
  split; [exact Hwf|].
  exists gst0, stor0, rd0, (S n).
  split; [exact (proj1 Hdrive)|]. split; [exact (proj2 Hdrive)|].
  split; [exact Hgst0|]. split; [exact Hsub|]. split; [exact Hq|].
  split; [rewrite Halloc; exact Haq|].
  split; [rewrite Hproc; exact Hmem|].
  split; [rewrite Halloc; exact Halive|].
  split; [exact Hblocks|]. rewrite Halloc. exact Hliveblock.
Qed.

Lemma prepare_stay (s : t) (N : Net ctx.A) :
  rep_inv_phase s N -> Ctrl.cu_ctl s = CtlPrepare ->
  rep_inv_phase (Ctrl.cu_drive s) N.
Proof.
  intros Hinv Hctl.
  assert (HctlD : Ctrl.cu_ctl (Ctrl.cu_drive s) = CtlPrepare)
    by (rewrite cu_ctl_drive; exact Hctl).
  unfold rep_inv_phase, Core.rep_inv_phase in Hinv.
  rewrite Hctl in Hinv. cbn in Hinv.
  destruct Hinv as [Hwf Hrest]. destruct Hrest as [p [rd0 [k Hrest]]].
  destruct Hrest as [Hload Hrest]. destruct Hrest as [Hrd0 Hrest].
  destruct Hrest as [Hmem Hrest]. destruct Hrest as [Hsub Hrest].
  destruct Hrest as [Hact Hrest]. destruct Hrest as [Haq Hrest].
  destruct Hrest as [Hsq Hrest]. destruct Hrest as [Halive Hrest].
  destruct Hrest as [Hblocks Hrest]. destruct Hrest as [Hliveblock Hpin].
  assert (Hdrive_cases : (Ctrl.cu_drive s = s) \/
    (Ctrl.cu_load (Ctrl.cu_drive s) = Loader.step (Ctrl.cu_load s) /\
     Ctrl.cu_rhs (Ctrl.cu_drive s) = Rhs.step (Ctrl.cu_rhs s) (Ctrl.rhs_input s) /\
     Ctrl.cu_alloc (Ctrl.cu_drive s) = Ctrl.cu_alloc s /\
     Ctrl.cu_stor (Ctrl.cu_drive s) = Ctrl.cu_stor s /\
     Ctrl.cu_proc (Ctrl.cu_drive s) = Ctrl.cu_proc s)).
  { unfold Ctrl.cu_drive. rewrite Hctl.
    destruct (Ctrl.cu_proto s) as [| gst| ast| frst| sst]; cbn.
    - right. repeat split; reflexivity.
    - left. reflexivity.
    - left. reflexivity.
    - left. reflexivity.
    - left. reflexivity. }
  destruct Hdrive_cases as [Hd | [HloadD [HrhsD [HallocD [HstorD HprocD]]]]].
  - rewrite Hd. unfold rep_inv_phase, Core.rep_inv_phase.
    rewrite Hctl. cbn. split; [exact Hwf|].
    exists p, rd0, k.
    split; [exact Hload|]. split; [exact Hrd0|]. split; [exact Hmem|].
    split; [exact Hsub|]. split; [exact Hact|]. split; [exact Haq|].
    split; [exact Hsq|]. split; [exact Halive|]. split; [exact Hblocks|].
    split; [exact Hliveblock|]. exact Hpin.
  - assert (HloadS : Ctrl.cu_load (Ctrl.cu_drive s) = iter Loader.step (S k) (Loader.init p rd0)).
    { rewrite HloadD, Hload. symmetry. apply iter_comm. }
    assert (HprocWr : Processor.wr_state (Ctrl.cu_proc (Ctrl.cu_drive s))
                      = Processor.wr_state (Ctrl.cu_proc s)) by (rewrite HprocD; reflexivity).
    assert (Hout : Loader.out (Ctrl.cu_load (Ctrl.cu_drive s)) = None \/
                   exists (pa1 pa2 : PreparedAgent ctx.A ctx.P),
                     Loader.out (Ctrl.cu_load (Ctrl.cu_drive s)) = Some (PPair ctx.A ctx.P pa1 pa2) /\
                     forall info, Rhs.out (Ctrl.cu_rhs (Ctrl.cu_drive s)) = Some info ->
                                  Rhs.rhs_map (pa_label pa1, pa_label pa2) = Some info).
    { destruct (Loader.out (Ctrl.cu_load s)) as [res|] eqn:Hout_s.
      - destruct Hpin as [Hnone | [pa1 [pa2 [Hpp Hpin2]]]].
        + discriminate Hnone.
        + injection Hpp as Hres. subst res.
          right. exists pa1, pa2. split.
          * rewrite HloadD. rewrite (Loader.out_stable _ ltac:(rewrite Hout_s; discriminate)). exact Hout_s.
          * intros info Hrhs. rewrite HrhsD in Hrhs.
            unfold Ctrl.rhs_input in *. rewrite Hout_s in HrhsD.
            cbn [Ctrl.rhs_input] in HrhsD. rewrite Hout_s in Hrhs.
            cbn in Hrhs.
            exact (Rhs.out_step_pinned _ _ info Hrhs).
      - destruct (Loader.out (Loader.step (Ctrl.cu_load s))) as [res|] eqn:Hstep_out.
        + assert (Hpp : exists (pa1 pa2 : PreparedAgent ctx.A ctx.P), res = PPair ctx.A ctx.P pa1 pa2).
          { rewrite Hload in Hstep_out.
            rewrite <- (iter_comm _ Loader.step k (Loader.init p rd0)) in Hstep_out.
            exact (Loader.init_out_ppair p rd0 (S k) res Hstep_out). }
          destruct Hpp as [pa1 [pa2 Hres]].
          right. exists pa1, pa2. split.
          * rewrite HloadD. rewrite <- Hres. exact Hstep_out.
          * intros info Hrhs. rewrite HrhsD in Hrhs.
            unfold Ctrl.rhs_input in *. rewrite Hout_s in HrhsD. cbn in HrhsD.
            rewrite Hout_s in Hrhs. cbn in Hrhs.
            rewrite (Rhs.out_step_none _) in Hrhs. discriminate Hrhs.
        + left. rewrite HloadD. exact Hstep_out. }
    unfold rep_inv_phase, Core.rep_inv_phase. rewrite HctlD. cbn.
    split; [exact Hwf|].
    exists p, rd0, (S k).
    split; [exact HloadS|].
    split; [rewrite HprocWr; exact Hrd0|].
    split; [rewrite HprocWr; exact Hmem|].
    split. { unfold Core.stored_sub_excl, Core.stored_sub in Hsub |- *. rewrite HstorD. exact Hsub. }
    split; [exact Hact|].
    split; [rewrite HallocD; exact Haq|].
    split; [rewrite HstorD; exact Hsq|].
    split; [rewrite HallocD; exact Halive|].
    split; [exact Hblocks|].
    split; [rewrite HallocD; exact Hliveblock|].
    exact Hout.
Qed.

Lemma reduce_stay (s : t) (N : Net ctx.A) :
  rep_inv_phase s N -> Ctrl.cu_ctl s = CtlReduce ->
  rep_inv_phase (Ctrl.cu_drive s) N.
Proof.
  intros Hinv Hctl.
  assert (HctlD : Ctrl.cu_ctl (Ctrl.cu_drive s) = CtlReduce)
    by (rewrite cu_ctl_drive; exact Hctl).
  unfold rep_inv_phase, Core.rep_inv_phase in Hinv.
  rewrite Hctl in Hinv. cbn in Hinv.
  destruct Hinv as [Hwf Hrest].
  destruct Hrest as [pa1 Hrest]. destruct Hrest as [pa2 Hrest].
  destruct Hrest as [bases Hrest]. destruct Hrest as [k Hrest].
  destruct Hrest as [p Hrest].
  destruct Hrest as [Hred Hrest]. destruct Hrest as [Haq Hrest].
  destruct Hrest as [Hsub Hrest]. destruct Hrest as [Hsq Hrest].
  destruct Hrest as [Hmem Hrest]. destruct Hrest as [Halive Hrest].
  destruct Hrest as [HoutL Hrest]. destruct Hrest as [Hfp Hrest].
  destruct Hrest as [Hblocks [Hliveblock Hgfinal]].
  unfold Core.pending_splice_static_wr in Hred. destruct Hred as [Hrediter Hpend].
  assert (Hdrive_cases : (Ctrl.cu_drive s = s) \/
    (Ctrl.cu_red (Ctrl.cu_drive s) = Reducer.step (Ctrl.cu_red s) /\
     Ctrl.cu_alloc (Ctrl.cu_drive s) = Ctrl.cu_alloc s /\
     Ctrl.cu_stor (Ctrl.cu_drive s) = Ctrl.cu_stor s /\
     Ctrl.cu_load (Ctrl.cu_drive s) = Ctrl.cu_load s /\
     Ctrl.cu_proc (Ctrl.cu_drive s) = Ctrl.cu_proc s)).
  { unfold Ctrl.cu_drive. rewrite Hctl.
    destruct (Ctrl.cu_proto s) as [| gst| ast| frst| sst]; cbn.
    - right. repeat split; reflexivity.
    - left. reflexivity.
    - left. reflexivity.
    - left. reflexivity.
    - left. reflexivity. }
  destruct Hdrive_cases as [Hd | [HredD [HallocD [HstorD [HloadD HprocD]]]]].
  - rewrite Hd. unfold rep_inv_phase, Core.rep_inv_phase.
    rewrite Hctl. cbn. split; [exact Hwf|].
    exists pa1, pa2, bases, k, p.
    split. { unfold Core.pending_splice_static_wr. split; assumption. }
    split; [exact Haq|]. split; [exact Hsub|]. split; [exact Hsq|].
    split; [exact Hmem|]. split; [exact Halive|].
    split; [exact HoutL|]. split; [exact Hfp|].
    split; [exact Hblocks|]. split; [exact Hliveblock|].
    exact Hgfinal.
  - assert (HredS : Ctrl.cu_red (Ctrl.cu_drive s) = iter Reducer.step (S k) (Reducer.init pa1 pa2 bases)).
    { rewrite HredD, Hrediter. symmetry. apply iter_comm. }
    unfold rep_inv_phase, Core.rep_inv_phase. rewrite HctlD. cbn.
    split; [exact Hwf|].
    exists pa1, pa2, bases, (S k), p.
    split. { unfold Core.pending_splice_static_wr. split; [exact HredS | exact Hpend]. }
    split; [rewrite HallocD; exact Haq|].
    split. { unfold Core.stored_sub_excl, Core.stored_sub in Hsub |- *. rewrite HstorD. exact Hsub. }
    split; [rewrite HstorD; exact Hsq|].
    split; [rewrite HprocD; exact Hmem|].
    split; [rewrite HallocD; exact Halive|].
    split; [rewrite HloadD; exact HoutL|].
    split; [rewrite HloadD; exact Hfp|].
    split; [exact Hblocks|].
    split; [rewrite HallocD; exact Hliveblock|].
    intros r Hr. rewrite HallocD. apply (Hgfinal r Hr).
Qed.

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
    destruct Hinv as [Hwf [Hsub [Haq [Hsq [Hmem [Halive [Hblocks Hliveblock]]]]]]].
    split; [exact Hwf|].
    exists (Ctrl.init_get_proto s), (Ctrl.cu_stor s),
           (Loader.rd_state (Ctrl.cu_load s)), 0.
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact Hsub|]. split; [exact Hsq|].
    split; [exact Haq|].
    split; [exact Hmem|]. split; [exact Halive|].
    split; [exact Hblocks|]. exact Hliveblock.
  Qed.

  Lemma idle_entry_same (s : t) (N : Net ctx.A) :
    rep_inv_phase s N ->
    Ctrl.cu_ctl s = CtlIdle ->
    Ctrl.ctl_has_reducible_pair s = true ->
    rep_inv_phase (step s) N.
  Proof. intros Hinv Hctl Hpair. exact (idle_entry s N Hinv Hctl Hpair). Qed.

  Lemma get_entry (s : t) (N : Net ctx.A) :
    rep_inv_phase s N ->
    Ctrl.cu_ctl s = CtlGet ->
    Ctrl.ctl_get_done s = true ->
    rep_inv_phase (step s) N.
  Proof.
    intros Hinv Hctl Hdone.
    destruct (Ctrl.ctl_get_done_loaded s Hdone) as [phase [stor' [rd [p Hproto']]]].
    unfold rep_inv_phase, Core.rep_inv_phase in Hinv.
    rewrite Hctl in Hinv. cbn in Hinv.
    destruct Hinv as [Hwf [gst0 [stor0 [rd0 [n [Hproto [Hstor [Hgst0 [Hsub [Hq [Haq [Hmem [Halive [Hblocks Hliveblock]]]]]]]]]]]]]].
    assert (Hrd_eq : rd = rd0).
    { assert (Heq : fst (Core.get_traj gst0 stor0 n) = (phase, Loaded p, stor', rd)).
      { rewrite Hproto in Hproto'. injection Hproto' as Heq. exact Heq. }
      pose proof (get_traj_rd gst0 stor0 n) as Hrdtr.
      rewrite Heq in Hrdtr. rewrite Hgst0 in Hrdtr. cbn in Hrdtr. exact Hrdtr. }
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
    assert (Hdrive_proc : Processor.wr_state (Ctrl.cu_proc (Ctrl.cu_drive s))
                           = Processor.wr_state (Ctrl.cu_proc s)).
    { apply (Ctrl.cu_drive_cu_proc_carry s). intro HC. rewrite Hctl in HC. discriminate HC. }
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
    split.
    { cbn. rewrite Hdrive_proc. reflexivity. }
    split.
    { cbn. rewrite Hdrive_proc. exact Hmem. }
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
    split.
    { rewrite Hdrive_stor. unfold Core.stor_quiescent. split; assumption. }
    split. { rewrite Hdrive_alloc. exact Halive. }
    split. { exact Hblocks. }
    split. { rewrite Hdrive_alloc. exact Hliveblock. }
    left. cbn [Ctrl.cu_load].
    destruct Hdrive_proto as [phase' Hproto_drive].
    rewrite (Ctrl.seed_load_loaded (Ctrl.cu_drive s) phase' stor' p rd0 Hproto_drive).
    apply Loader.init_out_none.
  Qed.

  Lemma get_entry_same (s : t) (N : Net ctx.A) :
    rep_inv_phase s N ->
    Ctrl.cu_ctl s = CtlGet ->
    Ctrl.ctl_get_done s = true ->
    rep_inv_phase (step s) N.
  Proof. intros Hinv Hctl Hdone. exact (get_entry s N Hinv Hctl Hdone). Qed.

  Lemma get_entry_drive (s : t) (N : Net ctx.A) :
  rep_inv_phase s N ->
  Ctrl.cu_ctl s = CtlGet ->
  Ctrl.ctl_get_done (Ctrl.cu_drive s) = true ->
  rep_inv_phase (step s) N.
Proof.
  intros Hinv Hctl HdoneD.
  pose proof (get_stay s N Hinv Hctl) as HinvD.
  destruct (Ctrl.ctl_get_done_loaded (Ctrl.cu_drive s) HdoneD) as [phase [stor' [rd [p Hproto']]]].
  unfold rep_inv_phase, Core.rep_inv_phase in HinvD.
  rewrite (cu_ctl_drive s) in HinvD. cbn in HinvD.
  destruct HinvD as [Hwf Hrest]. rewrite Hctl in Hrest. cbn in Hrest.
  destruct Hrest as [gst0 Hrest]. destruct Hrest as [stor0 Hrest]. destruct Hrest as [rd0 Hrest].
  destruct Hrest as [n Hrest]. destruct Hrest as [Hproto Hrest]. destruct Hrest as [Hstor Hrest].
  destruct Hrest as [Hgst0 Hrest]. destruct Hrest as [Hsub Hrest]. destruct Hrest as [Hq Hrest].
  destruct Hrest as [Haq Hrest]. destruct Hrest as [Hmem Hrest]. destruct Hrest as [Halive Hrest].
  destruct Hrest as [Hblocks Hliveblock].
  assert (Hrd_eq : rd = rd0).
  { assert (Heq : fst (Core.get_traj gst0 stor0 n) = (phase, Loaded p, stor', rd)).
    { rewrite Hproto in Hproto'. injection Hproto' as Heq. exact Heq. }
    pose proof (get_traj_rd gst0 stor0 n) as Hrdtr.
    rewrite Heq in Hrdtr. rewrite Hgst0 in Hrdtr. cbn in Hrdtr. exact Hrdtr. }
  rewrite Hrd_eq in Hproto'.
  assert (Htraj : Core.get_traj gst0 stor0 n = ((phase, Loaded p, stor', rd0), Ctrl.cu_stor (Ctrl.cu_drive s))).
  { destruct (Core.get_traj gst0 stor0 n) as [gst' live'] eqn:E.
    cbn in Hproto, Hstor.
    rewrite Hproto in Hproto'. injection Hproto' as Hg'.
    rewrite Hg'. rewrite <- Hstor. reflexivity. }
  rewrite Hgst0 in Htraj.
  pose proof (get_traj_loaded_excl stor0 rd0 n _ _ Htraj p eq_refl) as [Hp [Hswap [Hqg Hqs]]].
  assert (HExcl : ~ In (Core.canon_pair p) (map Core.canon_pair (Stor.stored (Ctrl.cu_stor (Ctrl.cu_drive s))))).
  { apply (canon_excl p (Stor.stored (Ctrl.cu_stor (Ctrl.cu_drive s))) Hp Hswap). }
  assert (Hctl_drive : Ctrl.cu_ctl (Ctrl.cu_drive s) = CtlGet)
    by (rewrite cu_ctl_drive; exact Hctl).
  pose proof (step_get_eval s Hctl_drive) as Hstep.
  rewrite Hstep, HdoneD.
  unfold rep_inv_phase, Core.rep_inv_phase. cbn [Ctrl.cu_ctl].
  split; [exact Hwf|].
  exists p,
    (Bridge.rd_of_wr (Processor.wr_state (Ctrl.cu_proc (Ctrl.cu_drive s)))), 0.
  split.
  { cbn. exact (Ctrl.seed_load_loaded (Ctrl.cu_drive s) phase stor' p rd0 Hproto'). }
  split.
  { cbn. reflexivity. }
  split.
  { cbn. exact Hmem. }
  split.
  { unfold Core.stored_sub_excl, Core.stored_sub.
    split.
    - cbn [Ctrl.cu_stor].
      exact (get_traj_stored_sub stor0 rd0 n N Hsub (phase, Loaded p, stor', rd0) (Ctrl.cu_stor (Ctrl.cu_drive s)) Htraj).
    - exact HExcl. }
  split.
  { exact (get_traj_loaded_active stor0 rd0 n N Hsub _ _ Htraj p eq_refl). }
  split; [exact Haq|].
  split.
  { unfold Core.stor_quiescent. split; assumption. }
  split. { exact Halive. }
  split. { exact Hblocks. }
  split. { exact Hliveblock. }
  left. cbn [Ctrl.cu_load].
  rewrite (Ctrl.seed_load_loaded (Ctrl.cu_drive s) phase stor' p rd0 Hproto').
  apply Loader.init_out_none.
Qed.

(** [mem_wr_decode_label]: a writer-memory decode of an agent of [N]
      has the net's label. *)
  Lemma mem_wr_decode_label (s : t) (N : Net ctx.A) (a : nat) (la : ctx.A) :
    Core.mem_represents_wr0 (Processor.wr_state (Ctrl.cu_proc s)) N ->
    In (a, la) (nt_agents N) ->
    forall pa, Wr.decode (Wr.mem (Processor.wr_state (Ctrl.cu_proc s)) a) = Some pa ->
               pa_label pa = la.
  Proof.
    intros Hmem Hin pa Hdec.
    destruct (Hmem a la Hin) as [pa0 [Hdec0 Hlab]].
    rewrite (Bridge.decode_transport (Wr.mem (Processor.wr_state (Ctrl.cu_proc s)) a)) in Hdec0.
    rewrite Hdec in Hdec0. injection Hdec0 as Hpa. subst pa0. exact Hlab.
  Qed.

  (** [read_decode_rd0]: decoding a bridged reader state is decoding
      the writer state it was bridged from. *)
  Lemma read_decode_rd0 (rd0 : Rd.t) (s : t) (a : nat) :
    rd0 = Bridge.rd_of_wr (Processor.wr_state (Ctrl.cu_proc s)) ->
    forall pa, Rd.decode (Rd.mem rd0 a) = Some pa ->
               Wr.decode (Wr.mem (Processor.wr_state (Ctrl.cu_proc s)) a) = Some pa.
  Proof.
    intros Hrd pa Hdec. rewrite Hrd in Hdec.
    rewrite (Bridge.rd_of_wr_mem (Processor.wr_state (Ctrl.cu_proc s)) a) in Hdec.
    rewrite (Bridge.decode_transport (Wr.mem (Processor.wr_state (Ctrl.cu_proc s)) a)) in Hdec.
    exact Hdec.
  Qed.

  (** **65-T9a alloc_terminal support lemmas.** *)

  (** [alloc_step_preserves_live]: one held alloc step preserves
      liveness of a cell at or above [rc_lo]: if the cell is live, the
      pure core's grant cannot cover it ([alloc_from_free]), so
      [is_free_step_inflight] leaves it unchanged. *)
  Lemma alloc_step_preserves_live (s : Alloc.t) (sz : nat) (cell : nat) :
    (alloc_cfg.rc_lo <= cell)%nat ->
    Alloc.is_free s cell = false ->
    Alloc.is_free (Alloc.step s (Some sz) None) cell = false.
  Proof.
    intros Hrc Hlive.
    pose proof (Alloc.is_free_step_inflight s (Some sz) None 0 cell) as Hstep.
    cbn [iter] in Hstep.
    assert (Hprem : (let (_, a) := Alloc.alloc s sz in
                     match a with
                     | AOk b => ~ b <= cell < b + sz
                     | Allocator.AOom => True end)).
    { destruct (Alloc.alloc s sz) as [s1 [b|]] eqn:Halloc.
      - cbn. intro Hrange. destruct Hrange as [Hb1 Hb2].
        assert (Hok : snd (Alloc.alloc s sz) = AOk b)
          by (rewrite Halloc; reflexivity).
        pose proof (Alloc.alloc_from_free s sz b Hok cell Hrc Hb2 Hb1) as Hfree.
        rewrite Hfree in Hlive. discriminate Hlive.
      - exact I. }
    rewrite (Hstep Hprem I). exact Hlive.
  Qed.

  (** [alloc_step_idle_preserves_is_free]: an idle step leaves every
      cell's freeness unchanged. *)
  Lemma alloc_step_idle_preserves_is_free (s : Alloc.t) (cell : nat) :
    Alloc.is_free (Alloc.step s None None) cell = Alloc.is_free s cell.
  Proof.
    pose proof (Alloc.is_free_step_inflight s None None 0 cell) as Hstep.
    simpl in Hstep. exact (Hstep I I).
  Qed.

  (** [alloc_traj_live_preserved]: liveness of a cell at or above
      [rc_lo] at the start of an [alloc_traj] is preserved to every
      later cycle (each step is either a held alloc step or an idle
      step). *)
  Lemma alloc_traj_live_preserved (ast0 : Ctrl.PA.state) (alloc0 : Alloc.t)
      (n : nat) (cell : nat) :
    (alloc_cfg.rc_lo <= cell)%nat ->
    Alloc.is_free alloc0 cell = false ->
    Alloc.is_free (snd (Core.alloc_traj ast0 alloc0 n)) cell = false.
  Proof.
    intros Hrc Hlive.
    induction n as [| n IH].
    - cbn. exact Hlive.
    - change (Core.alloc_traj ast0 alloc0 (S n)) with (IA.alloc_traj ast0 alloc0 (S n)).
      rewrite (IA.alloc_traj_S ast0 alloc0 n).
      destruct (IA.alloc_traj ast0 alloc0 n) as [ast live] eqn:Htraj.
      cbn [fst snd].
      assert (Hlive_n : Alloc.is_free live cell = false).
      { change (Core.alloc_traj ast0 alloc0 n) with (IA.alloc_traj ast0 alloc0 n) in IH.
        rewrite Htraj in IH. exact IH. }
      destruct (IA.Ctrl.PA.pstep ast live) as [ast' resp_in] eqn:Hstep.
      cbn [fst snd].
      destruct resp_in as [sz|].
      + apply (alloc_step_preserves_live live sz cell); assumption.
      + change (IA.Ctrl.PA.Rp.step live None) with (Alloc.step live None None).
        rewrite alloc_step_idle_preserves_is_free. exact Hlive_n.
  Qed.

  (** [alloc_traj_shift]: the [alloc_traj] trajectory splits at any
      intermediate cycle. *)
  Lemma alloc_traj_shift (ast0 : Ctrl.PA.state) (alloc0 : Alloc.t)
      (m j : nat) :
    IA.alloc_traj ast0 alloc0 (m + j) =
    IA.alloc_traj (fst (IA.alloc_traj ast0 alloc0 m)) (snd (IA.alloc_traj ast0 alloc0 m)) j.
  Proof.
    induction j as [| j IH].
    - rewrite Nat.add_0_r.
      destruct (IA.alloc_traj ast0 alloc0 m) as [ast live] eqn:Hm. cbn. reflexivity.
    - rewrite Nat.add_succ_r.
      rewrite (IA.alloc_traj_S ast0 alloc0 (m + j)).
      rewrite IH.
      rewrite (IA.alloc_traj_S _ _ j).
      reflexivity.
  Qed.

  Lemma iter_S (f : Alloc.t -> Alloc.t) (k : nat) (s : Alloc.t) :
    iter f (S k) s = f (iter f k s).
  Proof.
    revert s. induction k as [| k IH]; intros s.
    - reflexivity.
    - cbn. rewrite <- IH. reflexivity.
  Qed.

  (** [iter_live_of_out]: once the held-request trajectory from [s]
      produces a response to [Some a] at cycle [m - 1], every cell of the
      granted range is live in the state at cycle [m]. *)
  Lemma iter_live_of_out (s : Alloc.t) (a : nat) (m : nat) (b : nat) :
    1 <= m ->
    Alloc.alloc_out (iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) (m - 1) s)
      (Some a) None <> None ->
    snd (Alloc.alloc s a) = AOk b ->
    forall cell, b <= cell -> cell < b + a -> alloc_cfg.rc_lo <= cell ->
      Alloc.is_free (iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) m s) cell = false.
  Proof.
    intros Hm Hout Hok cell Hb1 Hb2 Hrc.
    pose proof (Alloc.corr_alloc s a) as Hcorr.
    destruct Hcorr as [k [Hkb [r [Hout_k [Hr Hstate]]]]].
    assert (Hlive_k : Alloc.is_free (fst (Alloc.alloc s a)) cell = false).
    { exact (Alloc.alloc_now_live s a b Hok cell Hb1 Hb2). }
    destruct (Nat.le_gt_cases m k) as [Hmk | Hmk].
    - (* m <= k: stability pins state at m to the handling state. *)
      assert (Hstab : iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) k s =
                      iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) (S (m - 1)) s).
      { pose proof (Alloc.alloc_state_stable_after_handling s a (m - 1) k) as Hs.
        assert (HS : S (m - 1) <= k) by lia.
        specialize (Hs HS).
        destruct (Alloc.alloc_out (iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) (m - 1) s) (Some a) None) as [resp |] eqn:Eout.
        - exact Hs.
        - exfalso. apply Hout. reflexivity. }
      rewrite Hstate in Hstab.
      replace (S (m - 1)) with m in Hstab by lia.
      rewrite <- Hstab. exact Hlive_k.
    - (* k < m: state at m is one held step past the handling state. *)
      assert (Hstab : iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) m s =
                      iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) (S k) s).
      { pose proof (Alloc.alloc_state_stable_after_handling s a k m) as Hs.
        assert (HS : S k <= m) by lia.
        specialize (Hs HS).
        destruct (Alloc.alloc_out (iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) k s) (Some a) None) as [resp |] eqn:Eout.
        - exact Hs.
        - exfalso. discriminate Hout_k. }
      rewrite Hstab.
      rewrite (iter_S (fun s' : Alloc.t => Alloc.step s' (Some a) None) k s).
      rewrite Hstate.
      apply (alloc_step_preserves_live (fst (Alloc.alloc s a)) a cell); assumption.
  Qed.

  (** [alloc_segment_prefix]: while a held alloc segment has not yet
      reached [Done], the live allocator threads by the held request
      [Some a] and the phase is [Request] or [Wait]. *)
  Lemma alloc_segment_prefix (ast0 : Ctrl.PA.state) (A0 : Alloc.t)
      (i : nat) (a : nat) (rest : list nat) (br : list nat) (k : nat) :
    fst (fst ast0) = CheckReady ->
    IA.pa_aux ast0 = Allocating (i, a :: rest, br) ->
    snd ast0 = A0 ->
    Alloc.in_flight_alloc A0 = false ->
    Alloc.in_flight_free A0 = false ->
    (forall k', k' <= k -> IA.pa_aux (fst (IA.alloc_traj ast0 A0 k')) =
                            Allocating (i, a :: rest, br)) ->
    (forall k', k' <= k -> fst (fst (fst (IA.alloc_traj ast0 A0 k'))) <> Done) ->
    (forall j, 1 <= j -> j <= k ->
       snd (IA.alloc_traj ast0 A0 j) =
       iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) (j - 1) A0) /\
    (forall j, 1 <= j -> j <= k ->
       fst (fst (fst (IA.alloc_traj ast0 A0 j))) = ChannelSig.Request \/
       fst (fst (fst (IA.alloc_traj ast0 A0 j))) = ChannelSig.Wait).
  Proof.
    intros Hph0 Haux0 Hsnap0 Hqa Hqf Hstay Hfirst.
    revert Hstay Hfirst.
    induction k as [| k IH].
    - intros Hstay Hfirst. split; intros j Hj1 Hj; exfalso; lia.
    - intros Hstay Hfirst.
      assert (Hstay_k : forall k', k' <= k ->
          IA.pa_aux (fst (IA.alloc_traj ast0 A0 k')) = Allocating (i, a :: rest, br)).
      { intros k' Hk'. apply Hstay. lia. }
      assert (Hfirst_k : forall k', k' <= k ->
          fst (fst (fst (IA.alloc_traj ast0 A0 k'))) <> Done).
      { intros k' Hk'. apply Hfirst. lia. }
      destruct (IH Hstay_k Hfirst_k) as [Hlive IHph].
      split.
      + intros j Hj1 Hj.
        destruct (Nat.eq_dec j (S k)) as [-> | Hne].
        * destruct (IA.alloc_traj ast0 A0 k) as [[ [ph aux] snap] live] eqn:Hk.
          assert (Haux_k : aux = Allocating (i, a :: rest, br)).
          { specialize (Hstay k (Nat.le_succ_diag_r k)). rewrite Hk in Hstay. cbn in Hstay. exact Hstay. }
          subst aux.
          destruct ph as [| | |] eqn:Hph_eq.
          -- (* CheckReady at k: only possible for k = 0. *)
             assert (Hk0 : k = 0).
             { destruct k as [| k'].
               - reflexivity.
               - exfalso.
                 assert (Hrw : fst (fst (fst (IA.alloc_traj ast0 A0 (S k')))) = ChannelSig.Request \/
                               fst (fst (fst (IA.alloc_traj ast0 A0 (S k')))) = ChannelSig.Wait).
                 { apply IHph; lia. }
                 rewrite Hk in Hrw. destruct Hrw; discriminate. }
             subst k. cbn in Hk. injection Hk as Hast0eq Hlive0.
             subst live.
             subst ast0. cbn [IA.alloc_traj Core.alloc_traj IA.Ctrl.PA.pstep IA.Ctrl.PA.Rq.step IA.Ctrl.PA.Rq.req].
             cbn [fst snd].
             change (IA.Ctrl.PA.Rp.step A0 None) with (Alloc.step A0 None None).
             rewrite (Alloc.idle_preserves_alloc_state A0 Hqa Hqf).
             reflexivity.
          -- (* Request at k *)
             assert (Hlive_k : live =
                 iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) (k - 1) A0).
             { destruct k as [| k'].
               - exfalso. cbn in Hk. injection Hk as Hast0eq _. subst ast0.
                 cbn in Hph0. discriminate Hph0.
               - assert (Hl := Hlive (S k') ltac:(lia) ltac:(lia)).
                 rewrite Hk in Hl. cbn in Hl. exact Hl. }
             rewrite (IA.alloc_traj_S ast0 A0 k). rewrite Hk. cbn [fst snd].
             cbn [IA.Ctrl.PA.pstep IA.Ctrl.PA.Rq.step IA.Ctrl.PA.Rq.req].
             assert (Hk1 : 1 <= k).
             { destruct k as [| k'].
               - exfalso. cbn in Hk. injection Hk as Hast0eq _. subst ast0.
                 cbn in Hph0. discriminate Hph0.
               - lia. }
             rewrite Hlive_k.
             change (IA.Ctrl.PA.Rp.step (iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) (k - 1) A0) (Some a)) with
               (Alloc.step (iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) (k - 1) A0) (Some a) None).
             rewrite <- (iter_S (fun s' : Alloc.t => Alloc.step s' (Some a) None) (k - 1) A0).
             replace (S (k - 1)) with k by lia.
             replace (S k - 1) with k by lia. reflexivity.
          -- (* Wait at k *)
             assert (Hlive_k : live =
                 iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) (k - 1) A0).
             { destruct k as [| k'].
               - exfalso. cbn in Hk. injection Hk as Hast0eq _. subst ast0.
                 cbn in Hph0. discriminate Hph0.
               - assert (Hl := Hlive (S k') ltac:(lia) ltac:(lia)).
                 rewrite Hk in Hl. cbn in Hl. exact Hl. }
             rewrite (IA.alloc_traj_S ast0 A0 k). rewrite Hk. cbn [fst snd].
             cbn [IA.Ctrl.PA.pstep IA.Ctrl.PA.Rq.step IA.Ctrl.PA.Rq.req].
             assert (Hk1 : 1 <= k).
             { destruct k as [| k'].
               - exfalso. cbn in Hk. injection Hk as Hast0eq _. subst ast0.
                 cbn in Hph0. discriminate Hph0.
               - lia. }
             rewrite Hlive_k.
             change (IA.Ctrl.PA.Rp.step (iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) (k - 1) A0) (Some a)) with
               (Alloc.step (iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) (k - 1) A0) (Some a) None).
             rewrite <- (iter_S (fun s' : Alloc.t => Alloc.step s' (Some a) None) (k - 1) A0).
             replace (S (k - 1)) with k by lia.
             replace (S k - 1) with k by lia. reflexivity.
          -- (* Done at k contradicts no-Done *)
             exfalso. apply (Hfirst_k k). lia. rewrite Hk. reflexivity.
        * apply Hlive; lia.
      + intros j Hj1 Hj.
        destruct (Nat.eq_dec j (S k)) as [-> | Hne].
        * destruct (IA.alloc_traj ast0 A0 k) as [[ [ph aux] snap] live] eqn:Hk.
          assert (Haux_k : aux = Allocating (i, a :: rest, br)).
          { specialize (Hstay k (Nat.le_succ_diag_r k)). rewrite Hk in Hstay. cbn in Hstay. exact Hstay. }
          subst aux.
          destruct ph as [| | |] eqn:Hph_eq.
          -- (* CheckReady at k: k = 0, next phase is Request. *)
             assert (Hk0 : k = 0).
             { destruct k as [| k'].
               - reflexivity.
               - exfalso.
                 assert (Hrw : fst (fst (fst (IA.alloc_traj ast0 A0 (S k')))) = ChannelSig.Request \/
                               fst (fst (fst (IA.alloc_traj ast0 A0 (S k')))) = ChannelSig.Wait).
                 { apply IHph; lia. }
                 rewrite Hk in Hrw. destruct Hrw; discriminate. }
             subst k. cbn in Hk. injection Hk as Hast0eq Hlive0.
             subst live.
             subst ast0. cbn [IA.alloc_traj Core.alloc_traj IA.Ctrl.PA.pstep IA.Ctrl.PA.Rq.step IA.Ctrl.PA.Rq.req].
             change (IA.Ctrl.PA.Rp.in_flight A0) with (Alloc.in_flight_alloc A0).
             rewrite Hqa. left. reflexivity.
          -- (* Request at k: next phase is Wait or Done; Done excluded. *)
             rewrite (IA.alloc_traj_S ast0 A0 k). rewrite Hk. cbn [fst snd].
             cbn [IA.Ctrl.PA.pstep IA.Ctrl.PA.Rq.step IA.Ctrl.PA.Rq.req].
             destruct (IA.Ctrl.PA.Rp.out live (Some a)) as [resp |] eqn:Hout.
             ++ cbn [fst]. exfalso. apply (Hfirst (S k)).
                ** lia.
                ** rewrite (IA.alloc_traj_S ast0 A0 k). rewrite Hk.
                   cbn [IA.Ctrl.PA.pstep IA.Ctrl.PA.Rq.step IA.Ctrl.PA.Rq.req].
                   rewrite Hout. reflexivity.
             ++ cbn [fst]. right. reflexivity.
          -- (* Wait at k *)
             rewrite (IA.alloc_traj_S ast0 A0 k). rewrite Hk. cbn [fst snd].
             cbn [IA.Ctrl.PA.pstep IA.Ctrl.PA.Rq.step IA.Ctrl.PA.Rq.req].
             destruct (IA.Ctrl.PA.Rp.out live (Some a)) as [resp |] eqn:Hout.
             ++ cbn [fst]. exfalso. apply (Hfirst (S k)).
                ** lia.
                ** rewrite (IA.alloc_traj_S ast0 A0 k). rewrite Hk.
                   cbn [IA.Ctrl.PA.pstep IA.Ctrl.PA.Rq.step IA.Ctrl.PA.Rq.req].
                   rewrite Hout. reflexivity.
             ++ cbn [fst]. right. reflexivity.
          -- exfalso. apply (Hfirst_k k). lia. rewrite Hk. reflexivity.
        * apply IHph; lia.
  Qed.

  (** [alloc_segment]: at the first [Done] of a held alloc segment, the
      response is the pure core's result and the live allocator threads by
      the held request. *)
  Lemma alloc_segment (ast0 : Ctrl.PA.state) (A0 : Alloc.t)
      (i : nat) (a : nat) (rest : list nat) (br : list nat) (k : nat) :
    fst (fst ast0) = CheckReady ->
    IA.pa_aux ast0 = Allocating (i, a :: rest, br) ->
    snd ast0 = A0 ->
    Alloc.in_flight_alloc A0 = false ->
    Alloc.in_flight_free A0 = false ->
    (forall k', k' <= k -> IA.pa_aux (fst (IA.alloc_traj ast0 A0 k')) =
                            Allocating (i, a :: rest, br)) ->
    (forall k', k' < k -> fst (fst (fst (IA.alloc_traj ast0 A0 k'))) <> Done) ->
    fst (fst (fst (IA.alloc_traj ast0 A0 k))) = Done ->
    2 <= k /\
    (exists resp, IA.Ctrl.PA.Rp.out (snd (IA.alloc_traj ast0 A0 (k - 1))) (Some a) = Some resp /\
                  resp = snd (Alloc.alloc A0 a)) /\
    (exists resp, IA.Ctrl.PA.Rp.out (snd (IA.alloc_traj ast0 A0 k)) (Some a) = Some resp /\
                  resp = snd (Alloc.alloc A0 a)) /\
    snd (IA.alloc_traj ast0 A0 k) =
      iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) (k - 1) A0.
  Proof.
    intros Hph0 Haux0 Hsnap0 Hqa Hqf Hstay Hfirst Hdone.
    destruct k as [| [| k']].
    - cbn in Hdone. exfalso. rewrite Hph0 in Hdone. discriminate Hdone.
    - (* k = 1: step from CheckReady cannot reach Done. *)
      exfalso.
      rewrite (IA.alloc_traj_S ast0 A0 0) in Hdone.
      change (IA.alloc_traj ast0 A0 0) with (ast0, A0) in Hdone.
      destruct ast0 as [[ph aux] snap]. cbn in Hph0, Haux0, Hsnap0. subst ph aux snap.
      cbn [IA.Ctrl.PA.pstep IA.Ctrl.PA.Rq.step IA.Ctrl.PA.Rq.req] in Hdone.
      cbn [fst] in Hdone.
      change (IA.Ctrl.PA.Rp.in_flight A0) with (Alloc.in_flight_alloc A0) in Hdone.
      rewrite Hqa in Hdone. discriminate Hdone.
    - (* k = S (S k'): prefix up to S k', then one step. *)
      assert (Hstay' : forall m, m <= S k' ->
          IA.pa_aux (fst (IA.alloc_traj ast0 A0 m)) = Allocating (i, a :: rest, br)).
      { intros m Hm. apply Hstay. lia. }
      assert (Hfirst' : forall m, m <= S k' ->
          fst (fst (fst (IA.alloc_traj ast0 A0 m))) <> Done).
      { intros m Hm. apply Hfirst. lia. }
      destruct (alloc_segment_prefix ast0 A0 i a rest br (S k')
                  Hph0 Haux0 Hsnap0 Hqa Hqf Hstay' Hfirst') as [Hlive Hph].
      destruct (IA.alloc_traj ast0 A0 (S k')) as [[ [ph aux] snap] live] eqn:Hk.
      assert (Haux_k : aux = Allocating (i, a :: rest, br)).
      { specialize (Hstay (S k') ltac:(lia)). rewrite Hk in Hstay. cbn in Hstay. exact Hstay. }
      subst aux.
      assert (Hph_k : ph = ChannelSig.Request \/ ph = ChannelSig.Wait).
      { assert (Hl := Hph (S k') ltac:(lia) ltac:(lia)). rewrite Hk in Hl. cbn in Hl. exact Hl. }
      assert (Hlive_k : live =
          iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) k' A0).
      { assert (Hl := Hlive (S k') ltac:(lia) ltac:(lia)). rewrite Hk in Hl. cbn in Hl.
        replace (k' - 0) with k' in Hl by lia. exact Hl. }
      rewrite (IA.alloc_traj_S ast0 A0 (S k')) in Hdone.
      rewrite Hk in Hdone.
      cbn [fst snd] in Hdone.
      cbn [IA.Ctrl.PA.pstep IA.Ctrl.PA.Rq.step IA.Ctrl.PA.Rq.req] in Hdone.
      destruct ph as [| | |] eqn:Hph_eq.
      + exfalso. destruct Hph_k; discriminate.
      + destruct (IA.Ctrl.PA.Rp.out live (Some a)) as [resp |] eqn:Hout; cbn [fst] in Hdone.
        * assert (Hresp : resp = snd (Alloc.alloc A0 a)).
          { apply (IA.Ctrl.PA.Rp.alloc_out_correct_on_traj A0 a k' resp).
            change (Alloc.alloc_out (iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) k' A0) (Some a) None = Some resp).
            rewrite <- Hlive_k. exact Hout. }
          repeat split.
          -- lia.
          -- exists resp. split.
             ++ replace (S (S k') - 1) with (S k') by lia.
                rewrite Hk. cbn [fst snd]. exact Hout.
             ++ exact Hresp.
          -- exists resp. split.
             ++ assert (Hstab := Alloc.stable_alloc A0 (Some a) None k' (S k')
                                  (Nat.le_succ_diag_r k')).
                assert (Hout' : Alloc.alloc_out
                                  (iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) k' A0)
                                  (Some a) None = Some resp).
                { rewrite <- Hlive_k. exact Hout. }
                rewrite Hout' in Hstab. cbn in Hstab.
                rewrite (IA.alloc_traj_S ast0 A0 (S k')). rewrite Hk.
                cbn [fst snd].
                cbn [IA.Ctrl.PA.pstep IA.Ctrl.PA.Rq.step IA.Ctrl.PA.Rq.req].
                rewrite Hout. rewrite Hlive_k.
                change (IA.Ctrl.PA.Rp.step (iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) k' A0) (Some a))
                  with (Alloc.step (iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) k' A0) (Some a) None).
                rewrite <- (iter_S (fun s' : Alloc.t => Alloc.step s' (Some a) None) k' A0).
                exact Hstab.
             ++ exact Hresp.
          -- rewrite (IA.alloc_traj_S ast0 A0 (S k')). rewrite Hk.
             cbn [fst snd].
             cbn [IA.Ctrl.PA.pstep IA.Ctrl.PA.Rq.step IA.Ctrl.PA.Rq.req].
             rewrite Hout. rewrite Hlive_k.
             change (IA.Ctrl.PA.Rp.step (iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) k' A0) (Some a))
               with (Alloc.step (iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) k' A0) (Some a) None).
             rewrite <- (iter_S (fun s' : Alloc.t => Alloc.step s' (Some a) None) k' A0).
             replace (S (S k') - 1) with (S k') by lia. reflexivity.
        * discriminate Hdone.
      + destruct (IA.Ctrl.PA.Rp.out live (Some a)) as [resp |] eqn:Hout; cbn [fst] in Hdone.
        * assert (Hresp : resp = snd (Alloc.alloc A0 a)).
          { apply (IA.Ctrl.PA.Rp.alloc_out_correct_on_traj A0 a k' resp).
            change (Alloc.alloc_out (iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) k' A0) (Some a) None = Some resp).
            rewrite <- Hlive_k. exact Hout. }
          repeat split.
          -- lia.
          -- exists resp. split.
             ++ replace (S (S k') - 1) with (S k') by lia.
                rewrite Hk. cbn [fst snd]. exact Hout.
             ++ exact Hresp.
          -- exists resp. split.
             ++ assert (Hstab := Alloc.stable_alloc A0 (Some a) None k' (S k')
                                  (Nat.le_succ_diag_r k')).
                assert (Hout' : Alloc.alloc_out
                                  (iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) k' A0)
                                  (Some a) None = Some resp).
                { rewrite <- Hlive_k. exact Hout. }
                rewrite Hout' in Hstab. cbn in Hstab.
                rewrite (IA.alloc_traj_S ast0 A0 (S k')). rewrite Hk.
                cbn [fst snd].
                cbn [IA.Ctrl.PA.pstep IA.Ctrl.PA.Rq.step IA.Ctrl.PA.Rq.req].
                rewrite Hout. rewrite Hlive_k.
                change (IA.Ctrl.PA.Rp.step (iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) k' A0) (Some a))
                  with (Alloc.step (iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) k' A0) (Some a) None).
                rewrite <- (iter_S (fun s' : Alloc.t => Alloc.step s' (Some a) None) k' A0).
                exact Hstab.
             ++ exact Hresp.
          -- rewrite (IA.alloc_traj_S ast0 A0 (S k')). rewrite Hk.
             cbn [fst snd].
             cbn [IA.Ctrl.PA.pstep IA.Ctrl.PA.Rq.step IA.Ctrl.PA.Rq.req].
             rewrite Hout. rewrite Hlive_k.
             change (IA.Ctrl.PA.Rp.step (iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) k' A0) (Some a))
               with (Alloc.step (iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) k' A0) (Some a) None).
             rewrite <- (iter_S (fun s' : Alloc.t => Alloc.step s' (Some a) None) k' A0).
             replace (S (S k') - 1) with (S k') by lia. reflexivity.
        * discriminate Hdone.
      + exfalso. destruct Hph_k; discriminate.
  Qed.

  (** [alloc_traj_live_preserved_from]: liveness of a cell at or above
      [rc_lo] at any trajectory cycle is preserved to every later cycle. *)
  Lemma alloc_traj_live_preserved_from (ast0 : Ctrl.PA.state) (alloc0 : Alloc.t)
      (h m : nat) (cell : nat) :
    h <= m ->
    alloc_cfg.rc_lo <= cell ->
    Alloc.is_free (snd (Core.alloc_traj ast0 alloc0 h)) cell = false ->
    Alloc.is_free (snd (Core.alloc_traj ast0 alloc0 m)) cell = false.
  Proof.
    intros Hhm Hrc Hlive.
    replace m with (h + (m - h)) by lia.
    change (Core.alloc_traj ast0 alloc0 (h + (m - h))) with
      (IA.alloc_traj ast0 alloc0 (h + (m - h))).
    rewrite (alloc_traj_shift ast0 alloc0 h (m - h)).
    change (fst (IA.alloc_traj ast0 alloc0 h)) with (fst (Core.alloc_traj ast0 alloc0 h)).
    change (snd (IA.alloc_traj ast0 alloc0 h)) with (snd (Core.alloc_traj ast0 alloc0 h)).
    apply (alloc_traj_live_preserved
             (fst (Core.alloc_traj ast0 alloc0 h)) (snd (Core.alloc_traj ast0 alloc0 h))
             (m - h) cell Hrc Hlive).
  Qed.

  (** [alloc_step_preserves_live_uncond]: one held alloc step preserves
      liveness of *every* cell, without the [rc_lo] guard: with
      [Alloc.alloc_rc_lo] a granted base is at or above [rc_lo], so a
      cell below [rc_lo] is never inside the granted range, and a
      cell at or above [rc_lo] is handled as in
      [alloc_step_preserves_live]. *)
  Lemma alloc_step_preserves_live_uncond (s : Alloc.t) (sz : nat) (cell : nat) :
    Alloc.is_free s cell = false ->
    Alloc.is_free (Alloc.step s (Some sz) None) cell = false.
  Proof.
    intros Hlive.
    pose proof (Alloc.is_free_step_inflight s (Some sz) None 0 cell) as Hstep.
    cbn [iter] in Hstep.
    assert (Hprem : (let (_, a) := Alloc.alloc s sz in
                     match a with
                     | AOk b => ~ b <= cell < b + sz
                     | Allocator.AOom => True end)).
    { destruct (Alloc.alloc s sz) as [s1 [b|]] eqn:Halloc.
      - cbn. intro Hrange. destruct Hrange as [Hb1 Hb2].
        assert (Hok : snd (Alloc.alloc s sz) = AOk b)
          by (rewrite Halloc; reflexivity).
        destruct (Alloc.alloc_rc_lo s sz b Hok) as [Hrcb _].
        pose proof (Alloc.alloc_from_free s sz b Hok cell ltac:(lia) Hb2 Hb1) as Hfree.
        rewrite Hfree in Hlive. discriminate Hlive.
      - exact I. }
    rewrite (Hstep Hprem I). exact Hlive.
  Qed.

  (** [alloc_traj_is_free_false_stable]: liveness of a cell along an
      [alloc_traj] is preserved from any earlier cycle [h] to any
      later cycle [n], unconditionally (65-T9b). Each step is a held
      alloc step or an idle step. *)
  Lemma alloc_traj_is_free_false_stable (ast0 : Ctrl.PA.state) (alloc0 : Alloc.t) :
    forall (h n : nat) (i : nat), h <= n ->
    Alloc.is_free (snd (IA.alloc_traj ast0 alloc0 h)) i = false ->
    Alloc.is_free (snd (IA.alloc_traj ast0 alloc0 n)) i = false.
  Proof.
    intros h n i Hhn Hlive.
    revert Hhn Hlive. induction n as [| n IH]; intros Hhn Hlive.
    - assert (h = 0) by lia. subst h. exact Hlive.
    - destruct (Nat.eq_dec h (S n)) as [->|Hne].
      + exact Hlive.
      + assert (Hhn' : h <= n) by lia.
        assert (Hlive_n : Alloc.is_free (snd (IA.alloc_traj ast0 alloc0 n)) i = false).
        { apply (IH Hhn'); exact Hlive. }
        rewrite (IA.alloc_traj_S ast0 alloc0 n).
        destruct (IA.alloc_traj ast0 alloc0 n) as [ast live] eqn:Htraj.
        cbn [fst snd] in Hlive_n |- *.
        destruct (IA.Ctrl.PA.pstep ast live) as [ast' resp_in] eqn:Hstep.
        cbn [fst snd].
        destruct resp_in as [sz|].
        * apply (alloc_step_preserves_live_uncond live sz i Hlive_n).
        * change (IA.Ctrl.PA.Rp.step live None) with (Alloc.step live None None).
          rewrite alloc_step_idle_preserves_is_free. exact Hlive_n.
  Qed.

  Lemma alloc_stay (s : t) (N : Net ctx.A) :
  rep_inv_phase s N -> Ctrl.cu_ctl s = CtlAlloc ->
  rep_inv_phase (Ctrl.cu_drive s) N.
Proof.
  intros Hinv Hctl.
  assert (HctlD : Ctrl.cu_ctl (Ctrl.cu_drive s) = CtlAlloc)
    by (rewrite cu_ctl_drive; exact Hctl).
  unfold rep_inv_phase, Core.rep_inv_phase in Hinv.
  rewrite Hctl in Hinv. cbn in Hinv.
  destruct Hinv as [Hwf Hrest].
  destruct Hrest as [ast0 Hrest]. destruct Hrest as [alloc0 Hrest].
  destruct Hrest as [sizes Hrest]. destruct Hrest as [n Hrest].
  destruct Hrest as [Hproto Hrest]. destruct Hrest as [Halloc Hrest].
  destruct Hrest as [Hast0 Hrest]. destruct Hrest as [Hq0 Hrest].
  destruct Hrest as [Hlive0 Hrest].
  destruct Hrest as [info Hrest]. destruct Hrest as [Hrhs Hrest].
  destruct Hrest as [Hsizes Hrest].
  destruct Hrest as [pa1 Hrest]. destruct Hrest as [pa2 Hrest].
  destruct Hrest as [Hout Hrest]. destruct Hrest as [Hrhsp Hrest].
  destruct Hrest as [bases Hrest]. destruct Hrest as [p Hrest].
  destruct Hrest as [Hpend Hrest]. destruct Hrest as [Hsub Hrest].
  destruct Hrest as [Hsq Hrest]. destruct Hrest as [Hmem Hrest].
  destruct Hrest as [Halive Hrest]. destruct Hrest as [Hblocks Hrest].
  destruct Hrest as [Hliveblock Hgfinal].
  assert (Hdrive : Ctrl.cu_proto (Ctrl.cu_drive s) = Ctrl.PLAlloc (fst (Core.alloc_traj ast0 alloc0 (S n))) /\
                   Ctrl.cu_alloc (Ctrl.cu_drive s) = snd (Core.alloc_traj ast0 alloc0 (S n)) /\
                   Ctrl.cu_stor (Ctrl.cu_drive s) = Ctrl.cu_stor s /\
                   Ctrl.cu_load (Ctrl.cu_drive s) = Ctrl.cu_load s /\
                   Ctrl.cu_rhs (Ctrl.cu_drive s) = Ctrl.cu_rhs s /\
                   Ctrl.cu_proc (Ctrl.cu_drive s) = Ctrl.cu_proc s).
  { destruct (Core.alloc_traj ast0 alloc0 n) as [ast live] eqn:E.
    cbn in Hproto, Halloc.
    unfold Ctrl.cu_drive. rewrite Hctl, Hproto, Halloc.
    change (Core.alloc_traj ast0 alloc0 (S n)) with (IA.alloc_traj ast0 alloc0 (S n)).
    rewrite IA.alloc_traj_S.
    change (IA.alloc_traj ast0 alloc0 n) with (Core.alloc_traj ast0 alloc0 n).
    rewrite E.
    destruct (Ctrl.PA.pstep ast live) as [ast' resp_in]; cbn; repeat split; reflexivity. }
  assert (HliveS : forall (x : nat) (la : ctx.A), In (x, la) (nt_agents N) ->
                   Alloc.is_free (Ctrl.cu_alloc (Ctrl.cu_drive s)) x = false).
  { intros x la Hin. rewrite (proj1 (proj2 Hdrive)).
    assert (Hlive_n : Alloc.is_free (snd (Core.alloc_traj ast0 alloc0 n)) x = false).
    { rewrite <- Halloc. apply (Halive x la Hin). }
    change (snd (Core.alloc_traj ast0 alloc0 (S n))) with (snd (IA.alloc_traj ast0 alloc0 (S n))).
    change (snd (Core.alloc_traj ast0 alloc0 n)) with (snd (IA.alloc_traj ast0 alloc0 n)) in Hlive_n.
    exact (alloc_traj_is_free_false_stable ast0 alloc0 n (S n) x ltac:(lia) Hlive_n). }
  assert (HliveblockS : forall (x : nat) (lx : ctx.A), In (x, lx) (nt_agents N) ->
                   forall i, i < Core.agent_block_size lx ->
                   Alloc.is_free (Ctrl.cu_alloc (Ctrl.cu_drive s)) (x + i) = false).
  { intros x lx Hin i Hi. rewrite (proj1 (proj2 Hdrive)).
    assert (Hlive_n : Alloc.is_free (snd (Core.alloc_traj ast0 alloc0 n)) (x + i) = false).
    { rewrite <- Halloc. apply (Hliveblock x lx Hin i Hi). }
    change (snd (Core.alloc_traj ast0 alloc0 (S n))) with (snd (IA.alloc_traj ast0 alloc0 (S n))).
    change (snd (Core.alloc_traj ast0 alloc0 n)) with (snd (IA.alloc_traj ast0 alloc0 n)) in Hlive_n.
    exact (alloc_traj_is_free_false_stable ast0 alloc0 n (S n) (x + i) ltac:(lia) Hlive_n). }
  unfold rep_inv_phase, Core.rep_inv_phase. rewrite HctlD. cbn.
  split; [exact Hwf|].
  exists ast0, alloc0, sizes, (S n).
  split; [exact (proj1 Hdrive)|]. split; [exact (proj1 (proj2 Hdrive))|].
  split; [exact Hast0|]. split; [exact Hq0|]. split; [exact Hlive0|].
  exists info.
  split; [rewrite (proj1 (proj2 (proj2 (proj2 (proj2 Hdrive))))); exact Hrhs |].
  split; [exact Hsizes|].
  exists pa1, pa2.
  split; [rewrite (proj1 (proj2 (proj2 (proj2 Hdrive)))); exact Hout |].
  split; [exact Hrhsp|].
  exists nil, p.
  split; [exact Hpend|].
  split. { unfold Core.stored_sub_excl, Core.stored_sub in Hsub |- *. rewrite (proj1 (proj2 (proj2 Hdrive))). exact Hsub. }
  split; [rewrite (proj1 (proj2 (proj2 Hdrive))); exact Hsq|].
  split; [rewrite (proj2 (proj2 (proj2 (proj2 (proj2 Hdrive))))); exact Hmem|].
  split; [exact HliveS|].
  split; [exact Hblocks|].
  split; [exact HliveblockS|].
  split; [rewrite (proj1 (proj2 (proj2 (proj2 Hdrive)))); exact (proj1 Hgfinal)|].
  intros r Hr. unfold Core.grant_facts_final.
  repeat split.
  - intros i x la b H1 H2. destruct i; simpl in H2; discriminate H2.
  - intros i x la b H1 H2. destruct i; simpl in H2; discriminate H2.
  - intros i x la b H1 H2. destruct i; simpl in H2; discriminate H2.
  - intros i1 i2 x1 x2 la1 la2 b1 b2 H1 H2 H3 H4 Hne. destruct i1; simpl in H2; discriminate H2.
Qed.

Lemma apply_stay (s : t) (N : Net ctx.A) :
  rep_inv_phase s N -> Ctrl.cu_ctl s = CtlApply ->
  rep_inv_phase (Ctrl.cu_drive s) N.
Proof.
  intros Hinv Hctl.
  assert (HctlD : Ctrl.cu_ctl (Ctrl.cu_drive s) = CtlApply)
    by (rewrite cu_ctl_drive; exact Hctl).
  destruct (Ctrl.cu_proto s) eqn:Hproto.
  - (* PLNone: the drive steps the processor once. *)
    unfold rep_inv_phase, Core.rep_inv_phase in Hinv.
    rewrite Hctl in Hinv. cbn in Hinv.
    destruct Hinv as [Hwf [d [wr0 [st0 [k [Hproc [Hmem [Halive [Hblocks [Hliveblock [Hsub [Hsq [Haq Hwit]]]]]]]]]]]]].
    assert (HprocD : Ctrl.cu_proc (Ctrl.cu_drive s)
                       = iter Processor.step (S k) (Processor.init d wr0 st0)).
    { unfold Ctrl.cu_drive. rewrite Hctl, Hproto. cbn [Ctrl.cu_proc].
      rewrite Hproc. symmetry. apply iter_comm. }
    assert (Hcarry : Ctrl.cu_alloc (Ctrl.cu_drive s) = Ctrl.cu_alloc s /\
                     Ctrl.cu_stor (Ctrl.cu_drive s) = Ctrl.cu_stor s /\
                     Ctrl.cu_load (Ctrl.cu_drive s) = Ctrl.cu_load s /\
                     Ctrl.cu_red (Ctrl.cu_drive s) = Ctrl.cu_red s /\
                     Ctrl.cu_rhs (Ctrl.cu_drive s) = Ctrl.cu_rhs s).
    { unfold Ctrl.cu_drive. rewrite Hctl, Hproto. cbn. repeat split; reflexivity. }
    destruct Hcarry as [Hda [Hdst [Hdl [Hdr Hdrh]]]].
    unfold rep_inv_phase, Core.rep_inv_phase. rewrite HctlD. cbn.
    split; [exact Hwf|].
    exists d, wr0, st0, (S k).
    split; [exact HprocD|].
    split.
    { rewrite HprocD. rewrite Hproc in Hmem.
      unfold Core.mem_represents_wr0 in *. intros a la Hin.
      destruct (Hmem a la Hin) as [pa [Hdec Hlab]].
      destruct (in_dec Nat.eq_dec a (map fst (Processor.encode d))) as [Hin_enc|Hnin].
      - rewrite Processor.encode_correct, map_app in Hin_enc.
        apply in_app_or in Hin_enc.
        destruct Hin_enc as [Hnode|Hrew].
        + exfalso.
          apply in_map_iff in Hnode. destruct Hnode as [[x w] [Hx Ha]].
          cbn in Hx. subst a.
          pose proof (Processor.nodes_written (ad_nodes d) x w Ha) as [id [pa0 [Hid Haid]]].
          subst x.
          assert (Hhas : has_agent ctx.A N id).
          { apply (proj2 (has_agent_In ctx.A N id)).
            exact (in_map fst _ _ Hin). }
          destruct Hwit as [Hwit | [pa1 [pa2 [bases [kred [p [_ [_ [_ [Hd _]]]]]]]]]].
          * destruct Hwit as [rr Hwit]. destruct Hwit as [a1 Hwit]. destruct Hwit as [a2 Hwit].
            destruct Hwit as [r Hwit]. destruct Hwit as [bases Hwit].
            destruct Hwit as [pa1 Hwit]. destruct Hwit as [pa2 Hwit].
            destruct Hwit as [alpha Hwit]. destruct Hwit as [beta Hwit].
            destruct Hwit as [Hres Hwit]. destruct Hwit as [Hd Hwit].
            destruct Hwit as [Hred Hwit]. destruct Hwit as [Hsys Hwit].
            destruct Hwit as [Hla1 Hwit]. destruct Hwit as [Hla2 Hwit].
            destruct Hwit as [Hpl1 Hwit]. destruct Hwit as [Hpl2 Hwit].
            destruct Hwit as [Hact Hwit]. destruct Hwit as [Hstor Hwit].
            destruct Hwit as [Hout Hwit]. destruct Hwit as [Hgrant Hfp].
            assert (Hid_node : In (id, pa0) (rr_nodes rr)).
            { rewrite Hd in Hid. unfold Ctrl.result_to_apply_desc in Hid. cbn in Hid. exact Hid. }
            pose proof (Reducer.result_nodes pa1 pa2 bases rr r Hsys Hred) as [_ [_ [_ Hbase]]].
            assert (Hid_base : In id bases) by (exact (Hbase (id, pa0) Hid_node)).
            destruct (In_nth_error bases id Hid_base) as [i Hb_i].
            pose proof (Reducer.result_nodes_bases pa1 pa2 bases rr r Hsys Hred) as Hlen_bases.
            assert (Hi_lt : (i < length (nt_agents (ru_rhs r)))%nat).
            { rewrite <- Hlen_bases. apply (nth_error_lt _ _ _ _ Hb_i). }
            destruct (nth_error_some_of_lt _ _ _ Hi_lt) as [[x lx] Hnth].
            exact ((proj1 Hgrant i x lx id Hnth Hb_i) Hhas).
          * rewrite Hd in Hid. cbn in Hid. destruct Hid.
        + apply in_map_iff in Hrew. destruct Hrew as [[x w] [Hx Hrew]].
          cbn in Hx. subst a.
          apply (Processor.rewire_applied (ad_rewire d)) in Hrew.
          destruct Hrew as [old [new [Hrew_in Ha]]]. subst x.
          cbn [iter]. rewrite (iter_comm _ Processor.step k (Processor.init d wr0 st0)).
          rewrite Bridge.decode_transport in Hdec.
          destruct (Processor.step_decode_rewire_label d wr0 st0 k old new Hrew_in pa Hdec)
            as [pa' [Hdec' Hlab']].
          exists pa'. split; [rewrite Bridge.decode_transport; exact Hdec' |].
          rewrite Hlab'. exact Hlab.
      - cbn [iter]. rewrite (iter_comm _ Processor.step k (Processor.init d wr0 st0)).
        rewrite (Processor.step_wr_state_local d wr0 st0 k a Hnin).
        exists pa. split; assumption. }
    split; [rewrite Hda; exact Halive|].
    split; [exact Hblocks|].
    split; [rewrite Hda; exact Hliveblock|].
    split.
    { unfold Core.stored_sub. cbn [Ctrl.cu_stor]. rewrite Hdst. exact Hsub. }
    split; [rewrite Hdst; exact Hsq|].
    split; [rewrite Hda; exact Haq|].
    destruct Hwit as [Hwit | [pa1 [pa2 [bases [kred [p [Hrediter [Hdone [Hnone [Hd [HoutL [Hfp Hpend]]]]]]]]]]]].
    + destruct Hwit as [rr Hwit]. destruct Hwit as [a1 Hwit]. destruct Hwit as [a2 Hwit].
      destruct Hwit as [r Hwit]. destruct Hwit as [bases Hwit].
      destruct Hwit as [pa1 Hwit]. destruct Hwit as [pa2 Hwit].
      destruct Hwit as [alpha Hwit]. destruct Hwit as [beta Hwit].
      destruct Hwit as [Hres Hwit]. destruct Hwit as [Hd Hwit].
      destruct Hwit as [Hred Hwit]. destruct Hwit as [Hsys Hwit].
      destruct Hwit as [Hla1 Hwit]. destruct Hwit as [Hla2 Hwit].
      destruct Hwit as [Hpl1 Hwit]. destruct Hwit as [Hpl2 Hwit].
      destruct Hwit as [Hact Hwit]. destruct Hwit as [Hstor Hwit].
      destruct Hwit as [Hout Hwit]. destruct Hwit as [Hgrant Hfp].
      left. exists rr, a1, a2, r, bases, pa1, pa2, alpha, beta.
      split; [rewrite Hdr; exact Hres|]. split; [exact Hd|].
      split; [exact Hred|]. split; [exact Hsys|].
      split; [exact Hla1|]. split; [exact Hla2|].
      split; [exact Hpl1|]. split; [exact Hpl2|].
      split; [exact Hact|].
      split; [rewrite Hdst; exact Hstor|].
      split; [rewrite Hdl; exact Hout|].
      split; [rewrite Hda; exact Hgrant|].
      rewrite Hdl. exact Hfp.
    + right. exists pa1, pa2, bases, kred, p.
      split; [rewrite Hdr; exact Hrediter|].
      split; [rewrite Hdr; exact Hdone|].
      split; [rewrite Hdr; exact Hnone|].
      split; [exact Hd|].
      split; [rewrite Hdl; exact HoutL|].
      split; [rewrite Hdl; exact Hfp|].
      exact Hpend.
  - assert (Hdrive : Ctrl.cu_drive s = s)
      by (unfold Ctrl.cu_drive; rewrite Hctl, Hproto; reflexivity).
    rewrite Hdrive. exact Hinv.
  - assert (Hdrive : Ctrl.cu_drive s = s)
      by (unfold Ctrl.cu_drive; rewrite Hctl, Hproto; reflexivity).
    rewrite Hdrive. exact Hinv.
  - assert (Hdrive : Ctrl.cu_drive s = s)
      by (unfold Ctrl.cu_drive; rewrite Hctl, Hproto; reflexivity).
    rewrite Hdrive. exact Hinv.
  - assert (Hdrive : Ctrl.cu_drive s = s)
      by (unfold Ctrl.cu_drive; rewrite Hctl, Hproto; reflexivity).
    rewrite Hdrive. exact Hinv.
Qed.

Lemma firstn_S_of_skipn (i : nat) (sizes : list nat) (a : nat) (rest : list nat) :
    skipn i sizes = a :: rest -> firstn (S i) sizes = app (firstn i sizes) (a :: nil).
  Proof.
    revert sizes a rest. induction i as [| i IH]; intros sizes a rest Hsk.
    - cbn in Hsk. subst sizes. cbn. reflexivity.
    - destruct sizes as [| x sizes'].
      + cbn in Hsk. discriminate Hsk.
      + cbn in Hsk. specialize (IH sizes' a rest Hsk).
        change (firstn (S (S i)) (x :: sizes')) with (x :: firstn (S i) sizes').
        change (firstn (S i) (x :: sizes')) with (x :: firstn i sizes').
        rewrite IH. reflexivity.
  Qed.

  Lemma skipn_S_of_skipn (i : nat) (sizes : list nat) (a : nat) (rest : list nat) :
    skipn i sizes = a :: rest -> skipn (S i) sizes = rest.
  Proof.
    revert sizes a rest. induction i as [| i IH]; intros sizes a rest Hsk.
    - cbn in Hsk. subst sizes. reflexivity.
    - destruct sizes as [| x sizes'].
      + cbn in Hsk. discriminate Hsk.
      + cbn in Hsk. apply (IH sizes' a rest Hsk).
  Qed.

  (** [pstep_snap_eq]: the [pstep] phase, requester, and response do not
      depend on the snapshot component of the state. *)
  Lemma pstep_snap_eq (ph : ChannelPhase) (rq : Ctrl.PA.Rq.t)
      (live : Alloc.t) (s1 s2 : Alloc.t) :
    fst (fst (fst (IA.Ctrl.PA.pstep ((ph, rq), s1) live))) =
      fst (fst (fst (IA.Ctrl.PA.pstep ((ph, rq), s2) live))) /\
    snd (fst (fst (IA.Ctrl.PA.pstep ((ph, rq), s1) live))) =
      snd (fst (fst (IA.Ctrl.PA.pstep ((ph, rq), s2) live))) /\
    snd (IA.Ctrl.PA.pstep ((ph, rq), s1) live) =
      snd (IA.Ctrl.PA.pstep ((ph, rq), s2) live).
  Proof.
    destruct ph as [| | |]; cbn [IA.Ctrl.PA.pstep].
    all: remember (IA.Ctrl.PA.Rq.step rq) as rq' eqn:Estep.
    all: remember (IA.Ctrl.PA.Rq.req rq) as r eqn:Er.
    all: destruct (IA.Ctrl.PA.Rp.out live r) as [a |] eqn:Eout.
    all: destruct r as [n |].
    all: try destruct (IA.Ctrl.PA.Rp.in_flight live) eqn:?;
         try destruct (IA.Ctrl.PA.Rq.consume rq a) eqn:?;
         cbn [fst snd]; repeat split; reflexivity.
  Qed.

  (** [alloc_traj_snap_eq]: the [alloc_traj] phase, requester, and live
      allocator do not depend on the snapshot component of the starting
      state (only the snapshot itself is carried, unchanged). *)
  Lemma alloc_traj_snap_eq (ph : ChannelPhase) (rq : Ctrl.PA.Rq.t)
      (A0 : Alloc.t) (k : nat) (s1 s2 : Alloc.t) :
    fst (fst (fst (IA.alloc_traj ((ph, rq), s1) A0 k))) =
      fst (fst (fst (IA.alloc_traj ((ph, rq), s2) A0 k))) /\
    snd (fst (fst (IA.alloc_traj ((ph, rq), s1) A0 k))) =
      snd (fst (fst (IA.alloc_traj ((ph, rq), s2) A0 k))) /\
    snd (IA.alloc_traj ((ph, rq), s1) A0 k) =
      snd (IA.alloc_traj ((ph, rq), s2) A0 k).
  Proof.
    induction k as [| k IH].
    - repeat split; reflexivity.
    - rewrite (IA.alloc_traj_S ((ph, rq), s1) A0 k).
      rewrite (IA.alloc_traj_S ((ph, rq), s2) A0 k).
      destruct (IA.alloc_traj ((ph, rq), s1) A0 k) as [[ [ph1 rq1] snap1] live1] eqn:H1.
      destruct (IA.alloc_traj ((ph, rq), s2) A0 k) as [[ [ph2 rq2] snap2] live2] eqn:H2.
      cbn in IH. destruct IH as [Hph [Hrq Hlive]].
      subst ph2 rq2 live2.
      pose proof (pstep_snap_eq ph1 rq1 live1 snap1 snap2) as [Hp [Hr Hresp]].
      destruct (IA.Ctrl.PA.pstep ((ph1, rq1), snap1) live1) as [[[ph' rq'] snap1''] resp1] eqn:E1.
      destruct (IA.Ctrl.PA.pstep ((ph1, rq1), snap2) live1) as [[[ph'' rq''] snap2''] resp2] eqn:E2.
      cbn [fst snd]. repeat split.
      + cbn in Hp. exact Hp.
      + cbn in Hr. exact Hr.
      + cbn in Hresp. rewrite Hresp. reflexivity.
  Qed.

  (** [grant_facts ast0 alloc0 n g]: the per-grant facts for the grants
      [g] (in grant order) along the trajectory: every size is positive,
      every granted cell at or above [rc_lo] is live at some witness cycle
      [h <= n], and was free at some earlier trajectory prefix cycle. *)
  Definition grant_facts (ast0 : Ctrl.PA.state) (alloc0 : Alloc.t) (n : nat)
      (g : list (nat * nat)) : Prop :=
    forall p, In p g ->
      snd p > 0 /\
      (exists h, h <= n /\
                 forall cell, fst p <= cell -> cell < fst p + snd p ->
                              alloc_cfg.rc_lo <= cell ->
                              Alloc.is_free (snd (IA.alloc_traj ast0 alloc0 h)) cell = false) /\
      (forall cell, fst p <= cell -> cell < fst p + snd p -> alloc_cfg.rc_lo <= cell ->
         exists j, j <= n /\ Alloc.is_free (snd (IA.alloc_traj ast0 alloc0 j)) cell = true).

  (** [grant_pairwise g]: distinct grants' ranges are disjoint
      (65-T9b). This is not derivable from [grant_facts] alone: it
      needs the ordering between grants (an earlier grant's live
      witness precedes a later grant's pre-free witness), which
      [alloc_traj_grants_inv] carries via [seg_info]. *)
  Definition grant_pairwise (g : list (nat * nat)) : Prop :=
    forall p1 p2, In p1 g -> In p2 g -> fst p1 <> fst p2 ->
      fst p1 + snd p1 <= fst p2 \/ fst p2 + snd p2 <= fst p1.

  (** [grant_rc_lo g]: every granted base lies at or above [rc_lo]
      (65-T9b), from [Alloc.alloc_rc_lo]. *)
  Definition grant_rc_lo (g : list (nat * nat)) : Prop :=
    forall p, In p g -> alloc_cfg.rc_lo <= fst p.

  (** [seg_info ast0 alloc0 n i suffix br g]: the held-request segment
      information for a non-[CheckReady] phase: the segment started at a
      [CheckReady] cycle [j0], the requester stayed put since, every
      previous grant's witness lies at or before [j0], and the live
      allocator threads by the held request from the segment start. *)
  Definition seg_info (ast0 : Ctrl.PA.state) (alloc0 : Alloc.t) (n : nat)
      (i : nat) (suffix : list nat) (br : list nat) (g : list (nat * nat)) : Prop :=
    forall a rest, suffix = a :: rest ->
    exists (j0 : nat) (Aseg : Alloc.t),
      j0 < n /\
      fst (fst (fst (IA.alloc_traj ast0 alloc0 j0))) = CheckReady /\
      snd (IA.alloc_traj ast0 alloc0 j0) = Aseg /\
      (forall m, j0 <= m -> m <= n ->
         IA.pa_aux (fst (IA.alloc_traj ast0 alloc0 m)) = Allocating (i, suffix, br)) /\
      (forall m, j0 < m -> m < n ->
         fst (fst (fst (IA.alloc_traj ast0 alloc0 m))) = ChannelSig.Request \/
         fst (fst (fst (IA.alloc_traj ast0 alloc0 m))) = ChannelSig.Wait) /\
      (forall p, In p g -> exists h, h <= j0 /\
         forall cell, fst p <= cell -> cell < fst p + snd p ->
                      alloc_cfg.rc_lo <= cell ->
                      Alloc.is_free (snd (IA.alloc_traj ast0 alloc0 h)) cell = false) /\
      snd (IA.alloc_traj ast0 alloc0 n) =
        iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) (n - j0 - 1) Aseg.

  (** [alloc_traj_grants_inv]: the alloc requester's grants along an
      [alloc_traj] from a quiescent [CheckReady] entry are a prefix of
      [sizes] with reversed bases, pairwise-distinct above [rc_lo], and
      each grant's cells are live from its witness cycle onward and were
      free at the segment start. *)
  Lemma alloc_traj_grants_inv (ast0 : Ctrl.PA.state) (alloc0 : Alloc.t)
      (sizes : list nat) :
    ast0 = (CheckReady, Allocating (0, sizes, nil), alloc0) ->
    Alloc.in_flight_alloc alloc0 = false ->
    Alloc.in_flight_free alloc0 = false ->
    (forall sz, In sz sizes -> 0 < sz) ->
    forall n,
      (exists (i : nat) (suffix : list nat) (br : list nat) (g : list (nat * nat)),
         IA.pa_aux (fst (IA.alloc_traj ast0 alloc0 n)) = Allocating (i, suffix, br) /\
         suffix = skipn i sizes /\
         length g = i /\
         map snd g = firstn i sizes /\
         br = rev (map fst g) /\
         NoDup (filter (fun b => alloc_cfg.rc_lo <=? b) (map fst g)) /\
         grant_pairwise g /\
         grant_rc_lo g /\
         grant_facts ast0 alloc0 n g /\
         (fst (fst (fst (IA.alloc_traj ast0 alloc0 n))) = CheckReady \/
          seg_info ast0 alloc0 n i suffix br g)) \/
      (exists (i : nat) (g : list (nat * nat)),
         IA.pa_aux (fst (IA.alloc_traj ast0 alloc0 n)) = AllocDone (i, map fst g) /\
         length g = i /\
         map snd g = sizes /\
         NoDup (filter (fun b => alloc_cfg.rc_lo <=? b) (map fst g)) /\
         grant_pairwise g /\
         grant_rc_lo g /\
         grant_facts ast0 alloc0 n g).
  Proof.
    intros Hast0 Hqa Hqf Hpos. induction n as [| n IH].
    - left. exists 0, sizes, nil, nil. cbn.
      split. { rewrite Hast0. reflexivity. }
      split. { reflexivity. }
      split. { reflexivity. }
      split. { reflexivity. }
      split. { reflexivity. }
      split. { apply NoDup_nil. }
      split. { intros p1 p2 Hp1 Hp2. cbn in Hp1. destruct Hp1. }
      split. { intros p Hp. cbn in Hp. destruct Hp. }
      split. { intros p Hp. cbn in Hp. destruct Hp. }
      left. rewrite Hast0. reflexivity.
    - destruct (IA.alloc_traj ast0 alloc0 n) as [[ [ph aux] snap] live] eqn:Hn.
      rewrite (IA.alloc_traj_S ast0 alloc0 n). rewrite Hn.
      destruct IH as [[i [suffix [br [g Hrest]]]] | [i [g Hrest2]]].
      + destruct Hrest as [Haux [Hsuffix [Hlen [Hmap [Hbr [Hnd [Hpair [Hrcg [Hg Hseg]]]]]]]]].
        destruct aux as [[[cnt sizes'] bases_rev] | [cnt bases_fin]] eqn:Haux_eq.
        * cbn in Haux. injection Haux as Hbr_eq Hsizes_eq Hcnt_eq. subst cnt sizes' bases_rev.
          destruct ph as [| | |].
          -- (* CheckReady *)
             destruct suffix as [| a rest] eqn:Hsuf.
             ++ (* suffix = nil: Rq.step finalizes *)
                right. exists i, g.
                split.
                { cbn [IA.Ctrl.PA.pstep IA.Ctrl.PA.Rq.step IA.Ctrl.PA.Rq.req IA.pa_aux].
                  rewrite Hbr. rewrite rev_involutive. reflexivity. }
                split. { exact Hlen. }
                split.
                { rewrite Hmap.
                  pose proof (firstn_skipn i sizes) as Hfs. rewrite <- Hsuffix in Hfs.
                  rewrite app_nil_r in Hfs. exact Hfs. }
                split. { exact Hnd. }
                split. { exact Hpair. }
                split. { exact Hrcg. }
                intros p Hp. unfold grant_facts in Hg. destruct (Hg p Hp) as [Hpos_p [Hh Hfree]].
                repeat split.
                ** exact Hpos_p.
                ** destruct Hh as [h [Hhn Hlive]]. exists h. split. lia. exact Hlive.
                ** intros cell Hb1 Hb2 Hrc. destruct (Hfree cell Hb1 Hb2 Hrc) as [j [Hjn Hfree_j]].
                   exists j. split. lia. exact Hfree_j.
             ++ (* suffix = a :: rest: new segment starts *)
                assert (Hqa_live : Alloc.in_flight_alloc live = false).
                { pose proof (IA.alloc_traj_phase_inflight ast0 alloc0 (S n) Hqa Hqf n (Nat.le_succ_diag_r n)) as Hinfl.
                  rewrite Hn in Hinfl. cbn in Hinfl.
                  apply Hinfl. left. reflexivity. }
                assert (Hqf_live : Alloc.in_flight_free live = false).
                { pose proof (IA.in_flight_free_idle_alloc_traj ast0 alloc0 n Hqf) as Hf.
                  rewrite Hn in Hf. cbn in Hf. exact Hf. }
                assert (Hlive' : IA.Ctrl.PA.Rp.step live None = live).
                { change (IA.Ctrl.PA.Rp.step live None) with (Alloc.step live None None).
                  apply Alloc.idle_preserves_alloc_state; assumption. }
                left. exists i, (a :: rest), br, g.
                split.
                { cbn [IA.Ctrl.PA.pstep IA.Ctrl.PA.Rq.step IA.Ctrl.PA.Rq.req IA.pa_aux].
                  change (IA.Ctrl.PA.Rp.in_flight live) with (Alloc.in_flight_alloc live).
                  rewrite Hqa_live. reflexivity. }
                split. { exact Hsuffix. }
                split. { exact Hlen. }
                split. { exact Hmap. }
                split. { exact Hbr. }
                split. { exact Hnd. }
                split. { exact Hpair. }
                split. { exact Hrcg. }
                split.
                { intros p Hp. unfold grant_facts in Hg. destruct (Hg p Hp) as [Hpos_p [Hh Hfree]].
                  repeat split.
                  ** exact Hpos_p.
                  ** destruct Hh as [h [Hhn Hlive]]. exists h. split. lia. exact Hlive.
                  ** intros cell Hb1 Hb2 Hrc. destruct (Hfree cell Hb1 Hb2 Hrc) as [j [Hjn Hfree_j]].
                     exists j. split. lia. exact Hfree_j. }
                right. intros a0 rest0 Hsuf0. injection Hsuf0 as Ha0 Hrest0. subst a0 rest0.
                exists n, live. repeat split.
                *** lia.
                *** rewrite Hn. reflexivity.
                *** rewrite Hn. reflexivity.
                *** intros m Hmn HmSn.
                    assert (Hm : m = n \/ m = S n) by lia. destruct Hm as [-> | ->].
                    ---- rewrite Hn. reflexivity.
                    ---- rewrite (IA.alloc_traj_S ast0 alloc0 n). rewrite Hn.
                         cbn [IA.Ctrl.PA.pstep IA.Ctrl.PA.Rq.step IA.Ctrl.PA.Rq.req IA.pa_aux].
                         change (IA.Ctrl.PA.Rp.in_flight live) with (Alloc.in_flight_alloc live).
                         rewrite Hqa_live. reflexivity.
                *** intros m Hmn HmSn. lia.
                *** intros p Hp. unfold grant_facts in Hg. destruct (Hg p Hp) as [_ [Hh _]].
                    destruct Hh as [h [Hhn Hlive]]. exists h. split. lia. exact Hlive.
                *** rewrite (IA.alloc_traj_S ast0 alloc0 n). rewrite Hn.
                    cbn [fst snd].
                    cbn [IA.Ctrl.PA.pstep IA.Ctrl.PA.Rq.step IA.Ctrl.PA.Rq.req].
                    change (IA.Ctrl.PA.Rp.in_flight live) with (Alloc.in_flight_alloc live).
                    rewrite Hqa_live.
                    replace (S n - n - 1) with 0 by lia. cbn [iter]. exact Hlive'.
          -- (* Request *)
             destruct suffix as [| a rest] eqn:Hsuf.
             ++ (* suffix = nil: Rq.step finalizes *)
                right. exists i, g.
                split.
                { cbn [IA.Ctrl.PA.pstep IA.Ctrl.PA.Rq.step IA.Ctrl.PA.Rq.req IA.pa_aux].
                  rewrite Hbr. rewrite rev_involutive. reflexivity. }
                split. { exact Hlen. }
                split.
                { rewrite Hmap.
                  pose proof (firstn_skipn i sizes) as Hfs. rewrite <- Hsuffix in Hfs.
                  rewrite app_nil_r in Hfs. exact Hfs. }
                split. { exact Hnd. }
                split. { exact Hpair. }
                split. { exact Hrcg. }
                intros p Hp. unfold grant_facts in Hg. destruct (Hg p Hp) as [Hpos_p [Hh Hfree]].
                repeat split.
                ** exact Hpos_p.
                ** destruct Hh as [h [Hhn Hlive]]. exists h. split. lia. exact Hlive.
                ** intros cell Hb1 Hb2 Hrc. destruct (Hfree cell Hb1 Hb2 Hrc) as [j [Hjn Hfree_j]].
                   exists j. split. lia. exact Hfree_j.
             ++ (* suffix = a :: rest: segment extends *)
                assert (Hseg' := Hseg).
                destruct Hseg as [Hcr | Hseg].
                ** cbn in Hcr. discriminate Hcr.
                ** assert (Hseg_r := Hseg a rest eq_refl).
                   destruct Hseg_r as [j0 [Aseg Hseg_rest]].
                   destruct Hseg_rest as [Hj0 H1]. destruct H1 as [Hph_j0 H2].
                   destruct H2 as [Hsnd_j0 H3]. destruct H3 as [Hstay H4].
                   destruct H4 as [Hph_seg H5]. destruct H5 as [Hh_seg Hlive_seg].
                   left. exists i, (a :: rest), br, g.
                   split.
                   { cbn [IA.Ctrl.PA.pstep IA.Ctrl.PA.Rq.step IA.Ctrl.PA.Rq.req IA.pa_aux].
                     reflexivity. }
                   split. { exact Hsuffix. }
                   split. { exact Hlen. }
                   split. { exact Hmap. }
                   split. { exact Hbr. }
                   split. { exact Hnd. }
                   split. { exact Hpair. }
                   split. { exact Hrcg. }
                   split.
                   { intros p Hp. unfold grant_facts in Hg. destruct (Hg p Hp) as [Hpos_p [Hh Hfree]].
                     repeat split.
                     *** exact Hpos_p.
                     *** destruct Hh as [h [Hhn Hlive]]. exists h. split. lia. exact Hlive.
                     *** intros cell Hb1 Hb2 Hrc. destruct (Hfree cell Hb1 Hb2 Hrc) as [j [Hjn Hfree_j]].
                         exists j. split. lia. exact Hfree_j. }
                   right. intros a0 rest0 Hsuf0. injection Hsuf0 as Ha0 Hrest0. subst a0 rest0.
                   exists j0, Aseg. repeat split.
                   **** lia.
                   **** exact Hph_j0.
                   **** exact Hsnd_j0.
                   **** intros m Hjm HmSn.
                        assert (Hm : m <= n \/ m = S n) by lia. destruct Hm as [Hm | ->].
                        ---- apply Hstay; lia.
                        ---- rewrite (IA.alloc_traj_S ast0 alloc0 n). rewrite Hn.
                             cbn [IA.Ctrl.PA.pstep IA.Ctrl.PA.Rq.step IA.Ctrl.PA.Rq.req IA.pa_aux].
                             reflexivity.
                   **** intros m Hjm HmSn.
                        assert (Hm : m < n \/ m = n) by lia. destruct Hm as [Hm | ->].
                        ---- apply Hph_seg; lia.
                        ---- rewrite Hn. left. reflexivity.
                   **** intros p Hp. apply Hh_seg. exact Hp.
                   **** rewrite (IA.alloc_traj_S ast0 alloc0 n). rewrite Hn.
                        cbn [fst snd].
                        cbn [IA.Ctrl.PA.pstep IA.Ctrl.PA.Rq.step IA.Ctrl.PA.Rq.req].
                        change (IA.Ctrl.PA.Rp.step live (Some a)) with
                          (Alloc.step live (Some a) None).
                        assert (Hlive_n : live = iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) (n - j0 - 1) Aseg).
                        { rewrite Hn in Hlive_seg. cbn in Hlive_seg. exact Hlive_seg. }
                        cbn [fst snd]. rewrite Hlive_n.
                        rewrite <- (iter_S (fun s' : Alloc.t => Alloc.step s' (Some a) None) (n - j0 - 1) Aseg).
                        replace (S n - j0 - 1) with (S (n - j0 - 1)) by lia. reflexivity.
          -- (* Wait *)
             destruct suffix as [| a rest] eqn:Hsuf.
             ++ (* suffix = nil: Rq.step finalizes *)
                right. exists i, g.
                split.
                { cbn [IA.Ctrl.PA.pstep IA.Ctrl.PA.Rq.step IA.Ctrl.PA.Rq.req IA.pa_aux].
                  rewrite Hbr. rewrite rev_involutive. reflexivity. }
                split. { exact Hlen. }
                split.
                { rewrite Hmap.
                  pose proof (firstn_skipn i sizes) as Hfs. rewrite <- Hsuffix in Hfs.
                  rewrite app_nil_r in Hfs. exact Hfs. }
                split. { exact Hnd. }
                split. { exact Hpair. }
                split. { exact Hrcg. }
                intros p Hp. unfold grant_facts in Hg. destruct (Hg p Hp) as [Hpos_p [Hh Hfree]].
                repeat split.
                ** exact Hpos_p.
                ** destruct Hh as [h [Hhn Hlive]]. exists h. split. lia. exact Hlive.
                ** intros cell Hb1 Hb2 Hrc. destruct (Hfree cell Hb1 Hb2 Hrc) as [j [Hjn Hfree_j]].
                   exists j. split. lia. exact Hfree_j.
             ++ (* suffix = a :: rest: segment extends *)
                assert (Hseg' := Hseg).
                destruct Hseg as [Hcr | Hseg].
                ** cbn in Hcr. discriminate Hcr.
                ** assert (Hseg_r := Hseg a rest eq_refl).
                   destruct Hseg_r as [j0 [Aseg Hseg_rest]].
                   destruct Hseg_rest as [Hj0 H1]. destruct H1 as [Hph_j0 H2].
                   destruct H2 as [Hsnd_j0 H3]. destruct H3 as [Hstay H4].
                   destruct H4 as [Hph_seg H5]. destruct H5 as [Hh_seg Hlive_seg].
                   left. exists i, (a :: rest), br, g.
                   split.
                   { cbn [IA.Ctrl.PA.pstep IA.Ctrl.PA.Rq.step IA.Ctrl.PA.Rq.req IA.pa_aux].
                     reflexivity. }
                   split. { exact Hsuffix. }
                   split. { exact Hlen. }
                   split. { exact Hmap. }
                   split. { exact Hbr. }
                   split. { exact Hnd. }
                   split. { exact Hpair. }
                   split. { exact Hrcg. }
                   split.
                   { intros p Hp. unfold grant_facts in Hg. destruct (Hg p Hp) as [Hpos_p [Hh Hfree]].
                     repeat split.
                     *** exact Hpos_p.
                     *** destruct Hh as [h [Hhn Hlive]]. exists h. split. lia. exact Hlive.
                     *** intros cell Hb1 Hb2 Hrc. destruct (Hfree cell Hb1 Hb2 Hrc) as [j [Hjn Hfree_j]].
                         exists j. split. lia. exact Hfree_j. }
                   right. intros a0 rest0 Hsuf0. injection Hsuf0 as Ha0 Hrest0. subst a0 rest0.
                   exists j0, Aseg. repeat split.
                   **** lia.
                   **** exact Hph_j0.
                   **** exact Hsnd_j0.
                   **** intros m Hjm HmSn.
                        assert (Hm : m <= n \/ m = S n) by lia. destruct Hm as [Hm | ->].
                        ---- apply Hstay; lia.
                        ---- rewrite (IA.alloc_traj_S ast0 alloc0 n). rewrite Hn.
                             cbn [IA.Ctrl.PA.pstep IA.Ctrl.PA.Rq.step IA.Ctrl.PA.Rq.req IA.pa_aux].
                             reflexivity.
                   **** intros m Hjm HmSn.
                        assert (Hm : m < n \/ m = n) by lia. destruct Hm as [Hm | ->].
                        ---- apply Hph_seg; lia.
                        ---- rewrite Hn. right. reflexivity.
                   **** intros p Hp. apply Hh_seg. exact Hp.
                   **** rewrite (IA.alloc_traj_S ast0 alloc0 n). rewrite Hn.
                        cbn [fst snd].
                        cbn [IA.Ctrl.PA.pstep IA.Ctrl.PA.Rq.step IA.Ctrl.PA.Rq.req].
                        change (IA.Ctrl.PA.Rp.step live (Some a)) with
                          (Alloc.step live (Some a) None).
                        assert (Hlive_n : live = iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) (n - j0 - 1) Aseg).
                        { rewrite Hn in Hlive_seg. cbn in Hlive_seg. exact Hlive_seg. }
                        cbn [fst snd]. rewrite Hlive_n.
                        rewrite <- (iter_S (fun s' : Alloc.t => Alloc.step s' (Some a) None) (n - j0 - 1) Aseg).
                        replace (S n - j0 - 1) with (S (n - j0 - 1)) by lia. reflexivity.
          -- destruct suffix as [| a rest] eqn:Hsuf.
             ++ (* suffix = nil *)
                cbn [IA.Ctrl.PA.pstep IA.Ctrl.PA.Rq.req IA.pa_aux].
                destruct (IA.Ctrl.PA.Rp.out live None) as [resp |] eqn:Hout.
                ** right. exists i, g.
                   split.
                   { cbn [IA.pa_aux]. rewrite (IA.Ctrl.PA.Rq.consume_finalize i br resp).
                     rewrite Hbr. rewrite rev_involutive. reflexivity. }
                   split. { exact Hlen. }
                   split.
                   { rewrite Hmap.
                     pose proof (firstn_skipn i sizes) as Hfs. rewrite <- Hsuffix in Hfs.
                     rewrite app_nil_r in Hfs. exact Hfs. }
                   split. { exact Hnd. }
                   split. { exact Hpair. }
                   split. { exact Hrcg. }
                   intros p Hp. unfold grant_facts in Hg. destruct (Hg p Hp) as [Hpos_p [Hh Hfree]].
                   repeat split.
                   exact Hpos_p.
                   destruct Hh as [h [Hhn Hlive]]. exists h. split. lia. exact Hlive.
                   intros cell Hb1 Hb2 Hrc. destruct (Hfree cell Hb1 Hb2 Hrc) as [j [Hjn Hfree_j]].
                   exists j. split. lia. exact Hfree_j.
                ** left. exists i, nil, br, g.
                   split. { cbn [IA.pa_aux]. reflexivity. }
                   split. { exact Hsuffix. }
                   split. { exact Hlen. }
                   split. { exact Hmap. }
                   split. { exact Hbr. }
                   split. { exact Hnd. }
                   split. { exact Hpair. }
                   split. { exact Hrcg. }
                   split.
                   { intros p Hp. unfold grant_facts in Hg. destruct (Hg p Hp) as [Hpos_p [Hh Hfree]].
                     repeat split.
                     + exact Hpos_p.
                     + destruct Hh as [h [Hhn Hlive]]. exists h. split. lia. exact Hlive.
                     + intros cell Hb1 Hb2 Hrc. destruct (Hfree cell Hb1 Hb2 Hrc) as [j [Hjn Hfree_j]].
                       exists j. split. lia. exact Hfree_j. }
                   left. cbn [fst]. reflexivity.
             ++ (* suffix = a :: rest: consume the response, or hold *)
                cbn [IA.Ctrl.PA.pstep IA.Ctrl.PA.Rq.req IA.pa_aux].
                destruct (IA.Ctrl.PA.Rp.out live (Some a)) as [resp |] eqn:Hout.
                destruct Hseg as [Hcr | Hseg].
                { cbn in Hcr. discriminate Hcr. }
                assert (Hseg_r := Hseg a rest eq_refl).
                destruct Hseg_r as [j0 [Aseg Hseg_rest]].
                destruct Hseg_rest as [Hj0 H1]. destruct H1 as [Hph_j0 H2].
                destruct H2 as [Hsnd_j0 H3]. destruct H3 as [Hstay H4].
                destruct H4 as [Hph_seg H5]. destruct H5 as [Hh_seg Hlive_seg].
                destruct (IA.alloc_traj ast0 alloc0 j0) as [[ [ph0 rq0] snap0] live0] eqn:Hj0eq.
                assert (Hph0 : ph0 = CheckReady).
                { cbn in Hph_j0. exact Hph_j0. }
                assert (Hrq0 : rq0 = Allocating (i, a :: rest, br)).
                { assert (Haux_j0 := Hstay j0 (Nat.le_refl j0) (Nat.lt_le_incl j0 n Hj0)).
                  rewrite Hj0eq in Haux_j0. cbn in Haux_j0. exact Haux_j0. }
                assert (Hlive0 : live0 = Aseg).
                { cbn in Hsnd_j0. exact Hsnd_j0. }
                assert (Hqa_seg : Alloc.in_flight_alloc Aseg = false).
                { pose proof (IA.alloc_traj_phase_inflight ast0 alloc0 n Hqa Hqf j0 (Nat.lt_le_incl j0 n Hj0)) as Hinfl.
                  rewrite Hj0eq in Hinfl. cbn in Hinfl.
                  rewrite Hlive0 in Hinfl. apply Hinfl. left. exact Hph0. }
                assert (Hqf_seg : Alloc.in_flight_free Aseg = false).
                { pose proof (IA.in_flight_free_idle_alloc_traj ast0 alloc0 j0 Hqf) as Hf.
                  rewrite Hj0eq in Hf. cbn in Hf. rewrite <- Hlive0. exact Hf. }
                assert (Htransfer : forall k' : nat,
                  fst (fst (fst (IA.alloc_traj (CheckReady, Allocating (i, a :: rest, br), Aseg) Aseg k'))) =
                    fst (fst (fst (IA.alloc_traj ast0 alloc0 (j0 + k')))) /\
                  IA.pa_aux (fst (IA.alloc_traj (CheckReady, Allocating (i, a :: rest, br), Aseg) Aseg k')) =
                    IA.pa_aux (fst (IA.alloc_traj ast0 alloc0 (j0 + k'))) /\
                  snd (IA.alloc_traj (CheckReady, Allocating (i, a :: rest, br), Aseg) Aseg k') =
                    snd (IA.alloc_traj ast0 alloc0 (j0 + k'))).
                { intros k'.
                  rewrite (alloc_traj_shift ast0 alloc0 j0 k').
                  rewrite Hj0eq. cbn [fst snd]. rewrite Hph0. rewrite Hrq0.
                  destruct (alloc_traj_snap_eq CheckReady (Allocating (i, a :: rest, br)) Aseg k' snap0 Aseg)
                    as [Hp [Hr Hlive]].
                  repeat split.
                  - rewrite Hlive0. exact (eq_sym Hp).
                  - unfold IA.pa_aux. rewrite Hlive0. exact (eq_sym Hr).
                  - rewrite Hlive0. exact (eq_sym Hlive). }
                assert (Hstay_seg : forall k', k' <= n - j0 ->
                  IA.pa_aux (fst (IA.alloc_traj (CheckReady, Allocating (i, a :: rest, br), Aseg) Aseg k')) =
                    Allocating (i, a :: rest, br)).
                { intros k' Hk'. pose proof (Htransfer k') as [_ [Hpa _]]. rewrite Hpa.
                  apply Hstay; lia. }
                assert (Hfirst_seg : forall k', k' < n - j0 ->
                  fst (fst (fst (IA.alloc_traj (CheckReady, Allocating (i, a :: rest, br), Aseg) Aseg k'))) <> Done).
                { intros k' Hk' Hd. pose proof (Htransfer k') as [Hph _]. rewrite Hph in Hd.
                  destruct (Nat.eq_dec k' 0) as [-> | Hk0].
                  - replace (j0 + 0) with j0 in Hd by lia. rewrite Hj0eq in Hd. cbn in Hd.
                    rewrite Hph0 in Hd. discriminate Hd.
                  - destruct (Hph_seg (j0 + k') ltac:(lia) ltac:(lia)) as [Hreq | Hwait].
                    + rewrite Hreq in Hd. discriminate Hd.
                    + rewrite Hwait in Hd. discriminate Hd. }
                assert (Hdone_seg : fst (fst (fst (IA.alloc_traj (CheckReady, Allocating (i, a :: rest, br), Aseg) Aseg (n - j0)))) = Done).
                { pose proof (Htransfer (n - j0)) as [Hph _]. rewrite Hph.
                  replace (j0 + (n - j0)) with n by lia. rewrite Hn. reflexivity. }
                destruct (alloc_segment (CheckReady, Allocating (i, a :: rest, br), Aseg) Aseg i a rest br (n - j0)
                    ltac:(reflexivity) ltac:(reflexivity) ltac:(reflexivity) Hqa_seg Hqf_seg Hstay_seg Hfirst_seg Hdone_seg)
                  as [Hk2 [Hout_seg1 [Hout_seg2 Hlive_seg_synth]]].
                destruct Hout_seg2 as [resp2 [Hout2 Hresp2]].
                assert (Hlive_n : live = iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) (n - j0 - 1) Aseg).
                { pose proof (Htransfer (n - j0)) as [_ [_ Hlive_tr]]. rewrite Hlive_tr in Hlive_seg_synth.
                  replace (j0 + (n - j0)) with n in Hlive_seg_synth by lia.
                  rewrite Hn in Hlive_seg_synth. cbn in Hlive_seg_synth. exact Hlive_seg_synth. }
                assert (Hout_live : IA.Ctrl.PA.Rp.out live (Some a) = Some resp2).
                { pose proof (Htransfer (n - j0)) as [_ [_ Hlive_tr]]. rewrite Hlive_tr in Hout2.
                  replace (j0 + (n - j0)) with n in Hout2 by lia.
                  rewrite Hn in Hout2. cbn in Hout2. exact Hout2. }
                assert (Hresp_eq : resp = resp2).
                { rewrite Hout_live in Hout. injection Hout as Hresp_eq. subst resp. reflexivity. }
                subst resp.
                destruct Hout_seg1 as [resp1 [Hout1_synth Hresp1]].
                assert (Hstay_pre : forall k', k' <= n - j0 - 1 ->
                  IA.pa_aux (fst (IA.alloc_traj (CheckReady, Allocating (i, a :: rest, br), Aseg) Aseg k')) =
                    Allocating (i, a :: rest, br)).
                { intros k' Hk'. apply Hstay_seg. lia. }
                assert (Hfirst_pre : forall k', k' <= n - j0 - 1 ->
                  fst (fst (fst (IA.alloc_traj (CheckReady, Allocating (i, a :: rest, br), Aseg) Aseg k'))) <> Done).
                { intros k' Hk'. apply Hfirst_seg. lia. }
                destruct (alloc_segment_prefix (CheckReady, Allocating (i, a :: rest, br), Aseg) Aseg i a rest br (n - j0 - 1)
                    ltac:(reflexivity) ltac:(reflexivity) ltac:(reflexivity) Hqa_seg Hqf_seg Hstay_pre Hfirst_pre)
                  as [Hlive_pre Hph_pre].
                assert (Hlive_prefix : snd (IA.alloc_traj (CheckReady, Allocating (i, a :: rest, br), Aseg) Aseg (n - j0 - 1)) =
                  iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) (n - j0 - 2) Aseg).
                { pose proof (Hlive_pre (n - j0 - 1) ltac:(lia) (Nat.le_refl _)) as Hp.
                  replace ((n - j0 - 1) - 1) with (n - j0 - 2) in Hp by lia. exact Hp. }
                assert (Hout1 : IA.Ctrl.PA.Rp.out
                  (iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) (n - j0 - 2) Aseg) (Some a) = Some resp1).
                { pose proof (Htransfer (n - j0 - 1)) as [_ [_ Hlive_tr]]. rewrite Hlive_tr in Hout1_synth.
                  replace (j0 + (n - j0 - 1)) with (n - 1) in Hout1_synth by lia.
                  replace (j0 + (n - j0 - 1)) with (n - 1) in Hlive_tr by lia.
                  rewrite <- Hlive_tr in Hout1_synth.
                  rewrite Hlive_prefix in Hout1_synth. exact Hout1_synth. }
                destruct (Alloc.alloc Aseg a) as [s1 [b |]] eqn:Halloc.
                cbn in Hresp2. subst resp2.
                assert (Ha_pos : 0 < a).
                { pose proof (firstn_skipn i sizes) as Hfs. rewrite <- Hsuffix in Hfs.
                  assert (Hin : In a (app (firstn i sizes) (a :: rest))) by (apply in_or_app; right; left; reflexivity).
                  rewrite Hfs in Hin. apply (Hpos a Hin). }
                assert (Hok : snd (Alloc.alloc Aseg a) = AOk b) by (rewrite Halloc; reflexivity).
                assert (Hlive_Sn : forall cell, b <= cell -> cell < b + a -> alloc_cfg.rc_lo <= cell ->
                  Alloc.is_free (snd (IA.alloc_traj ast0 alloc0 (S n))) cell = false).
                { intros cell Hb1 Hb2 Hrc.
                  assert (Hstep : snd (IA.alloc_traj ast0 alloc0 (S n)) = IA.Ctrl.PA.Rp.step live None).
                  { rewrite (IA.alloc_traj_S ast0 alloc0 n). rewrite Hn. cbn [fst snd].
                    cbn [IA.Ctrl.PA.pstep IA.Ctrl.PA.Rq.req].
                    destruct (IA.Ctrl.PA.Rp.out live (Some a)) eqn:HoutSn; cbn [fst snd].
                    - reflexivity.
                    - discriminate Hout. }
                  rewrite Hstep. change (IA.Ctrl.PA.Rp.step live None) with (Alloc.step live None None).
                  rewrite alloc_step_idle_preserves_is_free. rewrite Hlive_n.
                  apply (iter_live_of_out Aseg a (n - j0 - 1) b); try lia; try assumption.
                  change (Alloc.alloc_out (iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) (n - j0 - 1 - 1) Aseg) (Some a) None <> None).
                  replace (n - j0 - 1 - 1) with (n - j0 - 2) by lia.
                  intro Hnone.
                  change (IA.Ctrl.PA.Rp.out (iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) (n - j0 - 2) Aseg) (Some a) = None) in Hnone.
                  rewrite Hout1 in Hnone. discriminate Hnone. }
                assert (Hfree_j0 : forall cell, b <= cell -> cell < b + a -> alloc_cfg.rc_lo <= cell ->
                  Alloc.is_free (snd (IA.alloc_traj ast0 alloc0 j0)) cell = true).
                { intros cell Hb1 Hb2 Hrc. rewrite Hj0eq. cbn [snd]. rewrite Hlive0.
                  apply (Alloc.alloc_from_free Aseg a b Hok cell Hrc Hb2 Hb1). }
                left. exists (S i), rest, (b :: br), (app g ((b, a) :: nil)).
                split.
                { cbn [IA.pa_aux]. rewrite (IA.Ctrl.PA.Rq.consume_aok i a rest br b). reflexivity. }
                split. { exact (eq_sym (skipn_S_of_skipn i sizes a rest (eq_sym Hsuffix))). }
                split. { rewrite app_length. rewrite Hlen. cbn. lia. }
                split.
                { rewrite map_app. rewrite Hmap. cbn [map snd].
                  symmetry. exact (firstn_S_of_skipn i sizes a rest (eq_sym Hsuffix)). }
                split.
                { rewrite map_app. cbn [map fst].
                  assert (Hrev : forall l : list nat, rev (app l (b :: nil)) = b :: rev l).
                  { induction l as [| x l IH]; cbn [rev app]; [reflexivity | rewrite IH; reflexivity]. }
                  rewrite Hrev. rewrite <- Hbr. reflexivity. }
                split.
                { rewrite map_app. cbn [map fst]. rewrite filter_app.
                  destruct (Nat.le_gt_cases alloc_cfg.rc_lo b) as [Hrcb | Hrcb].
                  - cbn [filter]. rewrite (proj2 (Nat.leb_le alloc_cfg.rc_lo b) Hrcb). cbn [filter].
                    apply NoDup_app. repeat split.
                    + exact Hnd.
                    + apply NoDup_cons; [intros Hc; cbn in Hc; destruct Hc | apply NoDup_nil].
                    + intros x Hx Hxb. cbn in Hxb. destruct Hxb as [Hxb | Hxb]; [| destruct Hxb]. subst x.
                      apply (filter_In (fun b0 => alloc_cfg.rc_lo <=? b0)) in Hx.
                      destruct Hx as [Hx1 _].
                      apply in_map_iff in Hx1. destruct Hx1 as [p [Hpin Heq]].
                      destruct (Hh_seg p Heq) as [h [Hhj Hlive_h]].
                      assert (Hlive_j0 : Alloc.is_free (snd (IA.alloc_traj ast0 alloc0 j0)) b = false).
                      { pose proof (Hg p Heq) as [Hpos_p _].
                        apply (alloc_traj_live_preserved_from ast0 alloc0 h j0 b Hhj Hrcb).
                        apply Hlive_h; [rewrite Hpin; lia | rewrite Hpin; lia | exact Hrcb]. }
                      rewrite Hj0eq in Hlive_j0. cbn in Hlive_j0. rewrite Hlive0 in Hlive_j0.
                      pose proof (Alloc.alloc_from_free Aseg a b Hok b Hrcb ltac:(lia) ltac:(lia)) as Hfree_b.
                      rewrite Hfree_b in Hlive_j0. discriminate Hlive_j0.
                  - cbn [filter]. rewrite (proj2 (Nat.leb_gt alloc_cfg.rc_lo b) Hrcb). cbn [filter].
                    rewrite app_nil_r. exact Hnd. }
                assert (Hold_new : forall p, In p g -> fst p + snd p <= b \/ b + a <= fst p).
                { intros p Hp.
                  assert (Hcase1 : fst p + snd p <= b \/ b < fst p + snd p) by lia.
                  destruct Hcase1 as [Hle|Hgt]; [left; exact Hle|].
                  assert (Hcase2 : b + a <= fst p \/ fst p < b + a) by lia.
                  destruct Hcase2 as [Hle2|Hgt2]; [right; exact Hle2|].
                  exfalso.
                  pose proof (Hg p Hp) as [Hpos_p _].
                  set (cell := Nat.max b (fst p)).
                  assert (Hcell_b : b <= cell) by (unfold cell; lia).
                  assert (Hcell_p : fst p <= cell) by (unfold cell; lia).
                  assert (Hcell_ba : cell < b + a) by (unfold cell; lia).
                  assert (Hcell_pa : cell < fst p + snd p) by (unfold cell; lia).
                  destruct (Alloc.alloc_rc_lo Aseg a b Hok) as [Hrcb _].
                  assert (Hrc_cell : alloc_cfg.rc_lo <= cell) by lia.
                  destruct (Hh_seg p Hp) as [h [Hhj Hlive_h]].
                  assert (Hlive_j0 : Alloc.is_free (snd (IA.alloc_traj ast0 alloc0 j0)) cell = false).
                  { apply (alloc_traj_live_preserved_from ast0 alloc0 h j0 cell Hhj Hrc_cell).
                    apply (Hlive_h cell Hcell_p Hcell_pa Hrc_cell). }
                  pose proof (Hfree_j0 cell Hcell_b Hcell_ba Hrc_cell) as Hfree_cell.
                  rewrite Hfree_cell in Hlive_j0. discriminate Hlive_j0. }
                split.
                { intros p1 p2 Hp1 Hp2 Hne.
                  apply in_app_or in Hp1. apply in_app_or in Hp2.
                  destruct Hp1 as [Hp1|Hp1]; destruct Hp2 as [Hp2|Hp2].
                  - apply (Hpair p1 p2 Hp1 Hp2 Hne).
                  - cbn in Hp2. destruct Hp2 as [Hp2|Hp2]; [| destruct Hp2]. subst p2.
                    apply Hold_new. exact Hp1.
                  - cbn in Hp1. destruct Hp1 as [Hp1|Hp1]; [| destruct Hp1]. subst p1.
                    destruct (Hold_new p2 Hp2) as [H1|H1]; [right; exact H1 | left; exact H1].
                  - cbn in Hp1. destruct Hp1 as [Hp1|Hp1]; [| destruct Hp1]. subst p1.
                    cbn in Hp2. destruct Hp2 as [Hp2|Hp2]; [| destruct Hp2]. subst p2.
                    contradiction. }
                split.
                { intros p Hp. apply in_app_or in Hp. destruct Hp as [Hp|Hp].
                  - apply Hrcg. exact Hp.
                  - cbn in Hp. destruct Hp as [Hp|Hp]; [| destruct Hp]. subst p.
                    destruct (Alloc.alloc_rc_lo Aseg a b Hok) as [Hrcb _]. exact Hrcb. }
                split.
                { intros p Hp. apply in_app_or in Hp. destruct Hp as [Hp | Hp].
                  - unfold grant_facts in Hg. destruct (Hg p Hp) as [Hpos_p [Hh Hfree]].
                    repeat split.
                    + exact Hpos_p.
                    + destruct Hh as [h [Hhn Hlive]]. exists h. split. lia. exact Hlive.
                    + intros cell Hb1 Hb2 Hrc. destruct (Hfree cell Hb1 Hb2 Hrc) as [j [Hjn Hfree_j]].
                      exists j. split. lia. exact Hfree_j.
                  - cbn in Hp. destruct Hp as [Hp | Hp]; [| destruct Hp]. subst p.
                    repeat split.
                    + exact Ha_pos.
                    + exists (S n). split. lia. exact Hlive_Sn.
                    + intros cell Hb1 Hb2 Hrc. exists j0. split. lia. apply Hfree_j0; assumption. }
                left. cbn [fst]. reflexivity.
                cbn in Hresp2. subst resp2.
                left. exists i, (a :: rest), br, g.
                split. { cbn [IA.pa_aux IA.Ctrl.PA.Rq.consume]. reflexivity. }
                split. { exact Hsuffix. }
                split. { exact Hlen. }
                split. { exact Hmap. }
                split. { exact Hbr. }
                split. { exact Hnd. }
                split. { exact Hpair. }
                split. { exact Hrcg. }
                split.
                { intros p Hp. unfold grant_facts in Hg. destruct (Hg p Hp) as [Hpos_p [Hh Hfree]].
                  repeat split.
                  + exact Hpos_p.
                  + destruct Hh as [h [Hhn Hlive]]. exists h. split. lia. exact Hlive.
                  + intros cell Hb1 Hb2 Hrc. destruct (Hfree cell Hb1 Hb2 Hrc) as [j [Hjn Hfree_j]].
                    exists j. split. lia. exact Hfree_j. }
                left. cbn [fst]. reflexivity.
                left. exists i, (a :: rest), br, g.
                split. { cbn [IA.pa_aux]. reflexivity. }
                split. { exact Hsuffix. }
                split. { exact Hlen. }
                split. { exact Hmap. }
                split. { exact Hbr. }
                split. { exact Hnd. }
                split. { exact Hpair. }
                split. { exact Hrcg. }
                split.
                { intros p Hp. unfold grant_facts in Hg. destruct (Hg p Hp) as [Hpos_p [Hh Hfree]].
                  repeat split.
                  + exact Hpos_p.
                  + destruct Hh as [h [Hhn Hlive]]. exists h. split. lia. exact Hlive.
                  + intros cell Hb1 Hb2 Hrc. destruct (Hfree cell Hb1 Hb2 Hrc) as [j [Hjn Hfree_j]].
                    exists j. split. lia. exact Hfree_j. }
                left. cbn [fst]. reflexivity.
        * cbn in Haux. discriminate Haux.
      + destruct Hrest2 as [Haux [Hlen [Hmap [Hnd [Hpair [Hrcg Hg]]]]]].
        cbn in Haux. subst aux.
        destruct ph as [| | |]; right; exists i, g.
        * split. { cbn [IA.Ctrl.PA.pstep IA.Ctrl.PA.Rq.step IA.Ctrl.PA.Rq.req IA.pa_aux]. reflexivity. }
          split. { exact Hlen. }
          split. { exact Hmap. }
          split. { exact Hnd. }
          split. { exact Hpair. }
          split. { exact Hrcg. }
          intros p Hp. unfold grant_facts in Hg. destruct (Hg p Hp) as [Hpos_p [Hh Hfree]].
          repeat split.
          exact Hpos_p.
          destruct Hh as [h [Hhn Hlive]]. exists h. split. lia. exact Hlive.
          intros cell Hb1 Hb2 Hrc. destruct (Hfree cell Hb1 Hb2 Hrc) as [j [Hjn Hfree_j]].
          exists j. split. lia. exact Hfree_j.
        * split. { cbn [IA.Ctrl.PA.pstep IA.Ctrl.PA.Rq.step IA.Ctrl.PA.Rq.req IA.pa_aux].
            destruct (IA.Ctrl.PA.Rp.out live None) as [resp |]; reflexivity. }
          split. { exact Hlen. }
          split. { exact Hmap. }
          split. { exact Hnd. }
          split. { exact Hpair. }
          split. { exact Hrcg. }
          intros p Hp. unfold grant_facts in Hg. destruct (Hg p Hp) as [Hpos_p [Hh Hfree]].
          repeat split.
          exact Hpos_p.
          destruct Hh as [h [Hhn Hlive]]. exists h. split. lia. exact Hlive.
          intros cell Hb1 Hb2 Hrc. destruct (Hfree cell Hb1 Hb2 Hrc) as [j [Hjn Hfree_j]].
          exists j. split. lia. exact Hfree_j.
        * split. { cbn [IA.Ctrl.PA.pstep IA.Ctrl.PA.Rq.step IA.Ctrl.PA.Rq.req IA.pa_aux].
            destruct (IA.Ctrl.PA.Rp.out live None) as [resp |]; reflexivity. }
          split. { exact Hlen. }
          split. { exact Hmap. }
          split. { exact Hnd. }
          split. { exact Hpair. }
          split. { exact Hrcg. }
          intros p Hp. unfold grant_facts in Hg. destruct (Hg p Hp) as [Hpos_p [Hh Hfree]].
          repeat split.
          exact Hpos_p.
          destruct Hh as [h [Hhn Hlive]]. exists h. split. lia. exact Hlive.
          intros cell Hb1 Hb2 Hrc. destruct (Hfree cell Hb1 Hb2 Hrc) as [j [Hjn Hfree_j]].
          exists j. split. lia. exact Hfree_j.
        * split. { cbn [IA.Ctrl.PA.pstep IA.Ctrl.PA.Rq.req IA.Ctrl.PA.Rq.consume IA.pa_aux].
            destruct (IA.Ctrl.PA.Rp.out live None) as [resp |]; reflexivity. }
          split. { exact Hlen. }
          split. { exact Hmap. }
          split. { exact Hnd. }
          split. { exact Hpair. }
          split. { exact Hrcg. }
          intros p Hp. unfold grant_facts in Hg. destruct (Hg p Hp) as [Hpos_p [Hh Hfree]].
          repeat split.
          exact Hpos_p.
          destruct Hh as [h [Hhn Hlive]]. exists h. split. lia. exact Hlive.
          intros cell Hb1 Hb2 Hrc. destruct (Hfree cell Hb1 Hb2 Hrc) as [j [Hjn Hfree_j]].
          exists j. split. lia. exact Hfree_j.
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
      destruct ph as [| | |]; destruct aux as [[[cnt sizes] bases_rev] | [cnt b]].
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


  (** [fetched_pair_iter]: the loader's retained pair is the [init] pair
      after any number of steps. *)
  Lemma fetched_pair_iter (p : nat * nat) (rs : Rd.t) (k : nat) :
    Loader.fetched_pair (iter Loader.step k (Loader.init p rs)) = p.
  Proof.
    assert (Hgen : forall (m : nat) (x : Loader.state),
               Loader.fetched_pair (iter Loader.step m x) = Loader.fetched_pair x).
    { intros m. induction m as [| m IH]; intros x; cbn [iter].
      - reflexivity.
      - rewrite IH. apply Loader.fetched_pair_step. }
    rewrite Hgen. apply Loader.fetched_pair_init.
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
    destruct Hrest as [p [rd0 [k [Hload [Hrd0 [Hmem [Hsub [Hact [Haq [Hsq [Halive [Hblocks [Hliveblock Hpin]]]]]]]]]]]]].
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
                       Ctrl.cu_stor (Ctrl.cu_drive s) = Ctrl.cu_stor s /\
                       Processor.wr_state (Ctrl.cu_proc (Ctrl.cu_drive s))
                         = Processor.wr_state (Ctrl.cu_proc s)).
    { unfold Ctrl.cu_drive. rewrite Hctl.
      destruct (Ctrl.cu_proto s) as [| gst| ast| frst| sst].
      - exists (S k). split; [| split; [| split]].
        + rewrite Hload. cbn [Ctrl.cu_load].
          rewrite <- (iter_comm _ Loader.step k (Loader.init p rd0)). reflexivity.
        + reflexivity. + reflexivity. + reflexivity.
      - exists k. split; [exact Hload|].
        destruct (Ctrl.PG.pstep gst (Ctrl.cu_stor s)) as [gst' resp_in]; repeat split; reflexivity.
      - exists k. split; [exact Hload|].
        destruct (Ctrl.PA.pstep ast (Ctrl.cu_alloc s)) as [ast' resp_in]; repeat split; reflexivity.
      - exists k. split; [exact Hload|].
        destruct (Ctrl.PF.pstep frst (Ctrl.cu_alloc s)) as [frst' resp_in]; repeat split; reflexivity.
      - exists k. split; [exact Hload|].
        destruct (Ctrl.PS.pstep sst (Ctrl.cu_stor s)) as [sst' resp_in]; repeat split; reflexivity. }
    destruct Hdrive as [K [HloadK [HallocK [HstorK HprocK]]]].
    unfold Ctrl.ctl_prepare_done in Hdone.
    destruct (Loader.out (Ctrl.cu_load (Ctrl.cu_drive s))) as [r|] eqn:Hout; [| discriminate Hdone].
    destruct (Rhs.out (Ctrl.cu_rhs (Ctrl.cu_drive s))) as [info|] eqn:Hrhs; [| discriminate Hdone].
    destruct (Loader.init_out_ppair p rd0 K r) as [pa1 [pa2 Hpp]]; [rewrite HloadK in Hout; exact Hout |].
    rewrite Hpp in Hout.
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [rewrite HallocK; exact Haq|].
    split. { rewrite HallocK. exact Hliveblock. }
    exists info. split; [reflexivity|]. split.
    { unfold Ctrl.alloc_sizes. rewrite Hrhs. reflexivity. }
    exists pa1, pa2. split; [rewrite Hpp; reflexivity|].
    assert (Hrhs_map_pin : Rhs.rhs_map (pa_label pa1, pa_label pa2) = Some info).
    { assert (Hdrive_eq : (Ctrl.cu_proto s = Ctrl.PLNone /\
                           Ctrl.cu_load (Ctrl.cu_drive s) = Loader.step (Ctrl.cu_load s) /\
                           Ctrl.cu_rhs (Ctrl.cu_drive s) = Rhs.step (Ctrl.cu_rhs s) (Ctrl.rhs_input s))
                          \/ Ctrl.cu_drive s = s).
      { unfold Ctrl.cu_drive. rewrite Hctl.
        destruct (Ctrl.cu_proto s) as [| gst| ast| frst| sst]; cbn.
        - left. repeat split; reflexivity.
        - right. reflexivity.
        - right. reflexivity.
        - right. reflexivity.
        - right. reflexivity. }
      destruct Hdrive_eq as [[Hproto_pl [Hload_step Hrhs_step]] | Hdrive_id].
      - destruct (Loader.out (Ctrl.cu_load s)) as [ro|] eqn:Hout_s.
        + destruct ro as [pa1' pa2' |].
          * assert (Hpa_eq : pa1 = pa1' /\ pa2 = pa2').
            { assert (Hstable : Loader.out (Loader.step (Ctrl.cu_load s)) = Loader.out (Ctrl.cu_load s)).
              { apply Loader.out_stable. rewrite Hout_s. discriminate. }
              rewrite Hload_step in Hout. rewrite Hstable, Hout_s in Hout.
              injection Hout as H2 H1. subst pa1 pa2. split; reflexivity. }
            destruct Hpa_eq as [-> ->].
            unfold Ctrl.rhs_input in Hrhs_step. rewrite Hout_s in Hrhs_step. cbn in Hrhs_step.
            rewrite Hrhs_step in Hrhs.
            exact (Rhs.out_step_pinned _ _ info Hrhs).
          * assert (Hstable : Loader.out (Loader.step (Ctrl.cu_load s)) = Loader.out (Ctrl.cu_load s)).
            { apply Loader.out_stable. rewrite Hout_s. discriminate. }
            rewrite Hload_step, Hstable, Hout_s in Hout. discriminate Hout.
        + unfold Ctrl.rhs_input in Hrhs_step. rewrite Hout_s in Hrhs_step. cbn in Hrhs_step.
          rewrite Hrhs_step in Hrhs.
          rewrite (Rhs.out_step_none _) in Hrhs. discriminate Hrhs.
      - rewrite Hdrive_id in Hout, Hrhs.
        destruct Hpin as [Hloader_none | [pa1' [pa2' [Hout' Hpin']]]].
        + rewrite Hloader_none in Hout. discriminate Hout.
        + rewrite Hout' in Hout. injection Hout as H2 H1. subst pa1 pa2.
          apply (Hpin' info Hrhs). }
    split. { exact Hrhs_map_pin. }
    destruct p as [a1 a2].
    assert (Hpend : Core.pending_splice_wr pa1 pa2 nil N (a1, a2)).
    { unfold Core.pending_splice_wr.
      unfold is_active_pair in Hact. cbn in Hact.
      destruct Hact as [Hne [Hag1 [Hag2 Hlink]]].
      unfold has_agent in Hag1, Hag2.
      destruct (agent_label ctx.A N a1) as [alpha|] eqn:Hla1; [| exfalso; apply Hag1; reflexivity].
      destruct (agent_label ctx.A N a2) as [beta|] eqn:Hla2; [| exfalso; apply Hag2; reflexivity].
      destruct (Loader.corr_prepare_done a1 a2 rd0 K pa1 pa2) as [rs' [Hprep Hrs]].
      { rewrite <- HloadK. exact Hout. }
      assert (Hprep_snd : snd (Loader.prepare rd0 (a1, a2)) = Some (pa1, pa2))
        by (rewrite Hprep; reflexivity).
      destruct (Loader.prepare_correct rd0 a1 a2 pa1 pa2 Hprep_snd) as [Hr1 Hr2].
      assert (Hdec1 : Rd.decode (Rd.mem rd0 a1) = Some pa1).
      { destruct (Rd.read rd0 a1) as [s1 r1] eqn:Er1. cbn in Hr1.
          pose proof (Rd.read_correct rd0 a1) as Hrc. rewrite Er1 in Hrc. cbn in Hrc.
          rewrite Hr1 in Hrc. exact Hrc. }
        assert (Hdec2 : Rd.decode (Rd.mem rd0 a2) = Some pa2).
        { destruct (Rd.read rd0 a1) as [s1 r1] eqn:Er1.
          destruct (Rd.read s1 a2) as [s2 r2] eqn:Er2. cbn in Hr2. rewrite Er2 in Hr2. cbn in Hr2.
          pose proof (Rd.read_correct s1 a2) as Hrc. rewrite Er2 in Hrc. cbn in Hrc.
          rewrite Hr2 in Hrc.
          pose proof (Rd.read_mem_stable rd0 s1 a1 ltac:(rewrite Er1; reflexivity) a2) as Hstab.
          rewrite <- Hstab. exact Hrc. }
        assert (Hpa1 : pa_label pa1 = alpha).
        { apply (mem_wr_decode_label s N a1 alpha Hmem).
          - apply (agent_label_Some_In ctx.A N a1 alpha Hla1).
          - apply (read_decode_rd0 rd0 s a1 Hrd0). exact Hdec1. }
        assert (Hpa2 : pa_label pa2 = beta).
        { apply (mem_wr_decode_label s N a2 beta Hmem).
          - apply (agent_label_Some_In ctx.A N a2 beta Hla2).
          - apply (read_decode_rd0 rd0 s a2 Hrd0). exact Hdec2. }
        exists a1, a2, alpha, beta.
        split; [reflexivity|]. split; [exact Hla1|]. split; [exact Hla2|].
        split; [exact Hpa1|]. split; [exact Hpa2|].
        unfold is_active_pair. split; [exact Hne|]. split.
        { unfold has_agent. rewrite Hla1. discriminate. }
        split; [unfold has_agent; rewrite Hla2; discriminate | exact Hlink]. }
    exists nil, (a1, a2).
    split; [exact Hpend|].
    split.
    { unfold Core.stored_sub_excl, Core.stored_sub. cbn [Ctrl.cu_stor].
      rewrite HstorK. unfold Core.stored_sub in Hsub. exact Hsub. }
    split; [rewrite HstorK; exact Hsq|].
    split; [cbn; rewrite HprocK; exact Hmem|].
    split. { rewrite HallocK. exact Halive. }
    split. { exact Hblocks. }
    split. { rewrite HallocK. exact Hliveblock. }
    split. { cbn [Ctrl.cu_load]. rewrite HloadK. apply fetched_pair_iter. }
    intros r0 _. unfold Core.grant_facts_final. repeat split.
    + intros i x la b _ Hb. destruct i; cbn in Hb; discriminate Hb.
    + intros i x la b _ Hb. destruct i; cbn in Hb; discriminate Hb.
    + intros i x la b _ Hb. destruct i; cbn in Hb; discriminate Hb.
    + intros i1 i2 x1 x2 la1 la2 b1 b2 _ Hb1 _ _ _. destruct i1; cbn in Hb1; discriminate Hb1.
  Qed.

  Lemma prepare_entry_same (s : t) (N : Net ctx.A) :
    rep_inv_phase s N ->
    Ctrl.cu_ctl s = CtlPrepare ->
    Ctrl.ctl_prepare_done (Ctrl.cu_drive s) = true ->
    rep_inv_phase (step s) N.
  Proof. intros Hinv Hctl Hdone. exact (prepare_entry s N Hinv Hctl Hdone). Qed.

  Lemma alloc_terminal (s : t) (N : Net ctx.A) :
    rep_inv_phase s N ->
    Ctrl.cu_ctl s = CtlAlloc ->
    Ctrl.ctl_alloc_done s = true ->
    exists (ast0 : Ctrl.PA.state) (alloc0 : Alloc.t) (sizes : list nat)
           (n n0 : nat) (bases : list nat),
      ast0 = (CheckReady, Allocating (0, sizes, nil), alloc0) /\
      Ctrl.cu_proto s = Ctrl.PLAlloc (fst (Core.alloc_traj ast0 alloc0 n)) /\
      Ctrl.cu_alloc s = snd (Core.alloc_traj ast0 alloc0 n) /\
      fst (Core.alloc_traj ast0 alloc0 n) = (CheckReady, AllocDone (n0, bases), alloc0) /\
      Core.alloc_quiescent (Ctrl.cu_alloc s).
  Proof.
    intros Hinv Hctl Hdone.
    unfold rep_inv_phase, Core.rep_inv_phase in Hinv.
    rewrite Hctl in Hinv.
    destruct Hinv as [_ H].
    destruct H as [ast0 [alloc0 [sizes [n [Hproto [Halloc [Hast0 [Hq0 Hrest]]]]]]]].
    destruct (Ctrl.ctl_alloc_done_allocdone s Hdone) as [n0 [bases Haux0]].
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
    exists ast0, alloc0, sizes, n, n0, bases.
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

  (** [alloc_terminal_facts]: [alloc_terminal] with the per-grant
      facts: the terminal [bases] are the grant bases in grant order
      ([length bases = length sizes]), pairwise distinct at or above
      [rc_lo], and each grant's cells at or above [rc_lo] were live
      at a witness cycle and free at an earlier prefix cycle.  The
      [rc_lo] guard is essential: [AllocatorSig] imposes no
      [rc_lo <= b] constraint on granted bases, so distinctness and
      liveness below [rc_lo] are not provable. *)
  Lemma alloc_terminal_facts (s : t) (N : Net ctx.A) :
    rep_inv_phase s N ->
    Ctrl.cu_ctl s = CtlAlloc ->
    Ctrl.ctl_alloc_done s = true ->
    exists (ast0 : Ctrl.PA.state) (alloc0 : Alloc.t) (sizes : list nat)
           (n n0 : nat) (bases : list nat) (g : list (nat * nat)),
      ast0 = (CheckReady, Allocating (0, sizes, nil), alloc0) /\
      Ctrl.cu_proto s = Ctrl.PLAlloc (fst (Core.alloc_traj ast0 alloc0 n)) /\
      Ctrl.cu_alloc s = snd (Core.alloc_traj ast0 alloc0 n) /\
      fst (Core.alloc_traj ast0 alloc0 n) = (CheckReady, AllocDone (n0, bases), alloc0) /\
      Core.alloc_quiescent (Ctrl.cu_alloc s) /\
      length bases = length sizes /\
      NoDup (filter (fun b => alloc_cfg.rc_lo <=? b) bases) /\
      bases = map fst g /\
      n0 = length g /\
      map snd g = sizes /\
      grant_facts ast0 alloc0 n g /\
      grant_pairwise g /\
      grant_rc_lo g /\
      Core.alloc_live_block alloc0 N /\
      (exists info, Rhs.out (Ctrl.cu_rhs s) = Some info /\ sizes = rsi_per_agent info).
  Proof.
    intros Hinv Hctl Hdone.
    unfold rep_inv_phase, Core.rep_inv_phase in Hinv.
    rewrite Hctl in Hinv.
    destruct Hinv as [_ H].
    destruct H as [ast0 [alloc0 [sizes [n [Hproto [Halloc [Hast0 [Hq0 [Hlive0 Hrest]]]]]]]]].
    destruct Hrest as [info [Hrhs [Hsizes _]]].
    assert (Hpos : forall sz, In sz sizes -> 0 < sz).
    { pose proof (Rhs.sizes_positive_law (Ctrl.cu_rhs s)) as Hsp. rewrite Hrhs in Hsp.
      unfold sizes_positive in Hsp. intros sz Hin. apply Hsp. rewrite <- Hsizes. exact Hin. }
    unfold Core.alloc_quiescent in Hq0. destruct Hq0 as [Hqa0 Hqf0].
    destruct (Ctrl.ctl_alloc_done_allocdone s Hdone) as [n0 [bases Haux0]].
    unfold Ctrl.alloc_aux in Haux0. rewrite Hproto in Haux0. cbn in Haux0.
    assert (Hsnap0 : snd ast0 = alloc0) by (rewrite Hast0; reflexivity).
    pose proof (alloc_traj_allocdone_shape ast0 alloc0 n ltac:(rewrite Hast0; reflexivity) Hsnap0) as Hshape.
    destruct (Core.alloc_traj ast0 alloc0 n) as [[ [ph aux] snap] live] eqn:Htraj.
    cbn in Hshape. cbn in Haux0.
    pose proof (alloc_traj_grants_inv ast0 alloc0 sizes Hast0 Hqa0 Hqf0 Hpos n) as Hgr.
    change (Core.alloc_traj ast0 alloc0 n) with (IA.alloc_traj ast0 alloc0 n) in Htraj.
    rewrite Htraj in Hgr. cbn in Hgr.
    injection Haux0 as HauxEq. subst aux.
    destruct Hgr as [Hall | [i [g [Hauxg [Hlen [Hmap [Hnd [Hpair [Hrcg Hgf]]]]]]]]].
    - destruct Hall as [i [suffix [br [g [Hauxg _]]]]]. discriminate Hauxg.
    - destruct Hshape as [Hsnap [_ _]].
      injection Hauxg as Hi Hbases. subst i. symmetry in Hbases.
      assert (Hph : ph = CheckReady).
      { pose proof (alloc_traj_allocdone_shape ast0 alloc0 n ltac:(rewrite Hast0; reflexivity) Hsnap0) as Hsh2.
        change (Core.alloc_traj ast0 alloc0 n) with (IA.alloc_traj ast0 alloc0 n) in Hsh2.
        rewrite Htraj in Hsh2. cbn in Hsh2. destruct Hsh2 as [_ [Hph _]]. exact Hph. }
      exists ast0, alloc0, sizes, n, n0, bases, g.
      repeat split.
      + exact Hast0.
      + change (Core.alloc_traj ast0 alloc0 n) with (IA.alloc_traj ast0 alloc0 n). rewrite Htraj. exact Hproto.
      + change (Core.alloc_traj ast0 alloc0 n) with (IA.alloc_traj ast0 alloc0 n). rewrite Htraj. exact Halloc.
      + change (Core.alloc_traj ast0 alloc0 n) with (IA.alloc_traj ast0 alloc0 n). rewrite Htraj. cbn. rewrite Hph, Hsnap. reflexivity.
      + rewrite Halloc. cbn.
        pose proof (IA.alloc_traj_phase_inflight ast0 alloc0 n Hqa0 Hqf0 n (le_n n)) as Hinfl.
        rewrite Htraj in Hinfl. cbn in Hinfl. apply Hinfl. left. exact Hph.
      + rewrite Halloc. cbn.
        pose proof (IA.in_flight_free_idle_alloc_traj ast0 alloc0 n Hqf0) as Hfree.
        rewrite Htraj in Hfree. cbn in Hfree. exact Hfree.
      + rewrite <- Hbases, length_map, <- Hmap, length_map. reflexivity.
      + rewrite <- Hbases. exact Hnd.
      + symmetry. exact Hbases.
      + rewrite Hlen. reflexivity.
      + exact Hmap.
      + exact (proj1 (Hgf p H)).
      + exact (proj1 (proj2 (Hgf p H))).
      + exact (proj2 (proj2 (Hgf p H))).
      + exact Hpair.
      + exact Hrcg.
      + exact Hlive0.
      + exists info. split; [exact Hrhs | exact Hsizes].
  Qed.

  (** [grant_facts_final_of_terminal]: the distilled [grant_facts_final]
      facts for the final allocator state of an [alloc_traj] terminal
      grant list, from the per-grant [grant_facts], pairwise disjointness,
      [rc_lo] lower bounds, survivor liveness at the initial state, and the
      RHS size alignment. Liveness is propagated from grant witness cycles
      to the terminal cycle, and survivor liveness from cycle 0 to the
      grant's free-witness cycle, by [alloc_traj_is_free_false_stable]. *)
  Lemma grant_facts_final_of_terminal (ast0 : Ctrl.PA.state) (alloc0 : Alloc.t)
      (sizes : list nat) (n : nat) (bases : list nat) (g : list (nat * nat))
      (info : RhsSizesInfo) (N : Net ctx.A) (r : Rule ctx.A)
      (pa1 pa2 : PreparedAgent ctx.A ctx.P) (a : Alloc.t) :
    a = snd (Core.alloc_traj ast0 alloc0 n) ->
    Core.alloc_live_block alloc0 N ->
    map snd g = sizes ->
    sizes = rsi_per_agent info ->
    Rhs.rhs_map (pa_label pa1, pa_label pa2) = Some info ->
    sys_rules reducer_cfg.S (pa_label pa1) (pa_label pa2) = Some r ->
    grant_facts ast0 alloc0 n g ->
    grant_pairwise g ->
    grant_rc_lo g ->
    bases = map fst g ->
    Core.grant_facts_final a N r bases.
  Proof.
    intros Ha Hlive0 Hmap Hsizes Hrhsp Hr Hgf Hpair Hrcg Hbases.
    assert (Ha_traj : a = snd (IA.alloc_traj ast0 alloc0 n))
      by (rewrite Ha; reflexivity).
    assert (Htraj0 : snd (IA.alloc_traj ast0 alloc0 0) = alloc0) by reflexivity.
    assert (Halign : rsi_per_agent info =
               map (fun p => agent_size.size (agent_tag.tag (snd p)))
                   (nt_agents (ru_rhs r)))
      by (apply (align.rhs_per_agent_sizes (pa_label pa1) (pa_label pa2) r info Hr Hrhsp)).
    assert (Hgrant_of_i : forall i x la b,
        nth_error (nt_agents (ru_rhs r)) i = Some (x, la) ->
        nth_error bases i = Some b ->
        exists sz, In (b, sz) g /\ sz = Core.agent_block_size la).
    { intros i x la b Hnth Hb.
      rewrite Hbases in Hb. rewrite nth_error_map in Hb.
      destruct (nth_error g i) as [p|] eqn:Hg_i; [|discriminate Hb].
      destruct p as [b0 sz]. injection Hb as Hb_fst. subst b0.
      assert (Hsnd_i : nth_error (map snd g) i = Some sz).
      { rewrite nth_error_map. rewrite Hg_i. reflexivity. }
      rewrite Hmap, Hsizes, Halign, nth_error_map in Hsnd_i.
      rewrite Hnth in Hsnd_i. injection Hsnd_i as Hsz.
      exists sz. split.
      - apply (nth_error_In _ _ Hg_i).
      - unfold Core.agent_block_size. symmetry. exact Hsz. }
    assert (Hgrant_live : forall i x la b,
        nth_error (nt_agents (ru_rhs r)) i = Some (x, la) ->
        nth_error bases i = Some b ->
        forall j, j < Core.agent_block_size la ->
        Alloc.is_free (snd (IA.alloc_traj ast0 alloc0 n)) (b + j) = false).
    { intros i x la b Hnth Hb j Hj.
      destruct (Hgrant_of_i i x la b Hnth Hb) as [sz [Hin Hsz]].
      destruct (Hgf (b, sz) Hin) as [Hpos [Hh Hfree]].
      destruct Hh as [h [Hhn Hlive_h]].
      assert (Hrc_b : alloc_cfg.rc_lo <= b) by (apply (Hrcg (b, sz) Hin)).
      assert (Hc1 : fst (b, sz) <= b + j) by (cbn; lia).
      assert (Hc2 : b + j < fst (b, sz) + snd (b, sz)) by (cbn; rewrite <- Hsz in Hj; lia).
      assert (Hc3 : alloc_cfg.rc_lo <= b + j) by lia.
      assert (Hlive_n := alloc_traj_is_free_false_stable ast0 alloc0 h n (b + j) Hhn
                           (Hlive_h (b + j) Hc1 Hc2 Hc3)).
      exact Hlive_n. }
    assert (Hgrant_free : forall i x la b,
        nth_error (nt_agents (ru_rhs r)) i = Some (x, la) ->
        nth_error bases i = Some b ->
        forall cell, b <= cell -> cell < b + Core.agent_block_size la ->
        exists j0, j0 <= n /\ Alloc.is_free (snd (IA.alloc_traj ast0 alloc0 j0)) cell = true).
    { intros i x la b Hnth Hb cell Hb1 Hb2.
      destruct (Hgrant_of_i i x la b Hnth Hb) as [sz [Hin Hsz]].
      destruct (Hgf (b, sz) Hin) as [_ [_ Hfree]].
      assert (Hrc_b : alloc_cfg.rc_lo <= b) by (apply (Hrcg (b, sz) Hin)).
      assert (Hc1 : fst (b, sz) <= cell) by (cbn; lia).
      assert (Hc2 : cell < fst (b, sz) + snd (b, sz)) by (cbn; rewrite <- Hsz in Hb2; lia).
      assert (Hc3 : alloc_cfg.rc_lo <= cell) by lia.
      apply (Hfree cell Hc1 Hc2 Hc3). }
    unfold Core.grant_facts_final. repeat split.
    - intros i x la b Hnth Hb.
      destruct (Hgrant_of_i i x la b Hnth Hb) as [sz [Hin Hsz]].
      intro Hhas.
      apply (proj1 (has_agent_In ctx.A N b)) in Hhas.
      apply in_map_iff in Hhas. destruct Hhas as [[b' lb] [Heq Hlb]]. cbn in Heq. subst b'.
      assert (Hlive0_b : Alloc.is_free (snd (IA.alloc_traj ast0 alloc0 0)) b = false).
      { rewrite Htraj0. replace b with (b + 0) by lia. apply (Hlive0 b lb Hlb 0).
        unfold Core.agent_block_size.
        pose proof (agent_size.size_positive (agent_tag.tag lb)); lia. }
      assert (Hszpos : 0 < sz).
      { destruct (Hgf (b, sz) Hin) as [Hpos _]. exact Hpos. }
      destruct (Hgrant_free i x la b Hnth Hb b ltac:(lia)
                  ltac:(rewrite <- Hsz; lia)) as [j0 [Hj0n Hfree_j0]].
      assert (Hlive_j0 := alloc_traj_is_free_false_stable ast0 alloc0 0 j0 b ltac:(lia) Hlive0_b).
      rewrite Hfree_j0 in Hlive_j0. discriminate Hlive_j0.
    - intros i x la b Hnth Hb j Hj. rewrite Ha_traj. exact (Hgrant_live i x la b Hnth Hb j Hj).
    - intros i x la b Hnth Hb a0 lb Ha0.
      destruct (Hgrant_of_i i x la b Hnth Hb) as [sz [Hin Hsz]].
      assert (Hszpos : 0 < sz).
      { destruct (Hgf (b, sz) Hin) as [Hpos _]. exact Hpos. }
      assert (Hlbpos : 0 < Core.agent_block_size lb).
      { unfold Core.agent_block_size.
        pose proof (agent_size.size_positive (agent_tag.tag lb)); lia. }
      assert (Hcase1 : b + sz <= a0 \/ a0 < b + sz) by lia.
      destruct Hcase1 as [Hle|Hgt]; [left; rewrite <- Hsz; exact Hle|].
      assert (Hcase2 : a0 + Core.agent_block_size lb <= b \/ b < a0 + Core.agent_block_size lb) by lia.
      destruct Hcase2 as [Hle2|Hgt2]; [right; exact Hle2|].
      exfalso.
      set (cell := Nat.max b a0).
      assert (Hcell_b : b <= cell) by (unfold cell; lia).
      assert (Hcell_a0 : a0 <= cell) by (unfold cell; lia).
      assert (Hcell_bsz : cell < b + sz) by (unfold cell; lia).
      assert (Hcell_asz : cell < a0 + Core.agent_block_size lb) by (unfold cell; lia).
      assert (Hlive0_cell : Alloc.is_free (snd (IA.alloc_traj ast0 alloc0 0)) cell = false).
      { rewrite Htraj0. replace cell with (a0 + (cell - a0)) by lia.
        apply (Hlive0 a0 lb Ha0 (cell - a0)); lia. }
      destruct (Hgrant_free i x la b Hnth Hb cell Hcell_b
                  ltac:(rewrite <- Hsz; exact Hcell_bsz)) as [j0 [Hj0n Hfree_j0]].
      assert (Hlive_j0 := alloc_traj_is_free_false_stable ast0 alloc0 0 j0 cell ltac:(lia) Hlive0_cell).
      rewrite Hfree_j0 in Hlive_j0. discriminate Hlive_j0.
    - intros i1 i2 x1 x2 la1 la2 b1 b2 Hnth1 Hb1 Hnth2 Hb2 Hne.
      destruct (Hgrant_of_i i1 x1 la1 b1 Hnth1 Hb1) as [sz1 [Hin1 Hsz1]].
      destruct (Hgrant_of_i i2 x2 la2 b2 Hnth2 Hb2) as [sz2 [Hin2 Hsz2]].
      destruct (Hpair (b1, sz1) (b2, sz2) Hin1 Hin2 Hne) as [Hle|Hle].
      + left. rewrite <- Hsz1. exact Hle.
      + right. rewrite <- Hsz2. exact Hle.
  Qed.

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
    destruct Hrest as [ast0 [alloc0 [sizes [n [Hproto [Halloc [Hast0 [Hq0 [Hlive0 Hrest]]]]]]]]].
    destruct Hrest as [info [Hrhs [Hsizes Hrest]]].
    destruct Hrest as [pa1 [pa2 [Hout [Hrhsp Hrest]]]].
    destruct Hrest as [ba0 [p [Hpend [Hsub [Hsq [Hmem [Halive [Hblocks [Hliveblock [Hfp Hgfinal]]]]]]]]]].
    destruct (alloc_terminal_facts s N Hinv0 Hctl Hdone)
      as [A0 [L0 [Sz [M [N0 [B [g Rst]]]]]]].
    destruct Rst as [HA0 [HP0 [HL0 [HEnd [HQ [HlenB [Hnd [Hbases [Hn0 [Hmap [Hgf [Hpair [Hrcg [HliveT [infoT [HrhsT HsizesT]]]]]]]]]]]]]]]].
    assert (Hinfo_eq : infoT = info)
      by (rewrite Hrhs in HrhsT; injection HrhsT as H; symmetry; exact H).
    assert (Hfinal : forall r : Rule ctx.A,
        sys_rules reducer_cfg.S (pa_label pa1) (pa_label pa2) = Some r ->
        Core.grant_facts_final (Ctrl.cu_alloc s) N r B).
    { intros r Hr. subst infoT.
      apply (grant_facts_final_of_terminal A0 L0 Sz M B g info N r pa1 pa2
               (Ctrl.cu_alloc s) HL0 HliveT Hmap HsizesT Hrhsp Hr Hgf Hpair Hrcg Hbases). }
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
    exists pa1, pa2, B, 0, p.
    split.
    { unfold Core.pending_splice_static_wr. split.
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
    split; [cbn; rewrite (Ctrl.cu_drive_cu_proc_carry s ltac:(intro HC; rewrite Hctl in HC; discriminate HC)); exact Hmem|].
    split. { cbn [Ctrl.cu_alloc]. rewrite HallocD. exact Halive. }
    split. { cbn [Ctrl.cu_load]. rewrite HloadD. exact Hout. }
    split. { cbn [Ctrl.cu_load]. rewrite HloadD. exact Hfp. }
    split. { exact Hblocks. }
    split. { cbn [Ctrl.cu_alloc]. rewrite HallocD. exact Hliveblock. }
    intros r Hr. cbn [Ctrl.cu_alloc]. rewrite HallocD. apply (Hfinal r Hr).
  Qed.

  Lemma alloc_entry_same (s : t) (N : Net ctx.A) :
    rep_inv_phase s N ->
    Ctrl.cu_ctl s = CtlAlloc ->
    Ctrl.ctl_alloc_done s = true ->
    rep_inv_phase (step s) N.
  Proof. intros Hinv Hctl Hdone. exact (alloc_entry s N Hinv Hctl Hdone). Qed.

  Lemma reduce_entry_same (s : t) (N : Net ctx.A) :
    rep_inv_phase s N ->
    Ctrl.cu_ctl s = CtlReduce ->
    Ctrl.ctl_reduce_done s = true ->
    rep_inv_phase (step s) N.
  Proof.
    intros Hinv Hctl Hdone. pose proof Hinv as Hinv0.
    unfold rep_inv_phase, Core.rep_inv_phase in Hinv.
    rewrite Hctl in Hinv. cbn in Hinv.
    destruct Hinv as [Hwf Hrest].
    destruct Hrest as [pa1 [pa2 [bases [k [p [Hred [Haq [Hsub [Hsq [Hmem [Halive [HoutL [Hfp [Hblocks [Hliveblock Hgfinal]]]]]]]]]]]]]]].
    unfold Core.pending_splice_static_wr in Hred. destruct Hred as [Hrediter Hpend].
    unfold Core.pending_splice_wr in Hpend.
    destruct Hpend as [a1 [a2 [alpha [beta [Hp [Hla1 [Hla2 [Hpin1 [Hpin2 Hap]]]]]]]]].
    assert (Hres0 : Reducer.result (Ctrl.cu_red s) = Reducer.reduce pa1 pa2 bases).
    { unfold Ctrl.ctl_reduce_done in Hdone. rewrite Hrediter in Hdone.
      rewrite Hrediter. exact (Reducer.corr_reduce_done pa1 pa2 bases k Hdone). }
    assert (Hcase : (exists res r, Reducer.reduce pa1 pa2 bases = Some res /\
                      sys_rules reducer_cfg.S (pa_label pa1) (pa_label pa2) = Some r) \/
                    Reducer.reduce pa1 pa2 bases = None).
    { destruct (Reducer.reduce pa1 pa2 bases) as [res|] eqn:Hr.
      - left. exists res. destruct (Reducer.reduce_rule pa1 pa2 bases res Hr) as [r Hr2].
        exists r. split; [reflexivity | exact Hr2].
      - right. reflexivity. }
    assert (Hdrive : Ctrl.cu_ctl (Ctrl.cu_drive s) = CtlReduce /\
                     Ctrl.ctl_reduce_done (Ctrl.cu_drive s) = true /\
                     Ctrl.cu_alloc (Ctrl.cu_drive s) = Ctrl.cu_alloc s /\
                     Ctrl.cu_stor (Ctrl.cu_drive s) = Ctrl.cu_stor s /\
                     Ctrl.cu_load (Ctrl.cu_drive s) = Ctrl.cu_load s /\
                     Ctrl.cu_proc (Ctrl.cu_drive s) = Ctrl.cu_proc s /\
                     Reducer.result (Ctrl.cu_red (Ctrl.cu_drive s)) = Reducer.reduce pa1 pa2 bases).
    { unfold Ctrl.cu_drive. rewrite Hctl.
      destruct (Ctrl.cu_proto s) as [| gst| ast| frst| sst].
      - cbn [Ctrl.cu_ctl Ctrl.cu_alloc Ctrl.cu_stor Ctrl.cu_load Ctrl.cu_proc Ctrl.ctl_reduce_done Ctrl.cu_red].
        split; [reflexivity|]. split.
        { unfold Ctrl.ctl_reduce_done in Hdone |- *. apply (Reducer.done_sticky _ Hdone). }
        split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        rewrite (Reducer.result_stable (Ctrl.cu_red s)). exact Hres0. exact Hdone.
      - repeat split. all: first [reflexivity | exact Hctl | exact Hdone | exact Hres0].
      - repeat split. all: first [reflexivity | exact Hctl | exact Hdone | exact Hres0].
      - repeat split. all: first [reflexivity | exact Hctl | exact Hdone | exact Hres0].
      - repeat split. all: first [reflexivity | exact Hctl | exact Hdone | exact Hres0]. }
    destruct Hdrive as [Hdc [Hdd [Hda [Hds [Hdl [Hdp Hresd]]]]]].
    pose proof (step_reduce_eval s Hdc) as Hstep.
    rewrite Hstep, Hdd.
    unfold rep_inv_phase, Core.rep_inv_phase. cbn.
    split; [exact Hwf|].
    destruct Hcase as [[res [r [HredSome Hr2]]] | HredNone].
    - exists (Ctrl.result_to_apply_desc res),
             (Processor.wr_state (Ctrl.cu_proc (Ctrl.cu_drive s))),
             (Ctrl.cu_stor (Ctrl.cu_drive s)), 0.
      split.
      { cbn [Ctrl.cu_proc iter]. rewrite (Ctrl.seed_proc_result (Ctrl.cu_drive s) res).
        - reflexivity.
        - rewrite Hresd. exact HredSome. }
      split.
      { cbn [Ctrl.cu_proc]. rewrite (Ctrl.seed_proc_result (Ctrl.cu_drive s) res).
        - rewrite (Processor.init_wr_state (Ctrl.result_to_apply_desc res)
                    (Processor.wr_state (Ctrl.cu_proc (Ctrl.cu_drive s)))
                    (Ctrl.cu_stor (Ctrl.cu_drive s))). rewrite Hdp. exact Hmem.
        - rewrite Hresd. exact HredSome. }
      split.
      { rewrite Hda. exact Halive. }
      split. { exact Hblocks. }
      split. { rewrite Hda. exact Hliveblock. }
      destruct Hsub as [Hsub Hexcl].
      split.
      { unfold Core.stored_sub. cbn [Ctrl.cu_stor].
        rewrite Hds. exact Hsub. }
      split. { rewrite Hds. exact Hsq. }
      split. { rewrite Hda. exact Haq. }
      left.
      exists res, a1, a2, r, bases, pa1, pa2, alpha, beta.
      split; [rewrite Hresd; exact HredSome|].
      split; [reflexivity|]. split; [exact HredSome|].
      split; [exact Hr2|]. split; [exact Hla1|]. split; [exact Hla2|].
      split; [exact Hpin1|]. split; [exact Hpin2|].
      split; [exact Hap|].
      split.
      { rewrite Hp in Hexcl. rewrite Hds. exact Hexcl. }
      split. { cbn [Ctrl.cu_load]. rewrite Hdl. exact HoutL. }
      split. { rewrite Hda. apply (Hgfinal r Hr2). }
      cbn [Ctrl.cu_load]. rewrite Hdl. rewrite Hfp, Hp. reflexivity.
    - exists (mkApplyDesc nil nil),
             (Processor.wr_state (Ctrl.cu_proc (Ctrl.cu_drive s))),
             (Ctrl.cu_stor (Ctrl.cu_drive s)), 0.
      split.
      { cbn [Ctrl.cu_proc iter]. rewrite (Ctrl.seed_proc_none (Ctrl.cu_drive s)).
        - reflexivity.
        - rewrite Hresd. exact HredNone. }
      split.
      { cbn [Ctrl.cu_proc]. rewrite (Ctrl.seed_proc_none (Ctrl.cu_drive s)).
        - rewrite (Processor.init_wr_state (mkApplyDesc nil nil)
                    (Processor.wr_state (Ctrl.cu_proc (Ctrl.cu_drive s)))
                    (Ctrl.cu_stor (Ctrl.cu_drive s))). rewrite Hdp. exact Hmem.
        - rewrite Hresd. exact HredNone. }
      split.
      { rewrite Hda. exact Halive. }
      split. { exact Hblocks. }
      split. { rewrite Hda. exact Hliveblock. }
      split.
      { destruct Hsub as [Hsub _]. unfold Core.stored_sub. cbn [Ctrl.cu_stor].
        rewrite Hds. exact Hsub. }
      split. { rewrite Hds. exact Hsq. }
      split. { rewrite Hda. exact Haq. }
      right.
      assert (HredD : Ctrl.cu_red (Ctrl.cu_drive s)
                      = iter Reducer.step k (Reducer.init pa1 pa2 bases) \/
                      Ctrl.cu_red (Ctrl.cu_drive s)
                      = iter Reducer.step (S k) (Reducer.init pa1 pa2 bases)).
      { unfold Ctrl.cu_drive. rewrite Hctl. destruct (Ctrl.cu_proto s); cbn [Ctrl.cu_red].
        - right. rewrite Hrediter. symmetry. apply iter_comm.
        - left. exact Hrediter.
        - left. exact Hrediter.
        - left. exact Hrediter.
        - left. exact Hrediter. }
      destruct HredD as [HredD | HredD].
      + exists pa1, pa2, bases, k, p.
        split; [exact HredD|]. split; [unfold Ctrl.ctl_reduce_done in Hdd; exact Hdd|].
        split; [rewrite Hresd; exact HredNone|]. split; [reflexivity|].
        split. { rewrite Hdl. exact HoutL. }
        split. { rewrite Hdl. exact Hfp. }
        exists a1, a2, alpha, beta. unfold Core.pending_splice_wr.
        split; [exact Hp|]. split; [exact Hla1|]. split; [exact Hla2|].
        split; [exact Hpin1|]. split; [exact Hpin2|]. exact Hap.
      + exists pa1, pa2, bases, (S k), p.
        split; [exact HredD|]. split; [unfold Ctrl.ctl_reduce_done in Hdd; exact Hdd|].
        split; [rewrite Hresd; exact HredNone|]. split; [reflexivity|].
        split. { rewrite Hdl. exact HoutL. }
        split. { rewrite Hdl. exact Hfp. }
        exists a1, a2, alpha, beta. unfold Core.pending_splice_wr.
        split; [exact Hp|]. split; [exact Hla1|]. split; [exact Hla2|].
        split; [exact Hpin1|]. split; [exact Hpin2|]. exact Hap.
  Qed.

  Lemma reduce_entry (s : t) (N : Net ctx.A) :
    rep_inv_phase s N ->
    Ctrl.cu_ctl s = CtlReduce ->
    Ctrl.ctl_reduce_done s = true ->
    exists N', rep_inv_phase (step s) N'.
  Proof.
    intros Hinv Hctl Hdone. exists N.
    exact (reduce_entry_same s N Hinv Hctl Hdone).
  Qed.


  (** [wr_decode_to_mem]: a [Wr.decode] hit is a [mem_represents_wr0] hit
      (via [Bridge.decode_transport]). *)
  Lemma reduce_entry_drive_same (s : t) (N : Net ctx.A) :
  rep_inv_phase s N ->
  Ctrl.cu_ctl s = CtlReduce ->
  Ctrl.ctl_reduce_done (Ctrl.cu_drive s) = true ->
  rep_inv_phase (step s) N.
Proof.
  intros Hinv Hctl HdoneD.
  pose proof (reduce_stay s N Hinv Hctl) as HinvD.
  unfold rep_inv_phase, Core.rep_inv_phase in HinvD.
  rewrite (cu_ctl_drive s) in HinvD.
  cbn in HinvD.
  destruct HinvD as [Hwf Hrest].
  rewrite Hctl in Hrest.
  cbn in Hrest.
  destruct Hrest as [pa1 Hrest]. destruct Hrest as [pa2 Hrest].
  destruct Hrest as [bases Hrest]. destruct Hrest as [k Hrest].
  destruct Hrest as [p Hrest].
  destruct Hrest as [Hred Hrest]. destruct Hrest as [Haq Hrest].
  destruct Hrest as [Hsub Hrest]. destruct Hrest as [Hsq Hrest].
  destruct Hrest as [Hmem Hrest]. destruct Hrest as [Halive Hrest].
  destruct Hrest as [HoutL Hrest]. destruct Hrest as [Hfp Hrest].
  destruct Hrest as [Hblocks [Hliveblock Hgfinal]].
  unfold Core.pending_splice_static_wr in Hred. destruct Hred as [Hrediter Hpend].
  unfold Core.pending_splice_wr in Hpend.
  destruct Hpend as [a1 [a2 [alpha [beta [Hp [Hla1 [Hla2 [Hpin1 [Hpin2 Hap]]]]]]]]].
  assert (Hresd : Reducer.result (Ctrl.cu_red (Ctrl.cu_drive s)) = Reducer.reduce pa1 pa2 bases).
  { unfold Ctrl.ctl_reduce_done in HdoneD. rewrite Hrediter in HdoneD.
    rewrite Hrediter. exact (Reducer.corr_reduce_done pa1 pa2 bases k HdoneD). }
  assert (Hcase : (exists res r, Reducer.reduce pa1 pa2 bases = Some res /\
                      sys_rules reducer_cfg.S (pa_label pa1) (pa_label pa2) = Some r) \/
                    Reducer.reduce pa1 pa2 bases = None).
  { destruct (Reducer.reduce pa1 pa2 bases) as [res|] eqn:Hr.
    - left. exists res. destruct (Reducer.reduce_rule pa1 pa2 bases res Hr) as [r Hr2].
      exists r. split; [reflexivity | exact Hr2].
    - right. reflexivity. }
  assert (Hdc : Ctrl.cu_ctl (Ctrl.cu_drive s) = CtlReduce)
    by (rewrite cu_ctl_drive; exact Hctl).
  pose proof (step_reduce_eval s Hdc) as Hstep.
  rewrite Hstep, HdoneD.
  unfold rep_inv_phase, Core.rep_inv_phase. cbn.
  split; [exact Hwf|].
  destruct Hcase as [[res [r [HredSome Hr2]]] | HredNone].
  - exists (Ctrl.result_to_apply_desc res),
           (Processor.wr_state (Ctrl.cu_proc (Ctrl.cu_drive s))),
           (Ctrl.cu_stor (Ctrl.cu_drive s)), 0.
    split.
    { cbn [Ctrl.cu_proc iter]. rewrite (Ctrl.seed_proc_result (Ctrl.cu_drive s) res).
      - reflexivity.
      - rewrite Hresd. exact HredSome. }
    split.
    { cbn [Ctrl.cu_proc]. rewrite (Ctrl.seed_proc_result (Ctrl.cu_drive s) res).
      - rewrite (Processor.init_wr_state (Ctrl.result_to_apply_desc res)
                  (Processor.wr_state (Ctrl.cu_proc (Ctrl.cu_drive s)))
                  (Ctrl.cu_stor (Ctrl.cu_drive s))). exact Hmem.
      - rewrite Hresd. exact HredSome. }
    split. { exact Halive. }
    split. { exact Hblocks. }
    split. { exact Hliveblock. }
    destruct Hsub as [Hsub Hexcl].
    split. { exact Hsub. }
    split. { exact Hsq. }
    split. { exact Haq. }
    left.
    exists res, a1, a2, r, bases, pa1, pa2, alpha, beta.
    split; [rewrite Hresd; exact HredSome|].
    split; [reflexivity|]. split; [exact HredSome|].
    split; [exact Hr2|]. split; [exact Hla1|]. split; [exact Hla2|].
    split; [exact Hpin1|]. split; [exact Hpin2|].
    split; [exact Hap|].
    split. { rewrite Hp in Hexcl. exact Hexcl. }
    split. { exact HoutL. }
    split. { apply (Hgfinal r Hr2). }
    rewrite Hfp, Hp. reflexivity.
  - exists (mkApplyDesc nil nil),
           (Processor.wr_state (Ctrl.cu_proc (Ctrl.cu_drive s))),
           (Ctrl.cu_stor (Ctrl.cu_drive s)), 0.
    split.
    { cbn [Ctrl.cu_proc iter]. rewrite (Ctrl.seed_proc_none (Ctrl.cu_drive s)).
      - reflexivity.
      - rewrite Hresd. exact HredNone. }
    split.
    { cbn [Ctrl.cu_proc]. rewrite (Ctrl.seed_proc_none (Ctrl.cu_drive s)).
      - rewrite (Processor.init_wr_state (mkApplyDesc nil nil)
                  (Processor.wr_state (Ctrl.cu_proc (Ctrl.cu_drive s)))
                  (Ctrl.cu_stor (Ctrl.cu_drive s))). exact Hmem.
      - rewrite Hresd. exact HredNone. }
    split. { exact Halive. }
    split. { exact Hblocks. }
    split. { exact Hliveblock. }
    split. { destruct Hsub as [Hsub _]. exact Hsub. }
    split. { exact Hsq. }
    split. { exact Haq. }
    right. exists pa1, pa2, bases, k, p.
    split; [exact Hrediter|]. split; [unfold Ctrl.ctl_reduce_done in HdoneD; exact HdoneD|].
    split; [rewrite Hresd; exact HredNone|]. split; [reflexivity|].
    split; [exact HoutL|]. split; [exact Hfp|].
    exists a1, a2, alpha, beta. unfold Core.pending_splice_wr.
    split; [exact Hp|]. split; [exact Hla1|]. split; [exact Hla2|].
    split; [exact Hpin1|]. split; [exact Hpin2|]. exact Hap.
Qed.

Lemma reduce_entry_drive (s : t) (N : Net ctx.A) :
  rep_inv_phase s N ->
  Ctrl.cu_ctl s = CtlReduce ->
  Ctrl.ctl_reduce_done (Ctrl.cu_drive s) = true ->
  exists N', rep_inv_phase (step s) N'.
Proof.
  intros Hinv Hctl Hdone. exists N.
  exact (reduce_entry_drive_same s N Hinv Hctl Hdone).
Qed.

Lemma wr_decode_to_mem (w : Wr.t) (a : nat) (pa : PreparedAgent ctx.A ctx.P) :
    Wr.decode (Wr.mem w a) = Some pa ->
    Rd.decode (Bridge.transport_wr (Wr.mem w a)) = Some pa.
  Proof. intro H. rewrite Bridge.decode_transport. exact H. Qed.

  (** [splice_at_pres_pair]: an active pair of [N] disjoint from the fired
      pair [(a1, a2)] stays active in [splice_at ... N a1 a2 r bases]. Via
      [splice_at_iso] + [net_iso_pres_active_pair] + [raw_splice_pres_pair],
      with the isomorphism the identity on survivors. *)
  Lemma splice_at_pres_pair (N : Net ctx.A) (a1 a2 c d : nat) (r : Rule ctx.A) (bases : list nat) :
    well_formed ctx.A (sys_arity reducer_cfg.S) N ->
    is_active_pair ctx.A (sys_arity reducer_cfg.S) N a1 a2 ->
    is_active_pair ctx.A (sys_arity reducer_cfg.S) N c d ->
    a1 <> c /\ a1 <> d /\ a2 <> c /\ a2 <> d ->
    is_active_pair ctx.A (sys_arity reducer_cfg.S)
      (splice_at ctx.A (sys_arity reducer_cfg.S) N a1 a2 r bases) c d.
  Proof.
    intros Hwf Hap_ab Hap_cd Hdisj.
    pose proof (raw_splice_pres_pair ctx.A (sys_arity reducer_cfg.S) N a1 a2 c d r
                  Hwf Hap_ab Hap_cd Hdisj) as Hraw.
    unfold is_active_pair in Hraw |- *.
    destruct Hraw as [Hne [Hcag [Hdagent Hlink]]].
    destruct Hap_cd as [_ [HcN [HdN _]]].
    assert (Hcle : (c <= max_agent_id ctx.A N)%nat).
    { apply (agent_id_le_max_agent_id ctx.A N c). exact HcN. }
    assert (Hdle : (d <= max_agent_id ctx.A N)%nat).
    { apply (agent_id_le_max_agent_id ctx.A N d). exact HdN. }
    assert (Hagent : forall (x : nat) (Hx : has_agent ctx.A (raw_splice ctx.A (sys_arity reducer_cfg.S) N a1 a2 r) x),
               (x <= max_agent_id ctx.A N)%nat -> has_agent ctx.A (splice_at ctx.A (sys_arity reducer_cfg.S) N a1 a2 r bases) x).
    { intros x Hx Hxle.
      apply (proj2 (has_agent_In ctx.A (splice_at ctx.A (sys_arity reducer_cfg.S) N a1 a2 r bases) x)).
      assert (Hex : exists la, In (x, la) (nt_agents (raw_splice ctx.A (sys_arity reducer_cfg.S) N a1 a2 r))).
      { apply (proj1 (has_agent_In ctx.A (raw_splice ctx.A (sys_arity reducer_cfg.S) N a1 a2 r) x)) in Hx.
        apply in_map_iff in Hx. destruct Hx as [[y ly] [Hy Hin]].
        exists ly. rewrite <- Hy. exact Hin. }
      destruct Hex as [la Hin]. unfold raw_splice in Hin. cbn [nt_agents] in Hin.
      assert (Hin2 : In (splice_map ctx.A N r bases x, la)
                      (map (fun p : nat * ctx.A => (splice_map ctx.A N r bases (fst p), snd p))
                           (splice_agents ctx.A N a1 a2 r))).
      { apply in_map_iff. exists (x, la). split; [reflexivity | exact Hin]. }
      rewrite splice_at_agents.
      apply in_map_iff. exists (splice_map ctx.A N r bases x, la). split.
      - rewrite (splice_map_le ctx.A N r bases x Hxle). reflexivity.
      - exact Hin2. }
    refine (conj Hne (conj _ (conj _ _))).
    - apply (Hagent c Hcag Hcle).
    - apply (Hagent d Hdagent Hdle).
    - unfold has_link in Hlink |- *. destruct Hlink as [Hl | Hl].
      + unfold raw_splice in Hl. cbn [nt_links] in Hl.
        rewrite splice_at_links. destruct (PortRefOrder.leb (c, 0) (d, 0)) eqn:Eleb.
        * left. apply in_map_iff. exists ((c, 0), (d, 0)). split.
          -- unfold rename_link, rename_pr. cbn.
             rewrite (splice_map_le ctx.A N r bases c Hcle), (splice_map_le ctx.A N r bases d Hdle).
             unfold mk_link. rewrite Eleb. reflexivity.
          -- exact Hl.
        * right. apply in_map_iff. exists ((c, 0), (d, 0)). split.
          -- unfold rename_link, rename_pr. cbn.
             rewrite (splice_map_le ctx.A N r bases c Hcle), (splice_map_le ctx.A N r bases d Hdle).
             unfold mk_link. rewrite Eleb. reflexivity.
          -- exact Hl.
      + unfold raw_splice in Hl. cbn [nt_links] in Hl.
        rewrite splice_at_links. destruct (PortRefOrder.leb (d, 0) (c, 0)) eqn:Eleb.
        * right. apply in_map_iff. exists ((d, 0), (c, 0)). split.
          -- unfold rename_link, rename_pr. cbn.
             rewrite (splice_map_le ctx.A N r bases d Hdle), (splice_map_le ctx.A N r bases c Hcle).
             unfold mk_link. rewrite Eleb. reflexivity.
          -- exact Hl.
        * left. apply in_map_iff. exists ((d, 0), (c, 0)). split.
          -- unfold rename_link, rename_pr. cbn.
             rewrite (splice_map_le ctx.A N r bases d Hdle), (splice_map_le ctx.A N r bases c Hcle).
             unfold mk_link. rewrite Eleb. reflexivity.
          -- exact Hl.
  Qed.


  (** [rhs_fresh_base]: a freshened RHS agent id maps under [splice_map]
      to the granted base at the agent's position in the RHS agent list. *)
  Lemma rhs_fresh_base (N : Net ctx.A) (r : Rule ctx.A) (bases : list nat)
      (x : nat) (lx : ctx.A) :
    NoDup (map fst (nt_agents (ru_rhs r))) ->
    length bases = length (nt_agents (ru_rhs r)) ->
    In (x, lx) (nt_agents (ru_rhs r)) ->
    exists (i : nat) (b : nat),
      nth_error (nt_agents (ru_rhs r)) i = Some (x, lx) /\
      nth_error bases i = Some b /\
      splice_map ctx.A N r bases (fresh_id ctx.A N x) = b.
  Proof.
    intros Hnd Hlen Hin.
    destruct (rhs_pos_In ctx.A (nt_agents (ru_rhs r)) x lx Hin) as [i Hnth].
    assert (Hi_lt : (i < length bases)%nat).
    { rewrite Hlen. apply (nth_error_lt _ _ _ _ Hnth). }
    destruct (nth_error_some_of_lt _ _ _ Hi_lt) as [b Hb].
    exists i, b. repeat split.
    - exact Hnth.
    - exact Hb.
    - apply (splice_map_fresh ctx.A N r bases x lx i b Hnd Hnth Hb).
  Qed.

  (** [mem_splice_at]: [mem_represents_wr0] transports from [N] to
      [splice_at ... N a1 a2 r ba] when survivors decode in [N] and the
      RHS agents decode at their [ba + x] addresses. *)
  Lemma mem_splice_at (w : Wr.t) (N : Net ctx.A) (a1 a2 : nat) (r : Rule ctx.A) (bases : list nat) :
  Core.mem_represents_wr0 w N ->
  NoDup (map fst (nt_agents (ru_rhs r))) ->
  length bases = length (nt_agents (ru_rhs r)) ->
  (forall (i : nat) (x : nat) (la : ctx.A) (b : nat),
     nth_error (nt_agents (ru_rhs r)) i = Some (x, la) ->
     nth_error bases i = Some b ->
     exists pa, Wr.decode (Wr.mem w b) = Some pa /\ pa_label pa = la) ->
  Core.mem_represents_wr0 w (splice_at ctx.A (sys_arity reducer_cfg.S) N a1 a2 r bases).
Proof.
  intros Hmem Hnd Hlen HRHS a la Hin.
  rewrite splice_at_agents in Hin.
  apply in_map_iff in Hin. destruct Hin as [[y ly] [Heq Hin0]].
  injection Heq as Hmap Hla. subst ly.
  apply in_app_or in Hin0. destruct Hin0 as [Hsurv | Hrhs].
  - apply filter_In in Hsurv. destruct Hsurv as [Hsurv _].
    assert (Hyle : (y <= max_agent_id ctx.A N)%nat).
    { apply (agent_id_le_max_agent_id ctx.A N y).
      apply (proj2 (has_agent_In ctx.A N y)). apply (in_map fst _ _ Hsurv). }
    rewrite (splice_map_le ctx.A N r bases y Hyle) in Hmap. subst a.
    destruct (Hmem y la Hsurv) as [pa [Hdec Hlab]].
    exists pa. split; [exact Hdec | exact Hlab].
  - apply in_map_iff in Hrhs. destruct Hrhs as [[x0 lx] [Hfresh Hx]].
    injection Hfresh as Hy Hlx. subst y. subst lx.
    destruct (rhs_fresh_base N r bases x0 la Hnd Hlen Hx) as [i [b [Hnth [Hb Hmapb]]]].
    rewrite Hmapb in Hmap. subst a.
    destruct (HRHS i x0 la b Hnth Hb) as [pa [Hdec Hlab]].
    exists pa. split.
    + apply (wr_decode_to_mem w b pa Hdec).
    + exact Hlab.
Qed.

  (** [alloc_live_splice_at]: [alloc_live] transports from [N] to the
      [splice_at] net when the RHS addresses are live. *)
  Lemma alloc_live_splice_at (a : Alloc.t) (N : Net ctx.A) (a1 a2 : nat) (r : Rule ctx.A) (bases : list nat) :
  Core.alloc_live a N ->
  NoDup (map fst (nt_agents (ru_rhs r))) ->
  length bases = length (nt_agents (ru_rhs r)) ->
  (forall (i : nat) (x : nat) (la : ctx.A) (b : nat),
     nth_error (nt_agents (ru_rhs r)) i = Some (x, la) ->
     nth_error bases i = Some b ->
     Alloc.is_free a b = false) ->
  Core.alloc_live a (splice_at ctx.A (sys_arity reducer_cfg.S) N a1 a2 r bases).
Proof.
  intros Halive Hnd Hlen HRHS x la Hin.
  rewrite splice_at_agents in Hin.
  apply in_map_iff in Hin. destruct Hin as [[y ly] [Heq Hin0]].
  injection Heq as Hmap Hla. subst ly.
  apply in_app_or in Hin0. destruct Hin0 as [Hsurv | Hrhs].
  - apply filter_In in Hsurv. destruct Hsurv as [Hsurv _].
    assert (Hyle : (y <= max_agent_id ctx.A N)%nat).
    { apply (agent_id_le_max_agent_id ctx.A N y).
      apply (proj2 (has_agent_In ctx.A N y)). apply (in_map fst _ _ Hsurv). }
    rewrite (splice_map_le ctx.A N r bases y Hyle) in Hmap. subst x.
    exact (Halive y la Hsurv).
  - apply in_map_iff in Hrhs. destruct Hrhs as [[x0 lx] [Hfresh Hx]].
    injection Hfresh as Hy Hlx. subst y. subst lx.
    destruct (rhs_fresh_base N r bases x0 la Hnd Hlen Hx) as [i [b [Hnth [Hb Hmapb]]]].
    rewrite Hmapb in Hmap. subst x.
    exact (HRHS i x0 la b Hnth Hb).
Qed.

  (** [stored_sub_splice_at]: stored pairs (none touching the fired pair)
      stay active pairs in the [splice_at] net. *)
  Lemma stored_sub_splice_at (st : Stor.t) (N : Net ctx.A) (a1 a2 : nat) (r : Rule ctx.A) (bases : list nat) :
    well_formed ctx.A (sys_arity reducer_cfg.S) N ->
    is_active_pair ctx.A (sys_arity reducer_cfg.S) N a1 a2 ->
    Core.stored_sub_stor st N ->
    (forall p, In p (Stor.stored st) ->
       fst p <> a1 /\ fst p <> a2 /\ snd p <> a1 /\ snd p <> a2) ->
    Core.stored_sub_stor st (splice_at ctx.A (sys_arity reducer_cfg.S) N a1 a2 r bases).
  Proof.
    intros Hwf Hap Hstored Htouch p Hp.
    unfold Core.canon_pair in *. cbn [fst snd] in *.
    pose proof (Hstored p Hp) as Hin.
    pose proof (active_pairs_list_sound ctx.A (sys_arity reducer_cfg.S) N (Core.canon_pair p) Hin)
      as [_ Hapcd].
    unfold Core.canon_pair in Hin, Hapcd. cbn [fst snd] in Hin, Hapcd.
    assert (Hapfs : is_active_pair ctx.A (sys_arity reducer_cfg.S) N (fst p) (snd p)).
    { assert (Hle : (fst p <= snd p)%nat \/ (snd p < fst p)%nat) by lia.
      destruct Hle as [Hle | Hgt].
      - rewrite (Nat.min_l _ _ Hle), (Nat.max_r _ _ Hle) in Hapcd. exact Hapcd.
      - rewrite (Nat.min_r _ _ (Nat.lt_le_incl _ _ Hgt)),
                (Nat.max_l _ _ (Nat.lt_le_incl _ _ Hgt)) in Hapcd.
        unfold is_active_pair in Hapcd |- *.
        destruct Hapcd as [Hne [Ha [Hb Hl]]].
        split; [intro Heq; apply Hne; symmetry; exact Heq |].
        split; [exact Hb |]. split; [exact Ha |].
        apply (proj1 (has_link_sym ctx.A N (snd p, 0) (fst p, 0)) Hl). }
    apply (active_pairs_list_complete ctx.A (sys_arity reducer_cfg.S)
             (splice_at ctx.A (sys_arity reducer_cfg.S) N a1 a2 r bases) (fst p) (snd p)).
    apply (splice_at_pres_pair N a1 a2 (fst p) (snd p) r bases Hwf Hap Hapfs).
    destruct (Htouch p Hp) as [H1 [H2 [H3 H4]]].
    repeat split; intro Heq; [apply H1 | apply H3 | apply H2 | apply H4]; symmetry; exact Heq.
  Qed.


  (** [free_traj_aux_tg]: along a [free_traj] from [FreePending tg], the
      requester's aux stays [FreePending tg] / [FreePending2 tg] / [Freed]
      (the freed pair is always [tg]). *)

  (** [free_traj_aux_tg]: along a [free_traj] from [FreePending tg], the
      requester's aux stays [FreePending tg] / [FreePending2 tg] / [Freed]
      (the freed pair is always [tg]). *)
  Lemma free_traj_aux_tg (frst0 : Ctrl.PF.state) (alloc0 : Alloc.t) (tg : nat * nat) (n : nat) :
    frst0 = (CheckReady, FreePending tg, alloc0) ->
    forall frst alloc, Core.free_traj frst0 alloc0 n = (frst, alloc) ->
      snd (fst frst) = FreePending tg \/ snd (fst frst) = FreePending2 tg \/ snd (fst frst) = Freed.
  Proof.
    induction n as [| n IH]; intros Hfrst0 frst alloc Htraj.
    - cbn [Core.free_traj] in Htraj. apply pair_equal_spec in Htraj.
      destruct Htraj as [Hfr Halloc]. subst frst alloc. rewrite Hfrst0.
      left. reflexivity.
    - destruct tg as [b sz].
      cbn [Core.free_traj] in Htraj.
      destruct (Core.free_traj frst0 alloc0 n) as [frst_n live] eqn:Etraj.
      destruct (IH Hfrst0 frst_n live eq_refl) as [Haux | [Haux | Haux]].
      + destruct frst_n as [[ph rq] snap].
        destruct ph as [| | |]; destruct rq as [t | t |]; cbn in Haux;
          try discriminate Haux;
          try (injection Haux as Ht; subst t).
        * cbn [Ctrl.PF.pstep Ctrl.PF.Rq.step Ctrl.PF.Rq.req] in Htraj.
          destruct (Ctrl.PF.Rp.in_flight live); cbn in Htraj;
          apply pair_equal_spec in Htraj; destruct Htraj as [Hnew _];
          subst frst; left; reflexivity.
        * cbn [Ctrl.PF.pstep Ctrl.PF.Rq.step Ctrl.PF.Rq.req] in Htraj.
          destruct (Ctrl.PF.Rp.out live (Some (b, sz))); cbn in Htraj;
          apply pair_equal_spec in Htraj; destruct Htraj as [Hnew _];
          subst frst; left; reflexivity.
        * cbn [Ctrl.PF.pstep Ctrl.PF.Rq.step Ctrl.PF.Rq.req] in Htraj.
          destruct (Ctrl.PF.Rp.out live (Some (b, sz))); cbn in Htraj;
          apply pair_equal_spec in Htraj; destruct Htraj as [Hnew _];
          subst frst; left; reflexivity.
        * cbn [Ctrl.PF.pstep Ctrl.PF.Rq.req Ctrl.PF.Rq.consume] in Htraj.
          destruct (Ctrl.PF.Rp.out live (Some (b, sz))) as [s |]; cbn in Htraj;
          apply pair_equal_spec in Htraj; destruct Htraj as [Hnew _];
          subst frst; [right; left; reflexivity | left; reflexivity].
      + destruct frst_n as [[ph rq] snap].
        destruct ph as [| | |]; destruct rq as [t | t |]; cbn in Haux;
          try discriminate Haux;
          try (injection Haux as Ht; subst t).
        * cbn [Ctrl.PF.pstep Ctrl.PF.Rq.step Ctrl.PF.Rq.req] in Htraj.
          destruct (Ctrl.PF.Rp.in_flight live); cbn in Htraj;
          apply pair_equal_spec in Htraj; destruct Htraj as [Hnew _];
          subst frst; right; left; reflexivity.
        * cbn [Ctrl.PF.pstep Ctrl.PF.Rq.step Ctrl.PF.Rq.req] in Htraj.
          destruct (Ctrl.PF.Rp.out live (Some (b, sz))); cbn in Htraj;
          apply pair_equal_spec in Htraj; destruct Htraj as [Hnew _];
          subst frst; right; left; reflexivity.
        * cbn [Ctrl.PF.pstep Ctrl.PF.Rq.step Ctrl.PF.Rq.req] in Htraj.
          destruct (Ctrl.PF.Rp.out live (Some (b, sz))); cbn in Htraj;
          apply pair_equal_spec in Htraj; destruct Htraj as [Hnew _];
          subst frst; right; left; reflexivity.
        * cbn [Ctrl.PF.pstep Ctrl.PF.Rq.req Ctrl.PF.Rq.consume] in Htraj.
          destruct (Ctrl.PF.Rp.out live (Some (b, sz))) as [s |]; cbn in Htraj;
          apply pair_equal_spec in Htraj; destruct Htraj as [Hnew _];
          subst frst; [right; right; reflexivity | right; left; reflexivity].
      + destruct frst_n as [[ph rq] snap].
        destruct ph as [| | |]; destruct rq as [t | t |]; cbn in Haux;
          try discriminate Haux.
        * cbn [Ctrl.PF.pstep Ctrl.PF.Rq.step Ctrl.PF.Rq.req] in Htraj.
          destruct (Ctrl.PF.Rp.in_flight live); cbn in Htraj;
          apply pair_equal_spec in Htraj; destruct Htraj as [Hnew _];
          subst frst; right; right; reflexivity.
        * cbn [Ctrl.PF.pstep Ctrl.PF.Rq.step Ctrl.PF.Rq.req] in Htraj;
          apply pair_equal_spec in Htraj; destruct Htraj as [Hnew _];
          subst frst; right; right; reflexivity.
        * cbn [Ctrl.PF.pstep Ctrl.PF.Rq.step Ctrl.PF.Rq.req] in Htraj;
          apply pair_equal_spec in Htraj; destruct Htraj as [Hnew _];
          subst frst; right; right; reflexivity.
        * cbn [Ctrl.PF.pstep Ctrl.PF.Rq.req Ctrl.PF.Rq.consume] in Htraj.
          destruct (Ctrl.PF.Rp.out live None) as [s |]; cbn in Htraj;
          apply pair_equal_spec in Htraj; destruct Htraj as [Hnew _];
          subst frst; right; right; reflexivity.
  Qed.


  (**************************************************************************)
  (** [alloc_live_block_splice_at]: [alloc_live_block] transports from [N]
      to the [splice_at] net when the RHS block cells are live. *)
  Lemma alloc_live_block_splice_at (a : Alloc.t) (N : Net ctx.A) (a1 a2 : nat) (r : Rule ctx.A) (bases : list nat) :
  Core.alloc_live_block a N ->
  NoDup (map fst (nt_agents (ru_rhs r))) ->
  length bases = length (nt_agents (ru_rhs r)) ->
  (forall (i : nat) (x : nat) (la : ctx.A) (b : nat),
     nth_error (nt_agents (ru_rhs r)) i = Some (x, la) ->
     nth_error bases i = Some b ->
     forall j, j < Core.agent_block_size la -> Alloc.is_free a (b + j) = false) ->
  Core.alloc_live_block a (splice_at ctx.A (sys_arity reducer_cfg.S) N a1 a2 r bases).
Proof.
  intros Hlive Hnd Hlen HRHS x la Hin i Hi.
  rewrite splice_at_agents in Hin.
  apply in_map_iff in Hin. destruct Hin as [[y ly] [Heq Hin0]].
  injection Heq as Hmap Hla. subst ly.
  apply in_app_or in Hin0. destruct Hin0 as [Hsurv | Hrhs].
  - apply filter_In in Hsurv. destruct Hsurv as [Hsurv _].
    assert (Hyle : (y <= max_agent_id ctx.A N)%nat).
    { apply (agent_id_le_max_agent_id ctx.A N y).
      apply (proj2 (has_agent_In ctx.A N y)). apply (in_map fst _ _ Hsurv). }
    rewrite (splice_map_le ctx.A N r bases y Hyle) in Hmap. subst x.
    exact (Hlive y la Hsurv i Hi).
  - apply in_map_iff in Hrhs. destruct Hrhs as [[x0 lx] [Hfresh Hx]].
    injection Hfresh as Hy Hlx. subst y. subst lx.
    destruct (rhs_fresh_base N r bases x0 la Hnd Hlen Hx) as [i0 [b [Hnth [Hb Hmapb]]]].
    rewrite Hmapb in Hmap. subst x.
    exact (HRHS i0 x0 la b Hnth Hb i Hi).
Qed.

  (**************************************************************************)
  (** [blocks_disjoint_splice_at]: block disjointness transports from [N]
      to the [splice_at] net: survivor-survivor from [N], RHS-RHS from
      [align.rhs_ids_spaced], RHS-survivor from the interval premise. *)
  Lemma blocks_disjoint_splice_at (N : Net ctx.A) (a1 a2 : nat) (r : Rule ctx.A) (bases : list nat) :
    Core.blocks_disjoint N ->
    NoDup (map fst (nt_agents (ru_rhs r))) ->
    length bases = length (nt_agents (ru_rhs r)) ->
    (forall (i : nat) (x : nat) (la : ctx.A) (b : nat),
       nth_error (nt_agents (ru_rhs r)) i = Some (x, la) ->
       nth_error bases i = Some b ->
       forall (a : nat) (lb : ctx.A), In (a, lb) (nt_agents N) ->
         b + Core.agent_block_size la <= a \/ a + Core.agent_block_size lb <= b) ->
    (forall (i1 i2 : nat) (x1 x2 : nat) (la1 la2 : ctx.A) (b1 b2 : nat),
       nth_error (nt_agents (ru_rhs r)) i1 = Some (x1, la1) ->
       nth_error bases i1 = Some b1 ->
       nth_error (nt_agents (ru_rhs r)) i2 = Some (x2, la2) ->
       nth_error bases i2 = Some b2 ->
       b1 <> b2 ->
       b1 + Core.agent_block_size la1 <= b2 \/ b2 + Core.agent_block_size la2 <= b1) ->
    Core.blocks_disjoint (splice_at ctx.A (sys_arity reducer_cfg.S) N a1 a2 r bases).
  Proof.
    intros Hblocks Hnd Hlen Hdisj Hspacing x y lx ly Hx Hy Hne.
    rewrite splice_at_agents in Hx, Hy.
    apply in_map_iff in Hx. destruct Hx as [[x0 lx0] [Hmapx Hx0]].
    apply in_map_iff in Hy. destruct Hy as [[y0 ly0] [Hmapy Hy0]].
    injection Hmapx as Hmx Hlxeq. subst lx.
    injection Hmapy as Hmy Hlyeq. subst ly.
    apply in_app_or in Hx0. destruct Hx0 as [Hxs | Hxr].
    - apply filter_In in Hxs. destruct Hxs as [Hxs _].
      assert (Hxle : (x0 <= max_agent_id ctx.A N)%nat).
      { apply (agent_id_le_max_agent_id ctx.A N x0).
        apply (proj2 (has_agent_In ctx.A N x0)). apply (in_map fst _ _ Hxs). }
      rewrite (splice_map_le ctx.A N r bases x0 Hxle) in Hmx. subst x.
      apply in_app_or in Hy0. destruct Hy0 as [Hys | Hyr].
      + apply filter_In in Hys. destruct Hys as [Hys _].
        assert (Hyle : (y0 <= max_agent_id ctx.A N)%nat).
        { apply (agent_id_le_max_agent_id ctx.A N y0).
          apply (proj2 (has_agent_In ctx.A N y0)). apply (in_map fst _ _ Hys). }
        rewrite (splice_map_le ctx.A N r bases y0 Hyle) in Hmy. subst y.
        apply (Hblocks x0 y0 lx0 ly0 Hxs Hys).
        intro Heq. apply Hne. exact Heq.
      + apply in_map_iff in Hyr. destruct Hyr as [[x1 lx1] [Hfresh Hy1]].
        injection Hfresh as Hy1eq Hlx1. subst y0. subst lx1.
        destruct (rhs_fresh_base N r bases x1 ly0 Hnd Hlen Hy1)
          as [i1 [b1 [Hnth1 [Hb1 Hmapb1]]]].
        rewrite Hmapb1 in Hmy. subst y.
        destruct (Hdisj i1 x1 ly0 b1 Hnth1 Hb1 x0 lx0 Hxs) as [Hlt | Hge]; lia.
    - apply in_map_iff in Hxr. destruct Hxr as [[x1 lx1] [Hfresh Hx1]].
      injection Hfresh as Hx1eq Hlx1. subst x0. subst lx1.
      destruct (rhs_fresh_base N r bases x1 lx0 Hnd Hlen Hx1)
        as [i1 [b1 [Hnth1 [Hb1 Hmapb1]]]].
      rewrite Hmapb1 in Hmx. subst x.
      apply in_app_or in Hy0. destruct Hy0 as [Hys | Hyr].
      + apply filter_In in Hys. destruct Hys as [Hys _].
        assert (Hyle : (y0 <= max_agent_id ctx.A N)%nat).
        { apply (agent_id_le_max_agent_id ctx.A N y0).
          apply (proj2 (has_agent_In ctx.A N y0)). apply (in_map fst _ _ Hys). }
        rewrite (splice_map_le ctx.A N r bases y0 Hyle) in Hmy. subst y.
        destruct (Hdisj i1 x1 lx0 b1 Hnth1 Hb1 y0 ly0 Hys) as [Hlt | Hge]; lia.
      + apply in_map_iff in Hyr. destruct Hyr as [[y1 ly1] [Hfresh Hy1]].
        injection Hfresh as Hy1eq Hly1. subst y0. subst ly1.
        destruct (rhs_fresh_base N r bases y1 ly0 Hnd Hlen Hy1)
          as [i2 [b2 [Hnth2 [Hb2 Hmapb2]]]].
        rewrite Hmapb2 in Hmy. subst y.
        destruct (Hspacing i1 i2 x1 y1 lx0 ly0 b1 b2 Hnth1 Hb1 Hnth2 Hb2 Hne) as [Hsp | Hsp]; lia.
  Qed.

  (** [apply_entry]: the [CtlApply] done advance. The post-splice net is
      [splice_at ... N a1 a2 r bases] (or the swapped orientation when
      [ru_lhs r = (beta, alpha)]); the [None] witness keeps [N] (the
      [CtlFree1] no-op disjunct, [free_target = (0, 0)] by the T8 guard).
      Rule validity comes from [sys_valid] via the arm's [sys_rules]
      fact. The address facts are discharged from the arm's
      [grant_facts_final]: RHS non-membership, RHS liveness (pointwise
      and per block cell), RHS block-vs-survivor disjointness, and
      RHS-RHS spacing. Stored-pair non-touch follows from
      [pair_disjoint] + [stored_sub] + the arm's fired-pair exclusion,
      and free-target cell avoidance from [free_target]'s shape:
      [prepare_correct] in input order pins [fetched_pair = (a1, a2)]
      and [pa1] to the agent at [a1], so the freed block is
      [[a1, a1 + agent_block_size alpha)], disjoint from every survivor
      block ([blocks_disjoint] + [agent_label]) and every RHS block
      ([grant_facts_final]). Memory for survivors comes from the
      pre-advance [mem_represents_wr0] at the done iterate
      ([corr_apply_done]); new agents from [result_nodes_at] +
      [apply_decode_nodes]. *)
  Lemma apply_entry_witnessed (s : t) (N : Net ctx.A) :
    rep_inv_phase s N ->
    Ctrl.cu_ctl s = CtlApply ->
    Ctrl.ctl_apply_done s = true ->
    (exists (N' : Net ctx.A) (a b : nat) (r : Rule ctx.A) (bases : list nat)
            (alpha beta : ctx.A),
       rep_inv_phase (step s) (splice_at ctx.A (sys_arity reducer_cfg.S) N a b r bases) /\
       agent_label ctx.A N a = Some alpha /\
       agent_label ctx.A N b = Some beta /\
       is_active_pair ctx.A (sys_arity reducer_cfg.S) N a b /\
       sys_rules reducer_cfg.S alpha beta = Some r /\
       ru_lhs r = (alpha, beta) /\
       NoDup bases /\
       (forall b0, In b0 bases -> ~ has_agent ctx.A N b0) /\
       length bases = length (nt_agents (ru_rhs r))) \/
    (Reducer.result (Ctrl.cu_red s) = None /\ rep_inv_phase (step s) N).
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
    unfold rep_inv_phase, Core.rep_inv_phase in Hinv.
    rewrite Hctl in Hinv. cbn in Hinv.
    destruct Hinv as [Hwf [d [wr0 [st0 [k [Hproc [Hmem [Halive [Hblocks [Hliveblock [Hsub [Hsq [Haq Hwit]]]]]]]]]]]]].
    unfold Ctrl.ctl_apply_done in Hdone.
    destruct (Processor.apply wr0 st0 d) as [[wr' st'] ares] eqn:Happly.
    assert (Hdone_iter : Processor.done (iter Processor.step k (Processor.init d wr0 st0)) = true)
      by (rewrite <- Hproc; exact Hdone).
    pose proof (Processor.corr_apply_done d wr0 st0 k Hdone_iter) as Hcorr.
    rewrite Happly in Hcorr. destruct Hcorr as [Hwr' [_ _]].
    assert (Hmem_wr' : Core.mem_represents_wr0 wr' N).
    { rewrite <- Hwr', <- Hproc. exact Hmem. }
    assert (Hwr_drive : Processor.wr_state (Ctrl.cu_proc (Ctrl.cu_drive s)) = wr').
    { destruct (Ctrl.cu_proto s) eqn:Hproto.
      - unfold Ctrl.cu_drive. rewrite Hctl, Hproto. cbn [Ctrl.cu_proc].
        assert (HdoneS : Processor.done
                          (iter Processor.step (S k) (Processor.init d wr0 st0)) = true).
        { cbn [iter]. rewrite (iter_comm _ Processor.step k (Processor.init d wr0 st0)).
          rewrite <- Hproc. apply (Processor.done_sticky _ Hdone). }
        pose proof (Processor.corr_apply_done d wr0 st0 (S k) HdoneS) as HcorrS.
        rewrite Happly in HcorrS. destruct HcorrS as [HwrS [_ _]].
        cbn [iter] in HwrS.
        rewrite (iter_comm _ Processor.step k (Processor.init d wr0 st0)) in HwrS.
        rewrite Hproc. exact HwrS.
      - assert (Ctrl.cu_drive s = s)
          by (unfold Ctrl.cu_drive; rewrite Hctl, Hproto; reflexivity).
        rewrite H. rewrite <- Hwr', <- Hproc. reflexivity.
      - assert (Ctrl.cu_drive s = s)
          by (unfold Ctrl.cu_drive; rewrite Hctl, Hproto; reflexivity).
        rewrite H. rewrite <- Hwr', <- Hproc. reflexivity.
      - assert (Ctrl.cu_drive s = s)
          by (unfold Ctrl.cu_drive; rewrite Hctl, Hproto; reflexivity).
        rewrite H. rewrite <- Hwr', <- Hproc. reflexivity.
      - assert (Ctrl.cu_drive s = s)
          by (unfold Ctrl.cu_drive; rewrite Hctl, Hproto; reflexivity).
        rewrite H. rewrite <- Hwr', <- Hproc. reflexivity. }
    destruct Hwit as [[rr [a1 [a2 [r [bases [pa1 [pa2 [alpha [beta [Hres [Hd [Hred [Hrule [Hla1 [Hla2 [Hpin1 [Hpin2 [Hap [Hexcl [HoutL [Hgfinal Hfp]]]]]]]]]]]]]]]]]]]]] | [pa1 [pa2 [bases [kred [p [Hrediter [_ [Hnone [Hd0 [HoutL [Hfp Hpend]]]]]]]]]]]].
    - destruct Hgfinal as [Hg_dis [Hg_live [Hg_disj Hg_spacing]]].
      assert (Hrule_ab : sys_rules reducer_cfg.S alpha beta = Some r)
        by (rewrite <- Hpin1, <- Hpin2; exact Hrule).
      pose proof (sys_valid_wf ctx.A reducer_cfg.S alpha beta r Hrule_ab) as Hrhs_wf.
      pose proof (sys_valid_conn ctx.A reducer_cfg.S alpha beta r Hrule_ab) as Hconn.
      pose proof (sys_valid_lhs ctx.A reducer_cfg.S alpha beta r Hrule_ab) as Hlhs.
      assert (Hlen_bases : length bases = length (nt_agents (ru_rhs r))).
      { exact (Reducer.result_nodes_bases pa1 pa2 bases rr r Hrule Hred). }
      assert (Hndrhs : NoDup (map fst (nt_agents (ru_rhs r)))).
      { exact (wf_ids Hrhs_wf). }
      assert (Hnd_bases : NoDup bases).
      { destruct (Reducer.result_nodes pa1 pa2 bases rr r Hrule Hred)
          as [Hlen_nodes [_ [Hnd_nodes Hmem_nodes]]].
        apply (NoDup_incl_NoDup (l := map fst (rr_nodes rr)) (l' := bases)).
        - exact Hnd_nodes.
        - rewrite map_length. rewrite Hlen_nodes. apply le_n.
        - intros b Hb.
          destruct (In_nth_error (map fst (rr_nodes rr)) b Hb) as [i Hi].
          destruct (nth_error (rr_nodes rr) i) as [pr|] eqn:Hpr.
          2: { rewrite nth_error_map, Hpr in Hi. discriminate Hi. }
          rewrite nth_error_map, Hpr in Hi. injection Hi as Hi. subst b.
          apply (Hmem_nodes pr). apply (nth_error_In _ _ Hpr). }
      assert (HRHS_live : forall (i : nat) (x : nat) (la : ctx.A) (b : nat),
                  nth_error (nt_agents (ru_rhs r)) i = Some (x, la) ->
                  nth_error bases i = Some b ->
                  Alloc.is_free (Ctrl.cu_alloc s) b = false).
      { intros i x la b Hnth Hb.
        pose proof (Hg_live i x la b Hnth Hb 0 ltac:(unfold Core.agent_block_size;
          pose proof (agent_size.size_positive (agent_tag.tag la)); lia)) as Hlive0.
        rewrite Nat.add_0_r in Hlive0. exact Hlive0. }
      assert (HRHS_block_live : forall (i : nat) (x : nat) (la : ctx.A) (b : nat),
                  nth_error (nt_agents (ru_rhs r)) i = Some (x, la) ->
                  nth_error bases i = Some b ->
                  forall j, j < Core.agent_block_size la ->
                  Alloc.is_free (Ctrl.cu_alloc s) (b + j) = false).
      { intros i x la b Hnth Hb. exact (Hg_live i x la b Hnth Hb). }
      assert (HRHS_block_disj : forall (i : nat) (x : nat) (la : ctx.A) (b : nat),
                  nth_error (nt_agents (ru_rhs r)) i = Some (x, la) ->
                  nth_error bases i = Some b ->
                  forall (a0 : nat) (lb : ctx.A), In (a0, lb) (nt_agents N) ->
                    b + Core.agent_block_size la <= a0 \/ a0 + Core.agent_block_size lb <= b).
      { intros i x la b Hnth Hb. exact (Hg_disj i x la b Hnth Hb). }
      assert (Hspacing : forall (i1 i2 : nat) (x1 x2 : nat) (la1 la2 : ctx.A) (b1 b2 : nat),
                  nth_error (nt_agents (ru_rhs r)) i1 = Some (x1, la1) ->
                  nth_error bases i1 = Some b1 ->
                  nth_error (nt_agents (ru_rhs r)) i2 = Some (x2, la2) ->
                  nth_error bases i2 = Some b2 ->
                  b1 <> b2 ->
                  b1 + Core.agent_block_size la1 <= b2 \/ b2 + Core.agent_block_size la2 <= b1).
      { intros i1 i2 x1 x2 la1 la2 b1 b2 Hnth1 Hb1 Hnth2 Hb2 Hne.
        exact (Hg_spacing i1 i2 x1 x2 la1 la2 b1 b2 Hnth1 Hb1 Hnth2 Hb2 Hne). }
      assert (Hdisj_b : forall b, In b bases -> ~ has_agent ctx.A N b).
      { intros b Hb. destruct (In_nth_error bases b Hb) as [i Hb_i].
        assert (Hi_lt : (i < length (nt_agents (ru_rhs r)))%nat).
        { rewrite <- Hlen_bases. apply (nth_error_lt _ _ _ _ Hb_i). }
        destruct (nth_error_some_of_lt _ _ _ Hi_lt) as [[x lx] Hnth].
        exact (Hg_dis i x lx b Hnth Hb_i). }
      assert (HRHS_dec : forall (i : nat) (x : nat) (la : ctx.A) (b : nat),
                  nth_error (nt_agents (ru_rhs r)) i = Some (x, la) ->
                  nth_error bases i = Some b ->
                  exists pa, Wr.decode (Wr.mem wr' b) = Some pa /\ pa_label pa = la).
      { intros i x la b Hnth Hb.
        destruct (Reducer.result_nodes_at pa1 pa2 bases rr r Hrule Hred i x la b Hnth Hb)
          as [pa [Hin Hlab]].
        exists pa. split; [| exact Hlab].
        apply (Processor.apply_decode_nodes wr0 st0 d wr' st' ares Happly b pa).
        rewrite Hd. exact Hin. }
      assert (Htg : Ctrl.free_target (Ctrl.cu_drive s) = (a1, Core.agent_block_size alpha)).
      { unfold Ctrl.free_target. rewrite Hd_red, Hres, Hd_load, HoutL, Hfp. cbn [fst snd].
        unfold Core.agent_block_size. rewrite Hpin1. reflexivity. }
      assert (Ha1_in : In (a1, alpha) (nt_agents N)).
      { apply (agent_label_Some_In ctx.A N a1 alpha Hla1). }
      assert (Htouch : forall p, In p (Stor.stored (Ctrl.cu_stor s)) ->
                  fst p <> a1 /\ fst p <> a2 /\ snd p <> a1 /\ snd p <> a2).
      { intros p Hp.
        assert (Hapfs : is_active_pair ctx.A (sys_arity reducer_cfg.S) N (fst p) (snd p)).
        { assert (Hsub' : Core.stored_sub_stor (Ctrl.cu_stor s) N) by exact Hsub.
          pose proof (Hsub' p Hp) as Hin.
          pose proof (active_pairs_list_sound ctx.A (sys_arity reducer_cfg.S) N
                        (Core.canon_pair p) Hin) as [_ Hapcd].
          unfold Core.canon_pair in Hapcd. cbn [fst snd] in Hapcd.
          assert (Hle : (fst p <= snd p)%nat \/ (snd p < fst p)%nat) by lia.
          destruct Hle as [Hle | Hgt].
          - rewrite (Nat.min_l _ _ Hle), (Nat.max_r _ _ Hle) in Hapcd. exact Hapcd.
          - rewrite (Nat.min_r _ _ (Nat.lt_le_incl _ _ Hgt)),
                    (Nat.max_l _ _ (Nat.lt_le_incl _ _ Hgt)) in Hapcd.
            unfold is_active_pair in Hapcd |- *.
            destruct Hapcd as [Hne [Ha [Hb Hl]]].
            split; [intro Heq; apply Hne; symmetry; exact Heq |].
            split; [exact Hb |]. split; [exact Ha |].
            apply (proj1 (has_link_sym ctx.A N (snd p, 0) (fst p, 0)) Hl). }
        assert (Hdist : ~ ((fst p = a1 /\ snd p = a2) \/ (fst p = a2 /\ snd p = a1))).
        { intro Hsame.
          apply Hexcl.
          apply in_map_iff. exists p. split.
          - unfold Core.canon_pair. cbn [fst snd].
            destruct Hsame as [[H1 H2] | [H1 H2]]; rewrite H1, H2; f_equal; lia.
          - exact Hp. }
        assert (Hswap : forall x y, is_active_pair ctx.A (sys_arity reducer_cfg.S) N x y ->
                  is_active_pair ctx.A (sys_arity reducer_cfg.S) N y x).
        { intros x y Hxy. unfold is_active_pair in Hxy |- *.
          destruct Hxy as [Hne [Hx [Hy Hl]]].
          split; [intro Heq; apply Hne; symmetry; exact Heq |].
          split; [exact Hy |]. split; [exact Hx |].
          apply (proj1 (has_link_sym ctx.A N (x, 0) (y, 0)) Hl). }
        assert (Hap_sym := Hswap a1 a2 Hap).
        assert (Hapfs_sym := Hswap (fst p) (snd p) Hapfs).
        repeat split.
        - intro Heq. apply Hdist. left. split; [exact Heq |].
          symmetry. apply (pair_disjoint ctx.A (sys_arity reducer_cfg.S) N Hwf a1 a2 (fst p) (snd p)
                   Hap Hapfs (eq_sym Heq)).
        - intro Heq. apply Hdist. right. split; [exact Heq |].
          symmetry. apply (pair_disjoint ctx.A (sys_arity reducer_cfg.S) N Hwf a2 a1 (fst p) (snd p)
                   Hap_sym Hapfs (eq_sym Heq)).
        - intro Heq. apply Hdist. right. split; [| exact Heq].
          symmetry. apply (pair_disjoint ctx.A (sys_arity reducer_cfg.S) N Hwf a1 a2 (snd p) (fst p)
                   Hap Hapfs_sym (eq_sym Heq)).
        - intro Heq. apply Hdist. left. split; [| exact Heq].
          symmetry. apply (pair_disjoint ctx.A (sys_arity reducer_cfg.S) N Hwf a2 a1 (snd p) (fst p)
                   Hap_sym Hapfs_sym (eq_sym Heq)). }
      assert (Htg_cell : forall (u1 u2 : nat) (a : nat) (la : ctx.A) (i : nat),
                  (u1 = a1 /\ u2 = a2) \/ (u1 = a2 /\ u2 = a1) ->
                  In (a, la) (nt_agents (splice_at ctx.A (sys_arity reducer_cfg.S) N u1 u2 r bases)) ->
                  i < Core.agent_block_size la ->
                  ~ (fst (Ctrl.free_target (Ctrl.cu_drive s)) <= a + i /\
                     a + i < fst (Ctrl.free_target (Ctrl.cu_drive s)) + snd (Ctrl.free_target (Ctrl.cu_drive s)))).
      { intros u1 u2 a la i Hperm Hin Hi. rewrite splice_at_agents in Hin.
        apply in_map_iff in Hin. destruct Hin as [[y ly] [Heq Hin0]].
        injection Heq as Hmap Hla. subst ly.
        apply in_app_or in Hin0. destruct Hin0 as [Hsurv | Hrhs].
        - apply filter_In in Hsurv. destruct Hsurv as [Hsurv Hfilt].
          cbn in Hfilt.
          apply andb_true_iff in Hfilt. destruct Hfilt as [Hf1 Hf2].
          apply negb_true_iff in Hf1, Hf2.
          apply Nat.eqb_neq in Hf1, Hf2.
          assert (Hyle : (y <= max_agent_id ctx.A N)%nat).
          { apply (agent_id_le_max_agent_id ctx.A N y).
            apply (proj2 (has_agent_In ctx.A N y)). apply (in_map fst _ _ Hsurv). }
          rewrite (splice_map_le ctx.A N r bases y Hyle) in Hmap. subst a.
          rewrite Htg. cbn [fst snd]. intros [Hlo Hhi].
          assert (Hne : y <> a1).
          { destruct Hperm as [[Hu1 Hu2] | [Hu1 Hu2]];
              [rewrite Hu1 in Hf1; exact Hf1 | rewrite Hu2 in Hf2; exact Hf2]. }
          destruct (Hblocks y a1 la alpha Hsurv Ha1_in Hne) as [Hle | Hle]; lia.
        - apply in_map_iff in Hrhs. destruct Hrhs as [[x lx] [Hfresh Hx]].
          injection Hfresh as Hy Hlx. subst y. subst lx.
          destruct (rhs_fresh_base N r bases x la Hndrhs Hlen_bases Hx)
            as [i0 [b [Hnth [Hb Hmapb]]]].
          rewrite Hmapb in Hmap. subst a.
          rewrite Htg. cbn [fst snd]. intros [Hlo Hhi].
          destruct (Hg_disj i0 x la b Hnth Hb a1 alpha Ha1_in) as [Hle | Hle]; lia. }
      destruct Hlhs as [Hlhs | Hlhs].
      + left. exists (splice_at ctx.A (sys_arity reducer_cfg.S) N a1 a2 r bases), a1, a2, r, bases, alpha, beta.
        split.
        {
        unfold rep_inv_phase, Core.rep_inv_phase. cbn [Ctrl.cu_ctl].
        split.
        { apply (splice_at_wf ctx.A (sys_arity reducer_cfg.S) N a1 a2 r bases alpha beta
                   Hla1 Hla2 Hlhs Hwf Hap Hrhs_wf Hconn Hnd_bases Hdisj_b Hlen_bases). }
        exists (Ctrl.free_target (Ctrl.cu_drive s)),
               (Ctrl.init_free_proto (Ctrl.cu_drive s)), (Ctrl.cu_alloc (Ctrl.cu_drive s)), 0.
        split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        split; [rewrite Hd_alloc; exact Haq|].
        split.
        { cbn [Ctrl.cu_proc]. rewrite Hwr_drive.
          apply (mem_splice_at wr' N a1 a2 r bases Hmem_wr' Hndrhs Hlen_bases HRHS_dec). }
        split; [rewrite Hd_alloc; apply (alloc_live_splice_at (Ctrl.cu_alloc s) N a1 a2 r bases Halive Hndrhs Hlen_bases HRHS_live)|].
        split.
        { apply (blocks_disjoint_splice_at N a1 a2 r bases Hblocks Hndrhs Hlen_bases HRHS_block_disj Hspacing). }
        split.
        { rewrite Hd_alloc.
          apply (alloc_live_block_splice_at (Ctrl.cu_alloc s) N a1 a2 r bases Hliveblock Hndrhs Hlen_bases HRHS_block_live). }
        split.
        { intros a la Hin. pose proof (Htg_cell a1 a2 a la 0
              (or_introl (conj eq_refl eq_refl)) Hin
              ltac:(unfold Core.agent_block_size;
                    pose proof (agent_size.size_positive (agent_tag.tag la)); lia)) as Hc.
          lia. }
        split.
        { unfold Core.stored_sub. cbn [Ctrl.cu_stor]. rewrite Hd_stor.
          apply (stored_sub_splice_at (Ctrl.cu_stor s) N a1 a2 r bases Hwf Hap Hsub Htouch). }
        split; [rewrite Hd_stor; exact Hsq|].
        left. exists N, a1, a2, r, bases, alpha.
        split; [reflexivity|]. split; [exact Hla1|]. split; [exact Hblocks|].
        intros a la Hin i Hi.
        exact (Htg_cell a1 a2 a la i (or_introl (conj eq_refl eq_refl)) Hin Hi).
        }
        split; [exact Hla1|]. split; [exact Hla2|]. split; [exact Hap|].
        split; [exact Hrule_ab|]. split; [exact Hlhs|]. split; [exact Hnd_bases|].
        split; [exact Hdisj_b|]. exact Hlen_bases.
      + left. exists (splice_at ctx.A (sys_arity reducer_cfg.S) N a2 a1 r bases), a2, a1, r, bases, beta, alpha.
        split.
        {
        unfold rep_inv_phase, Core.rep_inv_phase. cbn [Ctrl.cu_ctl].
        assert (Hap_swap : is_active_pair ctx.A (sys_arity reducer_cfg.S) N a2 a1).
        { unfold is_active_pair in Hap |- *.
          destruct Hap as [Hne [Ha1 [Ha2 Hl]]].
          split; [intro Heq; apply Hne; symmetry; exact Heq |].
          split; [exact Ha2 |]. split; [exact Ha1 |].
          apply (proj1 (has_link_sym ctx.A N (a1, 0) (a2, 0)) Hl). }
        split.
        { apply (splice_at_wf ctx.A (sys_arity reducer_cfg.S) N a2 a1 r bases beta alpha
                   Hla2 Hla1 Hlhs Hwf Hap_swap Hrhs_wf Hconn Hnd_bases Hdisj_b Hlen_bases). }
        exists (Ctrl.free_target (Ctrl.cu_drive s)),
               (Ctrl.init_free_proto (Ctrl.cu_drive s)), (Ctrl.cu_alloc (Ctrl.cu_drive s)), 0.
        split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        split; [rewrite Hd_alloc; exact Haq|].
        split.
        { cbn [Ctrl.cu_proc]. rewrite Hwr_drive.
          apply (mem_splice_at wr' N a2 a1 r bases Hmem_wr' Hndrhs Hlen_bases HRHS_dec). }
        split; [rewrite Hd_alloc; apply (alloc_live_splice_at (Ctrl.cu_alloc s) N a2 a1 r bases Halive Hndrhs Hlen_bases HRHS_live)|].
        split.
        { apply (blocks_disjoint_splice_at N a2 a1 r bases Hblocks Hndrhs Hlen_bases HRHS_block_disj Hspacing). }
        split.
        { rewrite Hd_alloc.
          apply (alloc_live_block_splice_at (Ctrl.cu_alloc s) N a2 a1 r bases Hliveblock Hndrhs Hlen_bases HRHS_block_live). }
        split.
        { intros a la Hin. pose proof (Htg_cell a2 a1 a la 0
              (or_intror (conj eq_refl eq_refl)) Hin
              ltac:(unfold Core.agent_block_size;
                    pose proof (agent_size.size_positive (agent_tag.tag la)); lia)) as Hc.
          lia. }
        split.
        { unfold Core.stored_sub. cbn [Ctrl.cu_stor]. rewrite Hd_stor.
          apply (stored_sub_splice_at (Ctrl.cu_stor s) N a2 a1 r bases Hwf Hap_swap Hsub).
          intros p Hp. destruct (Htouch p Hp) as [T1 [T2 [T3 T4]]].
          repeat split; assumption. }
        split; [rewrite Hd_stor; exact Hsq|].
        left. exists N, a2, a1, r, bases, beta.
        split; [reflexivity|]. split; [exact Hla2|]. split; [exact Hblocks|].
        intros a la Hin i Hi.
        exact (Htg_cell a2 a1 a la i (or_intror (conj eq_refl eq_refl)) Hin Hi).
        }
        split; [exact Hla2|]. split; [exact Hla1|].
        split.
        { unfold is_active_pair in Hap |- *. destruct Hap as [Hne [Ha1 [Ha2 Hl]]].
          split; [intro Heq; apply Hne; symmetry; exact Heq |].
          split; [exact Ha2 |]. split; [exact Ha1 |].
          apply (proj1 (has_link_sym ctx.A N (a1, 0) (a2, 0)) Hl). }
        assert (Hrule_ba : sys_rules reducer_cfg.S beta alpha = Some r)
          by (rewrite (sys_sym reducer_cfg.S beta alpha); exact Hrule_ab).
        split; [exact Hrule_ba|]. split; [exact Hlhs|]. split; [exact Hnd_bases|].
        split; [exact Hdisj_b|]. exact Hlen_bases.
    - assert (Htg00 : Ctrl.free_target (Ctrl.cu_drive s) = (0, 0)).
      { unfold Ctrl.free_target. rewrite Hd_red, Hnone. reflexivity. }
      right. split; [exact Hnone|].
      unfold rep_inv_phase, Core.rep_inv_phase. cbn [Ctrl.cu_ctl].
      split; [exact Hwf|].
      exists (Ctrl.free_target (Ctrl.cu_drive s)),
             (Ctrl.init_free_proto (Ctrl.cu_drive s)), (Ctrl.cu_alloc (Ctrl.cu_drive s)), 0.
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [rewrite Hd_alloc; exact Haq|].
      split.
      { cbn [Ctrl.cu_proc]. rewrite Hwr_drive. exact Hmem_wr'. }
      split; [rewrite Hd_alloc; exact Halive|].
      split; [exact Hblocks|].
      split; [rewrite Hd_alloc; exact Hliveblock|].
      split.
      { intros a la Hin. rewrite Htg00. cbn [fst snd]. right. lia. }
      split.
      { unfold Core.stored_sub. cbn [Ctrl.cu_stor]. rewrite Hd_stor. exact Hsub. }
      split; [rewrite Hd_stor; exact Hsq|].
      right. exists N.
      split; [reflexivity|]. split; [exact Htg00|].
      cbn [Ctrl.cu_red]. rewrite Hd_red. exact Hnone.
  Qed.

  Lemma apply_entry (s : t) (N : Net ctx.A) :
    rep_inv_phase s N ->
    Ctrl.cu_ctl s = CtlApply ->
    Ctrl.ctl_apply_done s = true ->
    exists N', rep_inv_phase (step s) N'.
  Proof.
    intros Hinv Hctl Hdone.
    destruct (apply_entry_witnessed s N Hinv Hctl Hdone) as [[N' [a [b [r [bases [alpha [beta [Hrep _]]]]]]]] | [_ Hrep]].
    - exists (splice_at ctx.A (sys_arity reducer_cfg.S) N a b r bases). exact Hrep.
    - exists N. exact Hrep.
  Qed.

Lemma apply_entry_witnessed_drive (s : t) (N : Net ctx.A) :
  rep_inv_phase s N ->
  Ctrl.cu_ctl s = CtlApply ->
  Ctrl.ctl_apply_done (Ctrl.cu_drive s) = true ->
  (exists (N' : Net ctx.A) (a b : nat) (r : Rule ctx.A) (bases : list nat)
          (alpha beta : ctx.A),
     rep_inv_phase (step s) (splice_at ctx.A (sys_arity reducer_cfg.S) N a b r bases) /\
     agent_label ctx.A N a = Some alpha /\
     agent_label ctx.A N b = Some beta /\
     is_active_pair ctx.A (sys_arity reducer_cfg.S) N a b /\
     sys_rules reducer_cfg.S alpha beta = Some r /\
     ru_lhs r = (alpha, beta) /\
     NoDup bases /\
     (forall b0, In b0 bases -> ~ has_agent ctx.A N b0) /\
     length bases = length (nt_agents (ru_rhs r))) \/
  (Reducer.result (Ctrl.cu_red (Ctrl.cu_drive s)) = None /\ rep_inv_phase (step s) N).
Proof.
  intros Hinv Hctl HdoneD.
  pose proof (apply_stay s N Hinv Hctl) as HinvD.
  unfold rep_inv_phase, Core.rep_inv_phase in HinvD.
  rewrite (cu_ctl_drive s) in HinvD. cbn in HinvD.
  destruct HinvD as [Hwf Hrest]. rewrite Hctl in Hrest. cbn in Hrest.
  destruct Hrest as [d Hrest]. destruct Hrest as [wr0 Hrest]. destruct Hrest as [st0 Hrest]. destruct Hrest as [k Hrest].
  destruct Hrest as [Hproc Hrest]. destruct Hrest as [Hmem Hrest]. destruct Hrest as [Halive Hrest].
  destruct Hrest as [Hblocks Hrest]. destruct Hrest as [Hliveblock Hrest]. destruct Hrest as [Hsub Hrest].
  destruct Hrest as [Hsq Hrest]. destruct Hrest as [Haq Hwit].
  unfold Ctrl.ctl_apply_done in HdoneD. rewrite Hproc in HdoneD.
  destruct (Processor.apply wr0 st0 d) as [[wr' st'] ares] eqn:Happly.
  pose proof (Processor.corr_apply_done d wr0 st0 k HdoneD) as Hcorr.
  rewrite Happly in Hcorr. destruct Hcorr as [Hwr' [_ _]].
  assert (Hmem_wr' : Core.mem_represents_wr0 wr' N).
  { rewrite <- Hwr', <- Hproc. exact Hmem. }
  assert (Hdc : Ctrl.cu_ctl (Ctrl.cu_drive s) = CtlApply)
    by (rewrite cu_ctl_drive; exact Hctl).
  pose proof (step_apply_eval s Hdc) as Hstep.
  rewrite Hstep.
  unfold Ctrl.ctl_apply_done. rewrite Hproc, HdoneD.
  destruct Hwit as [Hwit | Hwit].
  - destruct Hwit as [rr Hwit]. destruct Hwit as [a1 Hwit]. destruct Hwit as [a2 Hwit].
    destruct Hwit as [r Hwit]. destruct Hwit as [bases Hwit]. destruct Hwit as [pa1 Hwit].
    destruct Hwit as [pa2 Hwit]. destruct Hwit as [alpha Hwit]. destruct Hwit as [beta Hwit].
    destruct Hwit as [Hres Hwit]. destruct Hwit as [Hd Hwit]. destruct Hwit as [Hred Hwit].
    destruct Hwit as [Hrule Hwit]. destruct Hwit as [Hla1 Hwit]. destruct Hwit as [Hla2 Hwit].
    destruct Hwit as [Hpin1 Hwit]. destruct Hwit as [Hpin2 Hwit]. destruct Hwit as [Hap Hwit].
    destruct Hwit as [Hexcl Hwit]. destruct Hwit as [HoutL Hwit]. destruct Hwit as [Hgfinal Hfp].
    destruct Hgfinal as [Hg_dis [Hg_live [Hg_disj Hg_spacing]]].
    assert (Hrule_ab : sys_rules reducer_cfg.S alpha beta = Some r)
      by (rewrite <- Hpin1, <- Hpin2; exact Hrule).
    pose proof (sys_valid_wf ctx.A reducer_cfg.S alpha beta r Hrule_ab) as Hrhs_wf.
    pose proof (sys_valid_conn ctx.A reducer_cfg.S alpha beta r Hrule_ab) as Hconn.
    pose proof (sys_valid_lhs ctx.A reducer_cfg.S alpha beta r Hrule_ab) as Hlhs.
    assert (Hlen_bases : length bases = length (nt_agents (ru_rhs r))).
    { exact (Reducer.result_nodes_bases pa1 pa2 bases rr r Hrule Hred). }
    assert (Hndrhs : NoDup (map fst (nt_agents (ru_rhs r)))).
    { exact (wf_ids Hrhs_wf). }
    assert (Hnd_bases : NoDup bases).
    { destruct (Reducer.result_nodes pa1 pa2 bases rr r Hrule Hred)
        as [Hlen_nodes [_ [Hnd_nodes Hmem_nodes]]].
      apply (NoDup_incl_NoDup (l := map fst (rr_nodes rr)) (l' := bases)).
      - exact Hnd_nodes.
      - rewrite map_length. rewrite Hlen_nodes. apply le_n.
      - intros b Hb.
        destruct (In_nth_error (map fst (rr_nodes rr)) b Hb) as [i Hi].
        destruct (nth_error (rr_nodes rr) i) as [pr|] eqn:Hpr.
        2: { rewrite nth_error_map, Hpr in Hi. discriminate Hi. }
        rewrite nth_error_map, Hpr in Hi. injection Hi as Hi. subst b.
        apply (Hmem_nodes pr). apply (nth_error_In _ _ Hpr). }
    assert (HRHS_live : forall (i : nat) (x : nat) (la : ctx.A) (b : nat),
                nth_error (nt_agents (ru_rhs r)) i = Some (x, la) ->
                nth_error bases i = Some b ->
                Alloc.is_free (Ctrl.cu_alloc (Ctrl.cu_drive s)) b = false).
    { intros i x la b Hnth Hb.
      pose proof (Hg_live i x la b Hnth Hb 0 ltac:(unfold Core.agent_block_size;
        pose proof (agent_size.size_positive (agent_tag.tag la)); lia)) as Hlive0.
      rewrite Nat.add_0_r in Hlive0. exact Hlive0. }
    assert (HRHS_block_live : forall (i : nat) (x : nat) (la : ctx.A) (b : nat),
                nth_error (nt_agents (ru_rhs r)) i = Some (x, la) ->
                nth_error bases i = Some b ->
                forall j, j < Core.agent_block_size la ->
                Alloc.is_free (Ctrl.cu_alloc (Ctrl.cu_drive s)) (b + j) = false).
    { intros i x la b Hnth Hb. exact (Hg_live i x la b Hnth Hb). }
    assert (HRHS_block_disj : forall (i : nat) (x : nat) (la : ctx.A) (b : nat),
                nth_error (nt_agents (ru_rhs r)) i = Some (x, la) ->
                nth_error bases i = Some b ->
                forall (a0 : nat) (lb : ctx.A), In (a0, lb) (nt_agents N) ->
                  b + Core.agent_block_size la <= a0 \/ a0 + Core.agent_block_size lb <= b).
    { intros i x la b Hnth Hb. exact (Hg_disj i x la b Hnth Hb). }
    assert (Hspacing : forall (i1 i2 : nat) (x1 x2 : nat) (la1 la2 : ctx.A) (b1 b2 : nat),
                nth_error (nt_agents (ru_rhs r)) i1 = Some (x1, la1) ->
                nth_error bases i1 = Some b1 ->
                nth_error (nt_agents (ru_rhs r)) i2 = Some (x2, la2) ->
                nth_error bases i2 = Some b2 ->
                b1 <> b2 ->
                b1 + Core.agent_block_size la1 <= b2 \/ b2 + Core.agent_block_size la2 <= b1).
    { intros i1 i2 x1 x2 la1 la2 b1 b2 Hnth1 Hb1 Hnth2 Hb2 Hne.
      exact (Hg_spacing i1 i2 x1 x2 la1 la2 b1 b2 Hnth1 Hb1 Hnth2 Hb2 Hne). }
    assert (Hdisj_b : forall b, In b bases -> ~ has_agent ctx.A N b).
    { intros b Hb. destruct (In_nth_error bases b Hb) as [i Hb_i].
      assert (Hi_lt : (i < length (nt_agents (ru_rhs r)))%nat).
      { rewrite <- Hlen_bases. apply (nth_error_lt _ _ _ _ Hb_i). }
      destruct (nth_error_some_of_lt _ _ _ Hi_lt) as [[x lx] Hnth].
      exact (Hg_dis i x lx b Hnth Hb_i). }
    assert (HRHS_dec : forall (i : nat) (x : nat) (la : ctx.A) (b : nat),
                nth_error (nt_agents (ru_rhs r)) i = Some (x, la) ->
                nth_error bases i = Some b ->
                exists pa, Wr.decode (Wr.mem wr' b) = Some pa /\ pa_label pa = la).
    { intros i x la b Hnth Hb.
      destruct (Reducer.result_nodes_at pa1 pa2 bases rr r Hrule Hred i x la b Hnth Hb)
        as [pa [Hin Hlab]].
      exists pa. split; [| exact Hlab].
      apply (Processor.apply_decode_nodes wr0 st0 d wr' st' ares Happly b pa).
      rewrite Hd. exact Hin. }
    assert (Htg : Ctrl.free_target (Ctrl.cu_drive s) = (a1, Core.agent_block_size alpha)).
    { unfold Ctrl.free_target. rewrite Hres, HoutL, Hfp. cbn [fst snd].
      unfold Core.agent_block_size. rewrite Hpin1. reflexivity. }
    assert (Ha1_in : In (a1, alpha) (nt_agents N)).
    { apply (agent_label_Some_In ctx.A N a1 alpha Hla1). }
    assert (Htouch : forall p, In p (Stor.stored (Ctrl.cu_stor (Ctrl.cu_drive s))) ->
                fst p <> a1 /\ fst p <> a2 /\ snd p <> a1 /\ snd p <> a2).
    { intros p Hp.
      assert (Hapfs : is_active_pair ctx.A (sys_arity reducer_cfg.S) N (fst p) (snd p)).
      { assert (Hsub' : Core.stored_sub_stor (Ctrl.cu_stor (Ctrl.cu_drive s)) N) by exact Hsub.
        pose proof (Hsub' p Hp) as Hin.
        pose proof (active_pairs_list_sound ctx.A (sys_arity reducer_cfg.S) N
                      (Core.canon_pair p) Hin) as [_ Hapcd].
        unfold Core.canon_pair in Hapcd. cbn [fst snd] in Hapcd.
        assert (Hle : (fst p <= snd p)%nat \/ (snd p < fst p)%nat) by lia.
        destruct Hle as [Hle | Hgt].
        - rewrite (Nat.min_l _ _ Hle), (Nat.max_r _ _ Hle) in Hapcd. exact Hapcd.
        - rewrite (Nat.min_r _ _ (Nat.lt_le_incl _ _ Hgt)),
                  (Nat.max_l _ _ (Nat.lt_le_incl _ _ Hgt)) in Hapcd.
          unfold is_active_pair in Hapcd |- *.
          destruct Hapcd as [Hne [Ha [Hb Hl]]].
          split; [intro Heq; apply Hne; symmetry; exact Heq |].
          split; [exact Hb |]. split; [exact Ha |].
          apply (proj1 (has_link_sym ctx.A N (snd p, 0) (fst p, 0)) Hl). }
      assert (Hdist : ~ ((fst p = a1 /\ snd p = a2) \/ (fst p = a2 /\ snd p = a1))).
      { intro Hsame.
        apply Hexcl.
        apply in_map_iff. exists p. split.
        - unfold Core.canon_pair. cbn [fst snd].
          destruct Hsame as [[H1 H2] | [H1 H2]]; rewrite H1, H2; f_equal; lia.
        - exact Hp. }
      assert (Hswap : forall x y, is_active_pair ctx.A (sys_arity reducer_cfg.S) N x y ->
                is_active_pair ctx.A (sys_arity reducer_cfg.S) N y x).
      { intros x y Hxy. unfold is_active_pair in Hxy |- *.
        destruct Hxy as [Hne [Hx [Hy Hl]]].
        split; [intro Heq; apply Hne; symmetry; exact Heq |].
        split; [exact Hy |]. split; [exact Hx |].
        apply (proj1 (has_link_sym ctx.A N (x, 0) (y, 0)) Hl). }
      assert (Hap_sym := Hswap a1 a2 Hap).
      assert (Hapfs_sym := Hswap (fst p) (snd p) Hapfs).
      repeat split.
      - intro Heq. apply Hdist. left. split; [exact Heq |].
        symmetry. apply (pair_disjoint ctx.A (sys_arity reducer_cfg.S) N Hwf a1 a2 (fst p) (snd p)
                 Hap Hapfs (eq_sym Heq)).
      - intro Heq. apply Hdist. right. split; [exact Heq |].
        symmetry. apply (pair_disjoint ctx.A (sys_arity reducer_cfg.S) N Hwf a2 a1 (fst p) (snd p)
                 Hap_sym Hapfs (eq_sym Heq)).
      - intro Heq. apply Hdist. right. split; [| exact Heq].
        symmetry. apply (pair_disjoint ctx.A (sys_arity reducer_cfg.S) N Hwf a1 a2 (snd p) (fst p)
                 Hap Hapfs_sym (eq_sym Heq)).
      - intro Heq. apply Hdist. left. split; [| exact Heq].
        symmetry. apply (pair_disjoint ctx.A (sys_arity reducer_cfg.S) N Hwf a2 a1 (snd p) (fst p)
                 Hap_sym Hapfs_sym (eq_sym Heq)). }
    assert (Htg_cell : forall (u1 u2 : nat) (a : nat) (la : ctx.A) (i : nat),
                (u1 = a1 /\ u2 = a2) \/ (u1 = a2 /\ u2 = a1) ->
                In (a, la) (nt_agents (splice_at ctx.A (sys_arity reducer_cfg.S) N u1 u2 r bases)) ->
                i < Core.agent_block_size la ->
                ~ (fst (Ctrl.free_target (Ctrl.cu_drive s)) <= a + i /\
                   a + i < fst (Ctrl.free_target (Ctrl.cu_drive s)) + snd (Ctrl.free_target (Ctrl.cu_drive s)))).
    { intros u1 u2 a la i Hperm Hin Hi. rewrite splice_at_agents in Hin.
      apply in_map_iff in Hin. destruct Hin as [[y ly] [Heq Hin0]].
      injection Heq as Hmap Hla. subst ly.
      apply in_app_or in Hin0. destruct Hin0 as [Hsurv | Hrhs].
      - apply filter_In in Hsurv. destruct Hsurv as [Hsurv Hfilt].
        cbn in Hfilt.
        apply andb_true_iff in Hfilt. destruct Hfilt as [Hf1 Hf2].
        apply negb_true_iff in Hf1, Hf2.
        apply Nat.eqb_neq in Hf1, Hf2.
        assert (Hyle : (y <= max_agent_id ctx.A N)%nat).
        { apply (agent_id_le_max_agent_id ctx.A N y).
          apply (proj2 (has_agent_In ctx.A N y)). apply (in_map fst _ _ Hsurv). }
        rewrite (splice_map_le ctx.A N r bases y Hyle) in Hmap. subst a.
        rewrite Htg. cbn [fst snd]. intros [Hlo Hhi].
        assert (Hne : y <> a1).
        { destruct Hperm as [[Hu1 Hu2] | [Hu1 Hu2]];
            [rewrite Hu1 in Hf1; exact Hf1 | rewrite Hu2 in Hf2; exact Hf2]. }
        destruct (Hblocks y a1 la alpha Hsurv Ha1_in Hne) as [Hle | Hle]; lia.
      - apply in_map_iff in Hrhs. destruct Hrhs as [[x lx] [Hfresh Hx]].
        injection Hfresh as Hy Hlx. subst y. subst lx.
        destruct (rhs_fresh_base N r bases x la Hndrhs Hlen_bases Hx)
          as [i0 [b [Hnth [Hb Hmapb]]]].
        rewrite Hmapb in Hmap. subst a.
        rewrite Htg. cbn [fst snd]. intros [Hlo Hhi].
        destruct (Hg_disj i0 x la b Hnth Hb a1 alpha Ha1_in) as [Hle | Hle]; lia. }
    destruct Hlhs as [Hlhs | Hlhs].
    + left. exists (splice_at ctx.A (sys_arity reducer_cfg.S) N a1 a2 r bases), a1, a2, r, bases, alpha, beta.
      split.
      {
      unfold rep_inv_phase, Core.rep_inv_phase. cbn [Ctrl.cu_ctl].
      split.
      { apply (splice_at_wf ctx.A (sys_arity reducer_cfg.S) N a1 a2 r bases alpha beta
                 Hla1 Hla2 Hlhs Hwf Hap Hrhs_wf Hconn Hnd_bases Hdisj_b Hlen_bases). }
      exists (Ctrl.free_target (Ctrl.cu_drive s)),
             (Ctrl.init_free_proto (Ctrl.cu_drive s)), (Ctrl.cu_alloc (Ctrl.cu_drive s)), 0.
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact Haq|].
      split.
      { cbn [Ctrl.cu_proc]. rewrite Hwr'.
        apply (mem_splice_at wr' N a1 a2 r bases Hmem_wr' Hndrhs Hlen_bases HRHS_dec). }
      split; [apply (alloc_live_splice_at (Ctrl.cu_alloc (Ctrl.cu_drive s)) N a1 a2 r bases Halive Hndrhs Hlen_bases HRHS_live)|].
      split.
      { apply (blocks_disjoint_splice_at N a1 a2 r bases Hblocks Hndrhs Hlen_bases HRHS_block_disj Hspacing). }
      split.
      { apply (alloc_live_block_splice_at (Ctrl.cu_alloc (Ctrl.cu_drive s)) N a1 a2 r bases Hliveblock Hndrhs Hlen_bases HRHS_block_live). }
      split.
      { intros a la Hin. pose proof (Htg_cell a1 a2 a la 0
            (or_introl (conj eq_refl eq_refl)) Hin
            ltac:(unfold Core.agent_block_size;
                  pose proof (agent_size.size_positive (agent_tag.tag la)); lia)) as Hc.
        lia. }
      split.
      { unfold Core.stored_sub. cbn [Ctrl.cu_stor].
        apply (stored_sub_splice_at (Ctrl.cu_stor (Ctrl.cu_drive s)) N a1 a2 r bases Hwf Hap Hsub Htouch). }
      split; [exact Hsq|].
      left. exists N, a1, a2, r, bases, alpha.
      split; [reflexivity|]. split; [exact Hla1|]. split; [exact Hblocks|].
      intros a la Hin i Hi.
      exact (Htg_cell a1 a2 a la i (or_introl (conj eq_refl eq_refl)) Hin Hi).
      }
      split; [exact Hla1|]. split; [exact Hla2|]. split; [exact Hap|].
      split; [exact Hrule_ab|]. split; [exact Hlhs|]. split; [exact Hnd_bases|].
      split; [exact Hdisj_b|]. exact Hlen_bases.
    + left. exists (splice_at ctx.A (sys_arity reducer_cfg.S) N a2 a1 r bases), a2, a1, r, bases, beta, alpha.
      split.
      {
      unfold rep_inv_phase, Core.rep_inv_phase. cbn [Ctrl.cu_ctl].
      assert (Hap_swap : is_active_pair ctx.A (sys_arity reducer_cfg.S) N a2 a1).
      { unfold is_active_pair in Hap |- *.
        destruct Hap as [Hne [Ha1 [Ha2 Hl]]].
        split; [intro Heq; apply Hne; symmetry; exact Heq |].
        split; [exact Ha2 |]. split; [exact Ha1 |].
        apply (proj1 (has_link_sym ctx.A N (a1, 0) (a2, 0)) Hl). }
      split.
      { apply (splice_at_wf ctx.A (sys_arity reducer_cfg.S) N a2 a1 r bases beta alpha
                 Hla2 Hla1 Hlhs Hwf Hap_swap Hrhs_wf Hconn Hnd_bases Hdisj_b Hlen_bases). }
      exists (Ctrl.free_target (Ctrl.cu_drive s)),
             (Ctrl.init_free_proto (Ctrl.cu_drive s)), (Ctrl.cu_alloc (Ctrl.cu_drive s)), 0.
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact Haq|].
      split.
      { cbn [Ctrl.cu_proc]. rewrite Hwr'.
        apply (mem_splice_at wr' N a2 a1 r bases Hmem_wr' Hndrhs Hlen_bases HRHS_dec). }
      split; [apply (alloc_live_splice_at (Ctrl.cu_alloc (Ctrl.cu_drive s)) N a2 a1 r bases Halive Hndrhs Hlen_bases HRHS_live)|].
      split.
      { apply (blocks_disjoint_splice_at N a2 a1 r bases Hblocks Hndrhs Hlen_bases HRHS_block_disj Hspacing). }
      split.
      { apply (alloc_live_block_splice_at (Ctrl.cu_alloc (Ctrl.cu_drive s)) N a2 a1 r bases Hliveblock Hndrhs Hlen_bases HRHS_block_live). }
      split.
      { intros a la Hin. pose proof (Htg_cell a2 a1 a la 0
            (or_intror (conj eq_refl eq_refl)) Hin
            ltac:(unfold Core.agent_block_size;
                  pose proof (agent_size.size_positive (agent_tag.tag la)); lia)) as Hc.
        lia. }
      split.
      { unfold Core.stored_sub. cbn [Ctrl.cu_stor].
        apply (stored_sub_splice_at (Ctrl.cu_stor (Ctrl.cu_drive s)) N a2 a1 r bases Hwf Hap_swap Hsub).
        intros p Hp. destruct (Htouch p Hp) as [T1 [T2 [T3 T4]]].
        repeat split; assumption. }
      split; [exact Hsq|].
      left. exists N, a2, a1, r, bases, beta.
      split; [reflexivity|]. split; [exact Hla2|]. split; [exact Hblocks|].
      intros a la Hin i Hi.
      exact (Htg_cell a2 a1 a la i (or_intror (conj eq_refl eq_refl)) Hin Hi).
      }
      split; [exact Hla2|]. split; [exact Hla1|].
      split.
      { unfold is_active_pair in Hap |- *. destruct Hap as [Hne [Ha1 [Ha2 Hl]]].
        split; [intro Heq; apply Hne; symmetry; exact Heq |].
        split; [exact Ha2 |]. split; [exact Ha1 |].
        apply (proj1 (has_link_sym ctx.A N (a1, 0) (a2, 0)) Hl). }
      assert (Hrule_ba : sys_rules reducer_cfg.S beta alpha = Some r)
        by (rewrite (sys_sym reducer_cfg.S beta alpha); exact Hrule_ab).
      split; [exact Hrule_ba|]. split; [exact Hlhs|]. split; [exact Hnd_bases|].
      split; [exact Hdisj_b|]. exact Hlen_bases.
  - destruct Hwit as [pa1 [pa2 [bases [kred [p [Hrediter [Hdone [Hnone [Hd0 [HoutL [Hfp Hpend]]]]]]]]]]].
    assert (Htg00 : Ctrl.free_target (Ctrl.cu_drive s) = (0, 0)).
    { unfold Ctrl.free_target. rewrite Hnone. reflexivity. }
    right. split; [exact Hnone|].
    unfold rep_inv_phase, Core.rep_inv_phase. cbn [Ctrl.cu_ctl].
    split; [exact Hwf|].
    exists (Ctrl.free_target (Ctrl.cu_drive s)),
           (Ctrl.init_free_proto (Ctrl.cu_drive s)), (Ctrl.cu_alloc (Ctrl.cu_drive s)), 0.
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact Haq|].
    split.
    { cbn [Ctrl.cu_proc]. rewrite Hwr'. exact Hmem_wr'. }
    split; [exact Halive|].
    split; [exact Hblocks|].
    split; [exact Hliveblock|].
    split.
    { intros a la Hin. rewrite Htg00. cbn [fst snd]. right. lia. }
    split.
    { unfold Core.stored_sub. cbn [Ctrl.cu_stor]. exact Hsub. }
    split; [exact Hsq|].
    right. exists N.
    split; [reflexivity|]. split; [exact Htg00|].
    cbn [Ctrl.cu_red]. exact Hnone.
Qed.

Lemma apply_entry_drive (s : t) (N : Net ctx.A) :
  rep_inv_phase s N ->
  Ctrl.cu_ctl s = CtlApply ->
  Ctrl.ctl_apply_done (Ctrl.cu_drive s) = true ->
  exists N', rep_inv_phase (step s) N'.
Proof.
  intros Hinv Hctl Hdone.
  destruct (apply_entry_witnessed_drive s N Hinv Hctl Hdone) as [[N' [a [b [r [bases [alpha [beta [Hrep _]]]]]]]] | [_ Hrep]].
  - exists (splice_at ctx.A (sys_arity reducer_cfg.S) N a b r bases). exact Hrep.
  - exists N. exact Hrep.
Qed.

Lemma free_traj_S_alloc_live_block (frst0 : Ctrl.PF.state) (alloc0 : Alloc.t)
      (tg : nat * nat) (n : nat) (N : Net ctx.A) :
    frst0 = (CheckReady, FreePending tg, alloc0) ->
    Core.alloc_live_block (snd (Core.free_traj frst0 alloc0 n)) N ->
    (forall (a : nat) (la : ctx.A), In (a, la) (nt_agents N) ->
       forall i, i < Core.agent_block_size la ->
       ~ (fst tg <= a + i /\ a + i < fst tg + snd tg)) ->
    Core.alloc_live_block (snd (Core.free_traj frst0 alloc0 (S n))) N.
  Proof.
    intros Hfrst0 Hlive Hcell.
    destruct tg as [b sz].
    assert (Hnone : forall (a0 : Alloc.t) (x : nat),
             Alloc.is_free (Alloc.step a0 None None) x = Alloc.is_free a0 x).
    { intros a0 x.
      pose proof (Alloc.is_free_step_inflight a0 None None 0 x
                    ltac:(exact I) ltac:(exact I)) as H. simpl in H. exact H. }
    assert (Hsome : forall (a0 : Alloc.t) (x : nat),
             ~ (b <= x /\ x < b + sz) ->
             Alloc.is_free (Alloc.step a0 None (Some (b, sz))) x = Alloc.is_free a0 x).
    { intros a0 x Hout.
      pose proof (Alloc.is_free_step_inflight a0 None (Some (b, sz)) 0 x
                    ltac:(exact I) Hout) as H. simpl in H. exact H. }
    cbn [Core.free_traj].
    destruct (Core.free_traj frst0 alloc0 n) as [frst_n live] eqn:Etraj.
    destruct (free_traj_aux_tg frst0 alloc0 (b, sz) n Hfrst0 frst_n live Etraj)
      as [Haux | [Haux | Haux]];
      destruct frst_n as [[ph rq] snap];
      destruct ph as [| | |]; destruct rq as [t | t |]; cbn in Haux;
      try discriminate Haux;
      try (injection Haux as Ht; subst t);
      intros x la Hx i Hi;
      cbn [Ctrl.PF.pstep Ctrl.PF.Rq.step Ctrl.PF.Rq.req Ctrl.PF.Rq.consume];
      destruct (Ctrl.PF.Rp.in_flight live);
      destruct (Ctrl.PF.Rp.out live (Some (b, sz)));
      destruct (Ctrl.PF.Rp.out live None); cbn;
      try (change (Ctrl.PF.Rp.step live None) with (Alloc.step live None None);
           rewrite Hnone; exact (Hlive x la Hx i Hi));
      (change (Ctrl.PF.Rp.step live (Some (b, sz)))
         with (Alloc.step live None (Some (b, sz)));
       rewrite (Hsome live (x + i));
       [exact (Hlive x la Hx i Hi)
       | exact (Hcell x la Hx i Hi)]).
  Qed.

  (** [free_traj_S_alloc_live]: one [free_traj] step preserves
      [alloc_live] for nets disjoint from the freed block [tg], via
      [Alloc.is_free_step_inflight] at [k = 0]. *)
  Lemma free_traj_S_alloc_live (frst0 : Ctrl.PF.state) (alloc0 : Alloc.t)
      (tg : nat * nat) (n : nat) (N : Net ctx.A) :
    frst0 = (CheckReady, FreePending tg, alloc0) ->
    Core.alloc_live (snd (Core.free_traj frst0 alloc0 n)) N ->
    (forall (a : nat) (la : ctx.A), In (a, la) (nt_agents N) ->
       a < fst tg \/ fst tg + snd tg <= a) ->
    Core.alloc_live (snd (Core.free_traj frst0 alloc0 (S n))) N.
  Proof.
    intros Hfrst0 Halive Hdisj.
    destruct tg as [b sz].
    assert (Hnone : forall (a0 : Alloc.t) (x : nat),
             Alloc.is_free (Alloc.step a0 None None) x = Alloc.is_free a0 x).
    { intros a0 x.
      pose proof (Alloc.is_free_step_inflight a0 None None 0 x
                    ltac:(exact I) ltac:(exact I)) as H. simpl in H. exact H. }
    assert (Hsome : forall (a0 : Alloc.t) (x : nat),
             ~ (b <= x /\ x < b + sz) ->
             Alloc.is_free (Alloc.step a0 None (Some (b, sz))) x = Alloc.is_free a0 x).
    { intros a0 x Hout.
      pose proof (Alloc.is_free_step_inflight a0 None (Some (b, sz)) 0 x
                    ltac:(exact I) Hout) as H. simpl in H. exact H. }
    cbn [Core.free_traj].
    destruct (Core.free_traj frst0 alloc0 n) as [frst_n live] eqn:Etraj.
    destruct (free_traj_aux_tg frst0 alloc0 (b, sz) n Hfrst0 frst_n live Etraj)
      as [Haux | [Haux | Haux]];
      destruct frst_n as [[ph rq] snap];
      destruct ph as [| | |]; destruct rq as [t | t |]; cbn in Haux;
      try discriminate Haux;
      try (injection Haux as Ht; subst t);
      intros x la Hx;
      cbn [Ctrl.PF.pstep Ctrl.PF.Rq.step Ctrl.PF.Rq.req Ctrl.PF.Rq.consume];
      destruct (Ctrl.PF.Rp.in_flight live);
      destruct (Ctrl.PF.Rp.out live (Some (b, sz)));
      destruct (Ctrl.PF.Rp.out live None); cbn;
      try (change (Ctrl.PF.Rp.step live None) with (Alloc.step live None None);
           rewrite Hnone; exact (Halive x la Hx));
      (change (Ctrl.PF.Rp.step live (Some (b, sz)))
         with (Alloc.step live None (Some (b, sz)));
       rewrite (Hsome live x);
       [exact (Halive x la Hx)
       | destruct (Hdisj x la Hx) as [Hlt | Hge];
         try (cbn in Hlt); try (cbn in Hge); lia]).
  Qed.


  Lemma free1_stay (s : t) (N : Net ctx.A) :
  rep_inv_phase s N -> Ctrl.cu_ctl s = CtlFree1 ->
  rep_inv_phase (Ctrl.cu_drive s) N.
Proof.
  intros Hinv Hctl.
  assert (HctlD : Ctrl.cu_ctl (Ctrl.cu_drive s) = CtlFree1)
    by (rewrite cu_ctl_drive; exact Hctl).
  unfold rep_inv_phase, Core.rep_inv_phase in Hinv.
  rewrite Hctl in Hinv. cbn in Hinv.
  destruct Hinv as [Hwf Hrest].
  destruct Hrest as [tg Hrest]. destruct Hrest as [frst0 Hrest].
  destruct Hrest as [alloc0 Hrest]. destruct Hrest as [n Hrest].
  destruct Hrest as [Hproto Hrest]. destruct Hrest as [Halloc Hrest].
  destruct Hrest as [Hfrst0 Hrest]. destruct Hrest as [Hq0 Hrest].
  destruct Hrest as [Hmem Hrest]. destruct Hrest as [Halive Hrest].
  destruct Hrest as [Htgdis Hrest]. destruct Hrest as [Hliveblock Hrest].
  destruct Hrest as [Hsub Hrest]. destruct Hrest as [Hsq Hdisj].
  destruct Hdisj as [Hsq0 Hdisj0].
  assert (Hcell : forall (a : nat) (la : ctx.A), In (a, la) (nt_agents N) ->
             forall i, i < Core.agent_block_size la ->
             ~ (fst tg <= a + i /\ a + i < fst tg + snd tg)).
  { destruct Hdisj0 as [[Npre [a1 [a2 [r [ba [alpha [HNpre [Hla1 [Hbd Hcell0]]]]]]]]] | [Npre [HNpre [Htg00 _]]]].
    - exact Hcell0.
    - subst tg. intros a la _ i _. cbn [fst snd]. lia. }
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
  unfold rep_inv_phase, Core.rep_inv_phase. rewrite HctlD. cbn.
  split; [exact Hwf|].
  exists tg, frst0, alloc0, (S n).
  split; [exact Hdp|]. split; [exact Hda|]. split; [exact Hfrst0|].
  split; [exact Hq0|].
  split; [rewrite Hdc; exact Hmem|].
  split.
  { rewrite Hda.
    apply (free_traj_S_alloc_live frst0 alloc0 tg n N Hfrst0).
    - rewrite Etraj, <- Halloc. exact Halive.
    - exact Hsub. }
  split; [exact Htgdis|].
  split.
  { rewrite Hda.
    apply (free_traj_S_alloc_live_block frst0 alloc0 tg n N Hfrst0).
    - rewrite Etraj, <- Halloc. exact Hliveblock.
    - exact Hcell. }
  split; [exact Hsub|].
  split.
  { unfold Core.stored_sub. cbn [Ctrl.cu_stor]. rewrite Hdst. exact Hsq. }
  split; [rewrite Hdst; exact Hsq0|].
  destruct Hdisj0 as [[Npre [a1 [a2 [r [ba [alpha [HNpre [Hla1 [Hbd Hcell0]]]]]]]]] | [Npre [HNpre [Htg00 Hnone]]]].
  - left. exists Npre, a1, a2, r, ba, alpha.
    split; [exact HNpre|]. split; [exact Hla1|]. split; [exact Hbd|]. exact Hcell0.
  - right. exists Npre. split; [exact HNpre|]. split; [exact Htg00|].
    rewrite Hdr. exact Hnone.
Qed.

Lemma free2_stay (s : t) (N : Net ctx.A) :
  rep_inv_phase s N -> Ctrl.cu_ctl s = CtlFree2 ->
  rep_inv_phase (Ctrl.cu_drive s) N.
Proof.
  intros Hinv Hctl.
  assert (HctlD : Ctrl.cu_ctl (Ctrl.cu_drive s) = CtlFree2)
    by (rewrite cu_ctl_drive; exact Hctl).
  unfold rep_inv_phase, Core.rep_inv_phase in Hinv.
  rewrite Hctl in Hinv. cbn in Hinv.
  destruct Hinv as [Hwf Hrest].
  destruct Hrest as [tg Hrest]. destruct Hrest as [frst0 Hrest].
  destruct Hrest as [alloc0 Hrest]. destruct Hrest as [n Hrest].
  destruct Hrest as [Hproto Hrest]. destruct Hrest as [Halloc Hrest].
  destruct Hrest as [Hfrst0 Hrest]. destruct Hrest as [Hq0 Hrest].
  destruct Hrest as [Hmem Hrest]. destruct Hrest as [Halive Hrest].
  destruct Hrest as [Htgdis Hrest]. destruct Hrest as [Hliveblock Hrest].
  destruct Hrest as [Hsub Hrest]. destruct Hrest as [Hsq Hdisj].
  destruct Hdisj as [Hsq0 Hdisj0].
  assert (Hcell : forall (a : nat) (la : ctx.A), In (a, la) (nt_agents N) ->
             forall i, i < Core.agent_block_size la ->
             ~ (fst tg <= a + i /\ a + i < fst tg + snd tg)).
  { destruct Hdisj0 as [[Npre [a1 [a2 [r [ba [alpha [HNpre [Hla1 [Hbd Hcell0]]]]]]]]] | [Npre [HNpre [Htg00 _]]]].
    - exact Hcell0.
    - subst tg. intros a la _ i _. cbn [fst snd]. lia. }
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
  unfold rep_inv_phase, Core.rep_inv_phase. rewrite HctlD. cbn.
  split; [exact Hwf|].
  exists tg, frst0, alloc0, (S n).
  split; [exact Hdp|]. split; [exact Hda|]. split; [exact Hfrst0|].
  split; [exact Hq0|].
  split; [rewrite Hdc; exact Hmem|].
  split.
  { rewrite Hda.
    apply (free_traj_S_alloc_live frst0 alloc0 tg n N Hfrst0).
    - rewrite Etraj, <- Halloc. exact Halive.
    - exact Hsub. }
  split; [exact Htgdis|].
  split.
  { rewrite Hda.
    apply (free_traj_S_alloc_live_block frst0 alloc0 tg n N Hfrst0).
    - rewrite Etraj, <- Halloc. exact Hliveblock.
    - exact Hcell. }
  split; [exact Hsub|].
  split.
  { unfold Core.stored_sub. cbn [Ctrl.cu_stor]. rewrite Hdst. exact Hsq. }
  split; [rewrite Hdst; exact Hsq0|].
  destruct Hdisj0 as [[Npre [a1 [a2 [r [ba [alpha [HNpre [Hla1 [Hbd Hcell0]]]]]]]]] | [Npre [HNpre [Htg00 Hnone]]]].
  - left. exists Npre, a1, a2, r, ba, alpha.
    split; [exact HNpre|]. split; [exact Hla1|]. split; [exact Hbd|]. exact Hcell0.
  - right. exists Npre. split; [exact HNpre|]. split; [exact Htg00|].
    rewrite Hdr. exact Hnone.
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
    destruct Hinv as [Hwf [tg [frst0 [alloc0 [n [Hproto [Halloc [Hfrst0 [Hq0 [Hmem [Halive [Htgdis [Hliveblock [Hsq Hsplit]]]]]]]]]]]]]].
    destruct Hsplit as [Hsub0 [Hsq0 Hdisj0]].
    assert (Hcell : forall (a : nat) (la : ctx.A), In (a, la) (nt_agents N) ->
             forall i, i < Core.agent_block_size la ->
             ~ (fst tg <= a + i /\ a + i < fst tg + snd tg)).
    { destruct Hdisj0 as [[Npre [a1 [a2 [r [ba [alpha [HNpre [Hla1 [Hbd Hcell0]]]]]]]]] | [Npre [HNpre [Htg00 _]]]].
      - exact Hcell0.
      - subst tg. intros a la _ i _. cbn [fst snd]. lia. }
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
    split. { rewrite Hdc. exact Hmem. }
    split. { rewrite Hda.
             apply (free_traj_S_alloc_live frst0 alloc0 tg n N Hfrst0).
             - rewrite Etraj, <- Halloc. exact Halive.
             - exact Hsq. }
    split; [exact Htgdis|].
    split. { rewrite Hda.
             apply (free_traj_S_alloc_live_block frst0 alloc0 tg n N Hfrst0).
             - rewrite Etraj, <- Halloc. exact Hliveblock.
             - exact Hcell. }
    split; [exact Hsq|].
    split. { unfold Core.stored_sub. cbn [Ctrl.cu_stor]. rewrite Hdst. exact Hsub0. }
    split; [rewrite Hdst; exact Hsq0|].
    destruct Hdisj0 as [[Npre [a1 [a2 [r [ba [alpha [HNpre [Hla1 [Hbd Hcell0]]]]]]]]] | [Npre [HNpre [Htg00 Hnone]]]].
    - left. exists Npre, a1, a2, r, ba, alpha.
      split; [exact HNpre|]. split; [exact Hla1|]. split; [exact Hbd|]. exact Hcell0.
    - right. exists Npre. split; [exact HNpre|]. split; [exact Htg00|].
      rewrite Hdr. exact Hnone.
  Qed.

  Lemma free1_entry_same (s : t) (N : Net ctx.A) :
    rep_inv_phase s N ->
    Ctrl.cu_ctl s = CtlFree1 ->
    Ctrl.ctl_free1_done s = true ->
    rep_inv_phase (step s) N.
  Proof. intros Hinv Hctl Hdone. exact (free1_entry s N Hinv Hctl Hdone). Qed.

  Lemma free2_entry (s : t) (N : Net ctx.A) :
    rep_inv_phase s N ->
    Ctrl.cu_ctl s = CtlFree2 ->
    Ctrl.ctl_free2_done s = true ->
    rep_inv_phase (step s) N.
  Proof.
    intros Hinv Hctl Hdone.
    unfold rep_inv_phase, Core.rep_inv_phase in Hinv.
    rewrite Hctl in Hinv. cbn in Hinv.
    destruct Hinv as [Hwf [tg [frst0 [alloc0 [n [Hproto [Halloc [Hfrst0 [Hq0 [Hmem [Halive [Htgdis [Hliveblock [Hsq Hsplit]]]]]]]]]]]]]].
    destruct Hsplit as [Hsub0 [Hsq0 Hdisj0]].
    assert (Hcell : forall (a : nat) (la : ctx.A), In (a, la) (nt_agents N) ->
             forall i, i < Core.agent_block_size la ->
             ~ (fst tg <= a + i /\ a + i < fst tg + snd tg)).
    { destruct Hdisj0 as [[Npre [a1 [a2 [r [ba [alpha [HNpre [Hla1 [Hbd Hcell0]]]]]]]]] | [Npre [HNpre [Htg00 _]]]].
      - exact Hcell0.
      - subst tg. intros a la _ i _. cbn [fst snd]. lia. }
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
    split; [exact Hsq0|].
    split; [exact Haq_drive|].
    split. { rewrite Hdc. exact Hmem. }
    split. { rewrite Hda.
             apply (free_traj_S_alloc_live frst0 alloc0 tg n N Hfrst0).
             - rewrite Etraj, <- Halloc. exact Halive.
             - exact Hsq. }
    split; [exact Htgdis|].
    split. { rewrite Hda.
             apply (free_traj_S_alloc_live_block frst0 alloc0 tg n N Hfrst0).
             - rewrite Etraj, <- Halloc. exact Hliveblock.
             - exact Hcell. }
    split. { unfold Core.stored_sub. cbn [Ctrl.cu_stor]. rewrite Hdst. exact Hsub0. }
    destruct Hdisj0 as [[Npre [a1 [a2 [r [ba [alpha [HNpre [Hla1 [Hbd _]]]]]]]]] | [Npre [HNpre [_ Hnone]]]].
    - left. exists Npre, a1, a2, r, ba, alpha.
      split; [exact HNpre|]. split; [exact Hla1|]. exact Hbd.
    - right. exists Npre. split; [exact HNpre|].
      rewrite Hdr. exact Hnone.
  Qed.

  Lemma free2_entry_same (s : t) (N : Net ctx.A) :
    rep_inv_phase s N ->
    Ctrl.cu_ctl s = CtlFree2 ->
    Ctrl.ctl_free2_done s = true ->
    rep_inv_phase (step s) N.
  Proof. intros Hinv Hctl Hdone. exact (free2_entry s N Hinv Hctl Hdone). Qed.

  Lemma save_entry (s : t) (N : Net ctx.A) :
    rep_inv_phase s N ->
    Ctrl.cu_ctl s = CtlSave ->
    rep_inv_phase (step s) N.
  Proof.
    intros Hinv Hctl.
    unfold rep_inv_phase, Core.rep_inv_phase in Hinv.
    rewrite Hctl in Hinv. cbn in Hinv.
    destruct Hinv as [Hwf [stor0 [Hproto [Hstor [Hsq [Haq [Hmem [Halive [Hblocks Hsplit]]]]]]]]].
    destruct Hsplit as [Hliveblock [Hsub Hdisj]].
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
    split; [exact Hwf|].
    split. { unfold Core.stored_sub. cbn [Ctrl.cu_stor]. rewrite Hdst. exact Hsub. }
    split; [rewrite Hda; exact Haq|].
    split; [rewrite Hdst; rewrite Hstor; exact Hsq|].
    split. { rewrite Hdc. exact Hmem. }
    split; [rewrite Hda; exact Halive|].
    split; [exact Hblocks|].
    rewrite Hda. exact Hliveblock.
  Qed.

  (** [save_advance]: the [CtlSave] advance step — [step] always moves
      on to [CtlIdle] (via [step_save_eval]), carrying the invariant
      from the [CtlSave] arm. Thin wrapper over [save_entry]. *)
  Lemma save_advance (s : t) (N : Net ctx.A) :
    rep_inv_phase s N -> Ctrl.cu_ctl s = CtlSave ->
    rep_inv_phase (step s) N.
  Proof. intros Hinv Hctl. exact (save_entry s N Hinv Hctl). Qed.


Lemma alloc_entry_drive (s : t) (N : Net ctx.A) :
  rep_inv_phase s N ->
  Ctrl.cu_ctl s = CtlAlloc ->
  Ctrl.ctl_alloc_done (Ctrl.cu_drive s) = true ->
  rep_inv_phase (step s) N.
Proof.
  intros Hinv Hctl HdoneD.
  pose proof (alloc_stay s N Hinv Hctl) as HinvD.
  assert (HctlD : Ctrl.cu_ctl (Ctrl.cu_drive s) = CtlAlloc)
    by (rewrite cu_ctl_drive; exact Hctl).
  destruct (alloc_terminal_facts (Ctrl.cu_drive s) N HinvD HctlD HdoneD)
    as [A0 [L0 [Sz [M [N0 [B [g Rst]]]]]]].
  destruct Rst as [HA0 Hrest]. destruct Hrest as [HP0 Hrest]. destruct Hrest as [HL0 Hrest].
  destruct Hrest as [HEnd Hrest]. destruct Hrest as [HQ Hrest]. destruct Hrest as [HlenB Hrest].
  destruct Hrest as [Hnd Hrest]. destruct Hrest as [Hbases Hrest]. destruct Hrest as [Hn0 Hrest].
  destruct Hrest as [Hmap Hrest]. destruct Hrest as [Hgf Hrest]. destruct Hrest as [Hpair Hrest].
  destruct Hrest as [Hrcg Hrest]. destruct Hrest as [HliveT Hrest]. destruct Hrest as [infoT Hrest].
  destruct Hrest as [HrhsT HsizesT].
  unfold rep_inv_phase, Core.rep_inv_phase in HinvD.
  rewrite (cu_ctl_drive s) in HinvD. cbn in HinvD.
  destruct HinvD as [Hwf Hrest]. rewrite Hctl in Hrest. cbn in Hrest.
  destruct Hrest as [ast0 Hrest]. destruct Hrest as [alloc0 Hrest]. destruct Hrest as [sizes Hrest].
  destruct Hrest as [n Hrest]. destruct Hrest as [Hproto Hrest]. destruct Hrest as [Halloc Hrest].
  destruct Hrest as [Hast0 Hrest]. destruct Hrest as [Hq0 Hrest]. destruct Hrest as [Hlive0 Hrest].
  destruct Hrest as [info Hrest]. destruct Hrest as [Hrhs Hrest]. destruct Hrest as [Hsizes Hrest].
  destruct Hrest as [pa1 Hrest]. destruct Hrest as [pa2 Hrest]. destruct Hrest as [Hout Hrest].
  destruct Hrest as [Hrhsp Hrest]. destruct Hrest as [bases Hrest]. destruct Hrest as [p Hrest].
  destruct Hrest as [Hpend Hrest]. destruct Hrest as [Hsub Hrest]. destruct Hrest as [Hsq Hrest].
  destruct Hrest as [Hmem Hrest]. destruct Hrest as [Halive Hrest]. destruct Hrest as [Hblocks Hrest].
  destruct Hrest as [Hliveblock Hgfinal].
  assert (Hinfo_eq : infoT = info)
    by (rewrite Hrhs in HrhsT; injection HrhsT as H; symmetry; exact H).
  assert (Hfinal : forall r : Rule ctx.A,
      sys_rules reducer_cfg.S (pa_label pa1) (pa_label pa2) = Some r ->
      Core.grant_facts_final (Ctrl.cu_alloc (Ctrl.cu_drive s)) N r B).
  { intros r Hr. subst infoT.
    apply (grant_facts_final_of_terminal A0 L0 Sz M B g info N r pa1 pa2
           (Ctrl.cu_alloc (Ctrl.cu_drive s)) HL0 HliveT Hmap HsizesT Hrhsp Hr Hgf Hpair Hrcg Hbases). }
  assert (HprotoS : Ctrl.cu_proto (Ctrl.cu_drive s) = Ctrl.PLAlloc (CheckReady, AllocDone (N0, B), L0))
    by (rewrite HP0; rewrite HEnd; reflexivity).
  assert (HauxD : Ctrl.alloc_aux (Ctrl.cu_drive s) = Some (AllocDone (N0, B))).
  { unfold Ctrl.alloc_aux. rewrite HprotoS. reflexivity. }
  pose proof (Core.step_alloc_eval s HctlD) as Hstep.
  change (step s) with (Core.step s).
  rewrite Hstep, HdoneD.
  unfold rep_inv_phase, Core.rep_inv_phase. cbn [Ctrl.cu_ctl].
  split; [exact Hwf|].
  exists pa1, pa2, B, 0, p.
  split.
  { unfold Core.pending_splice_static_wr. split.
    - cbn [Ctrl.cu_red]. rewrite (Ctrl.seed_red_ppair_allocdone (Ctrl.cu_drive s) pa1 pa2 N0 B).
      + reflexivity.
      + exact Hout.
      + exact HauxD.
    - exact Hpend. }
  split; [exact HQ|].
  split.
  { unfold Core.stored_sub_excl, Core.stored_sub. cbn [Ctrl.cu_stor].
    unfold Core.stored_sub in Hsub. exact Hsub. }
  split; [exact Hsq|].
  split; [cbn; exact Hmem|].
  split. { cbn [Ctrl.cu_alloc]. exact Halive. }
  split. { cbn [Ctrl.cu_load]. exact Hout. }
  destruct Hgfinal as [Hfp Hgfinal].
  split. { cbn [Ctrl.cu_load]. exact Hfp. }
  split. { exact Hblocks. }
  split. { cbn [Ctrl.cu_alloc]. exact Hliveblock. }
  intros r Hr. cbn [Ctrl.cu_alloc]. apply (Hfinal r Hr).
Qed.

Lemma free1_entry_drive (s : t) (N : Net ctx.A) :
  rep_inv_phase s N ->
  Ctrl.cu_ctl s = CtlFree1 ->
  Ctrl.ctl_free1_done (Ctrl.cu_drive s) = true ->
  rep_inv_phase (step s) N.
Proof.
  intros Hinv Hctl HdoneD.
  pose proof (free1_stay s N Hinv Hctl) as HinvD.
  unfold rep_inv_phase, Core.rep_inv_phase in HinvD.
  rewrite (cu_ctl_drive s) in HinvD. cbn in HinvD.
  destruct HinvD as [Hwf Hrest]. rewrite Hctl in Hrest. cbn in Hrest.
  destruct Hrest as [tg Hrest]. destruct Hrest as [frst0 Hrest]. destruct Hrest as [alloc0 Hrest].
  destruct Hrest as [n Hrest]. destruct Hrest as [Hproto Hrest]. destruct Hrest as [Halloc Hrest].
  destruct Hrest as [Hfrst0 Hrest]. destruct Hrest as [Hq0 Hrest]. destruct Hrest as [Hmem Hrest].
  destruct Hrest as [Halive Hrest]. destruct Hrest as [Htgdis Hrest]. destruct Hrest as [Hliveblock Hrest].
  destruct Hrest as [Hsub Hrest]. destruct Hrest as [Hsq Hrest]. destruct Hrest as [Hsq0 Hdisj0].
  assert (Hctl_drive : Ctrl.cu_ctl (Ctrl.cu_drive s) = CtlFree1)
    by (rewrite cu_ctl_drive; exact Hctl).
  unfold step, Core.step, Ctrl.cu_step. cbv zeta.
  rewrite Hctl_drive, HdoneD. cbn.
  unfold rep_inv_phase, Core.rep_inv_phase. cbn.
  split; [exact Hwf|].
  exists tg, frst0, alloc0, n.
  split; [exact Hproto|]. split; [exact Halloc|]. split; [exact Hfrst0|].
  split; [exact Hq0|].
  split; [cbn; exact Hmem|].
  split; [cbn; exact Halive|].
  split; [exact Htgdis|].
  split; [cbn; exact Hliveblock|].
  split; [exact Hsub|].
  split; [unfold Core.stored_sub; cbn [Ctrl.cu_stor]; exact Hsq|].
  split; [cbn; exact Hsq0|].
  exact Hdisj0.
Qed.

Lemma free2_entry_drive (s : t) (N : Net ctx.A) :
  rep_inv_phase s N ->
  Ctrl.cu_ctl s = CtlFree2 ->
  Ctrl.ctl_free2_done (Ctrl.cu_drive s) = true ->
  rep_inv_phase (step s) N.
Proof.
  intros Hinv Hctl HdoneD.
  pose proof (free2_stay s N Hinv Hctl) as HinvD.
  unfold rep_inv_phase, Core.rep_inv_phase in HinvD.
  rewrite (cu_ctl_drive s) in HinvD. cbn in HinvD.
  destruct HinvD as [Hwf Hrest]. rewrite Hctl in Hrest. cbn in Hrest.
  destruct Hrest as [tg Hrest]. destruct Hrest as [frst0 Hrest]. destruct Hrest as [alloc0 Hrest].
  destruct Hrest as [n Hrest]. destruct Hrest as [Hproto Hrest]. destruct Hrest as [Halloc Hrest].
  destruct Hrest as [Hfrst0 Hrest]. destruct Hrest as [Hq0 Hrest]. destruct Hrest as [Hmem Hrest].
  destruct Hrest as [Halive Hrest]. destruct Hrest as [Htgdis Hrest]. destruct Hrest as [Hliveblock Hrest].
  destruct Hrest as [Hsub Hrest]. destruct Hrest as [Hsq Hrest]. destruct Hrest as [Hsq0 Hdisj0].
  destruct (Core.free_traj frst0 alloc0 n) as [frst live] eqn:Etraj.
  assert (Hfreed_n : snd (fst (fst (Core.free_traj frst0 alloc0 n))) = Freed).
  { rewrite Etraj. unfold Ctrl.ctl_free2_done, Ctrl.free_aux in HdoneD.
    rewrite Hproto in HdoneD. cbn in HdoneD.
    destruct frst as [[ph rq] snap]; destruct rq as [t | t |]; cbn in HdoneD;
    try discriminate HdoneD; reflexivity. }
  assert (Haq_drive : Core.alloc_quiescent (Ctrl.cu_alloc (Ctrl.cu_drive s))).
  { rewrite Halloc. rewrite <- Etraj.
    eapply free_traj_quiescent_of_freed;
      [exists tg; exact Hfrst0 | exact Hq0 | exact Hfreed_n]. }
  assert (Hctl_drive : Ctrl.cu_ctl (Ctrl.cu_drive s) = CtlFree2)
    by (rewrite cu_ctl_drive; exact Hctl).
  unfold step, Core.step, Ctrl.cu_step. cbv zeta.
  rewrite Hctl_drive, HdoneD. cbn.
  unfold rep_inv_phase, Core.rep_inv_phase. cbn.
  split; [exact Hwf|].
  exists (Ctrl.cu_stor (Ctrl.cu_drive s)).
  split; [unfold Ctrl.init_save_proto, Ctrl.save_pair; cbn; reflexivity|].
  split; [reflexivity|].
  split; [exact Hsq0|].
  split; [exact Haq_drive|].
  split; [cbn; exact Hmem|].
  split; [cbn; exact Halive|].
  split; [exact Htgdis|].
  split; [cbn; exact Hliveblock|].
  split.
  { unfold Core.stored_sub. cbn [Ctrl.cu_stor]. exact Hsq. }
  destruct Hdisj0 as [[Npre [a1 [a2 [r [bases [alpha [HNpre [Hla1 [Hbd _]]]]]]]]] | [Npre [HNpre [_ Hnone]]]].
  - left. exists Npre, a1, a2, r, bases, alpha.
    split; [exact HNpre|]. split; [exact Hla1|]. exact Hbd.
  - right. exists Npre. split; [exact HNpre|]. exact Hnone.
Qed.

  (** **inv_preservation (invariant preservation).** The representation
      invariant [rep_inv] (= [rep_inv_phase]) is preserved by every [step]:
      from a state [s] representing [N], the next state [step s] represents
      some net [N']. Dispatches on the driven controller phase
      ([cu_ctl (cu_drive s)]): the done branches use the drive-done entry
      lemmas ([get_entry_drive], [prepare_entry], [alloc_entry_drive],
      [reduce_entry_drive], [apply_entry_drive], [free1_entry_drive],
      [free2_entry_drive], [save_advance]); the not-done branches rewrite
      [step] to [cu_drive s] via the [step_*_eval] laws and use the stay
      lemmas ([get_stay], ..., [apply_stay]). The [CtlIdle] branch uses
      [idle_entry] when a reducible pair is present, else [cu_drive s = s]. *)
  Lemma inv_preservation (s : t) (N : Net ctx.A) :
    rep_inv s N -> exists (N' : Net ctx.A), rep_inv (step s) N'.
  Proof.
    intros Href.
    unfold rep_inv, Core.rep_inv in Href |- *.
    destruct (Ctrl.cu_ctl (Ctrl.cu_drive s)) eqn:HctlD.
    - (* CtlIdle *)
      assert (Hctl : Ctrl.cu_ctl s = CtlIdle) by (rewrite <- cu_ctl_drive; exact HctlD).
      assert (Hdrive : Ctrl.cu_drive s = s)
        by (unfold Ctrl.cu_drive; rewrite Hctl; destruct (Ctrl.cu_proto s); reflexivity).
      destruct (Ctrl.ctl_has_reducible_pair (Ctrl.cu_drive s)) eqn:Hpair.
      + rewrite Hdrive in Hpair. exists N. exact (idle_entry s N Href Hctl Hpair).
      + pose proof (step_idle_eval s HctlD) as Hstep. rewrite Hstep, Hpair, Hdrive.
        exists N. exact Href.
    - (* CtlGet *)
      assert (Hctl : Ctrl.cu_ctl s = CtlGet) by (rewrite <- cu_ctl_drive; exact HctlD).
      destruct (Ctrl.ctl_get_done (Ctrl.cu_drive s)) eqn:Hdone.
      + exists N. exact (get_entry_drive s N Href Hctl Hdone).
      + pose proof (step_get_eval s HctlD) as Hstep. rewrite Hstep, Hdone.
        exists N. exact (get_stay s N Href Hctl).
    - (* CtlPrepare *)
      assert (Hctl : Ctrl.cu_ctl s = CtlPrepare) by (rewrite <- cu_ctl_drive; exact HctlD).
      destruct (Ctrl.ctl_prepare_done (Ctrl.cu_drive s)) eqn:Hdone.
      + exists N. exact (prepare_entry s N Href Hctl Hdone).
      + pose proof (step_prepare_eval s HctlD) as Hstep. rewrite Hstep, Hdone.
        exists N. exact (prepare_stay s N Href Hctl).
    - (* CtlAlloc *)
      assert (Hctl : Ctrl.cu_ctl s = CtlAlloc) by (rewrite <- cu_ctl_drive; exact HctlD).
      destruct (Ctrl.ctl_alloc_done (Ctrl.cu_drive s)) eqn:Hdone.
      + exists N. exact (alloc_entry_drive s N Href Hctl Hdone).
      + pose proof (Core.step_alloc_eval s HctlD) as Hstep.
        change (step s) with (Core.step s). rewrite Hstep, Hdone.
        exists N. exact (alloc_stay s N Href Hctl).
    - (* CtlReduce *)
      assert (Hctl : Ctrl.cu_ctl s = CtlReduce) by (rewrite <- cu_ctl_drive; exact HctlD).
      destruct (Ctrl.ctl_reduce_done (Ctrl.cu_drive s)) eqn:Hdone.
      + destruct (reduce_entry_drive s N Href Hctl Hdone) as [N' HN']. exists N'. exact HN'.
      + pose proof (step_reduce_eval s HctlD) as Hstep. rewrite Hstep, Hdone.
        exists N. exact (reduce_stay s N Href Hctl).
    - (* CtlApply *)
      assert (Hctl : Ctrl.cu_ctl s = CtlApply) by (rewrite <- cu_ctl_drive; exact HctlD).
      destruct (Ctrl.ctl_apply_done (Ctrl.cu_drive s)) eqn:Hdone.
      + destruct (apply_entry_drive s N Href Hctl Hdone) as [N' HN']. exists N'. exact HN'.
      + pose proof (step_apply_eval s HctlD) as Hstep. rewrite Hstep, Hdone.
        exists N. exact (apply_stay s N Href Hctl).
    - (* CtlFree1 *)
      assert (Hctl : Ctrl.cu_ctl s = CtlFree1) by (rewrite <- cu_ctl_drive; exact HctlD).
      destruct (Ctrl.ctl_free1_done (Ctrl.cu_drive s)) eqn:Hdone.
      + exists N. exact (free1_entry_drive s N Href Hctl Hdone).
      + pose proof (Core.step_free1_eval s HctlD) as Hstep. change (step s) with (Core.step s).
        rewrite Hstep, Hdone.
        exists N. exact (free1_stay s N Href Hctl).
    - (* CtlFree2 *)
      assert (Hctl : Ctrl.cu_ctl s = CtlFree2) by (rewrite <- cu_ctl_drive; exact HctlD).
      destruct (Ctrl.ctl_free2_done (Ctrl.cu_drive s)) eqn:Hdone.
      + exists N. exact (free2_entry_drive s N Href Hctl Hdone).
      + pose proof (Core.step_free2_eval s HctlD) as Hstep. change (step s) with (Core.step s).
        rewrite Hstep, Hdone.
        exists N. exact (free2_stay s N Href Hctl).
    - (* CtlSave *)
      assert (Hctl : Ctrl.cu_ctl s = CtlSave) by (rewrite <- cu_ctl_drive; exact HctlD).
      exists N. exact (save_advance s N Href Hctl).
  Qed.

  (** **inv_preservation_sig (the [Ltl.Always] corollary).** The [Ltl.Always]
      (safety) form of [inv_preservation] over the composite trace
      [Core.cu_sig s]: if [s] represents [N], then at every cycle [k] the
      state [Core.cu_sig s k] (= [iter step k s]) represents some net [N'].
      Induction on [k], bridging [iter step (S k) s] to [step (iter step k s)]
      via [iter_comm]. *)
  Lemma inv_preservation_sig (s : t) (N : Net ctx.A) :
    rep_inv s N ->
    Ltl.Always (fun k => exists (N' : Net ctx.A), rep_inv (Core.cu_sig s k) N').
  Proof.
    intros Href k. induction k as [| k IHk].
    - cbn [Core.cu_sig Ltl.trace_of_step iter]. exists N. exact Href.
    - destruct IHk as [N' HN'].
      destruct (inv_preservation (iter Core.step k s) N' HN') as [N'' HN''].
      exists N''.
      unfold Core.cu_sig, Ltl.trace_of_step. cbn [iter].
      rewrite (iter_comm _ Core.step k s). exact HN''.
  Qed.

  (** [apply_none_no_rule]: a [CtlApply] state whose reducer result is
      [None] fired a pair with no rule. The strengthened [CtlApply]
      [None] disjunct recovers the fired pair; [reduce_complete] +
      [corr_reduce_done] then exclude a rule for its labels. *)
  Lemma apply_none_no_rule (s : t) (N : Net ctx.A) :
    rep_inv_phase s N ->
    Ctrl.cu_ctl s = CtlApply ->
    Reducer.result (Ctrl.cu_red s) = None ->
    exists (a1 a2 : nat) (alpha beta : ctx.A),
      agent_label ctx.A N a1 = Some alpha /\
      agent_label ctx.A N a2 = Some beta /\
      is_active_pair ctx.A (sys_arity reducer_cfg.S) N a1 a2 /\
      sys_rules reducer_cfg.S alpha beta = None.
  Proof.
    intros Hinv Hctl Hnone.
    unfold rep_inv_phase, Core.rep_inv_phase in Hinv.
    rewrite Hctl in Hinv. cbn in Hinv.
    destruct Hinv as [Hwf [d [wr0 [st0 [k [Hproc [Hmem [Halive [Hblocks [Hliveblock [Hsub [Hsq [Haq Hwit]]]]]]]]]]]]].
    destruct Hwit as [Hwit | [pa1 [pa2 [bases [kred [p [Hrediter [Hdone [Hnone' [Hd [HoutL [Hfp Hpend]]]]]]]]]]]].
    - destruct Hwit as [rr [a1 [a2 [r [bases [pa1 [pa2 [alpha [beta [Hres _]]]]]]]]]]. rewrite Hres in Hnone. discriminate Hnone.
    - unfold Core.pending_splice_wr in Hpend.
      destruct Hpend as [a1 [a2 [alpha [beta [Hp [Hla1 [Hla2 [Hpin1 [Hpin2 Hap]]]]]]]]].
      exists a1, a2, alpha, beta.
      split; [exact Hla1|]. split; [exact Hla2|]. split; [exact Hap|].
      destruct (sys_rules reducer_cfg.S alpha beta) as [r |] eqn:Hr.
      + exfalso.
        assert (Hrule_pa : sys_rules reducer_cfg.S (pa_label pa1) (pa_label pa2) = Some r)
          by (rewrite Hpin1, Hpin2; exact Hr).
        destruct (Reducer.reduce_complete pa1 pa2 bases r Hrule_pa) as [res Hres].
        rewrite Hrediter in Hdone.
        pose proof (Reducer.corr_reduce_done pa1 pa2 bases kred Hdone) as Hcorr.
        rewrite <- Hrediter in Hcorr. rewrite Hcorr, Hres in Hnone. discriminate Hnone.
      + reflexivity.
  Qed.

  (** [splice_at_step]: a [splice_at] net is a [Step.step] successor. *)
  Lemma splice_at_step (N N' : Net ctx.A) (a b : nat) (r : Rule ctx.A) (bases : list nat)
      (alpha beta : ctx.A) :
    well_formed ctx.A (sys_arity reducer_cfg.S) N ->
    is_active_pair ctx.A (sys_arity reducer_cfg.S) N a b ->
    agent_label ctx.A N a = Some alpha ->
    agent_label ctx.A N b = Some beta ->
    sys_rules reducer_cfg.S alpha beta = Some r ->
    ru_lhs r = (alpha, beta) ->
    NoDup bases ->
    (forall b0, In b0 bases -> ~ has_agent ctx.A N b0) ->
    length bases = length (nt_agents (ru_rhs r)) ->
    N' = splice_at ctx.A (sys_arity reducer_cfg.S) N a b r bases ->
    Step.step ctx.A reducer_cfg.S N N'.
  Proof.
    intros Hwf Hap Hla Hlb Hr Hlhs Hnd Hdisj Hlen HN'.
    subst N'.
    refine (Step.step_intro ctx.A reducer_cfg.S N
              (splice_at ctx.A (sys_arity reducer_cfg.S) N a b r bases)
              a b alpha beta r Hwf Hap Hla Hlb Hr Hlhs _).
    apply (splice_at_iso ctx.A (sys_arity reducer_cfg.S) N a b r bases Hnd Hdisj Hlen).
    apply (wf_ids (sys_valid_wf ctx.A reducer_cfg.S alpha beta r Hr)).
  Qed.

  Lemma free1_next_phase (s : t) :
    Ctrl.cu_ctl s = CtlFree1 ->
    Ctrl.ctl_free1_done (Ctrl.cu_drive s) = true ->
    Ctrl.cu_ctl (step s) = CtlFree2.
  Proof.
    intros Hctl Hdone.
    assert (Hdc : Ctrl.cu_ctl (Ctrl.cu_drive s) = CtlFree1)
      by (rewrite cu_ctl_drive; exact Hctl).
    pose proof (Core.step_free1_eval s Hdc) as Hstep.
    change (step s) with (Core.step s). rewrite Hstep, Hdone. reflexivity.
  Qed.

  Lemma free1_stay_phase (s : t) :
    Ctrl.cu_ctl s = CtlFree1 ->
    Ctrl.ctl_free1_done (Ctrl.cu_drive s) = false ->
    Ctrl.cu_ctl (step s) = CtlFree1.
  Proof.
    intros Hctl Hdone.
    assert (Hdc : Ctrl.cu_ctl (Ctrl.cu_drive s) = CtlFree1)
      by (rewrite cu_ctl_drive; exact Hctl).
    pose proof (Core.step_free1_eval s Hdc) as Hstep.
    change (step s) with (Core.step s). rewrite Hstep, Hdone. exact Hdc.
  Qed.

  Lemma free2_next_phase (s : t) :
    Ctrl.cu_ctl s = CtlFree2 ->
    Ctrl.ctl_free2_done (Ctrl.cu_drive s) = true ->
    Ctrl.cu_ctl (step s) = CtlSave.
  Proof.
    intros Hctl Hdone.
    assert (Hdc : Ctrl.cu_ctl (Ctrl.cu_drive s) = CtlFree2)
      by (rewrite cu_ctl_drive; exact Hctl).
    pose proof (Core.step_free2_eval s Hdc) as Hstep.
    change (step s) with (Core.step s). rewrite Hstep, Hdone. reflexivity.
  Qed.

  Lemma free2_stay_phase (s : t) :
    Ctrl.cu_ctl s = CtlFree2 ->
    Ctrl.ctl_free2_done (Ctrl.cu_drive s) = false ->
    Ctrl.cu_ctl (step s) = CtlFree2.
  Proof.
    intros Hctl Hdone.
    assert (Hdc : Ctrl.cu_ctl (Ctrl.cu_drive s) = CtlFree2)
      by (rewrite cu_ctl_drive; exact Hctl).
    pose proof (Core.step_free2_eval s Hdc) as Hstep.
    change (step s) with (Core.step s). rewrite Hstep, Hdone. exact Hdc.
  Qed.

  Lemma save_next_phase (s : t) :
    Ctrl.cu_ctl s = CtlSave -> Ctrl.cu_ctl (step s) = CtlIdle.
  Proof.
    intros Hctl.
    assert (Hdc : Ctrl.cu_ctl (Ctrl.cu_drive s) = CtlSave)
      by (rewrite cu_ctl_drive; exact Hctl).
    pose proof (step_save_eval s Hdc) as Hstep. rewrite Hstep. reflexivity.
  Qed.

  (** [is_free_step_none]: an allocator step with both ports idle preserves
      [is_free] of every cell (the [k = 0] instance of
      [Alloc.is_free_step_inflight]). *)
  Lemma is_free_step_none (a : Alloc.t) (x : nat) :
    Alloc.is_free (Alloc.step a None None) x = Alloc.is_free a x.
  Proof.
    pose proof (Alloc.is_free_step_inflight a None None 0 x I I) as H.
    cbn in H. exact H.
  Qed.

  (** [ack_step_is_free]: one allocator step presenting a free request
      [(b, n)] whose ack is already given at the current state leaves every
      cell of the freed range free. The ack pins (via [Alloc.corr_free]) a
      later cycle whose state is the pure-core [Alloc.free]; the free-port
      stability law [Alloc.free_state_stable_after_handling] then makes the
      post-handling state a fixed point of the held request, and a second
      [Alloc.corr_free] at the fixed point pins it to [Alloc.free] of
      itself, so [Alloc.free_makes_free] applies. *)
  Lemma ack_step_is_free (a : Alloc.t) (b n i : nat) :
    Alloc.free_out a None (Some (b, n)) = true ->
    b <= i -> i < b + n ->
    Alloc.is_free (Alloc.step a None (Some (b, n))) i = true.
  Proof.
    intros Ha Hb Hlt.
    assert (Hstab : forall m, (1 <= m)%nat ->
      iter (fun s' => Alloc.step s' None (Some (b, n))) m a =
      iter (fun s' => Alloc.step s' None (Some (b, n))) 1 a).
    { intros m Hm.
      pose proof (Alloc.free_state_stable_after_handling a b n 0 m
                    ltac:(lia)) as H.
      cbn [iter] in H. rewrite Ha in H. exact H. }
    assert (Hfree_u : Alloc.free (iter (fun s' => Alloc.step s' None (Some (b, n))) 1 a) b n
                       = iter (fun s' => Alloc.step s' None (Some (b, n))) 1 a).
    { destruct (Alloc.corr_free
                  (iter (fun s' => Alloc.step s' None (Some (b, n))) 1 a) b n)
        as [k1 [_ [_ Hst1]]].
      rewrite <- (LamaGraph.Arch.Util.iter_add Alloc.t
                    (fun s' => Alloc.step s' None (Some (b, n))) 1 k1 a) in Hst1.
      rewrite Hstab in Hst1 by lia.
      symmetry. exact Hst1. }
    assert (Hfi : Alloc.is_free
                    (iter (fun s' => Alloc.step s' None (Some (b, n))) 1 a) i = true).
    { rewrite <- Hfree_u. apply (Alloc.free_makes_free _ b n i Hb Hlt). }
    cbn [iter] in Hfi. exact Hfi.
  Qed.

  (** [free_traj_is_free_done_freed]: along a [free_traj] from a
      [FreePending tg] entry with [0 < snd tg], the allocator cell
      [fst tg] is free whenever
      the protocol is in [Done] (the ack was just given on the preceding
      step), whenever the aux is [Freed] (the second ack has been
      consumed), and at a [CheckReady] state with aux [FreePending2 tg]
      (the first ack has been consumed). The three forms are proved
      together by induction: [Request]/[Wait] steps into [Done] use
      [ack_step_is_free]; [Done] steps consume with a [None] response, so
      [is_free] is carried by [is_free_step_none]. *)
  Lemma free_traj_is_free_done_freed (frst0 : Ctrl.PF.state) (alloc0 : Alloc.t)
      (tg : nat * nat) :
    frst0 = (CheckReady, FreePending tg, alloc0) ->
    (0 < snd tg)%nat ->
    forall n,
      (fst (fst (fst (Core.free_traj frst0 alloc0 n))) = Done ->
       Alloc.is_free (snd (Core.free_traj frst0 alloc0 n)) (fst tg) = true) /\
      (snd (fst (fst (Core.free_traj frst0 alloc0 n))) = Freed ->
       Alloc.is_free (snd (Core.free_traj frst0 alloc0 n)) (fst tg) = true) /\
      (fst (fst (fst (Core.free_traj frst0 alloc0 n))) = CheckReady /\
       snd (fst (fst (Core.free_traj frst0 alloc0 n))) = FreePending2 tg ->
       Alloc.is_free (snd (Core.free_traj frst0 alloc0 n)) (fst tg) = true).
  Proof.
    intros Hfrst0 Hpos n. induction n as [| n IH].
    - cbn [Core.free_traj]. rewrite Hfrst0. cbn.
      repeat split; intros H; try discriminate.
      destruct H as [H1 H2]. discriminate H2.
    - destruct (Core.free_traj frst0 alloc0 n) as [[ [ph aux] snap] live] eqn:Etraj.
      destruct tg as [b sz].
      assert (Hsz : (0 < sz)%nat) by exact Hpos.
      assert (Haux : aux = FreePending (b, sz) \/ aux = FreePending2 (b, sz) \/ aux = Freed).
      { pose proof (free_traj_aux_tg frst0 alloc0 (b, sz) n Hfrst0
                      (ph, aux, snap) live Etraj) as H. exact H. }
      destruct IH as [IHdone [IHfreed IHpend2]].
      cbn in IHdone, IHfreed, IHpend2.
      cbn [Core.free_traj]. rewrite Etraj.
      repeat (rewrite let_pair_eq).
      destruct ph as [| | |]; destruct aux as [t | t |];
        destruct Haux as [Haux | [Haux | Haux]]; try discriminate Haux;
        try (injection Haux as Ht; subst t).
      all: cbn [Ctrl.PF.pstep Ctrl.PF.Rq.step Ctrl.PF.Rq.req
                Ctrl.PF.Rq.consume fst snd].
      all: destruct (Ctrl.PF.Rp.in_flight live) eqn:Hinf.
      all: destruct (Ctrl.PF.Rp.out live (Some (b, sz))) as [u |] eqn:HoutS.
      all: destruct (Ctrl.PF.Rp.out live None) as [u2 |] eqn:HoutN.
      all: cbn.
      all: unfold Ctrl.PF.Rq.step.
      all: unfold Ctrl.PF.Rq.consume.
      all: repeat split; intros H; try discriminate H.
      all: try (destruct H as [H1 H2]); try discriminate H;
        try discriminate H1; try discriminate H2.
      all: first
        [ change (Ctrl.PF.Rp.step live (Some (b, sz)))
            with (Alloc.step live None (Some (b, sz)));
          apply (ack_step_is_free live b sz b);
          [ assert (Hfo : Alloc.free_out live None (Some (b, sz)) = true)
              by (unfold Ctrl.PF.Rp.out in HoutS;
                  destruct (Alloc.free_out live None (Some (b, sz))) eqn:He;
                  [reflexivity | discriminate HoutS]);
            exact Hfo | lia | lia ]
        | change (Ctrl.PF.Rp.step live None)
            with (Alloc.step live None None);
          rewrite is_free_step_none;
          first [ apply IHdone; reflexivity
                | apply IHfreed; reflexivity
                | apply IHpend2; split; reflexivity ] ].
  Qed.

  (** [pf_aux] / [pf_is_pending2] / [pf_is_freed]: the free protocol's
      requester auxiliary state and its boolean progress predicates, over
      the local [Core.free_traj] (the [Infra] aliases are separate
      instantiations, not convertible). *)
  Definition pf_aux (frst : Ctrl.PF.state) : Ctrl.PF.Rq.t := snd (fst frst).
  Definition pf_is_pending2 (frst : Ctrl.PF.state) : bool :=
    1 <=? Ctrl.PF.Rq.progress (pf_aux frst).
  Definition pf_is_freed (frst : Ctrl.PF.state) : bool :=
    2 <=? Ctrl.PF.Rq.progress (pf_aux frst).

  (** [free_drive_traj]: one [cu_drive] step in [CtlFree1] / [CtlFree2]
      advances the free trajectory by one index, for both the protocol
      state and the allocator state. *)
  Lemma free_drive_traj (s : t) (tg : nat * nat) (frst0 : Ctrl.PF.state)
      (alloc0 : Alloc.t) (m : nat) :
    (Ctrl.cu_ctl s = CtlFree1 \/ Ctrl.cu_ctl s = CtlFree2) ->
    Ctrl.cu_proto s = Ctrl.PLFree (fst (Core.free_traj frst0 alloc0 m)) ->
    Ctrl.cu_alloc s = snd (Core.free_traj frst0 alloc0 m) ->
    Ctrl.cu_proto (Ctrl.cu_drive s)
      = Ctrl.PLFree (fst (Core.free_traj frst0 alloc0 (S m))) /\
    Ctrl.cu_alloc (Ctrl.cu_drive s)
      = snd (Core.free_traj frst0 alloc0 (S m)).
  Proof.
    intros [Hctl | Hctl] Hproto Halloc.
    - destruct (Core.free_traj frst0 alloc0 m) as [frst live] eqn:Etraj.
      unfold Ctrl.cu_drive; rewrite Hctl, Hproto;
      cbn [fst snd]. cbn [fst snd] in Halloc. rewrite Halloc.
      cbn [Core.free_traj]. rewrite Etraj. repeat (rewrite let_pair_eq).
      cbn [Ctrl.cu_proto Ctrl.cu_alloc Ctrl.PF.Rp.step fst snd].
      split; reflexivity.
    - destruct (Core.free_traj frst0 alloc0 m) as [frst live] eqn:Etraj.
      unfold Ctrl.cu_drive; rewrite Hctl, Hproto;
      cbn [fst snd]. cbn [fst snd] in Halloc. rewrite Halloc.
      cbn [Core.free_traj]. rewrite Etraj. repeat (rewrite let_pair_eq).
      cbn [Ctrl.cu_proto Ctrl.cu_alloc Ctrl.PF.Rp.step fst snd].
      split; reflexivity.
  Qed.

  (** [pf_is_pending2_mono_traj]: the [FreePending2]/[Freed] progress is
      monotone along [free_traj]. *)
  Lemma pf_is_pending2_mono_traj (frst0 : Ctrl.PF.state) (alloc0 : Alloc.t)
      (m : nat) :
    pf_is_pending2 (fst (Core.free_traj frst0 alloc0 m)) = true ->
    pf_is_pending2 (fst (Core.free_traj frst0 alloc0 (S m))) = true.
  Proof.
    intros Hpend.
    destruct (Core.free_traj frst0 alloc0 m) as [[ [ph rq] snap] live] eqn:Etraj.
    unfold pf_is_pending2, pf_aux in Hpend. cbn in Hpend.
    destruct rq as [[b sz] | [b sz] | ]; cbn in Hpend; try discriminate Hpend.
    all: destruct ph as [| | |].
    all: cbn [Core.free_traj]. all: rewrite Etraj. all: repeat (rewrite let_pair_eq).
    all: unfold pf_is_pending2, pf_aux.
    all: cbn [Ctrl.PF.pstep Ctrl.PF.Rq.step Ctrl.PF.Rq.req Ctrl.PF.Rq.consume
              fst snd Ctrl.PF.Rq.progress].
    all: destruct (Ctrl.PF.Rp.in_flight live).
    all: try (destruct (Ctrl.PF.Rp.out live (Some (b, sz))) as [u |]).
    all: destruct (Ctrl.PF.Rp.out live None) as [u2 |].
    all: cbn. all: reflexivity.
  Qed.

  (** [pf_is_freed_aux]: [pf_is_freed] on a trajectory state means the aux
      is [Freed]. *)
  Lemma pf_is_freed_aux (frst0 : Ctrl.PF.state) (alloc0 : Alloc.t)
      (tg : nat * nat) (m : nat) :
    frst0 = (CheckReady, FreePending tg, alloc0) ->
    pf_is_freed (fst (Core.free_traj frst0 alloc0 m)) = true ->
    snd (fst (fst (Core.free_traj frst0 alloc0 m))) = Freed.
  Proof.
    intros _ Hfreed.
    destruct (Core.free_traj frst0 alloc0 m) as [[ [ph rq] snap] live] eqn:Etraj.
    unfold pf_is_freed, pf_aux in Hfreed.
    cbn [fst snd] in Hfreed. destruct rq as [t | t |];
      cbn [Ctrl.PF.Rq.progress] in Hfreed; try discriminate Hfreed; reflexivity.
  Qed.

  (** [completed_reduction_noop_no_rule]: a completed reduction from an
      [CtlIdle] state representing [N] cannot end representing [N] again,
      when every active pair of [N] has a rule. The induction on the step
      count carries a pre/post invariant: pre-apply states represent [N]
      (and are still in [Idle]/[Get]/[Prepare]/[Alloc]/[Reduce]/[Apply]);
      at the first [CtlApply]-done step either a rule fires (post: the
      free trajectory for the first fired agent [a] is tracked, and once
      the aux is [Freed] the cell [a] is free in [cu_alloc], carried
      through [Save]/[Idle]) or no rule fires ([apply_none_no_rule] +
      the rule-existence premise). At the [CtlIdle] endpoint the
      [alloc_live] conjunct of [rep_inv_phase s' N] then contradicts the
      carried [is_free] flag. *)
  Lemma completed_reduction_noop_no_rule (s s' : t) (N : Net ctx.A) :
    rep_inv_phase s N ->
    Ctrl.cu_ctl s = CtlIdle ->
    completed_reduction s s' ->
    (forall a b, is_active_pair ctx.A (sys_arity reducer_cfg.S) N a b ->
       exists (r : Rule ctx.A) (alpha beta : ctx.A),
         agent_label ctx.A N a = Some alpha /\
         agent_label ctx.A N b = Some beta /\
         sys_rules reducer_cfg.S alpha beta = Some r) ->
    rep_inv_phase s' N -> False.
  Proof.
    intros Hinv Hidle [n [Hn [Hs' [HIdle' [Hne Hfirst]]]]] HC2 Hrep'.
    subst s'. change (iter Core.step n s) with (iter step n s).
    assert (Hinv_all : forall k, (k <= n)%nat ->
      (rep_inv_phase (iter step k s) N /\
       (Ctrl.cu_ctl (iter step k s) = CtlIdle -> iter step k s = s) /\
       (Ctrl.cu_ctl (iter step k s) = CtlIdle \/
        Ctrl.cu_ctl (iter step k s) = CtlGet \/
        Ctrl.cu_ctl (iter step k s) = CtlPrepare \/
        Ctrl.cu_ctl (iter step k s) = CtlAlloc \/
        Ctrl.cu_ctl (iter step k s) = CtlReduce \/
        Ctrl.cu_ctl (iter step k s) = CtlApply)) \/
      ((0 < k)%nat /\ exists (N' : Net ctx.A) (a : nat) (alpha : ctx.A),
         rep_inv_phase (iter step k s) N' /\ In (a, alpha) (nt_agents N) /\
         ((exists (tg : nat * nat) (frst0 : Ctrl.PF.state) (alloc0 : Alloc.t)
             (m : nat),
             Ctrl.cu_ctl (iter step k s) = CtlFree1 /\
             frst0 = (CheckReady, FreePending tg, alloc0) /\
             tg = (a, Core.agent_block_size alpha) /\
             Ctrl.cu_proto (iter step k s)
               = Ctrl.PLFree (fst (Core.free_traj frst0 alloc0 m)) /\
             Ctrl.cu_alloc (iter step k s)
               = snd (Core.free_traj frst0 alloc0 m) /\
             pf_is_pending2 (fst (Core.free_traj frst0 alloc0 m)) = false)
          \/ (exists (tg : nat * nat) (frst0 : Ctrl.PF.state) (alloc0 : Alloc.t)
                (m : nat),
              Ctrl.cu_ctl (iter step k s) = CtlFree2 /\
              frst0 = (CheckReady, FreePending tg, alloc0) /\
              tg = (a, Core.agent_block_size alpha) /\
              Ctrl.cu_proto (iter step k s)
                = Ctrl.PLFree (fst (Core.free_traj frst0 alloc0 m)) /\
              Ctrl.cu_alloc (iter step k s)
                = snd (Core.free_traj frst0 alloc0 m) /\
              pf_is_pending2 (fst (Core.free_traj frst0 alloc0 m)) = true)
          \/ (Ctrl.cu_ctl (iter step k s) = CtlSave /\
              Alloc.is_free (Ctrl.cu_alloc (iter step k s)) a = true)
          \/ (Ctrl.cu_ctl (iter step k s) = CtlIdle /\
              Alloc.is_free (Ctrl.cu_alloc (iter step k s)) a = true)))).
    { induction k as [| k IHk]; intros Hk.
      - left. cbn [iter]. split.
        + exact Hinv.
        + split.
          * intros _. reflexivity.
          * left. exact Hidle.
      - assert (Hk_le : (k <= n)%nat) by lia.
        assert (Hiter : iter step (S k) s = step (iter step k s))
          by (rewrite (LamaGraph.Arch.Util.iter_S t step k s),
                      (LamaGraph.Arch.Util.iter_comm t step k s); reflexivity).
        rewrite Hiter.
        destruct (IHk Hk_le) as [[Hpre [HpreIdle HprePhase]] |
          [Hkpos [N' [a [alpha [Hrep [Hin Hflag]]]]]]].
        + (* pre-switch *)
          destruct (Ctrl.cu_ctl (Ctrl.cu_drive (iter step k s))) eqn:HctlD.
          * assert (Hctl : Ctrl.cu_ctl (iter step k s) = CtlIdle)
              by (rewrite <- cu_ctl_drive; exact HctlD).
            assert (Hdrive : Ctrl.cu_drive (iter step k s) = iter step k s)
              by (unfold Ctrl.cu_drive; rewrite Hctl; destruct (Ctrl.cu_proto _);
                  reflexivity).
            destruct (Ctrl.ctl_has_reducible_pair (Ctrl.cu_drive (iter step k s)))
              eqn:Hpair.
            -- left. assert (Hpair' : Ctrl.ctl_has_reducible_pair (iter step k s) = true)
                 by (rewrite <- Hdrive; exact Hpair).
               split.
               { exact (idle_entry _ _ Hpre Hctl Hpair'). }
               split.
               { intros HIdle. pose proof (step_idle_eval _ HctlD) as Hstep.
                 rewrite Hstep, Hpair in HIdle. cbn [Ctrl.cu_ctl] in HIdle.
                 discriminate HIdle. }
               right. left. pose proof (step_idle_eval _ HctlD) as Hstep.
               rewrite Hstep, Hpair. reflexivity.
            -- left. pose proof (step_idle_eval _ HctlD) as Hstep.
               split.
               { rewrite Hstep, Hpair, Hdrive. exact Hpre. }
               split.
               { intros _. rewrite Hstep, Hpair, Hdrive. apply HpreIdle. exact Hctl. }
               left. rewrite Hstep, Hpair, Hdrive. exact Hctl.
          * assert (Hctl : Ctrl.cu_ctl (iter step k s) = CtlGet)
              by (rewrite <- cu_ctl_drive; exact HctlD).
            destruct (Ctrl.ctl_get_done (Ctrl.cu_drive (iter step k s))) eqn:Hdone.
            -- left. pose proof (step_get_eval _ HctlD) as Hstep.
               split.
               { exact (get_entry_drive _ _ Hpre Hctl Hdone). }
               split.
               { intros HIdle. rewrite Hstep, Hdone in HIdle. 
                 discriminate HIdle. }
               right. right. left. rewrite Hstep, Hdone. reflexivity.
            -- left. pose proof (step_get_eval _ HctlD) as Hstep.
               split.
               { rewrite Hstep, Hdone. exact (get_stay _ _ Hpre Hctl). }
               split.
               { intros HIdle. rewrite Hstep, Hdone in HIdle.
                 rewrite cu_ctl_drive, Hctl in HIdle. discriminate HIdle. }
               right. left. rewrite Hstep, Hdone. rewrite cu_ctl_drive. exact Hctl.
          * assert (Hctl : Ctrl.cu_ctl (iter step k s) = CtlPrepare)
              by (rewrite <- cu_ctl_drive; exact HctlD).
            destruct (Ctrl.ctl_prepare_done (Ctrl.cu_drive (iter step k s))) eqn:Hdone.
            -- left. pose proof (step_prepare_eval _ HctlD) as Hstep.
               split.
               { exact (prepare_entry _ _ Hpre Hctl Hdone). }
               split.
               { intros HIdle. rewrite Hstep, Hdone in HIdle. 
                 discriminate HIdle. }
               right. right. right. left. rewrite Hstep, Hdone. reflexivity.
            -- left. pose proof (step_prepare_eval _ HctlD) as Hstep.
               split.
               { rewrite Hstep, Hdone. exact (prepare_stay _ _ Hpre Hctl). }
               split.
               { intros HIdle. rewrite Hstep, Hdone in HIdle.
                 rewrite cu_ctl_drive, Hctl in HIdle. discriminate HIdle. }
               right. right. left. rewrite Hstep, Hdone. rewrite cu_ctl_drive. exact Hctl.
          * assert (Hctl : Ctrl.cu_ctl (iter step k s) = CtlAlloc)
              by (rewrite <- cu_ctl_drive; exact HctlD).
            destruct (Ctrl.ctl_alloc_done (Ctrl.cu_drive (iter step k s))) eqn:Hdone.
            -- left. pose proof (Core.step_alloc_eval _ HctlD) as Hstep.
               split.
               { exact (alloc_entry_drive _ _ Hpre Hctl Hdone). }
               split.
               { intros HIdle.
                 change (step (iter step k s)) with (Core.step (iter step k s)) in HIdle.
                 rewrite Hstep, Hdone in HIdle. discriminate HIdle. }
               right. right. right. right. left.
               change (step (iter step k s)) with (Core.step (iter step k s)).
               rewrite Hstep, Hdone. reflexivity.
            -- left. pose proof (Core.step_alloc_eval _ HctlD) as Hstep.
               split.
               { change (step (iter step k s)) with (Core.step (iter step k s)).
                 rewrite Hstep, Hdone. exact (alloc_stay _ _ Hpre Hctl). }
               split.
               { intros HIdle. assert (HIdle2 : Ctrl.cu_ctl (Core.step (iter step k s)) = CtlIdle) by exact HIdle.
                 rewrite Hstep, Hdone in HIdle2. rewrite cu_ctl_drive, Hctl in HIdle2.
                 discriminate HIdle2. }
               right. right. right. left.
               change (step (iter step k s)) with (Core.step (iter step k s)).
               rewrite Hstep, Hdone. rewrite cu_ctl_drive. exact Hctl.
          * assert (Hctl : Ctrl.cu_ctl (iter step k s) = CtlReduce)
              by (rewrite <- cu_ctl_drive; exact HctlD).
            destruct (Ctrl.ctl_reduce_done (Ctrl.cu_drive (iter step k s))) eqn:Hdone.
            -- left. pose proof (step_reduce_eval _ HctlD) as Hstep.
               split.
               { exact (reduce_entry_drive_same _ _ Hpre Hctl Hdone). }
               split.
               { intros HIdle. rewrite Hstep, Hdone in HIdle. 
                 discriminate HIdle. }
               right. right. right. right. right. rewrite Hstep, Hdone. reflexivity.
            -- left. pose proof (step_reduce_eval _ HctlD) as Hstep.
               split.
               { rewrite Hstep, Hdone. exact (reduce_stay _ _ Hpre Hctl). }
               split.
               { intros HIdle. rewrite Hstep, Hdone in HIdle.
                 rewrite cu_ctl_drive, Hctl in HIdle. discriminate HIdle. }
               right. right. right. right. left. rewrite Hstep, Hdone.
               rewrite cu_ctl_drive. exact Hctl.
          * assert (Hctl : Ctrl.cu_ctl (iter step k s) = CtlApply)
              by (rewrite <- cu_ctl_drive; exact HctlD).
            destruct (Ctrl.ctl_apply_done (Ctrl.cu_drive (iter step k s))) eqn:Hdone.
            -- destruct (apply_entry_witnessed_drive _ _ Hpre Hctl Hdone)
                 as [[Nw [a0 [b0 [r0 [bases0 [alpha0 [beta0 [Hrep0 _]]]]]]]] |
                    [HnoneD _]].
               ++ (* rule fires: post-switch Free1, m = 0 *)
                  pose proof (apply_stay (iter step k s) N Hpre Hctl) as HinvD.
                   pose proof HinvD as HinvD_copy.
                  unfold rep_inv_phase, Core.rep_inv_phase in HinvD.
                  rewrite (cu_ctl_drive (iter step k s)) in HinvD. cbn in HinvD.
                  destruct HinvD as [Hwf Hrest]. rewrite Hctl in Hrest. cbn in Hrest.
                   destruct Hrest as [d Hrest]. destruct Hrest as [wr0 Hrest]. destruct Hrest as [st0 Hrest]. destruct Hrest as [kred Hrest].
                   destruct Hrest as [Hproc Hrest]. destruct Hrest as [Hmem Hrest]. destruct Hrest as [Halive Hrest].
                   destruct Hrest as [Hblocks Hrest]. destruct Hrest as [Hliveblock Hrest]. destruct Hrest as [Hsub Hrest].
                   destruct Hrest as [Hsq Hrest]. destruct Hrest as [Haq Hwit].
                  destruct Hwit as [Hwit | Hwit].
                   ** destruct Hwit as [rr [a1 [a2 [r [bases [pa1 [pa2 [alpha [beta [Hres [Hd [Hred [Hrule [Hla1 [Hla2 [Hpin1 [Hpin2 [Hap [Hexcl [HoutL [Hgfinal Hfp]]]]]]]]]]]]]]]]]]]]].
                     assert (Htg : Ctrl.free_target (Ctrl.cu_drive (iter step k s))
                                   = (a1, Core.agent_block_size alpha)).
                     { unfold Ctrl.free_target. rewrite Hres, HoutL, Hfp.
                       cbn [fst snd]. unfold Core.agent_block_size. rewrite Hpin1.
                       reflexivity. }
                     assert (Ha1_in : In (a1, alpha) (nt_agents N))
                       by (apply (agent_label_Some_In ctx.A N a1 alpha Hla1)).
                     right. split; [lia |].
                     exists (splice_at ctx.A (sys_arity reducer_cfg.S) N a0 b0 r0 bases0), a1, alpha.
                     split; [exact Hrep0 |]. split; [exact Ha1_in |].
                     left. exists (Ctrl.free_target (Ctrl.cu_drive (iter step k s))),
                            (Ctrl.init_free_proto (Ctrl.cu_drive (iter step k s))),
                            (Ctrl.cu_alloc (Ctrl.cu_drive (iter step k s))), 0.
                     pose proof (step_apply_eval _ HctlD) as Hstep.
                     split.
                     { rewrite Hstep, Hdone. reflexivity. }
                     split.
                     { unfold Ctrl.init_free_proto. reflexivity. }
                     split; [exact Htg |].
                     split.
                     { rewrite Hstep, Hdone. cbn [Ctrl.cu_proto Core.free_traj fst].
                       reflexivity. }
                     split.
                     { rewrite Hstep, Hdone. cbn [Ctrl.cu_alloc Core.free_traj snd].
                       reflexivity. }
                     unfold pf_is_pending2, pf_aux, Ctrl.init_free_proto.
                     cbn [Core.free_traj fst snd Ctrl.PF.Rq.progress]. reflexivity.
                   ** destruct Hwit as [pa1 [pa2 [bases [k0 [p [Hrediter [Hdone' [Hnone' [Hd [HoutL [Hfp Hpend]]]]]]]]]]].
                     assert (Hnone : Reducer.result (Ctrl.cu_red (Ctrl.cu_drive (iter step k s)))
                                      = None)
                       by exact Hnone'.
                     exfalso.
                     pose proof (apply_none_no_rule (Ctrl.cu_drive (iter step k s)) N
                                   HinvD_copy HctlD Hnone)
                       as [a1 [a2 [alpha' [beta' [Hla1 [Hla2 [Hap Hsys]]]]]]].
                     pose proof (HC2 a1 a2 Hap) as [r [alpha'' [beta'' [Hl1 [Hl2 Hsys2]]]]].
                     assert (Hae : alpha' = alpha'').
                     { congruence. }
                     assert (Hbe : beta' = beta'').
                     { congruence. }
                     rewrite Hae, Hbe in Hsys. rewrite Hsys2 in Hsys. discriminate Hsys.
               ++ exfalso.
                  pose proof (apply_none_no_rule (Ctrl.cu_drive (iter step k s)) N
                                (apply_stay _ _ Hpre Hctl) HctlD HnoneD)
                    as [a1 [a2 [alpha' [beta' [Hla1 [Hla2 [Hap Hsys]]]]]]].
                  pose proof (HC2 a1 a2 Hap) as [r [alpha'' [beta'' [Hl1 [Hl2 Hsys2]]]]].
                  assert (Hae : alpha' = alpha'').
                  { congruence. }
                  assert (Hbe : beta' = beta'').
                  { congruence. }
                  rewrite Hae, Hbe in Hsys. rewrite Hsys2 in Hsys. discriminate Hsys.
            -- left. pose proof (step_apply_eval _ HctlD) as Hstep.
               split.
               { rewrite Hstep, Hdone. exact (apply_stay _ _ Hpre Hctl). }
               split.
               { intros HIdle. rewrite Hstep, Hdone in HIdle.
                 rewrite cu_ctl_drive, Hctl in HIdle. discriminate HIdle. }
               right. right. right. right. right. rewrite Hstep, Hdone.
               rewrite cu_ctl_drive. exact Hctl.
          * assert (Hctl : Ctrl.cu_ctl (iter step k s) = CtlFree1)
              by (rewrite <- cu_ctl_drive; exact HctlD).
            exfalso. destruct HprePhase as [Hph | [Hph | [Hph | [Hph | [Hph | Hph]]]]];
              rewrite Hctl in Hph; discriminate Hph.
          * assert (Hctl : Ctrl.cu_ctl (iter step k s) = CtlFree2)
              by (rewrite <- cu_ctl_drive; exact HctlD).
            exfalso. destruct HprePhase as [Hph | [Hph | [Hph | [Hph | [Hph | Hph]]]]];
              rewrite Hctl in Hph; discriminate Hph.
          * assert (Hctl : Ctrl.cu_ctl (iter step k s) = CtlSave)
              by (rewrite <- cu_ctl_drive; exact HctlD).
            exfalso. destruct HprePhase as [Hph | [Hph | [Hph | [Hph | [Hph | Hph]]]]];
              rewrite Hctl in Hph; discriminate Hph.
        + (* post-switch *)
          destruct Hflag as [Hflag | [Hflag | [Hflag | Hflag]]].
          * destruct Hflag as [tg [frst0 [alloc0 [m [Hctl [Hfrst0 [Htg [Hproto [Halloc Hpend]]]]]]]]].
            assert (HctlD : Ctrl.cu_ctl (Ctrl.cu_drive (iter step k s)) = CtlFree1)
              by (rewrite cu_ctl_drive; exact Hctl).
            destruct (Ctrl.ctl_free1_done (Ctrl.cu_drive (iter step k s))) eqn:Hdone.
            -- right. split; [lia |]. exists N', a, alpha. split.
               { exact (free1_entry_drive _ _ Hrep Hctl Hdone). }
               split; [exact Hin |]. right. left.
               exists tg, frst0, alloc0, (S m).
               pose proof (free_drive_traj _ tg frst0 alloc0 m (or_introl Hctl) Hproto Halloc)
                 as [Hdp Hda].
               pose proof (Core.step_free1_eval _ HctlD) as Hstep.
               split.
               { change (step (iter step k s)) with (Core.step (iter step k s)). rewrite Hstep, Hdone. reflexivity. }
               split; [exact Hfrst0 |]. split; [exact Htg |].
               split.
               { change (step (iter step k s)) with (Core.step (iter step k s)). rewrite Hstep, Hdone. cbn [Ctrl.cu_proto]. exact Hdp. }
               split.
               { change (step (iter step k s)) with (Core.step (iter step k s)). rewrite Hstep, Hdone. cbn [Ctrl.cu_alloc]. exact Hda. }
               unfold Ctrl.ctl_free1_done, Ctrl.free_aux in Hdone.
               rewrite Hdp in Hdone. cbn [Ctrl.free_aux fst snd] in Hdone.
               unfold pf_is_pending2, pf_aux. cbn [fst snd]. exact Hdone.
            -- right. split; [lia |]. exists N', a, alpha. split.
               { pose proof (Core.step_free1_eval _ HctlD) as Hstep.
                 change (step (iter step k s)) with (Core.step (iter step k s)). rewrite Hstep, Hdone. exact (free1_stay _ _ Hrep Hctl). }
               split; [exact Hin |]. left.
               exists tg, frst0, alloc0, (S m).
               pose proof (free_drive_traj _ tg frst0 alloc0 m (or_introl Hctl) Hproto Halloc)
                 as [Hdp Hda].
               pose proof (Core.step_free1_eval _ HctlD) as Hstep.
               split.
               { change (step (iter step k s)) with (Core.step (iter step k s)). rewrite Hstep, Hdone. rewrite cu_ctl_drive. exact Hctl. }
               split; [exact Hfrst0 |]. split; [exact Htg |].
               split.
               { change (step (iter step k s)) with (Core.step (iter step k s)). rewrite Hstep, Hdone. exact Hdp. }
               split.
               { change (step (iter step k s)) with (Core.step (iter step k s)). rewrite Hstep, Hdone. exact Hda. }
               unfold Ctrl.ctl_free1_done, Ctrl.free_aux in Hdone.
               rewrite Hdp in Hdone. cbn [Ctrl.free_aux fst snd] in Hdone.
               unfold pf_is_pending2, pf_aux. cbn [fst snd]. exact Hdone.
          * destruct Hflag as [tg [frst0 [alloc0 [m [Hctl [Hfrst0 [Htg [Hproto [Halloc Hpend]]]]]]]]].
            assert (HctlD : Ctrl.cu_ctl (Ctrl.cu_drive (iter step k s)) = CtlFree2)
              by (rewrite cu_ctl_drive; exact Hctl).
            destruct (Ctrl.ctl_free2_done (Ctrl.cu_drive (iter step k s))) eqn:Hdone.
            -- right. split; [lia |]. exists N', a, alpha. split.
               { exact (free2_entry_drive _ _ Hrep Hctl Hdone). }
               split; [exact Hin |]. right. right. left.
               split.
               { pose proof (Core.step_free2_eval _ HctlD) as Hstep.
                 change (step (iter step k s)) with (Core.step (iter step k s)). rewrite Hstep, Hdone. reflexivity. }
               pose proof (free_drive_traj _ tg frst0 alloc0 m (or_intror Hctl) Hproto Halloc)
                 as [Hdp Hda].
               assert (Hfreed : snd (fst (fst (Core.free_traj frst0 alloc0 (S m)))) = Freed).
               { unfold Ctrl.ctl_free2_done, Ctrl.free_aux in Hdone.
                 rewrite Hdp in Hdone. cbn [Ctrl.free_aux fst snd] in Hdone.
                 unfold pf_is_freed, pf_aux in Hdone. cbn [fst snd] in Hdone.
                 apply (pf_is_freed_aux frst0 alloc0 tg (S m) Hfrst0). exact Hdone. }
               pose proof (free_traj_is_free_done_freed frst0 alloc0 tg Hfrst0
                             ltac:(rewrite Htg; cbn [snd]; unfold Core.agent_block_size;
                                   apply (agent_size.size_positive (agent_tag.tag alpha)))
                             (S m)) as [_ [Hfreed_arm _]].
               pose proof (Hfreed_arm Hfreed) as Hfree.
               pose proof (Core.step_free2_eval _ HctlD) as Hstep.
               change (step (iter step k s)) with (Core.step (iter step k s)). rewrite Hstep, Hdone. cbn [Ctrl.cu_alloc]. rewrite Hda.
               rewrite Htg in Hfree. cbn [fst] in Hfree. exact Hfree.
            -- right. split; [lia |]. exists N', a, alpha. split.
               { pose proof (Core.step_free2_eval _ HctlD) as Hstep.
                 change (step (iter step k s)) with (Core.step (iter step k s)). rewrite Hstep, Hdone. exact (free2_stay _ _ Hrep Hctl). }
               split; [exact Hin |]. right. left.
               exists tg, frst0, alloc0, (S m).
               pose proof (free_drive_traj _ tg frst0 alloc0 m (or_intror Hctl) Hproto Halloc)
                 as [Hdp Hda].
               pose proof (Core.step_free2_eval _ HctlD) as Hstep.
               split.
               { change (step (iter step k s)) with (Core.step (iter step k s)). rewrite Hstep, Hdone. rewrite cu_ctl_drive. exact Hctl. }
               split; [exact Hfrst0 |]. split; [exact Htg |].
               split.
               { change (step (iter step k s)) with (Core.step (iter step k s)). rewrite Hstep, Hdone. exact Hdp. }
               split.
               { change (step (iter step k s)) with (Core.step (iter step k s)). rewrite Hstep, Hdone. exact Hda. }
               exact (pf_is_pending2_mono_traj frst0 alloc0 m Hpend).
          * destruct Hflag as [Hctl Hfree].
            assert (HctlD : Ctrl.cu_ctl (Ctrl.cu_drive (iter step k s)) = CtlSave)
              by (rewrite cu_ctl_drive; exact Hctl).
            right. split; [lia |]. exists N', a, alpha. split.
            { exact (save_advance _ _ Hrep Hctl). }
            split; [exact Hin |]. right. right. right.
            split.
            { pose proof (Core.step_save_eval _ HctlD) as Hstep.
              change (step (iter step k s)) with (Core.step (iter step k s)). rewrite Hstep. reflexivity. }
            assert (Hda : Ctrl.cu_alloc (Ctrl.cu_drive (iter step k s))
                          = Ctrl.cu_alloc (iter step k s)).
            { unfold Ctrl.cu_drive. rewrite Hctl. destruct (Ctrl.cu_proto _); try reflexivity.
            destruct (Ctrl.PS.pstep _ _) as [? ?]; reflexivity. }
            pose proof (Core.step_save_eval _ HctlD) as Hstep.
            change (step (iter step k s)) with (Core.step (iter step k s)). rewrite Hstep. cbn [Ctrl.cu_alloc]. rewrite Hda. exact Hfree.
          * destruct Hflag as [Hid _]. exfalso. apply (Hfirst k); [lia | exact Hid].
    }
    pose proof (Hinv_all n (le_n n)) as [Hpre | [Hkpos [N' [a [alpha [Hrep [Hin Hflag]]]]]]].
    - destruct Hpre as [Hrep [HpreIdle HprePhase]].
      pose proof (HpreIdle HIdle') as Hid. apply Hne. symmetry. exact Hid.
    - destruct Hflag as [Hflag | [Hflag | [Hflag | Hflag]]].
      + destruct Hflag as [tg [frst0 [alloc0 [m [Hctl _]]]]].
        assert (Hid : Ctrl.cu_ctl (iter step n s) = CtlIdle) by exact HIdle'.
        rewrite Hid in Hctl. discriminate Hctl.
      + destruct Hflag as [tg [frst0 [alloc0 [m [Hctl _]]]]].
        assert (Hid : Ctrl.cu_ctl (iter step n s) = CtlIdle) by exact HIdle'.
        rewrite Hid in Hctl. discriminate Hctl.
      + destruct Hflag as [Hctl Hfree].
        assert (Hid : Ctrl.cu_ctl (iter step n s) = CtlIdle) by exact HIdle'.
        rewrite Hid in Hctl. discriminate Hctl.
      + destruct Hflag as [Hctl Hfree].
        unfold rep_inv_phase, Core.rep_inv_phase in Hrep'.
        rewrite HIdle' in Hrep'. cbn in Hrep'.
        destruct Hrep' as [Hwf [_ [_ [_ [_ [Halive _]]]]]].
        pose proof (Halive a alpha Hin) as Hlive.
        assert (Hfree2 : Alloc.is_free (Core.Ctrl.cu_alloc (iter Core.step n s)) a = true)
          by exact Hfree.
        rewrite Hlive in Hfree2. discriminate Hfree2.
  Qed.
  (** [completed_reduction_pipeline]: a completed reduction from an
      [CtlIdle] state either fires no rule (the endpoint still represents
      the original net) or fires exactly one rule: the endpoint
      represents [splice_at ... N a b r bases] for a rule of the pair
      [(a, b)] of [N], with the splice facts of [apply_entry_witnessed].
      The induction on the number of steps carries a pre/post invariant:
      pre-switch states represent [N]; post-switch states represent the
      splice and are in [CtlFree1]/[CtlFree2]/[CtlSave]/[CtlIdle] (the
      only phases reachable after [CtlApply]), so a second switch cannot
      occur. *)
  Lemma completed_reduction_pipeline (s : t) (N : Net ctx.A) :
    rep_inv_phase s N ->
    Ctrl.cu_ctl s = CtlIdle ->
    forall s', completed_reduction s s' ->
    (exists (N' : Net ctx.A) (a b : nat) (r : Rule ctx.A) (bases : list nat)
            (alpha beta : ctx.A),
       rep_inv_phase s' N' /\
       N' = splice_at ctx.A (sys_arity reducer_cfg.S) N a b r bases /\
       agent_label ctx.A N a = Some alpha /\
       agent_label ctx.A N b = Some beta /\
       is_active_pair ctx.A (sys_arity reducer_cfg.S) N a b /\
       sys_rules reducer_cfg.S alpha beta = Some r /\
       ru_lhs r = (alpha, beta) /\
       NoDup bases /\
       (forall b0, In b0 bases -> ~ has_agent ctx.A N b0) /\
       length bases = length (nt_agents (ru_rhs r))) \/
    rep_inv_phase s' N.
  Proof.
    intros Hinv Hidle s' [n [Hn [Hs' [_ [_ Hfirst]]]]].
    subst s'. change (iter Core.step n s) with (iter step n s).
    assert (Hinv_all : forall k, (k <= n)%nat ->
      rep_inv_phase (iter step k s) N \/
      (0 < k)%nat /\
      exists (N' : Net ctx.A) (a b : nat) (r : Rule ctx.A) (bases : list nat)
             (alpha beta : ctx.A),
        rep_inv_phase (iter step k s) N' /\
        N' = splice_at ctx.A (sys_arity reducer_cfg.S) N a b r bases /\
        agent_label ctx.A N a = Some alpha /\
        agent_label ctx.A N b = Some beta /\
        is_active_pair ctx.A (sys_arity reducer_cfg.S) N a b /\
        sys_rules reducer_cfg.S alpha beta = Some r /\
        ru_lhs r = (alpha, beta) /\
        NoDup bases /\
        (forall b0, In b0 bases -> ~ has_agent ctx.A N b0) /\
        length bases = length (nt_agents (ru_rhs r)) /\
        (Ctrl.cu_ctl (iter step k s) = CtlFree1 \/
         Ctrl.cu_ctl (iter step k s) = CtlFree2 \/
         Ctrl.cu_ctl (iter step k s) = CtlSave \/
         Ctrl.cu_ctl (iter step k s) = CtlIdle)).
    { induction k as [| k IHk]; intros Hk.
      - cbn [iter]. left. exact Hinv.
      - assert (Hk_le : (k <= n)%nat) by lia.
        assert (Hiter : iter step (S k) s = step (iter step k s))
          by (rewrite (LamaGraph.Arch.Util.iter_S t step k s),
                      (LamaGraph.Arch.Util.iter_comm t step k s); reflexivity).
        rewrite Hiter.
        destruct (IHk Hk_le) as [Hpre | [Hkpos [N' [a [b [r [bases [alpha [beta
          [Hrep [HN' [Hla1 [Hla2 [Hap [Hr [Hlhs [Hnd [Hdisj [Hlen Hphase]]]]]]]]]]]]]]]]]]].
        + (* pre-switch *)
          destruct (Ctrl.cu_ctl (Ctrl.cu_drive (iter step k s))) eqn:HctlD.
          * assert (Hctl : Ctrl.cu_ctl (iter step k s) = CtlIdle)
              by (rewrite <- cu_ctl_drive; exact HctlD).
            assert (Hdrive : Ctrl.cu_drive (iter step k s) = iter step k s)
              by (unfold Ctrl.cu_drive; rewrite Hctl; destruct (Ctrl.cu_proto _); reflexivity).
            destruct (Ctrl.ctl_has_reducible_pair (Ctrl.cu_drive (iter step k s))) eqn:Hpair.
            -- left. rewrite Hdrive in Hpair.
               exact (idle_entry _ _ Hpre Hctl Hpair).
            -- left. pose proof (step_idle_eval _ HctlD) as Hstep.
               rewrite Hstep, Hpair, Hdrive. exact Hpre.
          * assert (Hctl : Ctrl.cu_ctl (iter step k s) = CtlGet)
              by (rewrite <- cu_ctl_drive; exact HctlD).
            destruct (Ctrl.ctl_get_done (Ctrl.cu_drive (iter step k s))) eqn:Hdone.
            -- left. exact (get_entry_drive _ _ Hpre Hctl Hdone).
            -- left. pose proof (step_get_eval _ HctlD) as Hstep.
               rewrite Hstep, Hdone. exact (get_stay _ _ Hpre Hctl).
          * assert (Hctl : Ctrl.cu_ctl (iter step k s) = CtlPrepare)
              by (rewrite <- cu_ctl_drive; exact HctlD).
            destruct (Ctrl.ctl_prepare_done (Ctrl.cu_drive (iter step k s))) eqn:Hdone.
            -- left. exact (prepare_entry _ _ Hpre Hctl Hdone).
            -- left. pose proof (step_prepare_eval _ HctlD) as Hstep.
               rewrite Hstep, Hdone. exact (prepare_stay _ _ Hpre Hctl).
          * assert (Hctl : Ctrl.cu_ctl (iter step k s) = CtlAlloc)
              by (rewrite <- cu_ctl_drive; exact HctlD).
            destruct (Ctrl.ctl_alloc_done (Ctrl.cu_drive (iter step k s))) eqn:Hdone.
            -- left. exact (alloc_entry_drive _ _ Hpre Hctl Hdone).
            -- left. pose proof (Core.step_alloc_eval _ HctlD) as Hstep.
               change (step (iter step k s)) with (Core.step (iter step k s)).
               rewrite Hstep, Hdone. exact (alloc_stay _ _ Hpre Hctl).
          * assert (Hctl : Ctrl.cu_ctl (iter step k s) = CtlReduce)
              by (rewrite <- cu_ctl_drive; exact HctlD).
            destruct (Ctrl.ctl_reduce_done (Ctrl.cu_drive (iter step k s))) eqn:Hdone.
            -- left. exact (reduce_entry_drive_same _ _ Hpre Hctl Hdone).
            -- left. pose proof (step_reduce_eval _ HctlD) as Hstep.
               rewrite Hstep, Hdone. exact (reduce_stay _ _ Hpre Hctl).
          * assert (Hctl : Ctrl.cu_ctl (iter step k s) = CtlApply)
              by (rewrite <- cu_ctl_drive; exact HctlD).
            destruct (Ctrl.ctl_apply_done (Ctrl.cu_drive (iter step k s))) eqn:Hdone.
            -- destruct (apply_entry_witnessed_drive _ _ Hpre Hctl Hdone) as [Hw | [_ Hrep0]].
               ++ destruct Hw as [Nw [a0 [b0 [r0 [bases0 [alpha0 [beta0
                    [Hrep0 [Hla1' [Hla2' [Hap' [Hr' [Hlhs' [Hnd' [Hdisj' Hlen']]]]]]]]]]]]]]].
                  right. split; [lia|].
                  exists (splice_at ctx.A (sys_arity reducer_cfg.S) N a0 b0 r0 bases0),
                         a0, b0, r0, bases0, alpha0, beta0.
                  split; [exact Hrep0|]. split; [reflexivity|].
                  split; [exact Hla1'|]. split; [exact Hla2'|].
                  split; [exact Hap'|]. split; [exact Hr'|].
                  split; [exact Hlhs'|]. split; [exact Hnd'|].
                  split; [exact Hdisj'|]. split; [exact Hlen'|].
                  left. pose proof (step_apply_eval _ HctlD) as Hstep. rewrite Hstep, Hdone. reflexivity.
               ++ left. exact Hrep0.
            -- left. pose proof (step_apply_eval _ HctlD) as Hstep.
               rewrite Hstep, Hdone. exact (apply_stay _ _ Hpre Hctl).
          * assert (Hctl : Ctrl.cu_ctl (iter step k s) = CtlFree1)
              by (rewrite <- cu_ctl_drive; exact HctlD).
            destruct (Ctrl.ctl_free1_done (Ctrl.cu_drive (iter step k s))) eqn:Hdone.
            -- left. exact (free1_entry_drive _ _ Hpre Hctl Hdone).
            -- left. pose proof (Core.step_free1_eval _ HctlD) as Hstep.
               change (step (iter step k s)) with (Core.step (iter step k s)).
               rewrite Hstep, Hdone. exact (free1_stay _ _ Hpre Hctl).
          * assert (Hctl : Ctrl.cu_ctl (iter step k s) = CtlFree2)
              by (rewrite <- cu_ctl_drive; exact HctlD).
            destruct (Ctrl.ctl_free2_done (Ctrl.cu_drive (iter step k s))) eqn:Hdone.
            -- left. exact (free2_entry_drive _ _ Hpre Hctl Hdone).
            -- left. pose proof (Core.step_free2_eval _ HctlD) as Hstep.
               change (step (iter step k s)) with (Core.step (iter step k s)).
               rewrite Hstep, Hdone. exact (free2_stay _ _ Hpre Hctl).
          * assert (Hctl : Ctrl.cu_ctl (iter step k s) = CtlSave)
              by (rewrite <- cu_ctl_drive; exact HctlD).
            left. exact (save_advance _ _ Hpre Hctl).
        + (* post-switch *)
          destruct Hphase as [Hphase | [Hphase | [Hphase | Hphase]]].
          * destruct (Ctrl.ctl_free1_done (Ctrl.cu_drive (iter step k s))) eqn:Hdone.
            -- right. split; [lia|].
               exists N', a, b, r, bases, alpha, beta.
               split; [exact (free1_entry_drive _ _ Hrep Hphase Hdone)|].
               split; [exact HN'|]. split; [exact Hla1|]. split; [exact Hla2|].
               split; [exact Hap|]. split; [exact Hr|]. split; [exact Hlhs|].
               split; [exact Hnd|]. split; [exact Hdisj|]. split; [exact Hlen|].
               right. left. exact (free1_next_phase _ Hphase Hdone).
            -- right. split; [lia|].
               exists N', a, b, r, bases, alpha, beta.
               split.
               { assert (Hdc : Ctrl.cu_ctl (Ctrl.cu_drive (iter step k s)) = CtlFree1)
                   by (rewrite cu_ctl_drive; exact Hphase).
                 pose proof (Core.step_free1_eval _ Hdc) as Hstep.
                 change (step (iter step k s)) with (Core.step (iter step k s)).
                 rewrite Hstep, Hdone. exact (free1_stay _ _ Hrep Hphase). }
               split; [exact HN'|]. split; [exact Hla1|]. split; [exact Hla2|].
               split; [exact Hap|]. split; [exact Hr|]. split; [exact Hlhs|].
               split; [exact Hnd|]. split; [exact Hdisj|]. split; [exact Hlen|].
               left. exact (free1_stay_phase _ Hphase Hdone).
          * destruct (Ctrl.ctl_free2_done (Ctrl.cu_drive (iter step k s))) eqn:Hdone.
            -- right. split; [lia|].
               exists N', a, b, r, bases, alpha, beta.
               split; [exact (free2_entry_drive _ _ Hrep Hphase Hdone)|].
               split; [exact HN'|]. split; [exact Hla1|]. split; [exact Hla2|].
               split; [exact Hap|]. split; [exact Hr|]. split; [exact Hlhs|].
               split; [exact Hnd|]. split; [exact Hdisj|]. split; [exact Hlen|].
               right. right. left. exact (free2_next_phase _ Hphase Hdone).
            -- right. split; [lia|].
               exists N', a, b, r, bases, alpha, beta.
               split.
               { assert (Hdc : Ctrl.cu_ctl (Ctrl.cu_drive (iter step k s)) = CtlFree2)
                   by (rewrite cu_ctl_drive; exact Hphase).
                 pose proof (Core.step_free2_eval _ Hdc) as Hstep.
                 change (step (iter step k s)) with (Core.step (iter step k s)).
                 rewrite Hstep, Hdone. exact (free2_stay _ _ Hrep Hphase). }
               split; [exact HN'|]. split; [exact Hla1|]. split; [exact Hla2|].
               split; [exact Hap|]. split; [exact Hr|]. split; [exact Hlhs|].
               split; [exact Hnd|]. split; [exact Hdisj|]. split; [exact Hlen|].
               right. left. exact (free2_stay_phase _ Hphase Hdone).
          * right. split; [lia|].
            exists N', a, b, r, bases, alpha, beta.
            split; [exact (save_advance _ _ Hrep Hphase)|].
            split; [exact HN'|]. split; [exact Hla1|]. split; [exact Hla2|].
            split; [exact Hap|]. split; [exact Hr|]. split; [exact Hlhs|].
            split; [exact Hnd|]. split; [exact Hdisj|]. split; [exact Hlen|].
            right. right. right. exact (save_next_phase _ Hphase).
          * exfalso. apply (Hfirst k); [lia | exact Hphase].
    }
    pose proof (Hinv_all n (le_n n)) as [Hrep | [_ [N' [a [b [r [bases [alpha [beta
      [Hrep [HN' [Hla1 [Hla2 [Hap [Hr [Hlhs [Hnd [Hdisj [Hlen _]]]]]]]]]]]]]]]]]]].
    - right. exact Hrep.
    - left. exists N', a, b, r, bases, alpha, beta.
      split; [exact Hrep|]. split; [exact HN'|]. split; [exact Hla1|].
      split; [exact Hla2|]. split; [exact Hap|]. split; [exact Hr|].
      split; [exact Hlhs|]. split; [exact Hnd|]. split; [exact Hdisj|].
      exact Hlen.
  Qed.

End MakeInfraBridge.
