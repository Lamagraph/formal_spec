(**
 * InfraBridge — the BRIDGE-concern sub-functor of the Organization phase
 * (issue #92).
 *
 * Extracted from [Infra] (which is rewritten as a thin composition in S18):
 * concern **C6 (bridges)** — the per-phase bridge lemmas ([Core.joint_wiring_alloc],
 * [free1_bridge], [free2_bridge], [save_bridge]) and the endpoint lemmas
 * ([alloc1_endpoint_alloc_state], [alloc2_entry_oom_guard]) — and concern
 * **C7 (inv_preservation + prepare/reduce/apply bridges)** — the
 * representation-invariant preservation lemma ([inv_preservation]) and the
 * Prepare / Reduce / Apply phase bridges ([step_prepare_eval] /
 * [prepare_bridge_aux] / [prepare_bridge], [step_reduce_eval] /
 * [reduce_bridge_aux] / [reduce_bridge], [step_apply_eval] /
 * [apply_bridge_aux] / [apply_bridge]).
 *
 * **Why a separate module.** [MakeInfraBridge] re-establishes the *identical*
 * local aliases from its *own* [Core.MakeCore] instantiation, so the C7
 * lemmas move here **verbatim** (their statements and proof bodies are
 * unchanged): the aliases are definitionally equal to [Infra]'s (same
 * [MakeCore] functor, same parameters). It is a self-contained functor over
 * the part Sigs (the same parameters as [MakeInfra]) and depends on [Core]
 * and, for the cross-concern references below, on [InfraFree] /
 * [InfraAlloc] / [InfraSave] — nodes in the Organization-phase dependency
 * graph.
 *
 * **Cross-concern dependencies.** The C6 bridge lemmas reference the C2–C5
 * protocol trajectories and their laws: [free_traj] (C3, [IF]), [alloc_traj]
 * / [pa_aux] (C4, [IA]), and [save_traj] (C5, [IS]), plus the C4 shape lemma
 * ([traj_alloc_shape], [IA]) and the C5 in-flight lemma
 * ([in_flight_open_until_handling], [IS]). Those are re-established here by
 * instantiating [MakeInfraFree] / [MakeInfraAlloc] / [MakeInfraSave] as the
 * [IF] / [IA] / [IS] modules, and the references are qualified accordingly
 * (a mechanical reference qualification — the proof content is unchanged).
 * The C5 [step_*_eval] lemmas ([step_alloc_eval] / [step_free1_eval] /
 * [step_free2_eval]) are re-proven **locally** over the trajectory's
 * sub-functor ([IA] / [IF]): the [IS] copies are over [IS.t], which is not
 * convertible to [IA.t] / [IF.t] (non-convertible module projections), so the
 * bridges need the [cu_step] branch over their own sub-functor's projections.
 * Each is a mechanical re-proof of the C5 lemma (the proof content is
 * unchanged).
 *
 * **Non-convertible module projections.** Because [IF] / [IA] / [IS] are
 * *separate* [Core.MakeCore] instantiations, their [*.Ctrl.*] / [*.t] /
 * [*.step] projections are **not convertible** to this module's local
 * [Ctrl.*] / [t] / [step] (two module-functor applications of
 * [Core.MakeCore] yield non-convertible module projections). So a C6 bridge
 * that references a sub-functor's trajectory is stated and proved entirely
 * over that sub-functor's projections (e.g. [Core.joint_wiring_alloc] over [IA.*],
 * [free1_bridge] / [free2_bridge] over [IF.*], [save_bridge] over [IS.*]) —
 * a mechanical module-qualifier change (the tactics are unchanged), not a
 * proof-content edit. The C7 lemmas are self-contained (local aliases + the
 * part Sigs + C7-local names only) and keep the local [Ctrl.*] unqualified.
 * **S18's thin composition must wire these [InfraBridge] ← [InfraFree] /
 * [InfraAlloc] / [InfraSave] edges.**
 *
 * **Temporary duplication.** This subtask is *additive*: the C6/C7 content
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
Require Import ChannelSig.
Require Import ComputeUnit.
Require Import LamaGraph.INet.Net.
Require Import LamaGraph.INet.Agent.
Require Import ComputeUnitProto.
Require Import Core.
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


   (** [IF] is the FREE/PF sub-functor ([MakeInfraFree]) instantiated over the
       *same* parameters, re-establishing the C3 free-protocol trajectory
       ([free_traj]) and its laws. The [free1_bridge] / [free2_bridge] lemmas
       reference those C3 definitions, qualified [IF.] (a mechanical reference
       qualification — see the module header). *)
   Module IF := MakeInfraFree clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
     ap_mem_cfg ApMem Stor
     loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr Processor
     agent_size agent_tag Core.

   (** [IA] is the ALLOC/PA sub-functor ([MakeInfraAlloc]) instantiated over
       the *same* parameters, re-establishing the C4 alloc-protocol trajectory
       ([alloc_traj]) and its laws. The [Core.joint_wiring_alloc] /
       [alloc1_endpoint_alloc_state] / [alloc2_entry_oom_guard] lemmas
       reference those C4 definitions, qualified [IA.] (a mechanical reference
       qualification — see the module header). *)
   Module IA := MakeInfraAlloc clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
     ap_mem_cfg ApMem Stor
     loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr Processor
     agent_size agent_tag Core.

   (** [IS] is the SAVE/PS sub-functor ([MakeInfraSave]) instantiated over the
       *same* parameters, re-establishing the C5 save-protocol trajectory
       ([save_traj]), the C5 [step_*_eval] lemmas, and the C5 shape / in-flight
       lemmas ([traj_alloc_shape], [in_flight_open_until_handling]). The
       [save_bridge] / [Core.joint_wiring_alloc] / [free1_bridge] / [free2_bridge] /
       [alloc1_endpoint_alloc_state] lemmas reference those C5 definitions,
       qualified [IS.] (a mechanical reference qualification — see the module
       header). *)
   Module IS := MakeInfraSave clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
     ap_mem_cfg ApMem Stor
     loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr Processor
     agent_size agent_tag Core.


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
            (IA.Ctrl.cu_load (IA.Ctrl.cu_drive st)) (IA.Ctrl.cu_red (IA.Ctrl.cu_drive st))
            (IA.Ctrl.cu_proc (IA.Ctrl.cu_drive st))
       else IA.Ctrl.cu_drive st.
   Proof.
     intro Hph.
     change (IA.step st) with (Core.step st).
     exact (Core.step_alloc_eval st Hph).
   Qed.


   Lemma alloc1_endpoint_alloc_state (s : IA.t) (n : nat)
       (ast0' : IA.Ctrl.PA.state) :
     IA.well_configured s ->
     IA.Ctrl.cu_ctl s = CtlAlloc ->
     IA.Ctrl.cu_proto s = IA.Ctrl.PLAlloc (IA.Ctrl.init_alloc_proto s) ->
     IA.Ctrl.alloc_size s = 1 ->
     (forall k, k <= n -> IA.Ctrl.cu_ctl (iter IA.step k s) = CtlAlloc \/
                         IA.Ctrl.cu_ctl (iter IA.step k s) = CtlAlloc) ->
     (forall k, k < n -> IA.Ctrl.cu_ctl (iter IA.step k s) = CtlAlloc) ->
     IA.Ctrl.cu_ctl (iter IA.step n s) = CtlAlloc ->
     IA.Ctrl.cu_proto (iter IA.step n s) = IA.Ctrl.PLAlloc ast0' ->
     IA.pa_aux ast0' = Allocating (1, 1 :: nil) ->
     fst (fst ast0') = CheckReady ->
     (forall k, k < n ->
        IA.pa_aux (fst (IA.alloc_traj (IA.Ctrl.init_alloc_proto s) (IA.Ctrl.cu_alloc s) k))
        = Allocating (0, 1 :: 1 :: nil)) ->
     IA.Ctrl.cu_alloc (iter IA.step n s) = fst (Alloc.alloc (IA.Ctrl.cu_alloc s) 1).
   Proof.
     set (A0 := IA.Ctrl.cu_alloc s).
     set (A1 := fst (Alloc.alloc A0 1)).
     set (f := fun s' : Alloc.t => Alloc.step s' (Some 1) None).
     set (ast0 := IA.Ctrl.init_alloc_proto s).
     intros Hwc Hctl Hproto Hsz1 Hrange Hentry Hctln Hproto_n Hauxn Hphn Haux_pre.
     unfold IA.well_configured, Core.well_configured in Hwc.
     cbn in Hwc.
     rewrite Hctl in Hwc.
     cbn in Hwc.
     destruct Hwc as [Hidle [Hidle2 [Hidle_free [Hbusy [Hpd [Ha1ok [Ha2ok [Hred [Hpf1 Hpf2]]]]]]]]].
     (* ast0 = (CheckReady, Waiting1 1, A0). *)
     assert (Hast0 : ast0 = (CheckReady, Allocating (0, 1 :: 1 :: nil), A0)).
     { unfold ast0, IA.Ctrl.init_alloc_proto. cbn. repeat (rewrite Hsz1). reflexivity. }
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
     assert (Hauxn_traj : IA.pa_aux (fst (IA.alloc_traj ast0 A0 n)) = Allocating (1, 1 :: nil)).
     { rewrite Hast_n. exact Hauxn. }
     assert (Hphn_traj : fst (fst (fst (IA.alloc_traj ast0 A0 n))) = CheckReady).
     { rewrite Hast_n. exact Hphn. }
     (* Apply traj_alloc_shape. *)
     assert (Hph0 : fst (fst ast0) = CheckReady).
     { rewrite Hast0. cbn. reflexivity. }
     assert (Haux0 : IA.pa_aux ast0 = Allocating (0, 1 :: 1 :: nil)).
     { rewrite Hast0. cbn. reflexivity. }
     pose proof (IA.traj_alloc_shape ast0 A0 n
               Hph0 Haux0 Hidle Hidle_free Haux_pre Hauxn_traj Hphn_traj Ha1ok) as Hshape.
     destruct Hshape as [m [Hnm [Hshape_alloc [Hresp Hfirst]]]].
     (* The endpoint allocator is Alloc.step (iter f m A0) None None. *)
     rewrite Halloc_n.
     rewrite Hshape_alloc.
     (* The response is not observable at the quiescent entry A0 (cycle 0), so
          the first observable cycle m-1 is at least 1, i.e. m >= 2. *)
     assert (Hnoobs0 : Alloc.alloc_out A0 (Some 1) None = None).
     { exact (Alloc.quiescent_no_response A0 1 Hidle Hidle_free). }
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
     (* iter f m A0 = step (iter f (m-1) A0) (Some 1) None (m = S (m-1)). *)
     assert (Hiter_m :
              iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) m A0
              = Alloc.step
                  (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) (m - 1) A0)
                  (Some 1) None).
     {
       assert (HmS : m = S (m - 1)). { lia. }
       rewrite HmS.
       (* rewrite HmS also rewrote m inside m-1 on the RHS; fix it. *)
       assert (Hsub : S (m - 1) - 1 = m - 1). { lia. }
       rewrite Hsub.
       rewrite (iter_S Alloc.t
                  (fun s' : Alloc.t => Alloc.step s' (Some 1) None) (m - 1) A0).
       rewrite (iter_comm Alloc.t
                  (fun s' : Alloc.t => Alloc.step s' (Some 1) None) (m - 1) A0).
       reflexivity.
     }
     (* The window is open at m-1 (the first observable cycle, m-1 >= 1). *)
     assert (Hinflight_m1 : Alloc.in_flight_alloc
              (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) (m - 1) A0)
              = true).
     {
       exact (IS.in_flight_open_until_handling A0 m Hidle Hm2 Hresp Hfirst).
     }
     (* The window clears on the step m-1 -> m (3rd conjunct of
          in_flight_alloc_consistent): in-flight at m-1 + response observable
          at m-1 -> quiescent at m. *)
     assert (Hqa_m : Alloc.in_flight_alloc
              (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) m A0)
              = false).
     {
       pose proof (proj2 (proj2 (Alloc.in_flight_alloc_consistent)
                  (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) (m - 1) A0)
                  (Some 1) None)) as Hcons3.
       rewrite Hiter_m.
       apply Hcons3.
       - exact Hinflight_m1.
       - exact Hresp.
     }
     (* The free port is idle throughout the f-trajectory, so the free
          in-flight stays false (G3). *)
     assert (Hqf_all : forall j, Alloc.in_flight_free
              (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) j A0)
              = false).
     {
       intros j.
       induction j as [| j' IH].
       - cbn. exact Hidle_free.
       - cbn.
         rewrite (iter_comm Alloc.t
                    (fun s' : Alloc.t => Alloc.step s' (Some 1) None) j' A0).
         exact (Alloc.idle_free_preserves_quiescence
                  (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) j' A0)
                  (Some 1) IH).
     }
     assert (Hqf_m : Alloc.in_flight_free
              (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) m A0)
              = false).
     { exact (Hqf_all m). }
     (* corr_alloc pins the handling state to A1. *)
     pose proof (Alloc.corr_alloc A0 1) as Hcorr.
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
       assert (Hm1_A1 : iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) (m - 1) A0 = A1).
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
       { exact (proj1 (Alloc.alloc_result_quiescent A0 1)). }
       rewrite Hq_A1 in Hif_A1.
       discriminate Hif_A1.
     }
     assert (Hk_ge_m : S (m - 1) <= k).
     { lia. }
     destruct (Alloc.alloc_out
                (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) (m - 1) A0)
                (Some 1) None) as [r | ] eqn:Hdestr.
     - (* Some r: the response is observable at m-1. *)
       pose proof (Alloc.alloc_state_stable_after_handling A0 1 (m - 1) k Hk_ge_m)
          as Hstable2.
       rewrite Hdestr in Hstable2.
       simpl in Hstable2.
       (* Hstable2 : iter f k A0 = iter f (S (m-1)) A0 = iter f m A0. *)
       assert (Hm_A1 : iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) m A0 = A1).
       {
         (* Hstable2 : iter f k A0 = iter f (m-1) (f A0) (simpl iota-reduced the
              S (m-1) in the RHS). Rewrite the RHS to iter f m A0 via iter_comm
              + Hiter_m. *)
         rewrite (iter_comm Alloc.t
                    (fun s' : Alloc.t => Alloc.step s' (Some 1) None) (m - 1) A0)
           in Hstable2.
         rewrite <- Hiter_m in Hstable2.
         rewrite <- Hstable2.
         exact Hstate_k.
       }
       (* The final None-step collapses (G1): iter f m A0 is quiescent. *)
       pose proof (Alloc.idle_preserves_alloc_state
                (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) m A0)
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
   Lemma alloc2_entry_oom_guard (s : IA.t) (n : nat) (ast0' : IA.Ctrl.PA.state) :
     IA.well_configured s ->
     IA.Ctrl.cu_ctl s = CtlAlloc ->
     IA.Ctrl.cu_proto s = IA.Ctrl.PLAlloc (IA.Ctrl.init_alloc_proto s) ->
     IA.Ctrl.alloc_size s = 1 ->
     (forall k, k <= n -> IA.Ctrl.cu_ctl (iter IA.step k s) = CtlAlloc \/
                         IA.Ctrl.cu_ctl (iter IA.step k s) = CtlAlloc) ->
     (forall k, k < n -> IA.Ctrl.cu_ctl (iter IA.step k s) = CtlAlloc) ->
     IA.Ctrl.cu_ctl (iter IA.step n s) = CtlAlloc ->
     IA.Ctrl.cu_proto (iter IA.step n s) = IA.Ctrl.PLAlloc ast0' ->
     IA.pa_aux ast0' = Allocating (1, 1 :: nil) ->
     fst (fst ast0') = CheckReady ->
     (forall k, k < n ->
        IA.pa_aux (fst (IA.alloc_traj (IA.Ctrl.init_alloc_proto s) (IA.Ctrl.cu_alloc s) k))
        = Allocating (0, 1 :: 1 :: nil)) ->
     snd (Alloc.alloc (IA.Ctrl.cu_alloc (iter IA.step n s)) 1) <> Allocator.AOom.
   Proof.
     intros Hwc Hctl Hproto Hsz1 Hrange Hentry Hctl2 Hproto2 Haux Hphase Haux_pre.
     set (A0 := IA.Ctrl.cu_alloc s).
     set (A1 := fst (Alloc.alloc A0 1)).
     (* Save a copy of well_configured for the crux (destruct consumes Hwc). *)
     assert (Hwc_copy : IA.well_configured s). { exact Hwc. }
     (* Destruct well_configured (CtlAlloc) to get Ha2ok. *)
     unfold IA.well_configured, Core.well_configured in Hwc.
     cbn in Hwc.
     rewrite Hctl in Hwc.
     cbn in Hwc.
     destruct Hwc as [Hidle [Hidle2 [Hidle_free [Hsz [Hbusy [Ha1ok [Ha2ok [Hred [Hpf1 Hpf2]]]]]]]]].
     (* The crux pins the CtlAlloc entry allocator to A1. *)
     assert (Halloc_eq : IA.Ctrl.cu_alloc (iter IA.step n s) = A1).
     {
       pose proof (alloc1_endpoint_alloc_state s n ast0'
                  Hwc_copy Hctl Hproto Hsz1 Hrange Hentry Hctl2 Hproto2 Haux Hphase Haux_pre) as Hcrux.
       exact Hcrux.
     }
     rewrite Halloc_eq.
     change (snd (Alloc.alloc (fst (Alloc.alloc (IA.Ctrl.cu_alloc s) 1)) 1) <> Allocator.AOom).
     exact (Ha2ok Hproto).
   Qed.


   (** [step_free1_eval] is the [CtlFree1] branch of [Ctrl.cu_step] (the
       [step] evaluation in [CtlFree1]), restated over the [IF] sub-functor's
       projections so the [free1_bridge] proof's [rewrite]s match. The proof
       delegates to the shared-core definition ([Core.step_free1_eval], issue
       #92 S29b). (The [IF.t] / [IS.t] spellings are all definitionally the
       shared [Core.t] — issue #92 S18.) *)
   Lemma step_free1_eval (st : IF.t) :
     IF.Ctrl.cu_ctl (IF.Ctrl.cu_drive st) = CtlFree1 ->
     IF.step st =
       if IF.Ctrl.ctl_free1_done (IF.Ctrl.cu_drive st)
       then IF.Ctrl.mkCuState CtlFree2 (IF.Ctrl.cu_proto (IF.Ctrl.cu_drive st))
            (IF.Ctrl.cu_alloc (IF.Ctrl.cu_drive st)) (IF.Ctrl.cu_stor (IF.Ctrl.cu_drive st))
            (IF.Ctrl.cu_load (IF.Ctrl.cu_drive st)) (IF.Ctrl.cu_red (IF.Ctrl.cu_drive st))
            (IF.Ctrl.cu_proc (IF.Ctrl.cu_drive st))
       else IF.Ctrl.cu_drive st.
   Proof.
     intro Hph.
     change (IF.step st) with (Core.step st).
     exact (Core.step_free1_eval st Hph).
   Qed.

   (** [step_free2_eval] is the [CtlFree2] branch of [Ctrl.cu_step] (the
       [step] evaluation in [CtlFree2]), restated over the [IF] sub-functor's
       projections so the [free2_bridge] proof's [rewrite]s match. The proof
       delegates to the shared-core definition ([Core.step_free2_eval], issue
       #92 S29b). (The [IF.t] / [IS.t] spellings are all definitionally the
       shared [Core.t] — issue #92 S18.) *)
   Lemma step_free2_eval (st : IF.t) :
     IF.Ctrl.cu_ctl (IF.Ctrl.cu_drive st) = CtlFree2 ->
     IF.step st =
       if IF.Ctrl.ctl_free2_done (IF.Ctrl.cu_drive st)
       then IF.Ctrl.mkCuState CtlSave
            (IF.Ctrl.PLSave (IF.Ctrl.init_save_proto (IF.Ctrl.cu_drive st)))
            (IF.Ctrl.cu_alloc (IF.Ctrl.cu_drive st)) (IF.Ctrl.cu_stor (IF.Ctrl.cu_drive st))
            (IF.Ctrl.cu_load (IF.Ctrl.cu_drive st)) (IF.Ctrl.cu_red (IF.Ctrl.cu_drive st))
            (IF.Ctrl.cu_proc (IF.Ctrl.cu_drive st))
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

   (** [prepare_bridge_aux]: the **Prepare-phase bridge** (strengthened). While
       the controller stays in [CtlPrepare] (the [k <= n] premise) and the
       protocol-local state is [PLNone] at entry, the composite machine's
       loader part-state after [n] [step]s equals the [Loader.step] trajectory
       from the entry loader state [cu_load s], AND the protocol-local state
       remains [PLNone].
       **Why it holds.** In [CtlPrepare], [cu_drive] applies exactly one
       [Loader.step] to the loader (the other parts are carried unchanged) -
       the same recurrence [iter Loader.step] iterates. The [k <= n] premise
       ensures [cu_step] never advances out of [CtlPrepare] (so
       [cu_step s' = cu_drive s'] at every step). The [PLNone] premise is
       needed because [cu_drive] matches on the (phase, proto) pair: the
       [CtlPrepare] branch (which steps the loader) is selected only when the
       proto is [PLNone]. The strengthened [PLNone] conjunct is carried in the
       induction hypothesis so the [cu_drive] match reduces at every step.
       This is the direct-drive analogue of [get_bridge] (S5a). *)
   Lemma prepare_bridge_aux (s : t) (n : nat) :
     Ctrl.cu_ctl s = CtlPrepare ->
     Ctrl.cu_proto s = Ctrl.PLNone ->
     (forall k, k <= n -> Ctrl.cu_ctl (iter step k s) = CtlPrepare) ->
     Ctrl.cu_load (iter step n s) = iter Loader.step n (Ctrl.cu_load s) /\
     Ctrl.cu_proto (iter step n s) = Ctrl.PLNone.
   Proof.
     intros Hctl Hproto Hstay.
     induction n as [| n' IH].
     - (* n = 0: iter step 0 s = s; the part-state and proto are the entry values. *)
       cbn. split.
       + reflexivity.
       + exact Hproto.
     - (* n = S n': step the IH state. *)
       assert (Hle : n' <= S n'). { lia. }
       assert (Hstay' : forall k, k <= n' -> Ctrl.cu_ctl (iter step k s) = CtlPrepare).
       { intros k Hk.
         pose proof (Hstay k) as Hk'.
         refine (Hk' _).
         lia. }
       pose proof (IH Hstay') as HIH.
       destruct HIH as [Hload' Hproto'].
       assert (Hctl' : Ctrl.cu_ctl (iter step n' s) = CtlPrepare).
       { cbn in Hstay. exact (Hstay n' Hle). }
       (* cu_drive keeps the phase. *)
       assert (Hph : Ctrl.cu_ctl (Ctrl.cu_drive (iter step n' s)) = CtlPrepare).
       { unfold Ctrl.cu_drive.
         cbn.
         rewrite Hctl'.
         rewrite Hproto'.
         cbn.
         repeat (rewrite let_pair_eq).
         cbn.
         reflexivity. }
       (* [iter step (S n') s] = [step (iter step n' s)] (the [iter] recursion
          applies [step] to [s] FIRST, then commutes). Rewritten with
          lemmas, not [cbn]: plain [cbn] does not syntactically iota-reduce
          this nested-recursive [iter] in Rocq 9.3. *)
       rewrite (iter_S _ step n' s).
       rewrite (iter_comm _ step n' s).
       repeat (rewrite let_pair_eq).
       (* Evaluate [step (iter step n' s)] via [step_prepare_eval]. *)
       rewrite (step_prepare_eval (iter step n' s) Hph).
       destruct (Ctrl.ctl_prepare_done (Ctrl.cu_drive (iter step n' s))) eqn:Hdone.
       + (* done = true: [step] advances to [CtlAlloc], contradicting
            [Hstay (S n')] (the controller stays in [CtlPrepare] for all k <= n). *)
         exfalso.
         assert (HleS : S n' <= S n'). { lia. }
         pose proof (Hstay (S n') HleS) as HstayS.
         rewrite (iter_S _ step n' s) in HstayS.
         rewrite (iter_comm _ step n' s) in HstayS.
         assert (Hadv : Ctrl.cu_ctl (step (iter step n' s)) = CtlAlloc).
         { rewrite (step_prepare_eval (iter step n' s) Hph).
           rewrite Hdone.
           cbn.
           reflexivity. }
         rewrite Hadv in HstayS.
         discriminate HstayS.
       + (* done = false: cu_step _ = cu_drive _. *)
         cbn.
         split.
         * (* part-state: the driven loader is stepped by Loader.step. *)
           unfold Ctrl.cu_drive.
           cbn.
           rewrite Hctl'.
           rewrite Hproto'.
           cbn.
           repeat (rewrite let_pair_eq).
           cbn.
           rewrite Hload'.
           change (Loader.step (iter Loader.step n' (Ctrl.cu_load s)) = iter Loader.step n' (Loader.step (Ctrl.cu_load s))).
           rewrite <- (iter_comm _ Loader.step n' (Ctrl.cu_load s)).
           reflexivity.
         * (* proto: cu_drive keeps PLNone in the CtlPrepare branch. *)
           unfold Ctrl.cu_drive.
           cbn.
           rewrite Hctl'.
           rewrite Hproto'.
           cbn.
           repeat (rewrite let_pair_eq).
           cbn.
           reflexivity.
   Qed.

   (** [prepare_bridge]: the **Prepare-phase bridge**. While the controller
       stays in [CtlPrepare] (the [k <= n] premise) and the protocol-local
       state is [PLNone] at entry, the composite machine's loader part-state
       after [n] [step]s equals the [Loader.step] trajectory from the entry
       loader state [cu_load s]. Projected from [prepare_bridge_aux]. *)
   Lemma prepare_bridge (s : t) (n : nat) :
     Ctrl.cu_ctl s = CtlPrepare ->
     Ctrl.cu_proto s = Ctrl.PLNone ->
     (forall k, k <= n -> Ctrl.cu_ctl (iter step k s) = CtlPrepare) ->
     Ctrl.cu_load (iter step n s) = iter Loader.step n (Ctrl.cu_load s).
   Proof.
     intros Hctl Hproto Hstay.
     destruct (prepare_bridge_aux s n Hctl Hproto Hstay) as [H _].
     exact H.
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

   (** [reduce_bridge_aux]: the **Reduce-phase bridge** (strengthened). While
       the controller stays in [CtlReduce] (the [k <= n] premise) and the
       protocol-local state is [PLNone] at entry, the composite machine's
       reducer part-state after [n] [step]s equals the [Reducer.step]
       trajectory from the entry reducer state [cu_red s], AND the
       protocol-local state remains [PLNone].
       **Why it holds.** In [CtlReduce], [cu_drive] applies exactly one
       [Reducer.step] to the reducer (the other parts are carried unchanged) -
       the same recurrence [iter Reducer.step] iterates. The [k <= n] premise
       ensures [cu_step] never advances out of [CtlReduce] (so
       [cu_step s' = cu_drive s'] at every step). The [PLNone] premise is
       needed because [cu_drive] matches on the (phase, proto) pair: the
       [CtlReduce] branch (which steps the reducer) is selected only when the
       proto is [PLNone]. The strengthened [PLNone] conjunct is carried in the
       induction hypothesis so the [cu_drive] match reduces at every step.
       This is the direct-drive analogue of [get_bridge] (S5a). *)
   Lemma reduce_bridge_aux (s : t) (n : nat) :
     Ctrl.cu_ctl s = CtlReduce ->
     Ctrl.cu_proto s = Ctrl.PLNone ->
     (forall k, k <= n -> Ctrl.cu_ctl (iter step k s) = CtlReduce) ->
     Ctrl.cu_red (iter step n s) = iter Reducer.step n (Ctrl.cu_red s) /\
     Ctrl.cu_proto (iter step n s) = Ctrl.PLNone.
   Proof.
     intros Hctl Hproto Hstay.
     induction n as [| n' IH].
     - (* n = 0: iter step 0 s = s; the part-state and proto are the entry values. *)
       cbn. split.
       + reflexivity.
       + exact Hproto.
     - (* n = S n': step the IH state. *)
       assert (Hle : n' <= S n'). { lia. }
       assert (Hstay' : forall k, k <= n' -> Ctrl.cu_ctl (iter step k s) = CtlReduce).
       { intros k Hk.
         pose proof (Hstay k) as Hk'.
         refine (Hk' _).
         lia. }
       pose proof (IH Hstay') as HIH.
       destruct HIH as [Hred' Hproto'].
       assert (Hctl' : Ctrl.cu_ctl (iter step n' s) = CtlReduce).
       { cbn in Hstay. exact (Hstay n' Hle). }
       (* cu_drive keeps the phase. *)
       assert (Hph : Ctrl.cu_ctl (Ctrl.cu_drive (iter step n' s)) = CtlReduce).
       { unfold Ctrl.cu_drive.
         cbn.
         rewrite Hctl'.
         rewrite Hproto'.
         cbn.
         repeat (rewrite let_pair_eq).
         cbn.
         reflexivity. }
       rewrite (iter_S _ step n' s).
       rewrite (iter_comm _ step n' s).
       repeat (rewrite let_pair_eq).
       (* Evaluate [step (iter step n' s)] via [step_reduce_eval]. *)
       rewrite (step_reduce_eval (iter step n' s) Hph).
       destruct (Ctrl.ctl_reduce_done (Ctrl.cu_drive (iter step n' s))) eqn:Hdone.
       + (* done = true: [step] advances to [CtlApply], contradicting
            [Hstay (S n')] (the controller stays in [CtlReduce] for all k <= n). *)
         exfalso.
         assert (HleS : S n' <= S n'). { lia. }
         pose proof (Hstay (S n') HleS) as HstayS.
         rewrite (iter_S _ step n' s) in HstayS.
         rewrite (iter_comm _ step n' s) in HstayS.
         assert (Hadv : Ctrl.cu_ctl (step (iter step n' s)) = CtlApply).
         { rewrite (step_reduce_eval (iter step n' s) Hph).
           rewrite Hdone.
           cbn.
           reflexivity. }
         rewrite Hadv in HstayS.
         discriminate HstayS.
       + (* done = false: cu_step _ = cu_drive _. *)
         cbn.
         split.
         * (* part-state: the driven reducer is stepped by Reducer.step. *)
           unfold Ctrl.cu_drive.
           cbn.
           rewrite Hctl'.
           rewrite Hproto'.
           cbn.
           repeat (rewrite let_pair_eq).
           cbn.
           rewrite Hred'.
           change (Reducer.step (iter Reducer.step n' (Ctrl.cu_red s)) = iter Reducer.step n' (Reducer.step (Ctrl.cu_red s))).
           rewrite <- (iter_comm _ Reducer.step n' (Ctrl.cu_red s)).
           reflexivity.
         * (* proto: cu_drive keeps PLNone in the CtlReduce branch. *)
           unfold Ctrl.cu_drive.
           cbn.
           rewrite Hctl'.
           rewrite Hproto'.
           cbn.
           repeat (rewrite let_pair_eq).
           cbn.
           reflexivity.
   Qed.

   (** [reduce_bridge]: the **Reduce-phase bridge**. While the controller
       stays in [CtlReduce] (the [k <= n] premise) and the protocol-local
       state is [PLNone] at entry, the composite machine's reducer part-state
       after [n] [step]s equals the [Reducer.step] trajectory from the entry
       reducer state [cu_red s]. Projected from [reduce_bridge_aux]. *)
   Lemma reduce_bridge (s : t) (n : nat) :
     Ctrl.cu_ctl s = CtlReduce ->
     Ctrl.cu_proto s = Ctrl.PLNone ->
     (forall k, k <= n -> Ctrl.cu_ctl (iter step k s) = CtlReduce) ->
     Ctrl.cu_red (iter step n s) = iter Reducer.step n (Ctrl.cu_red s).
   Proof.
     intros Hctl Hproto Hstay.
     destruct (reduce_bridge_aux s n Hctl Hproto Hstay) as [H _].
     exact H.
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

   (** [apply_bridge_aux]: the **Apply-phase bridge** (strengthened). While
       the controller stays in [CtlApply] (the [k <= n] premise) and the
       protocol-local state is [PLNone] at entry, the composite machine's
       processor part-state after [n] [step]s equals the [Processor.step]
       trajectory from the entry processor state [cu_proc s], AND the
       protocol-local state remains [PLNone].
       **Why it holds.** In [CtlApply], [cu_drive] applies exactly one
       [Processor.step] to the processor (the other parts are carried
       unchanged) - the same recurrence [iter Processor.step] iterates. The
       [k <= n] premise ensures [cu_step] never advances out of [CtlApply]
       (so [cu_step s' = cu_drive s'] at every step). The [PLNone] premise is
       needed because [cu_drive] matches on the (phase, proto) pair: the
       [CtlApply] branch (which steps the processor) is selected only when the
       proto is [PLNone]. The strengthened [PLNone] conjunct is carried in the
       induction hypothesis so the [cu_drive] match reduces at every step.
       This is the direct-drive analogue of [get_bridge] (S5a). *)
   Lemma apply_bridge_aux (s : t) (n : nat) :
     Ctrl.cu_ctl s = CtlApply ->
     Ctrl.cu_proto s = Ctrl.PLNone ->
     (forall k, k <= n -> Ctrl.cu_ctl (iter step k s) = CtlApply) ->
     Ctrl.cu_proc (iter step n s) = iter Processor.step n (Ctrl.cu_proc s) /\
     Ctrl.cu_proto (iter step n s) = Ctrl.PLNone.
   Proof.
     intros Hctl Hproto Hstay.
     induction n as [| n' IH].
     - (* n = 0: iter step 0 s = s; the part-state and proto are the entry values. *)
       cbn. split.
       + reflexivity.
       + exact Hproto.
     - (* n = S n': step the IH state. *)
       assert (Hle : n' <= S n'). { lia. }
       assert (Hstay' : forall k, k <= n' -> Ctrl.cu_ctl (iter step k s) = CtlApply).
       { intros k Hk.
         pose proof (Hstay k) as Hk'.
         refine (Hk' _).
         lia. }
       pose proof (IH Hstay') as HIH.
       destruct HIH as [Hproc' Hproto'].
       assert (Hctl' : Ctrl.cu_ctl (iter step n' s) = CtlApply).
       { cbn in Hstay. exact (Hstay n' Hle). }
       (* cu_drive keeps the phase. *)
       assert (Hph : Ctrl.cu_ctl (Ctrl.cu_drive (iter step n' s)) = CtlApply).
       { unfold Ctrl.cu_drive.
         cbn.
         rewrite Hctl'.
         rewrite Hproto'.
         cbn.
         repeat (rewrite let_pair_eq).
         cbn.
         reflexivity. }
       rewrite (iter_S _ step n' s).
       rewrite (iter_comm _ step n' s).
       repeat (rewrite let_pair_eq).
       (* Evaluate [step (iter step n' s)] via [step_apply_eval]. *)
       rewrite (step_apply_eval (iter step n' s) Hph).
       destruct (Ctrl.ctl_apply_done (Ctrl.cu_drive (iter step n' s))) eqn:Hdone.
       + (* done = true: [step] advances to [CtlFree1], contradicting
            [Hstay (S n')] (the controller stays in [CtlApply] for all k <= n). *)
         exfalso.
         assert (HleS : S n' <= S n'). { lia. }
         pose proof (Hstay (S n') HleS) as HstayS.
         rewrite (iter_S _ step n' s) in HstayS.
         rewrite (iter_comm _ step n' s) in HstayS.
         assert (Hadv : Ctrl.cu_ctl (step (iter step n' s)) = CtlFree1).
         { rewrite (step_apply_eval (iter step n' s) Hph).
           rewrite Hdone.
           cbn.
           reflexivity. }
         rewrite Hadv in HstayS.
         discriminate HstayS.
       + (* done = false: cu_step _ = cu_drive _. *)
         cbn.
         split.
         * (* part-state: the driven processor is stepped by Processor.step. *)
           unfold Ctrl.cu_drive.
           cbn.
           rewrite Hctl'.
           rewrite Hproto'.
           cbn.
           repeat (rewrite let_pair_eq).
           cbn.
           rewrite Hproc'.
           change (Processor.step (iter Processor.step n' (Ctrl.cu_proc s)) = iter Processor.step n' (Processor.step (Ctrl.cu_proc s))).
           rewrite <- (iter_comm _ Processor.step n' (Ctrl.cu_proc s)).
           reflexivity.
         * (* proto: cu_drive keeps PLNone in the CtlApply branch. *)
           unfold Ctrl.cu_drive.
           cbn.
           rewrite Hctl'.
           rewrite Hproto'.
           cbn.
           repeat (rewrite let_pair_eq).
           cbn.
           reflexivity.
   Qed.

   (** [apply_bridge]: the **Apply-phase bridge**. While the controller
       stays in [CtlApply] (the [k <= n] premise) and the protocol-local
       state is [PLNone] at entry, the composite machine's processor
       part-state after [n] [step]s equals the [Processor.step] trajectory
       from the entry processor state [cu_proc s]. Projected from
       [apply_bridge_aux]. *)
   Lemma apply_bridge (s : t) (n : nat) :
     Ctrl.cu_ctl s = CtlApply ->
     Ctrl.cu_proto s = Ctrl.PLNone ->
     (forall k, k <= n -> Ctrl.cu_ctl (iter step k s) = CtlApply) ->
     Ctrl.cu_proc (iter step n s) = iter Processor.step n (Ctrl.cu_proc s).
   Proof.
     intros Hctl Hproto Hstay.
     destruct (apply_bridge_aux s n Hctl Hproto Hstay) as [H _].
     exact H.
   Qed.

End MakeInfraBridge.
