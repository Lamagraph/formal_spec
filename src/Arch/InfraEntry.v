(**
 * InfraEntry — the ENTRY/QUIESCENCE sub-functor of the Organization phase
 * (issue #92).
 *
 * Extracted from [Infra] (which is rewritten as a thin composition in S18):
 * concern **C11 (entry/quiescence)** — the [well_configured] carry-through
 * helpers: the definitional bridges (responder [in_flight] = part
 * [in_flight]), the storage idle-step quiescence, and the per-phase
 * entry-quiescence lemmas ([get_entry_pg_quiescent],
 * [alloc_entry_outs], [alloc2_entry_pa_quiescent] /
 * [alloc2_entry_pf_quiescent], [reduce_entry_pf_quiescent],
 * [free2_entry_pf_quiescent], [save_entry_ps_quiescent]).
 *
 * **Why a separate module.** [MakeInfraEntry] re-establishes the *identical*
 * local aliases from its *own* [Core.MakeCore] instantiation, so the C11
 * lemmas move here with their statements and proof bodies unchanged except
 * for a mechanical module-qualifier change on the cross-concern references
 * below. It is a self-contained functor over the part Sigs (the same
 * parameters as [MakeInfra]) and depends on [Core] and, for the
 * cross-concern references, on [InfraBridge] — a node in the
 * Organization-phase dependency graph.
 *
 * **Cross-concern dependencies.** The C11 lemmas reference the C7
 * step-evaluation lemma ([step_prepare_eval] — in [InfraBridge]) and the
 * C6 alloc-protocol endpoint lemma ([alloc1_endpoint_alloc_state] — in
 * [InfraBridge], stated over [InfraBridge]'s [IA] instance). Those are
 * re-established here by instantiating [MakeInfraBridge] as the [IB] module,
 * and the references are qualified accordingly (a mechanical reference
 * qualification — the proof content is unchanged).
 *
 * **Non-convertible module projections.** Because [IB] is a *separate*
 * [Core.MakeCore] instantiation, its [*.t] / [*.step] / [*.Ctrl.*]
 * projections are **not convertible** to this module's local [t] / [step] /
 * [Ctrl.*] (two module-functor applications of [Core.MakeCore] yield
 * non-convertible module projections). So a C11 lemma that references a
 * sub-functor's [t]-stated lemma is stated and proved entirely over that
 * sub-functor's projections — a mechanical module-qualifier change (the
 * tactics are unchanged), not a proof-content edit:
 * - [alloc_entry_outs] is over [IB.*] (it calls [IB.step_prepare_eval],
 *   which is stated over [IB.t]);
 * - [alloc2_entry_pa_quiescent] / [alloc2_entry_pf_quiescent] are over
 *   [IB.IA.*] (they call [IB.alloc1_endpoint_alloc_state], which is stated
 *   over [IB.IA.t], and the C4 [pa_aux] / [alloc_traj] references are
 *   qualified with [IB.IA.*] to match its hypotheses).
 *
 * **Temporary duplication.** This subtask is *additive*: the C11 content
 * still lives in [Infra] until S18 deletes it. The two copies are in
 * distinct modules (no name collision) and the build stays green throughout.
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
Require Import LamaGraph.Arch.RhsShape.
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
Require Import InfraBridge.

Open Scope nat_scope.
Open Scope bool_scope.

Module MakeInfraEntry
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


   (** [IB] is the BRIDGE sub-functor ([MakeInfraBridge]) instantiated over
       the *same* parameters, re-establishing the C7 step-evaluation lemma
       ([step_prepare_eval], stated over [IB.t]) and the C6 alloc-protocol
       endpoint lemma ([alloc1_endpoint_alloc_state], stated over [IB.IA.t]).
       The C11 entry-quiescence lemmas that reference them are stated over
       [IB.*] / [IB.IA.*] (see the module header). *)
   Module IB := MakeInfraBridge clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
     ap_mem_cfg ApMem Stor
     loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr Bridge Processor
     Rhs agent_size agent_tag align Core.


   (**************************************************************************)
   (** ** The [well_configured] carry-through helpers (S5d) *)

   (** These helpers establish the in-flight / quiescence conjuncts of
       [well_configured] at each **phase-entry** state, carrying them through
       from the prior phase's exit. As the composite machine advances
       [CtlIdle -> CtlGet -> CtlPrepare -> CtlAlloc -> CtlAlloc -> CtlReduce
       -> CtlApply -> CtlFree1 -> CtlFree2 -> CtlSave -> CtlIdle], each phase
       drives exactly **one** part (loader / reducer / processor / storage /
       allocator) and leaves the others untouched; the helpers show that the
       quiescence of the **undriven** parts is preserved, and that the
       **driven** part's in-flight window is handled by a one-step or
       trajectory law. They are the building blocks the [unit_progress]
       proof uses to thread [well_configured] through the transaction. *)

   (**************************************************************************)
   (** ** Definitional bridges: responder [in_flight] = part [in_flight] *)

   (** [pa_rp_in_flight_is_alloc_in_flight]: the [PA] (alloc) responder's
       [in_flight] window is **definitionally** the allocator's
       [in_flight_alloc] window (the [MakeAllocResponder] adapter defines
       [in_flight] as [Alloc.in_flight_alloc]). Connects the responder-level
       quiescence conjuncts of [well_configured] to the allocator-level
       [in_flight_alloc] / [in_flight_free] windows. *)
   Lemma pa_rp_in_flight_is_alloc_in_flight (s : Alloc.t) :
     Ctrl.PA.Rp.in_flight s = Alloc.in_flight_alloc s.
   Proof. reflexivity. Qed.

   (** [pf_rp_in_flight_is_free_in_flight]: the [PF] (free) responder's
       [in_flight] window is **definitionally** the allocator's
       [in_flight_free] window (the [MakeFreeResponder] adapter defines
       [in_flight] as [Alloc.in_flight_free]). *)
   Lemma pf_rp_in_flight_is_free_in_flight (s : Alloc.t) :
     Ctrl.PF.Rp.in_flight s = Alloc.in_flight_free s.
   Proof. reflexivity. Qed.

   (** [pg_rp_in_flight_is_get_in_flight]: the [PG] (get) responder's
       [in_flight] window is **definitionally** the storage's [in_flight_get]
       window (the [MakeGetResponder] adapter). *)
   Lemma pg_rp_in_flight_is_get_in_flight (s : Stor.t) :
     Ctrl.PG.Rp.in_flight s = Stor.in_flight_get s.
   Proof. reflexivity. Qed.

   (** [ps_rp_in_flight_is_save_in_flight]: the [PS] (save) responder's
       [in_flight] window is **definitionally** the storage's
       [in_flight_save] window (the [MakeSaveResponder] adapter). *)
   Lemma ps_rp_in_flight_is_save_in_flight (s : Stor.t) :
     Ctrl.PS.Rp.in_flight s = Stor.in_flight_save s.
   Proof. reflexivity. Qed.

   (**************************************************************************)
   (** ** Storage idle-step quiescence (H11) *)

   (** [idle_storage_preserves_in_flight]: a storage [None]-step from a
       **quiescent** state (both ports' [in_flight] windows [false]) preserves
       [in_flight_get = false]. Follows from the storage's [idle_noop] law
       (the [None]-step is the identity on a quiescent state). Used for the
       [well_configured] carry-through at the CtlGet / CtlSave entries (the
       get-port quiescence after the [CheckReady] [None]-step). *)
   Lemma idle_storage_preserves_in_flight (s : Stor.t) :
     Stor.in_flight_get s = false ->
     Stor.in_flight_save s = false ->
     Stor.in_flight_get (Stor.step s None None) = false.
   Proof.
     intros Hg Hs.
     pose proof (Stor.idle_noop s Hg Hs) as Hnoop.
     rewrite Hnoop.
     exact Hg.
   Qed.

   (** [idle_storage_preserves_in_flight_save]: the save-port analogue of
       [idle_storage_preserves_in_flight]: a storage [None]-step from a
       quiescent state preserves [in_flight_save = false]. *)
   Lemma idle_storage_preserves_in_flight_save (s : Stor.t) :
     Stor.in_flight_get s = false ->
     Stor.in_flight_save s = false ->
     Stor.in_flight_save (Stor.step s None None) = false.
   Proof.
     intros Hg Hs.
     pose proof (Stor.idle_noop s Hg Hs) as Hnoop.
     rewrite Hnoop.
     exact Hs.
   Qed.

   (**************************************************************************)
   (** ** Get-phase entry quiescence (H8) *)

   (** [cu_drive_idle_noop]: the [CtlIdle] drive is a **no-op**: when the
       controller is in [CtlIdle], [cu_drive] leaves the state unchanged
       (the [CtlIdle] arm of [cu_drive] returns [st] for every [cu_proto]).
       Used to show the dispatch does not step any part. *)
   Lemma cu_drive_idle_noop (s : t) :
     Ctrl.cu_ctl s = CtlIdle -> Ctrl.cu_drive s = s.
   Proof.
     intros Hctl.
     unfold Ctrl.cu_drive.
     rewrite Hctl.
     cbn.
     destruct (Ctrl.cu_proto s); reflexivity.
   Qed.

   (** [get_entry_pg_quiescent]: at the **CtlGet entry** (after the [CtlIdle]
       dispatch), the storage's get-port in-flight window is [false] **after
       the [CheckReady] [None]-step** (the [well_configured] CtlGet conjunct
       [PG.Rp.in_flight (PG.Rp.step cu_stor None) = false]). The dispatch does
       not step the storage (the [CtlIdle] drive is a no-op), so the storage
       state is unchanged; the CtlIdle quiescence ([in_flight_get] and
       [in_flight_save] both [false]) carries through, and the [None]-step
       quiescence follows from [idle_storage_preserves_in_flight]. *)
   Lemma get_entry_pg_quiescent (s : t) :
     well_configured s ->
     Ctrl.cu_ctl s = CtlIdle ->
     Ctrl.cu_ctl (step s) = CtlGet ->
     Ctrl.PG.Rp.in_flight (Ctrl.PG.Rp.step (Ctrl.cu_stor (step s)) None) = false.
   Proof.
     intros Hwc Hctl Hctl2.
     (* Extract the storage quiescence from well_configured (CtlIdle). *)
     unfold well_configured, Core.well_configured in Hwc.
     rewrite Hctl in Hwc.
     cbn in Hwc.
     destruct Hwc as [Hpg [Hload [Hbusy [Hpd [Ha1ok [Ha2ok [Hps [Hpa [Hpa2 [Hfree [Hred [Hpf [Hpf2 _]]]]]]]]]]]]].
     (* The dispatch does not step the storage: cu_stor (step s) = cu_stor s. *)
     assert (Hstor : Ctrl.cu_stor (step s) = Ctrl.cu_stor s).
     { unfold step, Core.step, Ctrl.cu_step.
       assert (Hdrive : Ctrl.cu_drive s = s).
       { exact (cu_drive_idle_noop s Hctl). }
       rewrite Hdrive.
       cbn.
       rewrite Hctl.
       cbn.
       destruct (Ctrl.ctl_has_reducible_pair s).
       - cbn. reflexivity.
       - reflexivity. }
     rewrite Hstor.
     (* Normalize to the storage-level statement. *)
     change (Stor.in_flight_get (Stor.step (Ctrl.cu_stor s) None None) = false).
     pose proof (idle_storage_preserves_in_flight (Ctrl.cu_stor s)) as Hh11.
     apply Hh11.
     - (* in_flight_get (cu_stor s) = false. *)
       rewrite <- (pg_rp_in_flight_is_get_in_flight (Ctrl.cu_stor s)).
       exact Hpg.
     - (* in_flight_save (cu_stor s) = false. *)
       rewrite <- (ps_rp_in_flight_is_save_in_flight (Ctrl.cu_stor s)).
       exact Hps.
   Qed.

   (**************************************************************************)
   (** ** Alloc-phase entry: outputs populated (H4) *)

   (** [alloc_entry_outs]: at the **CtlAlloc entry** (the step that
       transitions from [CtlPrepare] to [CtlAlloc]), both the loader's [out]
       window and the [Rhs] part's [out] are populated. The transition fires
       exactly when [ctl_prepare_done] is [true] (issue #76, A7b: loader
       [out = Some _] **and** [Rhs.out = Some _]), and the entry carries the
       driven loader / [Rhs] states. **Mechanical re-statement** over the
       [IB] sub-functor's projections (it calls [IB.step_prepare_eval], which
       is stated over [IB.t]); the proof content is unchanged. *)
   Lemma alloc_entry_outs (s : IB.t) (n : nat) :
     n > 0 ->
     IB.Ctrl.cu_ctl (iter IB.step (n - 1) s) = CtlPrepare ->
     IB.Ctrl.cu_ctl (iter IB.step n s) = CtlAlloc ->
     exists l, Loader.out (IB.Ctrl.cu_load (iter IB.step n s)) = Some l /\
               exists info, Rhs.out (IB.Ctrl.cu_rhs (iter IB.step n s)) = Some info.
   Proof.
     intros Hnpos Hprep Halloc1.
     assert (HnS : n = S (n - 1)). { lia. }
     rewrite HnS in Halloc1.
     rewrite HnS.
     (* [iter] recursion laws (top-level, matching the [get_traj] pattern). *)
     (* iter IB.step (S (n-1)) s = IB.step (iter IB.step (n-1) s). *)
     assert (Hiter : iter IB.step (S (n - 1)) s = IB.step (iter IB.step (n - 1) s)).
     { rewrite (iter_S _ IB.step (n - 1) s).
       rewrite (iter_comm _ IB.step (n - 1) s).
       reflexivity. }
     rewrite Hiter in Halloc1.
     rewrite Hiter.
     (* Now: Halloc1 : cu_ctl (IB.step (iter IB.step (n - 1) s)) = CtlAlloc.
        Goal: Loader.out (cu_load (IB.step (iter IB.step (n - 1) s))) = Some _
        and Rhs.out (cu_rhs (IB.step (iter IB.step (n - 1) s))) = Some _. *)
     (* The driven state stays in CtlPrepare (the CtlPrepare drive keeps the
        phase; the catch-all also keeps it). *)
     assert (Hdrive_prep : IB.Ctrl.cu_ctl (IB.Ctrl.cu_drive (iter IB.step (n - 1) s)) = CtlPrepare).
     { unfold IB.Ctrl.cu_drive.
       cbn.
       rewrite Hprep.
       cbn.
       (* [proto_local] has 5 constructors; the [CtlPrepare, PLNone] arm keeps
          the phase, and every other proto falls to the catch-all [_, _ => st]
          (so [cu_drive st = st] and the phase is [cu_ctl st = CtlPrepare]). *)
       destruct (IB.Ctrl.cu_proto (iter IB.step (n - 1) s)).
       - cbn. reflexivity.
       - cbn. rewrite Hprep. reflexivity.
       - cbn. rewrite Hprep. reflexivity.
       - cbn. rewrite Hprep. reflexivity.
       - cbn. rewrite Hprep. reflexivity. }
     pose proof (IB.step_prepare_eval (iter IB.step (n - 1) s) Hdrive_prep) as Hstep.
     (* Hstep : IB.step (iter IB.step (n - 1) s) = if ctl_prepare_done (cu_drive (iter IB.step (n - 1) s))
                 then mkCuState CtlAlloc ... (cu_load (cu_drive (iter IB.step (n - 1) s))) ...
                 else cu_drive (iter IB.step (n - 1) s). *)
     destruct (IB.Ctrl.ctl_prepare_done (IB.Ctrl.cu_drive (iter IB.step (n - 1) s))) eqn:Hdone.
     - (* then branch: the entry carries cu_load / cu_rhs of the driven state,
          and ctl_prepare_done = true means both outputs are Some _. *)
       rewrite Hstep.
       cbn.
       unfold IB.Ctrl.ctl_prepare_done in Hdone.
       cbn in Hdone.
       destruct (Loader.out (IB.Ctrl.cu_load (IB.Ctrl.cu_drive (iter IB.step (n - 1) s)))) as [l0 | ] eqn:Hout.
       + destruct (Rhs.out (IB.Ctrl.cu_rhs (IB.Ctrl.cu_drive (iter IB.step (n - 1) s)))) as [info0 | ] eqn:Houtr.
         * exists l0. split.
           -- reflexivity.
           -- exists info0. reflexivity.
         * discriminate Hdone.
       + discriminate Hdone.
     - (* else branch: IB.step (iter IB.step (n - 1) s) = cu_drive (iter IB.step (n - 1) s), so cu_ctl (IB.step (iter IB.step (n - 1) s))
          = CtlPrepare, contradicting Halloc1. *)
       exfalso.
       (* [Hstep] gives [IB.step ... = cu_drive ...] (the [if] reduces to the [else]
          arm since [ctl_prepare_done ... = false]); [Hdrive_prep] then gives
          [CtlPrepare], contradicting [Halloc1]'s [CtlAlloc]. *)
       rewrite Hstep in Halloc1.
       rewrite Hdrive_prep in Halloc1.
       discriminate Halloc1.
   Qed.

   (**************************************************************************)
   (** ** Alloc2-phase entry quiescence (H2, H3) *)

   (** [alloc2_entry_pa_quiescent]: at the **CtlAlloc entry** (the [k < n]
       premise pins [n] to that first [CtlAlloc] cycle), the alloc-port
       in-flight window is [false]. The crux [alloc1_endpoint_alloc_state]
       pins the entry allocator to [A1 = fst (Alloc.alloc (cu_alloc s) 1)],
       and [alloc_result_quiescent] says [A1] is quiescent (both windows
       [false]); this is the 1st conjunct.
       **Mechanical re-statement** over the [IB.IA] sub-functor's
       projections (it calls [IB.alloc1_endpoint_alloc_state], which is
       stated over [IB.IA.t]); the proof content is unchanged. *)
   Lemma alloc2_entry_pa_quiescent (s : IB.IA.t) (n : nat) (ast0' : IB.IA.Ctrl.PA.state)
       (a : nat) (rest : list nat) :
     IB.IA.well_configured s ->
     IB.IA.Ctrl.cu_ctl s = CtlAlloc ->
     IB.IA.Ctrl.cu_proto s = IB.IA.Ctrl.PLAlloc (IB.IA.Ctrl.init_alloc_proto s) ->
     IB.IA.Ctrl.alloc_sizes s = a :: rest ->
     snd (Alloc.alloc (IB.IA.Ctrl.cu_alloc s) a) <> Allocator.AOom ->
     (forall k, k <= n -> IB.IA.Ctrl.cu_ctl (iter IB.IA.step k s) = CtlAlloc \/
                         IB.IA.Ctrl.cu_ctl (iter IB.IA.step k s) = CtlAlloc) ->
     (forall k, k < n -> IB.IA.Ctrl.cu_ctl (iter IB.IA.step k s) = CtlAlloc) ->
     IB.IA.Ctrl.cu_ctl (iter IB.IA.step n s) = CtlAlloc ->
     IB.IA.Ctrl.cu_proto (iter IB.IA.step n s) = IB.IA.Ctrl.PLAlloc ast0' ->
     (exists b, IB.IA.pa_aux ast0' = Allocating (1, rest, keep_first None b)) ->
     fst (fst ast0') = CheckReady ->
     (forall k, k < n ->
        IB.IA.pa_aux (fst (IB.IA.alloc_traj (IB.IA.Ctrl.init_alloc_proto s) (IB.IA.Ctrl.cu_alloc s) k))
        = Allocating (0, a :: rest, None)) ->
     IB.IA.Ctrl.PA.Rp.in_flight (IB.IA.Ctrl.cu_alloc (iter IB.IA.step n s)) = false.
   Proof.
     intros Hwc Hctl Hproto Halloc_sizes Ha1ok Hrange Hentry Hctl2 Hproto2 Haux Hphase Haux_pre.
     set (A0 := IB.IA.Ctrl.cu_alloc s).
     set (A1 := fst (Alloc.alloc A0 a)).
     (* The crux pins the CtlAlloc entry allocator to A1. *)
     assert (Halloc_eq : IB.IA.Ctrl.cu_alloc (iter IB.IA.step n s) = A1).
     {
       pose proof (IB.alloc1_endpoint_alloc_state s n ast0' a rest
                  Hwc Hctl Hproto Halloc_sizes Ha1ok Hrange Hentry Hctl2 Hproto2 Haux Hphase Haux_pre) as Hcrux.
       exact Hcrux.
     }
     rewrite Halloc_eq.
     (* Normalize to the allocator-level statement. *)
     change (Alloc.in_flight_alloc (fst (Alloc.alloc (IB.IA.Ctrl.cu_alloc s) a)) = false).
     exact (proj1 (Alloc.alloc_result_quiescent (IB.IA.Ctrl.cu_alloc s) a)).
   Qed.

   (** [alloc2_entry_pf_quiescent]: at the **CtlAlloc entry**, the free-port
       in-flight window is [false]. Same argument as [alloc2_entry_pa_quiescent]
       but for the free port (2nd conjunct of [alloc_result_quiescent]).
       **Mechanical re-statement** over the [IB.IA] sub-functor's
       projections (see [alloc2_entry_pa_quiescent]); the proof content
       is unchanged. *)
   Lemma alloc2_entry_pf_quiescent (s : IB.IA.t) (n : nat) (ast0' : IB.IA.Ctrl.PA.state)
       (a : nat) (rest : list nat) :
     IB.IA.well_configured s ->
     IB.IA.Ctrl.cu_ctl s = CtlAlloc ->
     IB.IA.Ctrl.cu_proto s = IB.IA.Ctrl.PLAlloc (IB.IA.Ctrl.init_alloc_proto s) ->
     IB.IA.Ctrl.alloc_sizes s = a :: rest ->
     snd (Alloc.alloc (IB.IA.Ctrl.cu_alloc s) a) <> Allocator.AOom ->
     (forall k, k <= n -> IB.IA.Ctrl.cu_ctl (iter IB.IA.step k s) = CtlAlloc \/
                         IB.IA.Ctrl.cu_ctl (iter IB.IA.step k s) = CtlAlloc) ->
     (forall k, k < n -> IB.IA.Ctrl.cu_ctl (iter IB.IA.step k s) = CtlAlloc) ->
     IB.IA.Ctrl.cu_ctl (iter IB.IA.step n s) = CtlAlloc ->
     IB.IA.Ctrl.cu_proto (iter IB.IA.step n s) = IB.IA.Ctrl.PLAlloc ast0' ->
     (exists b, IB.IA.pa_aux ast0' = Allocating (1, rest, keep_first None b)) ->
     fst (fst ast0') = CheckReady ->
     (forall k, k < n ->
        IB.IA.pa_aux (fst (IB.IA.alloc_traj (IB.IA.Ctrl.init_alloc_proto s) (IB.IA.Ctrl.cu_alloc s) k))
        = Allocating (0, a :: rest, None)) ->
     IB.IA.Ctrl.PF.Rp.in_flight (IB.IA.Ctrl.cu_alloc (iter IB.IA.step n s)) = false.
   Proof.
     intros Hwc Hctl Hproto Halloc_sizes Ha1ok Hrange Hentry Hctl2 Hproto2 Haux Hphase Haux_pre.
     set (A0 := IB.IA.Ctrl.cu_alloc s).
     set (A1 := fst (Alloc.alloc A0 a)).
     (* The crux pins the CtlAlloc entry allocator to A1. *)
     assert (Halloc_eq : IB.IA.Ctrl.cu_alloc (iter IB.IA.step n s) = A1).
     {
       pose proof (IB.alloc1_endpoint_alloc_state s n ast0' a rest
                  Hwc Hctl Hproto Halloc_sizes Ha1ok Hrange Hentry Hctl2 Hproto2 Haux Hphase Haux_pre) as Hcrux.
       exact Hcrux.
     }
     rewrite Halloc_eq.
     (* Normalize to the allocator-level statement. *)
     change (Alloc.in_flight_free (fst (Alloc.alloc (IB.IA.Ctrl.cu_alloc s) a)) = false).
     exact (proj2 (Alloc.alloc_result_quiescent (IB.IA.Ctrl.cu_alloc s) a)).
   Qed.

   (**************************************************************************)
   (** ** Reduce / Free2 / Save-phase entry quiescence (H5, H6, H7) *)

   (** [reduce_entry_pf_quiescent]: at the **CtlReduce entry** (after the
       CtlAlloc phase completes), the free-port in-flight window is [false].
       This is the [well_configured] CtlReduce conjunct
       [Ctrl.PF.Rp.in_flight (cu_alloc s) = false] (the free port is idle
       throughout the alloc phases, so the free window — false at the
       CtlAlloc entry by [alloc2_entry_pf_quiescent] — stays closed). *)
   Lemma reduce_entry_pf_quiescent (s : t) :
     well_configured s ->
     Ctrl.cu_ctl s = CtlReduce ->
     Ctrl.PF.Rp.in_flight (Ctrl.cu_alloc s) = false.
   Proof.
     intros Hwc Hctl.
     unfold well_configured, Core.well_configured in Hwc.
     cbn in Hwc.
     rewrite Hctl in Hwc.
     cbn in Hwc.
     destruct Hwc as [Hbusy [Hred [Hpd [Hpf Hpf2]]]].
     exact Hpf.
   Qed.

   (** [free2_entry_pf_quiescent]: at the **CtlFree2 entry** (after the
       CtlFree1 phase), the free-port in-flight window is [false]. This is
       the [well_configured] CtlFree2 conjunct
       [Ctrl.PF.Rp.in_flight (cu_alloc s) = false]. *)
   Lemma free2_entry_pf_quiescent (s : t) :
     well_configured s ->
     Ctrl.cu_ctl s = CtlFree2 ->
     Ctrl.PF.Rp.in_flight (Ctrl.cu_alloc s) = false.
   Proof.
     intros Hwc Hctl.
     unfold well_configured, Core.well_configured in Hwc.
     cbn in Hwc.
     rewrite Hctl in Hwc.
     cbn in Hwc.
     destruct Hwc as [Hpf Hpf2].
     exact Hpf.
   Qed.

   (** [save_entry_ps_quiescent]: at the **CtlSave entry** (after the
       CtlFree2 phase), the save-port in-flight window is [false]. This is
       the [well_configured] CtlSave conjunct
       [Ctrl.PS.Rp.in_flight (cu_stor s) = false]. *)
   Lemma save_entry_ps_quiescent (s : t) :
     well_configured s ->
     Ctrl.cu_ctl s = CtlSave ->
     Ctrl.PS.Rp.in_flight (Ctrl.cu_stor s) = false.
   Proof.
     intros Hwc Hctl.
     unfold well_configured, Core.well_configured in Hwc.
     cbn in Hwc.
     rewrite Hctl in Hwc.
     cbn in Hwc.
     destruct Hwc as [Hps Hps2].
     exact Hps.
   Qed.

End MakeInfraEntry.
