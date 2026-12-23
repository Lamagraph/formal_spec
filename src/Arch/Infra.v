(**
 * Infra — the thin composition of the Organization phase (issue #92).
 *
 * This module is the **single composition point** of the shared compute-unit
 * infrastructure: the functor [MakeInfra] instantiates the ten per-concern
 * sub-functors (one concern per file, S10–S17) and re-exports their lemmas, so
 * [MakeComputeUnit]'s [Inf.<name>] references are **unchanged** (the critical
 * gate of the Organization phase).
 *
 * **The sub-functors (one concern per file).** Each is a self-contained functor
 * over the same part Sigs (the same parameters as [MakeInfra]) that
 * re-establishes the identical local aliases from its own [Core.MakeCore]
 * instantiation, so its lemmas moved **verbatim** (no reference rewrites, no
 * proof edits):
 *   - [MakeInfraCore] ([InfraCore.v]) — C1 core aliases + basic props, C8 iteration helpers.
 *   - [MakeInfraGet] ([InfraGet.v]) — C2 GET.
 *   - [MakeInfraFree] ([InfraFree.v]) — C3 FREE.
 *   - [MakeInfraAlloc] ([InfraAlloc.v]) — C4 ALLOC/PA.
 *   - [MakeInfraSave] ([InfraSave.v]) — C5 SAVE + eval.
 *   - [MakeInfraBridge] ([InfraBridge.v]) — C6 bridges + C7 [inv_preservation].
 *   - [MakeInfraStayProg] ([InfraStayProg.v]) — C9 stays + small progress.
 *   - [MakeInfraProgress] ([InfraProgress.v]) — C10 big progress.
 *   - [MakeInfraEntry] ([InfraEntry.v]) — C11 entry/quiescence.
 *   - [MakeInfraStepPres] ([InfraStepPres.v]) — C12 step-preservation.
 *
 * **The re-export aliases.** The local aliases ([t] / [init] / [step] / …) are
 * re-established from [MakeInfraCore]'s instantiation ([IC]); the moved lemmas
 * are re-exported one-per-lemma as [Definition <name> := <sub-functor>.<name>.].
 *
 * **Why this works (definitional equality).** Inside a functor body (bound
 * parameters) the cross-path projections are *not* convertible
 * ([IB.IA.t] ↮ [IA.t], [IB.t] ↮ the local [t], …); with **concrete closed**
 * arguments they *become* convertible — every sub-functor's [Core.MakeCore]
 * instantiation reduces to the *same* term, so all the [t] types and [Ctrl]
 * projections coincide. [MakeComputeUnit] instantiates [MakeInfra] with concrete
 * arguments, so the re-export aliases resolve there as a drop-in replacement for
 * the original monolithic definitions.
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
Require Import InfraCore.
Require Import InfraGet.
Require Import InfraFree.
Require Import InfraAlloc.
Require Import InfraSave.
Require Import InfraBridge.
Require Import InfraStayProg.
Require Import InfraProgress.
Require Import InfraEntry.
Require Import InfraStepPres.

Open Scope nat_scope.
Open Scope bool_scope.

Module MakeInfra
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

  (**************************************************************************)
  (** ** The sub-functor instantiations (one concern per file, S10–S17) *)

  Module IC := MakeInfraCore clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
    ap_mem_cfg ApMem Stor
    loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr Processor
    agent_size agent_tag.
  Module IG := MakeInfraGet clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
    ap_mem_cfg ApMem Stor
    loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr Processor
    agent_size agent_tag IC.Core.
  Module IF := MakeInfraFree clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
    ap_mem_cfg ApMem Stor
    loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr Processor
    agent_size agent_tag IC.Core.
  Module IA := MakeInfraAlloc clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
    ap_mem_cfg ApMem Stor
    loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr Processor
    agent_size agent_tag IC.Core.
  Module IS := MakeInfraSave clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
    ap_mem_cfg ApMem Stor
    loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr Processor
    agent_size agent_tag IC.Core.
  Module IB := MakeInfraBridge clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
    ap_mem_cfg ApMem Stor
    loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr Processor
    agent_size agent_tag IC.Core.
  Module ISP := MakeInfraStayProg clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
    ap_mem_cfg ApMem Stor
    loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr Processor
    agent_size agent_tag IC.Core.
  Module IP := MakeInfraProgress clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
    ap_mem_cfg ApMem Stor
    loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr Processor
    agent_size agent_tag IC.Core.
  Module IE := MakeInfraEntry clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
    ap_mem_cfg ApMem Stor
    loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr Processor
    agent_size agent_tag IC.Core.
  Module IPS := MakeInfraStepPres clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
    ap_mem_cfg ApMem Stor
    loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr Processor
    agent_size agent_tag IC.Core.

  (**************************************************************************)
  (** ** The local aliases (re-established from [MakeInfraCore]) *)

  (** [Core] is the shared core (issue #71): the controller FSM alias
      ([Ctrl]), the opaque composite state ([t]), the initial state ([init]),
      the per-cycle transition ([step]), the status window ([status]), the
      auxiliary predicates ([has_reducible_pair], [completed_reduction]), the
      global bound ([global_cycle_bound]), the representation invariant
      ([rep_inv]), and the phase-aware entry condition ([well_configured]).
      Re-established from [MakeInfraCore]'s instantiation ([IC]) so the
      per-phase [unit_progress] modules can share it without duplication; the
      local aliases below keep the phase lemmas' references unchanged. *)
  Module Core := IC.Core.
  Module Ctrl := IC.Ctrl.
  Definition t := IC.Core.t.
  Definition init : t := IC.Core.init.
  Definition step (s : t) : t := IC.Core.step s.
  Definition status (s : t) : cu_status := IC.Core.status s.
  Definition has_reducible_pair (s : t) : Prop := IC.Core.has_reducible_pair s.
  Definition completed_reduction (s s' : t) : Prop := IC.Core.completed_reduction s s'.
  Definition global_cycle_bound (s : t) : nat := IC.Core.global_cycle_bound s.
  Definition rep_inv (s : t) (N : Net ctx.A) : Prop := IC.Core.rep_inv s N.
  Definition well_configured (s : t) : Prop := IC.Core.well_configured s.

  (**************************************************************************)
  (** ** The re-export aliases (one per moved lemma) *)

  (** C1 + C8 — [MakeInfraCore]: the basic properties of the composite machine
      and the generic iteration helpers. *)
  Lemma step_ctl (s : t) :
    Ctrl.cu_ctl (step s) = Ctrl.ctl_next_phase (Ctrl.cu_drive s).
  Proof.
    exact (IC.step_ctl s).
  Qed.
  Lemma cu_drive_preserves_consistent (st : t) :
    Ctrl.proto_consistent st -> Ctrl.proto_consistent (Ctrl.cu_drive st).
  Proof.
    exact (IC.cu_drive_preserves_consistent st).
  Qed.
  Lemma proto_consistent_preserved (s : t) :
    Ctrl.proto_consistent s -> Ctrl.proto_consistent (step s).
  Proof.
    exact (IC.proto_consistent_preserved s).
  Qed.

  (** C2 — [MakeInfraGet]: the GET protocol. *)
  Lemma step_get_eval (st : t) :
    Ctrl.cu_ctl (Ctrl.cu_drive st) = CtlGet ->
    step st =
      if Ctrl.ctl_get_done (Ctrl.cu_drive st)
      then Ctrl.mkCuState CtlPrepare Ctrl.PLNone
           (Ctrl.cu_alloc (Ctrl.cu_drive st)) (Ctrl.cu_stor (Ctrl.cu_drive st))
           (Ctrl.cu_load (Ctrl.cu_drive st)) (Ctrl.cu_red (Ctrl.cu_drive st))
           (Ctrl.cu_proc (Ctrl.cu_drive st))
      else Ctrl.cu_drive st.
  Proof.
    exact (IG.step_get_eval st).
  Qed.
  Lemma get_progress (s : t) :
    well_configured s ->
    Ctrl.cu_ctl s = CtlGet ->
    Ctrl.cu_proto s = Ctrl.PLGet (Ctrl.init_get_proto s) ->
    has_reducible_pair s ->
    exists n,
      n <= Ctrl.PG.Rp.cycle_bound (Ctrl.PG.Rp.step (Ctrl.cu_stor s) None) (Some tt) + 5
      /\ (forall k, k < n -> Ctrl.cu_ctl (iter step k s) = CtlGet)
      /\ Ctrl.cu_ctl (iter step n s) = CtlPrepare.
  Proof.
    exact (IG.get_progress s).
  Qed.
  Lemma first_true (P : nat -> bool) (bound : nat) :
    (forall k, P k = true -> P (S k) = true) ->
    P 0 = false ->
    P bound = true ->
    exists m, m <= bound /\ P m = true /\ (forall j, j < m -> P j = false).
  Proof.
    exact (IG.first_true P bound).
  Qed.

  (** C3 — [MakeInfraFree]: the FREE protocol. *)
  Definition free_traj := IF.free_traj.
  Lemma free_traj_S (frst0 : Ctrl.PF.state) (alloc0 : Alloc.t) (n : nat) :
    free_traj frst0 alloc0 (S n) =
      let (frst, alloc) := free_traj frst0 alloc0 n in
      let (frst', resp_in) := Ctrl.PF.pstep frst alloc in
      (frst', Ctrl.PF.Rp.step alloc resp_in).
  Proof.
    exact (IF.free_traj_S frst0 alloc0 n).
  Qed.
  Definition pf_aux (frst : Ctrl.PF.state) : Ctrl.PF.Rq.t := snd (fst frst).
  Definition pf_is_pending2 (frst : Ctrl.PF.state) : bool :=
    1 <=? Ctrl.PF.Rq.progress (pf_aux frst).
  Lemma free_traj_phase_inflight (t : nat * nat) (frst0 : Ctrl.PF.state)
      (A0 : Alloc.t) (n : nat)
      (Hph0 : fst (fst frst0) = Ctrl.PF.CheckReady)
      (Hq0 : Alloc.in_flight_alloc A0 = false)
      (Hq0f : Alloc.in_flight_free A0 = false)
      (Hreq_held : forall k, k <= n ->
                   Ctrl.PF.Rq.req (pf_aux (fst (free_traj frst0 A0 k))) = Some t) :
    Alloc.in_flight_alloc (snd (free_traj frst0 A0 n)) = false /\
    (match fst (fst (fst (free_traj frst0 A0 n))) with
     | Ctrl.PF.Wait => Alloc.in_flight_free (snd (free_traj frst0 A0 n)) = true
     | _ => Alloc.in_flight_free (snd (free_traj frst0 A0 n)) = false end).
  Proof.
    intros.
    exact (IF.free_traj_phase_inflight t frst0 A0 n Hph0 Hq0 Hq0f Hreq_held).
  Qed.
  Lemma free_traj_cb_decreasing (frst0 : Ctrl.PF.state) (A0 : Alloc.t)
      (n : nat) (r : option (nat * nat)) :
    Ctrl.PF.Rp.cycle_bound (snd (free_traj frst0 A0 n)) r
    <= Ctrl.PF.Rp.cycle_bound A0 r.
  Proof.
    intros.
    exact (IF.free_traj_cb_decreasing _ _ _ _).
  Qed.
  Lemma free_traj_fp2_checkready_first_ack (t : nat * nat) (frst0 : Ctrl.PF.state)
      (A0 : Alloc.t) (n : nat) :
    fst (fst frst0) = Ctrl.PF.CheckReady ->
    pf_aux frst0 = FreePending t ->
    Alloc.in_flight_alloc A0 = false ->
    Alloc.in_flight_free A0 = false ->
    (forall k, k <= n ->
       Ctrl.PF.Rq.req (pf_aux (fst (free_traj frst0 A0 k))) = Some t) ->
    0 < n ->
    fst (fst (fst (free_traj frst0 A0 n))) = Ctrl.PF.CheckReady ->
    pf_aux (fst (free_traj frst0 A0 n)) = FreePending2 t ->
    pf_aux (fst (free_traj frst0 A0 (n - 1))) = FreePending t.
  Proof.
    intros.
    exact (IF.free_traj_fp2_checkready_first_ack t frst0 A0 n H H0 H1 H2 H3 H4 H5 H6).
  Qed.
  Lemma pf_is_pending2_backward (frst0 : Ctrl.PF.state) (A0 : Alloc.t) (n : nat) :
    pf_is_pending2 (fst (free_traj frst0 A0 n)) = false ->
    forall j, j <= n -> pf_is_pending2 (fst (free_traj frst0 A0 j)) = false.
  Proof.
    intros.
    exact (IF.pf_is_pending2_backward frst0 A0 n H j H0).
  Qed.

  (** C4 — [MakeInfraAlloc]: the ALLOC/PA protocol. *)
  Definition alloc_traj := IA.alloc_traj.
  Lemma alloc_traj_S (ast0 : Ctrl.PA.state) (alloc0 : Alloc.t) (n : nat) :
    alloc_traj ast0 alloc0 (S n) =
      let (ast, alloc) := alloc_traj ast0 alloc0 n in
      let (ast', resp_in) := Ctrl.PA.pstep ast alloc in
      (ast', Ctrl.PA.Rp.step alloc resp_in).
  Proof.
    exact (IA.alloc_traj_S ast0 alloc0 n).
  Qed.
  Lemma alloc_traj_from_checkready (rq : Ctrl.PA.Rq.t) (sz : nat) (alloc0 : Alloc.t)
      (live : Alloc.t) (c : nat) :
    Ctrl.PA.Rq.req rq = Some sz ->
    Ctrl.PA.Rp.in_flight live = false ->
    alloc_traj (Ctrl.PA.CheckReady, rq, alloc0) live (S c)
      = Ctrl.PA.PQ (Ctrl.PA.Rq.step rq) alloc0 (Ctrl.PA.Rp.step live None) c.
  Proof.
    exact (IA.alloc_traj_from_checkready rq sz alloc0 live c).
  Qed.
  Definition pa_aux (ast : Ctrl.PA.state) : Ctrl.PA.Rq.t := snd (fst ast).
  Definition pa_is_waiting2 (ast : Ctrl.PA.state) : bool :=
    1 <=? Ctrl.PA.Rq.progress (pa_aux ast).
  Definition pa_is_allocdone (ast : Ctrl.PA.state) : bool :=
    match pa_aux ast with
    | AllocDone _ => true
    | _ => false
    end.
  Definition pa_aux_sizes_one (ast : Ctrl.PA.state) : Prop :=
    match pa_aux ast with
    | Allocating (n, sizes) => forall x, List.In x sizes -> x = 1
    | AllocDone n => True
    end.
  Lemma pa_aux_len_progress (ast0 : Ctrl.PA.state) (alloc0 : Alloc.t) (n : nat) :
    pa_aux ast0 = Allocating (0, 1 :: 1 :: nil) ->
    forall k, k <= n ->
      match pa_aux (fst (alloc_traj ast0 alloc0 k)) with
      | Allocating (n', szs) => length szs + n' = 2
      | AllocDone n' => n' = 2
      end.
  Proof.
    exact (IA.pa_aux_len_progress ast0 alloc0 n).
  Qed.
  Lemma pa_aux_always_one (ast0 : Ctrl.PA.state) (alloc0 : Alloc.t) (n : nat) :
    pa_aux ast0 = Allocating (0, 1 :: 1 :: nil) ->
    forall k, k <= n ->
      pa_aux_sizes_one (fst (alloc_traj ast0 alloc0 k)).
  Proof.
    exact (IA.pa_aux_always_one ast0 alloc0 n).
  Qed.
  Lemma pa_pq_no_done_before_impl_initial_aux
      (rq : Ctrl.PA.Rq.t) (alloc0 : Alloc.t) (live : Alloc.t) (c : nat) :
    Ctrl.PA.Rq.step rq = rq ->
    (forall c', c' < c -> ~ Ctrl.PA.is_done_at rq alloc0 live c') ->
    snd (fst (fst (Ctrl.PA.PQ rq alloc0 live c))) = rq.
  Proof.
    exact (IA.pa_pq_no_done_before_impl_initial_aux rq alloc0 live c).
  Qed.
  Lemma PA_PQ_S (rq : Ctrl.PA.Rq.t) (alloc0 : Alloc.t) (live : Alloc.t)
      (c : nat) :
    Ctrl.PA.PQ rq alloc0 live (S c) =
      let (st_prev, resp_prev) := Ctrl.PA.PQ rq alloc0 live c in
      let (st, resp_in) := Ctrl.PA.pstep st_prev resp_prev in
      (st, Ctrl.PA.Rp.step resp_prev resp_in).
  Proof.
    exact (IA.PA_PQ_S rq alloc0 live c).
  Qed.
  Lemma in_flight_free_idle_alloc_traj (ast0 : Ctrl.PA.state) (alloc0 : Alloc.t)
      (n : nat) :
    Alloc.in_flight_free alloc0 = false ->
    Alloc.in_flight_free (snd (alloc_traj ast0 alloc0 n)) = false.
  Proof.
    exact (IA.in_flight_free_idle_alloc_traj ast0 alloc0 n).
  Qed.

  (** C5 — [MakeInfraSave]: the SAVE protocol + eval. *)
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
    exact (IS.step_alloc_eval st).
  Qed.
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
    exact (IS.step_free1_eval st).
  Qed.
  Lemma in_flight_open_until_handling (A0 : Alloc.t) (m : nat) :
    Alloc.in_flight_alloc A0 = false ->
    2 <= m ->
    Alloc.alloc_out (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) (m - 1) A0) (Some 1) None <> None ->
    (forall j, j < m - 1 -> Alloc.alloc_out (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) j A0) (Some 1) None = None) ->
    Alloc.in_flight_alloc (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) (m - 1) A0) = true.
  Proof.
    exact (IS.in_flight_open_until_handling A0 m).
  Qed.

  (** C6 + C7 — [MakeInfraBridge]: the bridges + [inv_preservation]. The
      local-alias lemmas ([step_prepare_eval] / [step_reduce_eval] /
      [reduce_bridge]) are re-stated over [Infra]'s aliases via [exact]
      (convertible: both unfold to the shared [Core]); the cross-concern
      bridges are re-proven below over the top-level instances so
      [MakeComputeUnit]'s [rewrite]s match syntactically. *)
  Lemma alloc_bridge (s : t) (ast0 : Ctrl.PA.state) (n : nat) :
    Ctrl.cu_ctl s = CtlAlloc ->
    Ctrl.cu_proto s = Ctrl.PLAlloc ast0 ->
    (forall k, k <= n -> Ctrl.cu_ctl (iter step k s) = CtlAlloc) ->
    let (ast, alloc) := alloc_traj ast0 (Ctrl.cu_alloc s) n in
    Ctrl.cu_proto (iter step n s) = Ctrl.PLAlloc ast /\
    Ctrl.cu_alloc (iter step n s) = alloc.
  Proof.
    exact (IB.alloc_bridge s ast0 n).
  Qed.
  Lemma free1_bridge (s : t) (frst0 : Ctrl.PF.state) (n : nat) :
    Ctrl.cu_ctl s = CtlFree1 ->
    Ctrl.cu_proto s = Ctrl.PLFree frst0 ->
    (forall k, k <= n -> Ctrl.cu_ctl (iter step k s) = CtlFree1) ->
    let (frst, alloc) := free_traj frst0 (Ctrl.cu_alloc s) n in
    Ctrl.cu_proto (iter step n s) = Ctrl.PLFree frst /\
    Ctrl.cu_alloc (iter step n s) = alloc.
  Proof.
    exact (IB.free1_bridge s frst0 n).
  Qed.
  Lemma alloc1_endpoint_alloc_state (s : t) (n : nat)
      (ast0' : Ctrl.PA.state) :
    well_configured s ->
    Ctrl.cu_ctl s = CtlAlloc ->
    Ctrl.cu_proto s = Ctrl.PLAlloc (Ctrl.init_alloc_proto s) ->
    Ctrl.alloc_size s = 1 ->
    (forall k, k <= n -> Ctrl.cu_ctl (iter step k s) = CtlAlloc \/
                        Ctrl.cu_ctl (iter step k s) = CtlAlloc) ->
    (forall k, k < n -> Ctrl.cu_ctl (iter step k s) = CtlAlloc) ->
    Ctrl.cu_ctl (iter step n s) = CtlAlloc ->
    Ctrl.cu_proto (iter step n s) = Ctrl.PLAlloc ast0' ->
    pa_aux ast0' = Allocating (1, 1 :: nil) ->
    fst (fst ast0') = Ctrl.PA.CheckReady ->
    (forall k, k < n ->
       pa_aux (fst (alloc_traj (Ctrl.init_alloc_proto s) (Ctrl.cu_alloc s) k))
       = Allocating (0, 1 :: 1 :: nil)) ->
    Ctrl.cu_alloc (iter step n s) = fst (Alloc.alloc (Ctrl.cu_alloc s) 1).
  Proof.
    exact (IB.alloc1_endpoint_alloc_state s n ast0').
  Qed.
  Lemma alloc2_entry_oom_guard (s : t) (n : nat) (ast0' : Ctrl.PA.state) :
    well_configured s ->
    Ctrl.cu_ctl s = CtlAlloc ->
    Ctrl.cu_proto s = Ctrl.PLAlloc (Ctrl.init_alloc_proto s) ->
    Ctrl.alloc_size s = 1 ->
    (forall k, k <= n -> Ctrl.cu_ctl (iter step k s) = CtlAlloc \/
                        Ctrl.cu_ctl (iter step k s) = CtlAlloc) ->
    (forall k, k < n -> Ctrl.cu_ctl (iter step k s) = CtlAlloc) ->
    Ctrl.cu_ctl (iter step n s) = CtlAlloc ->
    Ctrl.cu_proto (iter step n s) = Ctrl.PLAlloc ast0' ->
    pa_aux ast0' = Allocating (1, 1 :: nil) ->
    fst (fst ast0') = Ctrl.PA.CheckReady ->
    (forall k, k < n ->
       pa_aux (fst (alloc_traj (Ctrl.init_alloc_proto s) (Ctrl.cu_alloc s) k))
       = Allocating (0, 1 :: 1 :: nil)) ->
    snd (Alloc.alloc (Ctrl.cu_alloc (iter step n s)) 1) <> Allocator.AOom.
  Proof.
    exact (IB.alloc2_entry_oom_guard s n ast0').
  Qed.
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
    exact (IB.step_prepare_eval st).
  Qed.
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
    exact (IB.step_reduce_eval st).
  Qed.
  Lemma reduce_bridge (s : t) (n : nat) :
    Ctrl.cu_ctl s = CtlReduce ->
    Ctrl.cu_proto s = Ctrl.PLNone ->
    (forall k, k <= n -> Ctrl.cu_ctl (iter step k s) = CtlReduce) ->
    Ctrl.cu_red (iter step n s) = iter Reducer.step n (Ctrl.cu_red s).
  Proof.
    exact (IB.reduce_bridge s n).
  Qed.

  (** C9 — [MakeInfraStayProg]: the stays + small progress. *)
  Lemma prepare_progress (s : t) :
    well_configured s ->
    Ctrl.cu_ctl s = CtlPrepare ->
    Ctrl.cu_proto s = Ctrl.PLNone ->
    exists n,
      n <= Loader.cycle_bound (Ctrl.cu_load s)
      /\ Ctrl.cu_ctl (iter step n s) = CtlAlloc
      /\ (forall k, k < n -> Ctrl.cu_ctl (iter step k s) = CtlPrepare).
  Proof.
    exact (ISP.prepare_progress s).
  Qed.
  Lemma reduce_stay_when_notdone (s : t) (k : nat) :
    Ctrl.cu_ctl s = CtlReduce ->
    Ctrl.cu_proto s = Ctrl.PLNone ->
    (forall j, j <= k -> Reducer.done (iter Reducer.step j (Ctrl.cu_red s)) = false) ->
    (forall j, j <= k -> Ctrl.cu_ctl (iter step j s) = CtlReduce /\
                          Ctrl.cu_proto (iter step j s) = Ctrl.PLNone).
  Proof.
    exact (ISP.reduce_stay_when_notdone s k).
  Qed.
  Lemma apply_to_free1 (s : t) :
    Ctrl.cu_ctl s = CtlApply ->
    Ctrl.cu_proto s = Ctrl.PLNone ->
    Processor.done (Ctrl.cu_proc s) = false ->
    exists n, 0 < n /\
      n <= Processor.cycle_bound (Ctrl.cu_proc s) /\
      (forall k, k < n -> Ctrl.cu_ctl (iter step k s) = CtlApply) /\
      Ctrl.cu_ctl (iter step n s) = CtlFree1 /\
      Ctrl.cu_proto (iter step n s) =
        Ctrl.PLFree (Ctrl.init_free_proto (iter step n s)).
  Proof.
    exact (ISP.apply_to_free1 s).
  Qed.
  Lemma save_progress (s : t) :
    Ctrl.cu_ctl s = CtlSave ->
    Ctrl.cu_ctl (step s) = CtlIdle.
  Proof.
    exact (ISP.save_progress s).
  Qed.

  (** C10 — [MakeInfraProgress]: the big progress. *)
  Lemma alloc1_progress (s : t) :
    well_configured s ->
    Ctrl.cu_ctl s = CtlAlloc ->
    Ctrl.cu_proto s = Ctrl.PLAlloc (Ctrl.init_alloc_proto s) ->
    Ctrl.alloc_size s = 1 ->
    exists n,
      n <= Ctrl.PA.Rp.cycle_bound (Ctrl.PA.Rp.step (Ctrl.cu_alloc s) None) (Some 1) + 3
      /\ Ctrl.cu_ctl (iter step n s) = CtlAlloc
      /\ (forall k, k < n -> Ctrl.cu_ctl (iter step k s) = CtlAlloc)
      /\ (forall k, k < n ->
            pa_is_waiting2 (fst (alloc_traj (Ctrl.init_alloc_proto s) (Ctrl.cu_alloc s) k)) = false)
      /\ exists (ast0' : Ctrl.PA.state),
            Ctrl.cu_proto (iter step n s) = Ctrl.PLAlloc ast0'
            /\ pa_aux ast0' = Allocating (1, 1 :: nil)
            /\ fst (fst ast0') = Ctrl.PA.CheckReady.
  Proof.
    exact (IP.alloc1_progress s).
  Qed.
  Lemma alloc2_progress (s : t) (ast0 : Ctrl.PA.state) (a1 : nat) :
    well_configured s ->
    Ctrl.cu_ctl s = CtlAlloc ->
    Ctrl.cu_proto s = Ctrl.PLAlloc ast0 ->
    pa_aux ast0 = Allocating (1, 1 :: nil) ->
    fst (fst ast0) = Ctrl.PA.CheckReady ->
    exists n,
      n <= Ctrl.PA.Rp.cycle_bound (Ctrl.PA.Rp.step (Ctrl.cu_alloc s) None) (Some 1) + 4
      /\ Ctrl.cu_ctl (iter step n s) = CtlReduce
      /\ (forall k, k < n -> Ctrl.cu_ctl (iter step k s) = CtlAlloc)
      /\ (forall k, k < n ->
            pa_is_allocdone (fst (alloc_traj ast0 (Ctrl.cu_alloc s) k)) = false).
  Proof.
    exact (IP.alloc2_progress s ast0 a1).
  Qed.
  Lemma free1_stay_when_pending (s : t) (frst : Ctrl.PF.state) (k : nat) :
    Ctrl.cu_ctl s = CtlFree1 ->
    Ctrl.cu_proto s = Ctrl.PLFree frst ->
    (forall j, j <= k -> pf_is_pending2 (fst (free_traj frst (Ctrl.cu_alloc s) j)) = false) ->
    (forall j, j <= k -> Ctrl.cu_ctl (iter step j s) = CtlFree1).
  Proof.
    exact (IP.free1_stay_when_pending s frst k).
  Qed.
  Lemma free1_progress (s : t) :
    well_configured s ->
    Ctrl.cu_ctl s = CtlFree1 ->
    Ctrl.cu_proto s = Ctrl.PLFree (Ctrl.init_free_proto s) ->
    exists n,
      n <= Ctrl.PF.Rp.cycle_bound (Ctrl.PF.Rp.step (Ctrl.cu_alloc s) None) (Some (0, 0)) + 3
      /\ Ctrl.cu_ctl (iter step n s) = CtlFree2
      /\ 0 < n
      /\ exists (frst0' : Ctrl.PF.state) (t : nat * nat),
            Ctrl.cu_proto (iter step n s) = Ctrl.PLFree frst0'
            /\ pf_aux frst0' = FreePending2 t
            /\ fst (fst frst0') = Ctrl.PF.CheckReady
            /\ frst0' = fst (free_traj (Ctrl.init_free_proto s) (Ctrl.cu_alloc s) n)
            /\ (forall k, k < n ->
                  pf_is_pending2 (fst (free_traj (Ctrl.init_free_proto s) (Ctrl.cu_alloc s) k)) = false).
  Proof.
    exact (IP.free1_progress s).
  Qed.
  Lemma free2_progress (s : t) (frst0 : Ctrl.PF.state) (t : nat * nat) :
    well_configured s ->
    Ctrl.cu_ctl s = CtlFree2 ->
    Ctrl.cu_proto s = Ctrl.PLFree frst0 ->
    pf_aux frst0 = FreePending2 t ->
    fst (fst frst0) = Ctrl.PF.CheckReady ->
    exists n,
      n <= Ctrl.PF.Rp.cycle_bound (Ctrl.PF.Rp.step (Ctrl.cu_alloc s) None) (Some (0, 0)) + 3
      /\ Ctrl.cu_ctl (iter step n s) = CtlSave.
  Proof.
    exact (IP.free2_progress s frst0 t).
  Qed.

  (** C11 — [MakeInfraEntry]: the entry/quiescence. *)
  Lemma alloc1_entry_alloc_size (s : t) (n : nat) :
    n > 0 ->
    Ctrl.cu_ctl (iter step (n - 1) s) = CtlPrepare ->
    Ctrl.cu_ctl (iter step n s) = CtlAlloc ->
    Ctrl.alloc_size (iter step n s) = 1.
  Proof.
    exact (IE.alloc1_entry_alloc_size s n).
  Qed.
  Lemma alloc2_entry_pa_quiescent (s : t) (n : nat) (ast0' : Ctrl.PA.state) :
    well_configured s ->
    Ctrl.cu_ctl s = CtlAlloc ->
    Ctrl.cu_proto s = Ctrl.PLAlloc (Ctrl.init_alloc_proto s) ->
    Ctrl.alloc_size s = 1 ->
    (forall k, k <= n -> Ctrl.cu_ctl (iter step k s) = CtlAlloc \/
                          Ctrl.cu_ctl (iter step k s) = CtlAlloc) ->
    (forall k, k < n -> Ctrl.cu_ctl (iter step k s) = CtlAlloc) ->
    Ctrl.cu_ctl (iter step n s) = CtlAlloc ->
    Ctrl.cu_proto (iter step n s) = Ctrl.PLAlloc ast0' ->
    pa_aux ast0' = Allocating (1, 1 :: nil) ->
    fst (fst ast0') = Ctrl.PA.CheckReady ->
    (forall k, k < n ->
       pa_aux (fst (alloc_traj (Ctrl.init_alloc_proto s) (Ctrl.cu_alloc s) k))
       = Allocating (0, 1 :: 1 :: nil)) ->
    Ctrl.PA.Rp.in_flight (Ctrl.cu_alloc (iter step n s)) = false.
  Proof.
    exact (IE.alloc2_entry_pa_quiescent s n ast0').
  Qed.
  Lemma alloc2_entry_pf_quiescent (s : t) (n : nat) (ast0' : Ctrl.PA.state) :
    well_configured s ->
    Ctrl.cu_ctl s = CtlAlloc ->
    Ctrl.cu_proto s = Ctrl.PLAlloc (Ctrl.init_alloc_proto s) ->
    Ctrl.alloc_size s = 1 ->
    (forall k, k <= n -> Ctrl.cu_ctl (iter step k s) = CtlAlloc \/
                          Ctrl.cu_ctl (iter step k s) = CtlAlloc) ->
    (forall k, k < n -> Ctrl.cu_ctl (iter step k s) = CtlAlloc) ->
    Ctrl.cu_ctl (iter step n s) = CtlAlloc ->
    Ctrl.cu_proto (iter step n s) = Ctrl.PLAlloc ast0' ->
    pa_aux ast0' = Allocating (1, 1 :: nil) ->
    fst (fst ast0') = Ctrl.PA.CheckReady ->
    (forall k, k < n ->
       pa_aux (fst (alloc_traj (Ctrl.init_alloc_proto s) (Ctrl.cu_alloc s) k))
       = Allocating (0, 1 :: 1 :: nil)) ->
    Ctrl.PF.Rp.in_flight (Ctrl.cu_alloc (iter step n s)) = false.
  Proof.
    exact (IE.alloc2_entry_pf_quiescent s n ast0').
  Qed.
  Lemma get_entry_pg_quiescent (s : t) :
    well_configured s ->
    Ctrl.cu_ctl s = CtlIdle ->
    Ctrl.cu_ctl (step s) = CtlGet ->
    Ctrl.PG.Rp.in_flight (Ctrl.PG.Rp.step (Ctrl.cu_stor (step s)) None) = false.
  Proof.
    exact (IE.get_entry_pg_quiescent s).
  Qed.
  Lemma cu_drive_idle_noop (s : t) :
    Ctrl.cu_ctl s = CtlIdle -> Ctrl.cu_drive s = s.
  Proof.
    exact (IE.cu_drive_idle_noop s).
  Qed.

  (** C12 — [MakeInfraStepPres]: the step-preservation. *)
  Lemma cu_drive_preserves_ctl (st : t) :
    Ctrl.cu_ctl (Ctrl.cu_drive st) = Ctrl.cu_ctl st.
  Proof.
    exact (IPS.cu_drive_preserves_ctl st).
  Qed.
  Lemma step_preserves_alloc_in_apply (s : t) :
    Ctrl.cu_ctl s = CtlApply ->
    Ctrl.cu_alloc (step s) = Ctrl.cu_alloc s.
  Proof.
    exact (IPS.step_preserves_alloc_in_apply s).
  Qed.
  Lemma step_preserves_alloc_proc_in_reduce (s : t) :
    Ctrl.cu_ctl s = CtlReduce ->
    Ctrl.cu_alloc (step s) = Ctrl.cu_alloc s /\
    Ctrl.cu_proc (step s) = Ctrl.cu_proc s.
  Proof.
    exact (IPS.step_preserves_alloc_proc_in_reduce s).
  Qed.
  Lemma step_preserves_alloc_red_proc_stor_in_prepare (s : t) :
    Ctrl.cu_ctl s = CtlPrepare ->
    Ctrl.cu_alloc (step s) = Ctrl.cu_alloc s /\
    Ctrl.cu_red (step s) = Ctrl.cu_red s /\
    Ctrl.cu_proc (step s) = Ctrl.cu_proc s /\
    Ctrl.cu_stor (step s) = Ctrl.cu_stor s.
  Proof.
    exact (IPS.step_preserves_alloc_red_proc_stor_in_prepare s).
  Qed.
  Lemma step_preserves_load_alloc_red_proc_mem_in_get (s : t) :
    Ctrl.cu_ctl s = CtlGet ->
    Ctrl.cu_load (step s) = Ctrl.cu_load s /\
    Ctrl.cu_alloc (step s) = Ctrl.cu_alloc s /\
    Ctrl.cu_red (step s) = Ctrl.cu_red s /\
    Ctrl.cu_proc (step s) = Ctrl.cu_proc s.
  Proof.
    exact (IPS.step_preserves_load_alloc_red_proc_mem_in_get s).
  Qed.
  Lemma step_preserves_red_proc_stor_in_alloc1 (s : t) :
    Ctrl.cu_ctl s = CtlAlloc ->
    Ctrl.cu_red (step s) = Ctrl.cu_red s /\
    Ctrl.cu_proc (step s) = Ctrl.cu_proc s /\
    Ctrl.cu_stor (step s) = Ctrl.cu_stor s.
  Proof.
    exact (IPS.step_preserves_red_proc_stor_in_alloc1 s).
  Qed.
  Lemma step_preserves_red_proc_stor_in_alloc2 (s : t) :
    Ctrl.cu_ctl s = CtlAlloc ->
    Ctrl.cu_red (step s) = Ctrl.cu_red s /\
    Ctrl.cu_proc (step s) = Ctrl.cu_proc s /\
    Ctrl.cu_stor (step s) = Ctrl.cu_stor s.
  Proof.
    exact (IPS.step_preserves_red_proc_stor_in_alloc2 s).
  Qed.

End MakeInfra.

(**************************************************************************)
(** ** [InfraSig]: the signature of [MakeInfra] *)

(** The signature of the [MakeInfra] instantiation, so the per-phase
    [CU*] sub-functors (issue #92, S20) can take a single shared [Inf]
    instance as a parameter instead of re-instantiating [MakeInfra] (which
    would give each phase a distinct, non-convertible [Inf.step] / [Inf.Ctrl]
    instance under bound functor parameters — the S18 trap). The [CU*]
    functors take [(Inf : InfraSig ...)] and state their lemmas over the
    passed-in [Inf]; [MakeComputeUnit] instantiates [MakeInfra] once and
    passes the same instance to every [CU*] functor. *)
Module Type InfraSig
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
  Include (MakeInfra clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
    ap_mem_cfg ApMem Stor loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr
    Processor agent_size agent_tag).
End InfraSig.
