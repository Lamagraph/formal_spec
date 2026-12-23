(**
 * InfraGet — the GET-concern sub-functor of the Organization phase (issue #92).
 *
 * Extracted from [Infra] (which is rewritten as a thin composition in S18):
 * concern **C2 (GET)** — the get-protocol trajectory ([get_traj]) and its laws
 * ([get_traj_S], [PQ_S]), the Get-phase bridge ([get_bridge]), the get-phase
 * progress lemma ([get_progress]), and the [pg_*] / [pq_*] helpers.
 *
 * **Why a separate module.** [MakeInfraGet] re-establishes the *identical*
 * local aliases from its *own* [Core.MakeCore] instantiation, so the C2
 * lemmas move here **verbatim** (their statements and proof bodies are
 * unchanged): the aliases are definitionally equal to [Infra]'s (same
 * [MakeCore] functor, same parameters). It is a self-contained functor over
 * the part Sigs (the same parameters as [MakeInfra]) and depends only on
 * [Core] — a node in the Organization-phase dependency graph.
 *
 * **Temporary duplication.** This subtask is *additive*: the C2 content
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

 Module MakeInfraGet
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


   (**************************************************************************)
   (** ** Get-phase bridge (S5a) *)

   (** [get_traj gst0 stor0 n] is the **get-protocol trajectory**: the joint
       state + live storage after [n] iterations of one [PG.pstep] + one
       [PG.Rp.step], starting from the entry joint state [gst0] and entry
       storage [stor0]. This is the **generalized** [PG.PQ] trajectory: unlike
       [PG.PQ] (which starts in [PG.Request] at [c = 0]), [get_traj] starts in
       **any** phase (the entry phase of the composite machine's get protocol),
       so it models the composite trajectory from an arbitrary entry state.
       The storage is threaded by [PG.Rp.step] (= [Stor.step _ _ None]), the
       same step the composite drive applies to the storage in [CtlGet]. *)
   Fixpoint get_traj (gst0 : Ctrl.PG.state) (stor0 : Stor.t) (n : nat)
     : Ctrl.PG.state * Stor.t :=
     match n with
     | 0 => (gst0, stor0)
     | S n' =>
         let (gst, stor) := get_traj gst0 stor0 n' in
         let (gst', resp_in) := Ctrl.PG.pstep gst stor in
         (gst', Ctrl.PG.Rp.step stor resp_in)
     end.

   (** [step_get_eval]: in [CtlGet], [step st] (= [Ctrl.cu_step st]) is the
       [CtlPrepare] state if the get is done, else the driven state. This is
       the [CtlGet] branch of [Ctrl.cu_step], isolated as a lemma so the
       bridge proof can [rewrite] with it robustly (the [step]/[cu_step]
       unfolding + let-zeta in the bridge goal is fragile). *)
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
     intro Hph.
     unfold step, Core.step.
     unfold Ctrl.cu_step.
     cbv zeta.
     rewrite Hph.
     cbn.
     reflexivity.
   Qed.

   (** [get_bridge]: the **Get-phase bridge**. While the controller stays in
       [CtlGet] (the [k <= n] premise), the composite machine's protocol joint
       state + storage after [n] [step]s equal the [get_traj] trajectory from
       the entry joint state [gst0] and entry storage [cu_stor s].
       **Why it holds.** In [CtlGet], [cu_drive] applies exactly one
       [PG.pstep] (to the joint state) + one [Stor.step _ _ None] (=
       [PG.Rp.step]) to the storage — the same recurrence [get_traj] iterates.
       The [k <= n] premise ensures [cu_step] never advances out of [CtlGet]
       (so [cu_step s' = cu_drive s'], the driven state, at every step).
       This is the model for the other protocol-phase bridges (S5b). *)
 (**************************************************************************)
 (** ** Bridges (machine state <-> protocol trajectory) *)

   Lemma get_bridge (s : t) (gst0 : Ctrl.PG.state) (n : nat) :
     Ctrl.cu_ctl s = CtlGet ->
     Ctrl.cu_proto s = Ctrl.PLGet gst0 ->
     (forall k, k <= n -> Ctrl.cu_ctl (iter step k s) = CtlGet) ->
     let (gst, stor) := get_traj gst0 (Ctrl.cu_stor s) n in
     Ctrl.cu_proto (iter step n s) = Ctrl.PLGet gst /\
     Ctrl.cu_stor (iter step n s) = stor.
   Proof.
     intros Hctl Hproto Hstay.
     induction n as [| n' IH].
     - (* n = 0: iter step 0 s = s; the conclusion is the entry state. *)
        cbn. split.
       + exact Hproto.
       + reflexivity.
     - (* n = S n': step the IH state. *)
        assert (Hle : n' <= S n'). { lia. }
        assert (Hstay' : forall k, k <= n' -> Ctrl.cu_ctl (iter step k s) = CtlGet).
        { intros k Hk.
          pose proof (Hstay k) as Hk'.
          refine (Hk' _).
          lia. }
        pose proof (IH Hstay') as HIH.
        repeat (rewrite let_pair_eq in HIH).
        cbn in HIH.
        destruct HIH as [Hproto' Hstor'].
        assert (Hctl' : Ctrl.cu_ctl (iter step n' s) = CtlGet).
        { cbn in Hstay. exact (Hstay n' Hle). }
        (* cu_drive keeps the phase. *)
        assert (Hph : Ctrl.cu_ctl (Ctrl.cu_drive (iter step n' s)) = CtlGet).
        { unfold Ctrl.cu_drive.
          cbn.
          rewrite Hctl'.
          rewrite Hproto'.
          cbn.
          repeat (rewrite let_pair_eq).
          cbn.
          reflexivity. }
        (* [iter step (S n') s] = [iter step n' (step s)] (the [iter] recursion
           applies [step] to [s] FIRST) = [step (iter step n' s)] (commute) —
           the OUTER [step] redex. Rewritten with lemmas, not [cbn]: plain
           [cbn] does not syntactically iota-reduce this nested-recursive
           [iter] in Rocq 9.3, so [rewrite] would not find the subterm. *)
        assert (iter_S : forall (A : Type) (f : A -> A) (n' : nat) (a : A),
                 iter f (S n') a = iter f n' (f a)).
        { intros. reflexivity. }
        assert (iter_comm : forall (A : Type) (g : A -> A) (k : nat) (a : A),
                 iter g k (g a) = g (iter g k a)).
        { intros A g k a.
          revert a. induction k; intros a; cbn; auto. }
        rewrite (iter_S _ step n' s).
        rewrite (iter_comm _ step n' s).
        (* Zeta-reduce the outer let-PAIR: [cbv zeta] does NOT zeta-reduce
           let-pairs (only singleton lets) — [let_pair_eq] does. *)
        repeat (rewrite let_pair_eq).
        (* Evaluate [step (iter step n' s)] via [step_get_eval] (robust: avoids
           the fragile [step]/[cu_step] unfold + let-zeta in this goal). *)
        rewrite (step_get_eval (iter step n' s) Hph).
        destruct (Ctrl.ctl_get_done (Ctrl.cu_drive (iter step n' s))) eqn:Hdone.
        + (* done = true: [step] advances to [CtlPrepare], contradicting
             [Hstay (S n')] (the controller stays in [CtlGet] for all k <= n). *)
          exfalso.
          assert (HleS : S n' <= S n'). { lia. }
          pose proof (Hstay (S n') HleS) as HstayS.
          (* Normalize [HstayS]'s LHS [iter step (S n') s] to [step (iter step
             n' s)] (the same state, via the [iter] recursion laws) so it
             matches [Hprep]. *)
          rewrite (iter_S _ step n' s) in HstayS.
          rewrite (iter_comm _ step n' s) in HstayS.
          (* [step_get_eval] + [Hdone = true]: [step (iter step n' s)] is the
             [CtlPrepare] state, so its controller phase is [CtlPrepare]. *)
          assert (Hprep : Ctrl.cu_ctl (step (iter step n' s)) = CtlPrepare).
          { rewrite (step_get_eval (iter step n' s) Hph).
            rewrite Hdone.
            cbn.
            reflexivity. }
          rewrite Hprep in HstayS.
          discriminate HstayS.
        + (* done = false: cu_step _ = cu_drive _. *)
          cbn.
          unfold Ctrl.cu_drive.
          cbn.
          rewrite Hctl'.
          rewrite Hproto'.
          cbn.
          rewrite Hstor'.
          cbn.
          repeat (rewrite let_pair_eq).
          cbn.
          split.
          * reflexivity.
          * unfold Ctrl.PG.Rp.step.
            cbn.
            reflexivity.
   Qed.

   (** [get_traj_from_request]: [get_traj] from the [Request] entry phase is
       exactly [PG.PQ] (which also starts in [Request] at [c = 0]): the two
       fixpoints have the same recurrence and the same base case. This lets the
       Get-phase progress lemma apply [PG.pprogress] (stated for [PQ]) to the
       composite machine's [get_traj] trajectory when the entry phase is
       [Request]. *)
   Lemma get_traj_from_request (rq : Ctrl.PG.Rq.t) (stor0 : Stor.t)
       (rd0 : Rd.t) (live : Stor.t) (n : nat) :
     get_traj (Ctrl.PG.Request, rq, stor0, rd0) live n
       = Ctrl.PG.PQ rq stor0 rd0 live n.
   Proof.
     induction n as [| n' IH].
     - reflexivity.
     - cbn.
       repeat (rewrite let_pair_eq).
       rewrite IH.
       repeat (rewrite let_pair_eq).
       cbn.
       reflexivity.
   Qed.

   (** [pg_aux gst] is the get protocol's requester auxiliary state (the 2nd
       component of the joint state): [NotLoaded] before the pair is retrieved,
       [Loaded _] after. [pg_is_loaded gst] is its boolean form. These are the
       windows the Get-phase progress argument reasons about. *)
   Definition pg_aux (gst : Ctrl.PG.state) : Ctrl.PG.Rq.t := snd (fst (fst gst)).
   Definition pg_is_loaded (gst : Ctrl.PG.state) : bool :=
     match pg_aux gst with
     | Loaded _ => true
     | NotLoaded => false
     end.

   (** [pg_is_loaded_mono]: the aux state, once [Loaded], stays [Loaded] through
       one protocol step. [Rq.step] is the identity on [Loaded]; [Rq.consume] on
       [Loaded] keeps it [Loaded] regardless of the response. Hence the aux is
       monotone along the whole [get_traj] trajectory. *)
   Lemma pg_is_loaded_mono (gst : Ctrl.PG.state) (live : Stor.t) :
     pg_is_loaded gst = true ->
     pg_is_loaded (fst (Ctrl.PG.pstep gst live)) = true.
   Proof.
     refine (match gst with (ph, rq, stor0, rd0) => _ end).
     intro Hloaded.
     change (pg_is_loaded (ph, rq, stor0, rd0) = true) in Hloaded.
     cbn in Hloaded.
     destruct rq as [ | lp].
     - (* rq = NotLoaded: Hloaded says false = true. *)
       exfalso.
       cbn in Hloaded.
       discriminate Hloaded.
     - (* rq = Loaded lp: the aux stays Loaded after one pstep. *)
       destruct ph as [ | | | ].
       + (* CheckReady: rq' = step (Loaded lp) = Loaded lp. *)
         cbn. repeat (rewrite let_pair_eq). cbn. reflexivity.
       + (* Request: rq' = step (Loaded lp) = Loaded lp. *)
         cbn. repeat (rewrite let_pair_eq). cbn. reflexivity.
       + (* Wait: rq' = step (Loaded lp) = Loaded lp. *)
         cbn. repeat (rewrite let_pair_eq). cbn. reflexivity.
       + (* Done: rq' = consume (Loaded lp) _ = Loaded lp. The response match is
            on [Rp.out live None] (req (Loaded lp) = None); destruct it so the
            match reduces. *)
         cbn. repeat (rewrite let_pair_eq). cbn.
         destruct (Ctrl.PG.Rp.out live None) as [resp |].
         * (* Some resp: rq' = consume (Loaded lp) resp = Loaded lp. *)
           cbn. repeat (rewrite let_pair_eq). cbn. reflexivity.
         * (* None: rq' = Loaded lp. *)
           cbn. repeat (rewrite let_pair_eq). cbn. reflexivity.
   Qed.

   (** One-level expansions of the [get_traj] / [PG.PQ] fixpoints (keep the
       recursive call intact so the induction hypothesis can [rewrite] it). *)
   Lemma get_traj_S (gst0 : Ctrl.PG.state) (stor0 : Stor.t) (n : nat) :
     get_traj gst0 stor0 (S n) =
       let (gst, stor) := get_traj gst0 stor0 n in
       let (gst', resp_in) := Ctrl.PG.pstep gst stor in
       (gst', Ctrl.PG.Rp.step stor resp_in).
   Proof. reflexivity. Qed.

   Lemma PQ_S (rq : Ctrl.PG.Rq.t) (stor0 : Stor.t) (rd0 : Rd.t) (live : Stor.t)
       (c : nat) :
     Ctrl.PG.PQ rq stor0 rd0 live (S c) =
       let (st_prev, resp_prev) := Ctrl.PG.PQ rq stor0 rd0 live c in
       let (st, resp_in) := Ctrl.PG.pstep st_prev resp_prev in
       (st, Ctrl.PG.Rp.step resp_prev resp_in).
   Proof. reflexivity. Qed.

   (** [get_traj_from_checkready]: [get_traj] from the [CheckReady] entry phase
       (with a pending request and an idle storage) is [PG.PQ] (which starts in
       [Request]) shifted by one step, at the post-[CheckReady] live storage.
       This aligns the composite machine's [get_traj] trajectory with [PG.PQ] so
       that [PG.pprogress] (stated for [PQ]) applies. *)
   Lemma get_traj_from_checkready (stor0 : Stor.t) (rd0 : Rd.t) (live : Stor.t)
       (c : nat)
       (Hreq : Ctrl.PG.Rq.req NotLoaded = Some tt)
       (Hidle : Ctrl.PG.Rp.in_flight live = false) :
     get_traj (Ctrl.PG.CheckReady, NotLoaded, stor0, rd0) live (S c)
       = Ctrl.PG.PQ NotLoaded stor0 rd0 (Ctrl.PG.Rp.step live None) c.
   Proof.
     induction c as [| c' IH].
     - (* c = 0: get_traj ... 1 = (Request, NotLoaded, stor0, rd0, Rp.step live None)
          = PQ ... 0. The CheckReady->Request transition fires (ready = true). *)
       cbn.
       repeat (rewrite let_pair_eq).
       rewrite Hidle.
       cbn.
       repeat (rewrite let_pair_eq).
       cbn.
       reflexivity.
     - (* c = S c': expand both sides one level (keeping the recursive call
          intact), then rewrite the recursive call with the IH. *)
       rewrite (get_traj_S (Ctrl.PG.CheckReady, NotLoaded, stor0, rd0) live (S c')).
       rewrite (PQ_S NotLoaded stor0 rd0 (Ctrl.PG.Rp.step live None) c').
       rewrite IH.
       cbn.
       repeat (rewrite let_pair_eq).
       cbn.
       reflexivity.
   Qed.

   (** [get_stay_when_notloaded]: while the get protocol's aux state stays
       [NotLoaded] along the [get_traj] trajectory (from the entry joint state
       [gst], live storage [cu_stor s]), the composite controller stays in
       [CtlGet]. This is the forward direction of the phase characterization:
       the controller advances out of [CtlGet] exactly when the aux state
       becomes [Loaded]. *)
   Lemma get_stay_when_notloaded (s : t) (gst : Ctrl.PG.state) (k : nat) :
     Ctrl.cu_ctl s = CtlGet ->
     Ctrl.cu_proto s = Ctrl.PLGet gst ->
     (forall j, j <= k -> pg_is_loaded (fst (get_traj gst (Ctrl.cu_stor s) j)) = false) ->
     (forall j, j <= k -> Ctrl.cu_ctl (iter step j s) = CtlGet).
   Proof.
     intros Hctl Hproto Haux.
     induction k as [| k' IH].
     - (* k = 0: the controller is in CtlGet at step 0. *)
       intros j Hj.
       assert (Hj0 : j = 0). { lia. }
       subst j.
       assumption.
     - (* k = S k'. The IH (generalized over the [k]-dependent [Haux]):
            [Hauxk -> forall j, j <= k' -> cu_ctl (iter step j s) = CtlGet],
            where [Hauxk] is the aux-NotLoaded premise bounded by [k']. *)
       (* Narrow [Haux] (bounded by [S k']) to [k']. *)
       assert (Hauxk : forall j, j <= k' ->
                       pg_is_loaded (fst (get_traj gst (Ctrl.cu_stor s) j)) = false).
       { intros jj Hjj. apply Haux. lia. }
       intros j Hj.
       assert (Hj' : j <= k' \/ j = S k'). { lia. }
       destruct Hj' as [Hjle | HjS].
       + (* j <= k': use the IH. *)
         exact (IH Hauxk j Hjle).
       + (* j = S k': the controller is in CtlGet at step k' and does not
            advance (the aux is NotLoaded at step S k'). *)
         subst j.
         assert (Hstayk : Ctrl.cu_ctl (iter step k' s) = CtlGet).
         { exact (IH Hauxk k' (le_n k')). }
         (* get_bridge: the composite joint state at step k' is J_{k'}. The
            [k <= n] premise is the IH (the controller stays in [CtlGet] for
            all k <= k'). *)
         pose proof (get_bridge s gst k' Hctl Hproto (fun kk Hkk => IH Hauxk kk Hkk))
           as Hbridge.
         repeat (rewrite let_pair_eq in Hbridge).
         cbn in Hbridge.
         destruct Hbridge as [Hproto' Hstor'].
         (* cu_proto (cu_drive (iter step k' s)) = PLGet (J_{S k'}): the
            [CtlGet] branch of [cu_drive] applies one [PG.pstep] to the joint
            state at step k' (= J_{k'}) with the live storage at step k'
            (= S_{k'}), which is exactly the [get_traj] recurrence one level
            up (= J_{S k'}). Closed by [reflexivity] (the kernel's conversion
            iota-reduces [get_traj ... (S k')] and zeta-reduces the let-pair). *)
         assert (Hpr : Ctrl.cu_proto (Ctrl.cu_drive (iter step k' s))
                    = Ctrl.PLGet (fst (get_traj gst (Ctrl.cu_stor s) (S k')))).
         { unfold Ctrl.cu_drive.
           cbn.
           rewrite Hstayk.
           rewrite Hproto'.
           cbn.
           rewrite Hstor'.
           cbn.
           repeat (rewrite let_pair_eq).
           cbn.
           reflexivity. }
         (* ctl_get_done (cu_drive (iter step k' s)) = false: the aux of the
            driven joint state (J_{S k'}) is NotLoaded (Haux at S k'), so its
            [progress] is 0 and [1 <=? 0 = false]. *)
         assert (Hnotdone : Ctrl.ctl_get_done (Ctrl.cu_drive (iter step k' s)) = false).
         { unfold Ctrl.ctl_get_done.
           unfold Ctrl.get_aux.
           rewrite Hpr.
           cbn.
           change ((1 <=? Ctrl.PG.Rq.progress
                      (pg_aux (fst (get_traj gst (Ctrl.cu_stor s) (S k'))))) = false).
           (* The aux of J_{S k'} is NotLoaded (Haux at S k'). *)
           assert (HauxS : pg_is_loaded (fst (get_traj gst (Ctrl.cu_stor s) (S k'))) = false).
           { apply Haux. lia. }
           (* Unfold [pg_is_loaded] so the match is on [pg_aux ...] (the same
              term we destruct); do NOT [cbn] (it would delta-reduce [pg_aux]
              and break the syntactic match). *)
           unfold pg_is_loaded in HauxS.
           destruct (pg_aux (fst (get_traj gst (Ctrl.cu_stor s) (S k')))) as [ | lp].
           + (* NotLoaded: progress = 0, so 1 <=? 0 = false. *)
             cbn.
             change ((1 <=? 0) = false).
             reflexivity.
           + (* Loaded lp: HauxS is true = false (discriminated). *)
             discriminate HauxS. }
         (* cu_drive keeps the phase CtlGet (same unfold pattern as [Hpr]). *)
         assert (Hph : Ctrl.cu_ctl (Ctrl.cu_drive (iter step k' s)) = CtlGet).
         { unfold Ctrl.cu_drive.
           cbn.
           rewrite Hstayk.
           rewrite Hproto'.
           cbn.
           repeat (rewrite let_pair_eq).
           cbn.
           reflexivity. }
         (* Normalize [iter step (S k') s] to [step (iter step k' s)] (the
            [iter] recursion laws; plain [cbn] does not iota-reduce this
            nested-recursive [iter] in Rocq 9.3). *)
         assert (iter_S : forall (A : Type) (f : A -> A) (n' : nat) (a : A),
                  iter f (S n') a = iter f n' (f a)).
         { intros. reflexivity. }
         assert (iter_comm : forall (A : Type) (g : A -> A) (k : nat) (a : A),
                  iter g k (g a) = g (iter g k a)).
         { intros A g k a.
           revert a. induction k; intros a; cbn; auto. }
         rewrite (iter_S _ step k' s).
         rewrite (iter_comm _ step k' s).
         (* step (iter step k' s) = cu_drive (iter step k' s) (stays in CtlGet):
            [step_get_eval] + [Hnotdone] give [step _ = cu_drive _]. *)
         rewrite (step_get_eval (iter step k' s) Hph).
         rewrite Hnotdone.
         cbn.
         exact Hph.
   Qed.
(** [pg_notloaded_req]: if the aux state is **not** [Loaded]
        ([pg_is_loaded gst = false]), then the request it carries is the unit
        get request ([req (pg_aux gst) = Some tt]). This is the precondition
        [pstep_done_implies_out] needs: a [Done] transition from a
        [NotLoaded] requester is driven by the [Some tt] request, so the
        response it observes is the [Some tt] response. *)
    Lemma pg_notloaded_req (gst : Ctrl.PG.state) :
      pg_is_loaded gst = false -> Ctrl.PG.Rq.req (pg_aux gst) = Some tt.
    Proof.
      unfold pg_is_loaded, pg_aux.
      intros H.
      destruct (snd (fst (fst gst))) as [ | Hlp].
      - (* NotLoaded: the match reduces to [false = false]; req NotLoaded = Some tt. *)
        cbn in H.
        cbn.
        reflexivity.
      - (* Loaded Hlp: the match reduces to [true = false]. Contradiction. *)
        exfalso.
        cbn in H.
        discriminate H.
    Qed.
(** [get_response_gpair]: from a quiescent storage with a reducible pair,
       the get response at the post-[CheckReady] live storage is [GPair]. The
       [idle_preserves_stored] law gives [stored (Rp.step (cu_stor s) None) =
       stored (cu_stor s)]; [has_reducible_pair] gives [stored (cu_stor s) <>
       nil]; hence [stored (Rp.step (cu_stor s) None) <> nil], so [get_pair]
       returns a pair and [get_res_of] is [GPair]. This is the
       "no-out-of-thin-air" conservation: the quiescent idle cycle neither
       creates nor destroys pairs, so the snapshot's pair survives to the
       post-idle state. *)
    Lemma get_response_gpair (s : t)
        (Hidle : Ctrl.PG.Rp.in_flight (Ctrl.cu_stor s) = false)
        (Hsave_idle : Ctrl.PS.Rp.in_flight (Ctrl.cu_stor s) = false)
        (Hred : has_reducible_pair s) :
      exists a1 a2,
        Ctrl.PG.Rp.get_res_of (Ctrl.PG.Rp.step (Ctrl.cu_stor s) None) = GPair a1 a2.
    Proof.
      (* The quiescent idle cycle preserves the stored pairs. *)
      assert (Hstored : Stor.stored (Ctrl.PG.Rp.step (Ctrl.cu_stor s) None)
                     = Stor.stored (Ctrl.cu_stor s)).
      { exact (Stor.idle_preserves_stored (Ctrl.cu_stor s) Hidle Hsave_idle). }
      (* has_reducible_pair: the snapshot has a pair. *)
      unfold has_reducible_pair, Core.has_reducible_pair in Hred.
      unfold Ctrl.ctl_has_reducible_pair in Hred.
      assert (Hne : Stor.stored (Ctrl.cu_stor s) <> nil).
      { intro Hnil.
        rewrite Hnil in Hred.
        cbn in Hred.
        discriminate Hred. }
      (* So the post-idle storage has a pair. *)
      assert (Hne2 : Stor.stored (Ctrl.PG.Rp.step (Ctrl.cu_stor s) None) <> nil).
      { intro Hnil. rewrite Hstored in Hnil. exact (Hne Hnil). }
      (* get_none_empty: stored <> nil implies get_pair returns Some. *)
      assert (Hsome : snd (Stor.get_pair (Ctrl.PG.Rp.step (Ctrl.cu_stor s) None)) <> None).
      { intro Hnone.
        pose proof (Stor.get_none_empty (Ctrl.PG.Rp.step (Ctrl.cu_stor s) None)) as Hge.
        assert (Hnil : Stor.stored (Ctrl.PG.Rp.step (Ctrl.cu_stor s) None) = nil).
        { apply (proj1 Hge). exact Hnone. }
        exact (Hne2 Hnil). }
      (* get_res_of s1 = GPair (since get_pair s1 = (_, Some _)). *)
      unfold Ctrl.PG.Rp.get_res_of.
      destruct (Stor.get_pair (Ctrl.PG.Rp.step (Ctrl.cu_stor s) None)) as [s' res].
      destruct res as [pair |].
      - (* res = Some pair: get_res_of = GPair a1 a2. *)
        destruct pair as [a1 a2].
        exists a1, a2.
        cbn. reflexivity.
      - (* res = None: contradicts Hsome. *)
        exfalso.
        exact (Hsome eq_refl).
    Qed.
(** [pstep_done_implies_out]: if a [PG.pstep] transition lands in the
       [Done] phase, then the response was available on the live storage
       [live] (i.e. [Rp.out live (Some tt) <> None]). **Precondition.** The
       request carried by the joint state [st] is the unit get request
       ([req (snd (fst (fst st))) = Some tt]); this is exactly the fact the
       [get_progress] proof supplies (the requester is [NotLoaded] before the
       [Done] phase). **Why it is stated this way.** The [Done] phase is
       reached only from the [Request]/[Wait] phase when the response is
       present; the [CheckReady] and [Done] phases never transition to
       [Done]. Stating the conclusion in terms of [live] (not the joint state
       [st]) lets the proof case-split on [st] (via [refine (match …)])
       without the "variable used in conclusion" restriction that blocks a
       bare [destruct] of a trajectory state inside [get_progress]. The
       conclusion is [<> None] (not [= Some _]) because an anonymous
       existential in a lemma statement is not instantiated by the proof in
       this toolchain (see the project cheatsheet). *)
    Lemma pstep_done_implies_out (st : Ctrl.PG.state) (live : Stor.t)
        (Hreq : Ctrl.PG.Rq.req (snd (fst (fst st))) = Some tt) :
      match fst (Ctrl.PG.pstep st live) with
      | (Ctrl.PG.Done, _, _, _) => True
      | _ => False
      end ->
      Ctrl.PG.Rp.out live (Some tt) <> None.
    Proof.
      intro Hdone.
      (* [Hdone] depends on [st]; revert it so the case analysis on [st]
         updates it in each branch (a bare [destruct st] is rejected with
         "This variable is used in conclusion" because [Hdone] depends on
         [st] while the goal does not). *)
      revert Hdone.
      destruct st as [[[ph rq] stor0] rd0].
      destruct ph as [ | | | ].
      all: intro Hdone.
      - (* CheckReady: phase -> Request/CheckReady, never Done. *)
        unfold Ctrl.PG.pstep.
        cbn in Hdone.
        (* [Hdone] is [match (if ready then Request else CheckReady)
           with Done => True | _ => False end]; case-split on [ready] so
           [cbn] can finish the reduction to [False]. *)
        destruct ((match Ctrl.PG.Rq.req rq with
                   | Some _ => true
                   | None => false end)
                  && negb (Ctrl.PG.Rp.in_flight live)) eqn:Hready.
        + (* ready = true: phase = Request (not Done). *)
          cbn in Hdone.
          exfalso.
          apply Hdone.
        + (* ready = false: phase = CheckReady (not Done). *)
          cbn in Hdone.
          exfalso.
          apply Hdone.
      - (* Request: phase -> Done iff the response is available. *)
        unfold Ctrl.PG.pstep.
        cbn in Hdone.
        (* By the precondition, [req rq = Some tt]. *)
        assert (Hreq_rq : Ctrl.PG.Rq.req rq = Some tt).
        { simpl in Hreq. exact Hreq. }
        rewrite Hreq_rq in Hdone.
        cbn in Hdone.
        destruct (Ctrl.PG.Rp.out live (Some tt)) as [resp | ] eqn:Hout.
        + (* out = Some resp: the response is available. *)
          intro H.
          discriminate H.
        + (* out = None: the phase is Wait, not Done. Contradiction. *)
          exfalso.
          cbn in Hdone.
          apply Hdone.
      - (* Wait: same as Request. *)
        unfold Ctrl.PG.pstep.
        cbn in Hdone.
        assert (Hreq_rq : Ctrl.PG.Rq.req rq = Some tt).
        { simpl in Hreq. exact Hreq. }
        rewrite Hreq_rq in Hdone.
        cbn in Hdone.
        destruct (Ctrl.PG.Rp.out live (Some tt)) as [resp | ] eqn:Hout.
        + (* out = Some resp: the response is available. *)
          intro H.
          discriminate H.
        + (* out = None: the phase is Wait, not Done. Contradiction. *)
          exfalso.
          cbn in Hdone.
          apply Hdone.
      - (* Done: phase -> CheckReady, never Done. *)
        unfold Ctrl.PG.pstep.
        cbn in Hdone.
        (* [Hdone] is [match (match Rp.out live (req rq) with
           Some _ => CheckReady | None => CheckReady end) with
           Done => True | _ => False end]; case-split on [Rp.out] so
           [cbn] can finish the reduction to [False]. *)
        destruct (Ctrl.PG.Rp.out live (Ctrl.PG.Rq.req rq)) eqn:Hout.
        + (* out = Some _: phase = CheckReady (not Done). *)
          cbn in Hdone.
          exfalso.
          apply Hdone.
        + (* out = None: phase = CheckReady (not Done). *)
          cbn in Hdone.
          exfalso.
          apply Hdone.
    Qed.

   (** [first_true]: for a monotone boolean predicate [P] (once true, stays
       true) that is false at 0 and true at [bound], there is a **first** step
       [m <= bound] where [P] becomes true (false at every earlier step). This
       is the well-ordering of [nat] applied to the upward-closed set
       {[k | P k = true]}. *)
   Lemma first_true (P : nat -> bool) (bound : nat)
      (Hmono : forall k, P k = true -> P (S k) = true)
      (H0 : P 0 = false)
      (HB : P bound = true) :
    exists m, m <= bound /\ P m = true /\ (forall j, j < m -> P j = false).
   Proof.
     (* Upward closure: P j = true and j <= k implies P k = true. *)
     assert (Hup : forall j k, j <= k -> P j = true -> P k = true).
     { intros j k Hjk Hpj.
       induction Hjk as [| k' Hjk' IH].
       - assumption.
       - apply Hmono.
         exact IH. }
     (* Move [HB] into the goal so the IH carries the [P b' = true] premise. *)
     revert HB.
     induction bound as [| b' IHb].
     - (* bound = 0: P 0 = true and P 0 = false. Contradiction. *)
       intro HB.
       exfalso.
       rewrite HB in H0.
       discriminate H0.
     - (* bound = S b'. *)
       intro HB. (* HB : P (S b') = true *)
       destruct (P b') eqn:Hpb.
       + (* P b' = true: the first true step is <= b' (use the IH). *)
         pose proof (IHb eq_refl) as Him.
         destruct Him as [m [Hm [Hpm Hj]]].
         exists m.
         split. { lia. }
         split. { assumption. }
         { intros j Hjlt.
           exact (Hj j Hjlt). }
       + (* P b' = false: the first true step is S b'. *)
         exists (S b').
         split. { lia. }
         split. { assumption. }
         { intros j Hjlt.
           assert (Hjb : j <= b'). { lia. }
           assert (Hpjfalse : P j = false).
           { destruct (P j) eqn:Hpf.
             + (* P j = true: contradicts Hup + Hpb. *)
               exfalso.
               pose proof (Hup j b' Hjb Hpf) as Hpbtrue.
               rewrite Hpb in Hpbtrue.
               discriminate Hpbtrue.
             + (* P j = false. *)
               reflexivity. }
           assumption. }
   Qed.

   (** The loader requester has a pending request ([req = Some _]) exactly when
       its aux is [NotLoaded] ([req (Loaded _) = None]). Used by the phase/aux
       invariant below. *)
   Lemma loader_req_some_notloaded (rq : Ctrl.PG.Rq.t) :
     Ctrl.PG.Rq.req rq = Some tt -> rq = NotLoaded.
   Proof.
     destruct rq as [ | Hlp].
     - intros. reflexivity.
     - intros H. cbn in H. discriminate H.
   Qed.

   (** [pq_req_wait_notloaded]: in the Get protocol trajectory [PQ], whenever
       the phase is [Request] or [Wait], the requester aux is [NotLoaded].
       **Why.** The phase enters [Request] only from [CheckReady] with a pending
       request (which, for the loader, means the aux is [NotLoaded]); the aux is
       constant across [Request]/[Wait] (the loader's [Rq.step] is the identity)
       and changes only on a [Done]-phase [consume], after which the phase is
       [CheckReady] (never [Request]/[Wait]). *)
   Lemma pq_req_wait_notloaded (stor0 : Stor.t) (rd0 : Rd.t) (live0 : Stor.t) (n : nat) :
     forall (st : Ctrl.PG.state) (live : Stor.t),
       Ctrl.PG.PQ NotLoaded stor0 rd0 live0 n = (st, live) ->
       match fst (fst (fst st)) with
       | Ctrl.PG.Request | Ctrl.PG.Wait => snd (fst (fst st)) = NotLoaded
       | _ => True
       end.
   Proof.
     induction n as [| n IH]; intros st live Hpn.
     - (* n = 0: PQ ... 0 = ((Request, NotLoaded, stor0, rd0), live0). *)
       cbn in Hpn.
       injection Hpn.
       intros Hlive Hst.
       subst st.
       cbn. reflexivity.
     - (* n = S n: the state at step S n is one pstep after the state at step n. *)
       destruct (Ctrl.PG.PQ NotLoaded stor0 rd0 live0 n) as [st_n live_n] eqn:Hpn_n.
       (* IH at step n: the phase/aux invariant for the state at step n.
          (Asserted BEFORE destructing st_n, so the pair is not flattened.) *)
       assert (IHn : match fst (fst (fst st_n)) with
                     | Ctrl.PG.Request | Ctrl.PG.Wait => snd (fst (fst st_n)) = NotLoaded
                     | _ => True end).
       { apply (IH st_n live_n). reflexivity. }
       (* The goal's [st] is the pstep-successor of [st_n] (the PQ S-case).
          Expand PQ (S n) via PQ_S, then substitute PQ n = (st_n, live_n). *)
       pose proof (PQ_S NotLoaded stor0 rd0 live0 n) as Hpn_S.
       rewrite Hpn_S in Hpn.
       rewrite Hpn_n in Hpn.
       cbn in Hpn.
       destruct (Ctrl.PG.pstep st_n live_n) as [st' resp_in] eqn:Hps.
       cbn in Hpn.
       injection Hpn.
       intros Hst Hlive.
       subst st.
       (* Relate st' to fst (pstep st_n live_n) via Hps (BEFORE destructing st_n,
          so st_n is still in scope). *)
       assert (Hst_eq : fst (Ctrl.PG.pstep st_n live_n) = st').
       { rewrite Hps. cbn. reflexivity. }
       rewrite <- Hst_eq.
       (* Now destruct st_n to get the phase/aux at step n. *)
       destruct st_n as [[[ph_n rq_n] stor_n] rd_n].
       simpl in IHn.
       (* Case-split on the phase at step n. In each branch, cbn reduces pstep
          (st_n and ph_n are destructed), then case-split on rq_n. *)
       destruct ph_n as [ | | | ].
       + (* ph_n = CheckReady: phase' = Request iff (req rq_n = Some _) && negb (in_flight live_n). *)
         cbn.
         destruct rq_n as [ | Hlp].
         * (* rq_n = NotLoaded: req = Some tt; phase' = Request iff negb (in_flight live_n).
              in_flight=true -> CheckReady (vacuous); in_flight=false -> Request,
              need step NotLoaded = NotLoaded (loader step is identity). *)
           cbn.
           destruct (Ctrl.PG.Rp.in_flight live_n); cbn; reflexivity.
         * (* rq_n = Loaded: req = None; not ready; phase' = CheckReady. Vacuous. *)
           cbn. reflexivity.
       + (* ph_n = Request: phase' = Done (out = Some _) or Wait (out = None). *)
         cbn.
         destruct rq_n as [ | Hlp].
         * (* rq_n = NotLoaded: req = Some tt; phase' = Done (out=Some, vacuous)
              or Wait (out=None, need step NotLoaded = NotLoaded). *)
           cbn.
           destruct (Ctrl.PG.Rp.out live_n (Some tt)); cbn; reflexivity.
         * (* rq_n = Loaded: contradicts IHn (ph_n = Request => rq_n = NotLoaded). *)
           discriminate IHn.
       + (* ph_n = Wait: same as Request. *)
         cbn.
         destruct rq_n as [ | Hlp].
         * (* rq_n = NotLoaded: req = Some tt; phase' = Done (out=Some, vacuous)
              or Wait (out=None, need step NotLoaded = NotLoaded). *)
           cbn.
           destruct (Ctrl.PG.Rp.out live_n (Some tt)); cbn; reflexivity.
         * (* rq_n = Loaded: contradicts IHn (ph_n = Wait => rq_n = NotLoaded). *)
           discriminate IHn.
       + (* ph_n = Done: phase' = CheckReady (both out-branches). Vacuous. *)
         cbn.
         destruct (Ctrl.PG.Rp.out live_n (Ctrl.PG.Rq.req rq_n)); cbn; reflexivity.
   Qed.

   (** [pq_req_wait_notloaded']: the phase/aux invariant stated directly for the
       [PQ] trajectory (no need to name the state). Used by [get_progress] to
       contradict a [Loaded] aux in the [Request]/[Wait] phase. *)
   Lemma pq_req_wait_notloaded' (stor0 : Stor.t) (rd0 : Rd.t) (live0 : Stor.t) (n : nat) :
     match fst (fst (fst (fst (Ctrl.PG.PQ NotLoaded stor0 rd0 live0 n)))) with
     | Ctrl.PG.Request | Ctrl.PG.Wait =>
         snd (fst (fst (fst (Ctrl.PG.PQ NotLoaded stor0 rd0 live0 n)))) = NotLoaded
     | _ => True
     end.
   Proof.
     destruct (Ctrl.PG.PQ NotLoaded stor0 rd0 live0 n) as [st live] eqn:Hpn.
     apply (pq_req_wait_notloaded stor0 rd0 live0 n st live).
     exact Hpn.
   Qed.

(** [get_progress]: the **Get-phase progress** lemma. From a
       [well_configured] state in [CtlGet] with the get protocol at its entry
       ([init_get_proto]) and a reducible pair present, the controller reaches
       [CtlPrepare] within [cycle_bound (Rp.step (cu_stor s) None) (Some tt) + 5]
       composite [step]s. **Why it holds.** The get protocol's aux state becomes
       [Loaded] exactly when the get response is [GPair]; the quiescent idle
       cycle (the [CheckReady] [None]-step) preserves the stored pairs
       ([idle_preserves_stored]), so the snapshot's reducible pair survives to
       the post-[CheckReady] live storage and the response is [GPair]
       ([get_response_gpair]). The aux is monotone ([pg_is_loaded_mono]), so
       [first_true] gives the first step [m] where it is [Loaded]; while it
       stays [NotLoaded] the controller stays in [CtlGet]
       ([get_stay_when_notloaded]), and at step [m] it advances to [CtlPrepare]. *)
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
      intros Hwc Hctl Hproto Hred.
      set (gst := Ctrl.init_get_proto s).
      change (Ctrl.PLGet (Ctrl.init_get_proto s)) with (Ctrl.PLGet gst) in Hproto.
      (* Extract the quiescence facts from well_configured (CtlGet case). *)
      unfold well_configured, Core.well_configured in Hwc.
      rewrite Hctl in Hwc.
      cbn in Hwc.
      destruct Hwc as [Hidle [Hidle2 [Hsave_idle _]]].
      (* The get request. *)
      assert (Hreq : Ctrl.PG.Rq.req NotLoaded = Some tt).
      { cbn. reflexivity. }
      (* pprogress: the protocol reaches Done within the bound. *)
      pose proof (Ctrl.PG.pprogress NotLoaded (Ctrl.cu_stor s)
                 (Loader.rd_state (Ctrl.cu_load s))
                 (Ctrl.PG.Rp.step (Ctrl.cu_stor s) None) tt Hreq Hidle2) as Hprog.
      destruct Hprog as [c [Hcb [Hdone [Hcpos [Hconn Hph_c']]]]].
      set (P := fun j : nat => pg_is_loaded (fst (get_traj gst (Ctrl.cu_stor s) j))).
      (* P 0 = false: the aux is NotLoaded at step 0 (gst's aux is NotLoaded). *)
      assert (H0 : P 0 = false).
      { unfold P.
        assert (Hbase : get_traj gst (Ctrl.cu_stor s) 0 = (gst, Ctrl.cu_stor s)).
        { reflexivity. }
        rewrite Hbase.
        assert (Hfst : fst (gst, Ctrl.cu_stor s) = gst).
        { reflexivity. }
        rewrite Hfst.
        (* Show the aux of gst is NotLoaded. *)
        assert (Haux : pg_aux gst = NotLoaded).
        { unfold pg_aux.
          change (snd (fst (fst gst)) = NotLoaded).
          change (gst) with (Ctrl.PG.CheckReady, NotLoaded, Ctrl.cu_stor s, Loader.rd_state (Ctrl.cu_load s)).
          cbn.
          reflexivity. }
        unfold pg_is_loaded.
        rewrite Haux.
        cbn.
        reflexivity. }
      (* Monotonicity: the aux, once Loaded, stays Loaded along get_traj. *)
      assert (Hmono : forall k, P k = true -> P (S k) = true).
      { intros k Hpk.
        unfold P.
        rewrite (get_traj_S gst (Ctrl.cu_stor s) k).
        repeat (rewrite let_pair_eq).
        cbn.
        apply pg_is_loaded_mono.
        exact Hpk. }
      (* Subtask A: c > 0 (PQ 0 is Request, not Done) + expand PQ … c via PQ_S. *)
      destruct c as [| c'].
      * (* c = 0: PQ … 0 is in the Request phase, not Done. Contradiction. *)
        cbn in Hdone.
        exfalso.
        apply Hdone.
      * (* c = S c'. Subtask B: show the aux at PQ … (S c' + 1) is Loaded. *)
        set (live0 := Ctrl.PG.Rp.step (Ctrl.cu_stor s) None).
        set (f := fun s' : Stor.t => Stor.step s' (Some tt) None).
        change (Ctrl.PG.Rp.step (Ctrl.cu_stor s) None) with live0 in Hdone.
        (* The live storage at step S c' is iter f (S c') live0. *)
        set (live_c := iter f (S c') live0).
        (* Subtask B: case-split on the phase of PQ … c' IN THE MAIN GOAL
           (allowed: the goal does not depend on c'). This extracts the
           transition-to-Done fact (Hout_prev) in the surviving branches. *)
        pose proof (PQ_S NotLoaded (Ctrl.cu_stor s)
                  (Loader.rd_state (Ctrl.cu_load s)) live0 c') as Hexp.
        unfold Ctrl.PG.is_done_at in Hdone.
        rewrite Hexp in Hdone.
        repeat (rewrite let_pair_eq in Hdone).
        destruct (Ctrl.PG.PQ NotLoaded (Ctrl.cu_stor s)
                  (Loader.rd_state (Ctrl.cu_load s)) live0 c')
          as [state_c' live_prev] eqn:Hdestr.
        destruct state_c' as [[[ph rq_c] _stor] _rd].
        (* Hlive: the live storage at step c' is the held-request iter
           trajectory (the pprogress connection Hconn, with c - 1 = c'). *)
        assert (Hlive : live_prev = iter f c' live0).
        { assert (Hsub' : S c' - 1 = c').
          { cbn. rewrite Nat.sub_0_r. reflexivity. }
          rewrite Hsub' in Hconn.
          change (Ctrl.PG.Rp.step (Ctrl.cu_stor s) None) with live0 in Hconn.
          assert (Hsnd : snd (Ctrl.PG.PQ NotLoaded (Ctrl.cu_stor s)
                                (Loader.rd_state (Ctrl.cu_load s)) live0 c') = live_prev).
          { rewrite Hdestr. simpl. reflexivity. }
          rewrite Hsnd in Hconn.
          exact Hconn. }
        destruct ph as [ | | | ].
        + (* CheckReady: pstep goes to Request/CheckReady, never Done. Contradiction. *)
          unfold Ctrl.PG.pstep in Hdone.
          cbn in Hdone.
          exfalso.
          assert (Hcr : match (if (match Ctrl.PG.Rq.req rq_c with Some _ => true | None => false end && negb (Ctrl.PG.Rp.in_flight live_prev)) then Ctrl.PG.Request else Ctrl.PG.CheckReady) with Ctrl.PG.Done => True | _ => False end = False).
          { destruct (Ctrl.PG.Rq.req rq_c).
            - destruct (Ctrl.PG.Rp.in_flight live_prev).
              + cbn. reflexivity.
              + cbn. reflexivity.
            - cbn. reflexivity. }
          rewrite Hcr in Hdone. apply Hdone.
        + (* Request: pstep goes to Done iff the response is available. *)
          unfold Ctrl.PG.pstep in Hdone.
          cbn in Hdone.
          destruct rq_c as [ | Hlp].
          - (* rq_c = NotLoaded: req = Some tt. Hdone forces the response. *)
            rewrite Hreq in Hdone.
            assert (Hout_prev : exists r, Ctrl.PG.Rp.out live_prev (Some tt) = Some r).
            { destruct (Ctrl.PG.Rp.out live_prev (Some tt)) as [r' | ] eqn:Hout.
              - eexists r'. reflexivity.
              - exfalso. cbn in Hdone. exact Hdone. }
            destruct Hout_prev as [r_prev Hr_prev].
            (* C: response available at step c. *)
            assert (Hout_c : Ctrl.PG.Rp.out (iter f (S c') live0) (Some tt) = Some r_prev).
            { unfold Ctrl.PG.Rp.out in Hr_prev.
              simpl in Hr_prev.
              rewrite Hlive in Hr_prev.
              assert (Hle : c' <= S c'). { lia. }
              pose proof (Stor.stable_get live0 (Some tt) None c' (S c') Hle) as Hstable.
              destruct (Stor.get_out (iter (fun s' => Stor.step s' (Some tt) None) c' live0) (Some tt) None) as [r | ] eqn:Hout0.
              - (* Some r: the response is available at c'; by stability it is at S c'. *)
                (* Put Hr_prev in the explicit-lambda form Hout0 / Hstable use
                   (f is a set binding; rewrite does not zeta-match it here). *)
                change (iter f c' live0) with
                       (iter (fun s' : Stor.t => Stor.step s' (Some tt) None) c' live0) in Hr_prev.
                rewrite Hout0 in Hr_prev.
                injection Hr_prev. intros. subst r.
                exact Hstable.
              - (* None: contradicts Hr_prev (the response is Some r_prev at c'). *)
                exfalso.
                change (iter f c' live0) with
                       (iter (fun s' : Stor.t => Stor.step s' (Some tt) None) c' live0) in Hr_prev.
                rewrite Hout0 in Hr_prev.
                discriminate Hr_prev. }
            (* D: response pinned to get_res_of live0. *)
            (* The response at S c' is Some r_prev (Hout_c). Pin r_prev to
               get_res_of live0. *)
            assert (Hpin : r_prev = Ctrl.PG.Rp.get_res_of live0).
            { pose proof (Ctrl.PG.Rp.get_out_correct_on_traj live0 (S c') r_prev) as Hcorr.
              apply Hcorr.
              unfold Ctrl.PG.Rp.out, Ctrl.PG.Rp.step in Hout_c.
              change (Stor.get_out (iter (fun s' => Stor.step s' (Some tt) None) (S c') live0) (Some tt) None = Some r_prev) in Hout_c.
              exact Hout_c. }
            (* E: response is GPair. *)
            pose proof (get_response_gpair s Hidle Hsave_idle Hred) as Hgp.
            destruct Hgp as [a1 [a2 Hgp]].
            change (Ctrl.PG.Rp.get_res_of (Ctrl.PG.Rp.step (Ctrl.cu_stor s) None) = GPair a1 a2) in Hgp.
            change (Ctrl.PG.Rp.step (Ctrl.cu_stor s) None) with live0 in Hgp.
            rewrite Hgp in Hpin.
            (* F: aux Loaded at PQ (c+1). The aux at PQ … c is NotLoaded (rq_c),
               so pstep in the Done phase consumes g = GPair a1 a2 and sets
               the aux to Loaded (a1, a2). *)
            assert (Haux_loaded : pg_is_loaded (fst (Ctrl.PG.PQ NotLoaded (Ctrl.cu_stor s)
                                            (Loader.rd_state (Ctrl.cu_load s)) live0 ((S c') + 1))) = true).
            { (* The phase at S c' is Done (Hdone). The Done phase preserves
               the aux, so the aux at S (S c') equals the aux at S c',
               which is Loaded (set by the Request->Done pstep). *)
              unfold pg_is_loaded.
              rewrite (Nat.add_1_r (S c')).
              pose proof (PQ_S NotLoaded (Ctrl.cu_stor s) (Loader.rd_state (Ctrl.cu_load s)) live0 (S c')) as Hexp2.
              rewrite Hexp2.
              repeat (rewrite let_pair_eq).
              (* Expand PQ (S c') one more level (Hexp) so the goal contains PQ c',
                 then substitute the concrete state at c' (Request/Wait, NotLoaded, ...). *)
              rewrite Hexp.
              repeat (rewrite let_pair_eq).
              unfold Ctrl.PG.pstep.
              cbn.
              (* Reduce the inner pstep (at c'): out = Some r_prev (Hr_prev),
                 so phase' = Done, rq' = step NotLoaded = NotLoaded. *)
              rewrite Hr_prev.
              cbn.
              (* The state at S c' is now (Done, NotLoaded, _stor, _rd) and the
                 outer pstep is in the Done phase with aux NotLoaded. Its aux is
                 consume NotLoaded s if Rp.out (Rp.step live_prev (Some tt))
                 (Some tt) = Some s, else NotLoaded. Show the live storage at
                 S c' is iter f (S c') live0. *)
              assert (iter_S : forall (A : Type) (f : A -> A) (n' : nat) (a : A),
                       iter f (S n') a = iter f n' (f a)).
              { intros. reflexivity. }
              assert (iter_comm : forall (A : Type) (h : A -> A) (k : nat) (a : A),
                       iter h k (h a) = h (iter h k a)).
              { intros A h k a.
                revert a. induction k; intros a; cbn; auto. }
              assert (HliveS : Ctrl.PG.Rp.step live_prev (Some tt) = iter f (S c') live0).
              { change (Ctrl.PG.Rp.step live_prev (Some tt)) with (f live_prev).
                rewrite Hlive.
                rewrite (iter_S _ f c' live0).
                rewrite (iter_comm _ f c' live0).
                reflexivity. }
              rewrite HliveS.
              (* The response at iter f (S c') live0 is GPair a1 a2. *)
              rewrite Hout_c.
              rewrite Hpin.
              cbn.
              reflexivity. }
            (* G: P (c+2) = true. *)
            assert (Hloaded : P ((S c') + 2) = true).
            { unfold P.
              (* (S c') + 2 and S ((S c') + 1) are not definitionally equal (nat
                 addition recurses on the first argument), so align the goal's
                 count with Htraj's LHS count before applying the bridge. *)
              assert (Hcnt : (S c') + 2 = S ((S c') + 1)). { lia. }
              rewrite Hcnt.
              (* rewrite does not zeta/delta-reduce the gst set-binding when
                 matching Htraj's LHS, so make the explicit tuple appear. *)
              change (gst) with (Ctrl.PG.CheckReady, NotLoaded, Ctrl.cu_stor s,
                                 Loader.rd_state (Ctrl.cu_load s)).
              pose proof (get_traj_from_checkready (Ctrl.cu_stor s)
                       (Loader.rd_state (Ctrl.cu_load s)) (Ctrl.cu_stor s) ((S c') + 1)
                       Hreq Hidle) as Htraj.
              change (Ctrl.PG.Rp.step (Ctrl.cu_stor s) None) with live0 in Htraj.
              rewrite Htraj.
              exact Haux_loaded. }
            (* Tail: first_true, get_stay_when_notloaded, step_get_eval, bound. *)
            pose proof (first_true P ((S c') + 2) Hmono H0 Hloaded) as Hfirst.
            destruct Hfirst as [m [Hm [Hpm Hj]]].
            (* m > 0: P m = true and P 0 = false. Needed to relate j <= m - 1
               and j < m (nat subtraction truncates at 0). *)
            assert (Hmneq0 : m <> 0).
            { intro Hm0. subst m. rewrite H0 in Hpm. discriminate Hpm. }
            assert (Hmpos : 0 < m). { lia. }
            (* Narrow Hj (j < m) to the j <= m - 1 bound get_stay needs. *)
            assert (Haux_false : forall j, j <= m - 1 -> P j = false).
            { intros j Hjle.
              assert (Hjlt : j < m). { lia. }
              exact (Hj j Hjlt). }
            pose proof (get_stay_when_notloaded s gst (m - 1) Hctl Hproto Haux_false) as Hstay.
            assert (Hm1le : m - 1 <= m - 1). { lia. }
            pose proof (Hstay (m - 1) Hm1le) as Hctl_m1.
            exists m.
            set (CB := Ctrl.PG.Rp.cycle_bound (Ctrl.PG.Rp.step (Ctrl.cu_stor s) None) (Some tt)).
            change (Ctrl.PG.Rp.cycle_bound live0 (Some tt) + 5) with (CB + 5).
            change (Ctrl.PG.Rp.cycle_bound (Ctrl.PG.Rp.step (Ctrl.cu_stor s) None) (Some tt)) with CB in Hcb.
            repeat split.
            { assert (Hmid : S c' + 2 <= CB + 5). { lia. }
              exact (Nat.le_trans _ _ _ Hm Hmid). }
            { intros k Hk. apply (Hstay k). lia. }
            (* cu_ctl (iter step m s) = CtlPrepare. *)
            assert (HmS : m = S (m - 1)). { lia. }
              (* Bridge: proto + storage at step m-1 match the trajectory. *)
              pose proof (get_bridge s gst (m - 1) Hctl Hproto Hstay) as Hbr.
              repeat (rewrite let_pair_eq in Hbr).
              cbn in Hbr.
              destruct Hbr as [Hproto_m1 Hstor_m1].
              (* cu_drive advances the proto by one pstep (CtlGet branch). *)
              assert (Hproto_drive : Ctrl.cu_proto (Ctrl.cu_drive (iter step (m - 1) s))
                               = Ctrl.PLGet (fst (get_traj gst (Ctrl.cu_stor s) m))).
              { unfold Ctrl.cu_drive.
                rewrite Hctl_m1, Hproto_m1, Hstor_m1.
                repeat (rewrite let_pair_eq).
                pose proof (get_traj_S gst (Ctrl.cu_stor s) (m - 1)) as HtrajS.
                assert (Htraj_m : get_traj gst (Ctrl.cu_stor s) m
                                 = get_traj gst (Ctrl.cu_stor s) (S (m - 1))).
                { f_equal. exact HmS. }
                rewrite Htraj_m.
                rewrite HtrajS.
                cbn.
                repeat (rewrite let_pair_eq).
                reflexivity. }
              (* ctl_get_done (cu_drive (iter step (m-1) s)) = true. *)
              assert (Hdone_drive : Ctrl.ctl_get_done (Ctrl.cu_drive (iter step (m - 1) s)) = true).
              { unfold Ctrl.ctl_get_done, Ctrl.get_aux.
                rewrite Hproto_drive.
                unfold P in Hpm.
                destruct (pg_aux (fst (get_traj gst (Ctrl.cu_stor s) m))) as [ | Hlp] eqn:Haux_eq.
                + unfold pg_is_loaded in Hpm.
                  rewrite Haux_eq in Hpm.
                  cbn in Hpm.
                  discriminate Hpm.
                + unfold pg_aux in Haux_eq.
                  rewrite Haux_eq.
                  cbn.
                  reflexivity. }
              (* cu_ctl (iter step m s) = CtlPrepare. *)
              assert (Hph : Ctrl.cu_ctl (Ctrl.cu_drive (iter step (m - 1) s)) = CtlGet).
              { unfold Ctrl.cu_drive.
                rewrite Hctl_m1, Hproto_m1.
                repeat (rewrite let_pair_eq).
                cbn.
                reflexivity. }
              assert (iter_comm : forall (A : Type) (h : A -> A) (k : nat) (a : A),
                       iter h k (h a) = h (iter h k a)).
              { intros A h k a. revert a. induction k; intros a; cbn; auto. }
              pose proof (step_get_eval (iter step (m - 1) s) Hph) as Hsge.
              rewrite HmS.
              cbn.
              rewrite (iter_comm _ step (m - 1) s).
              rewrite Hsge.
              rewrite Hdone_drive.
              cbn.
              reflexivity.
          - (* rq_c = Loaded: contradicts pq_req_wait_notloaded (the phase at
               step c' is Request/Wait by Hph_c', so the aux is NotLoaded). *)
            pose proof (pq_req_wait_notloaded' (Ctrl.cu_stor s)
                       (Loader.rd_state (Ctrl.cu_load s)) live0 c') as Hinv.
            rewrite Hdestr in Hinv.
            cbn in Hinv.
            discriminate Hinv.
        + (* Wait: same transition-to-Done logic as Request. *)
          unfold Ctrl.PG.pstep in Hdone.
          cbn in Hdone.
          destruct rq_c as [ | Hlp].
          - (* rq_c = NotLoaded: req = Some tt. Hdone forces the response. *)
            assert (Hout_prev : exists r, Ctrl.PG.Rp.out live_prev (Some tt) = Some r).
            { destruct (Ctrl.PG.Rp.out live_prev (Some tt)) as [r' | ] eqn:Hout.
              - eexists r'. reflexivity.
              - exfalso. rewrite Hreq in Hdone. rewrite Hout in Hdone. cbn in Hdone. exact Hdone. }
            destruct Hout_prev as [r_prev Hr_prev].
            assert (Hout_c : Ctrl.PG.Rp.out (iter f (S c') live0) (Some tt) = Some r_prev).
            { unfold Ctrl.PG.Rp.out in Hr_prev.
              simpl in Hr_prev.
              rewrite Hlive in Hr_prev.
              assert (Hle : c' <= S c'). { lia. }
              pose proof (Stor.stable_get live0 (Some tt) None c' (S c') Hle) as Hstable.
              destruct (Stor.get_out (iter (fun s' => Stor.step s' (Some tt) None) c' live0) (Some tt) None) as [r | ] eqn:Hout0.
              - (* Some r: the response is available at c'; by stability it is at S c'. *)
                change (iter f c' live0) with
                       (iter (fun s' : Stor.t => Stor.step s' (Some tt) None) c' live0) in Hr_prev.
                rewrite Hout0 in Hr_prev.
                injection Hr_prev. intros. subst r.
                exact Hstable.
              - (* None: contradicts Hr_prev (the response is Some r_prev at c'). *)
                exfalso.
                change (iter f c' live0) with
                       (iter (fun s' : Stor.t => Stor.step s' (Some tt) None) c' live0) in Hr_prev.
                rewrite Hout0 in Hr_prev.
                discriminate Hr_prev. }
            (* The response at S c' is Some r_prev (Hout_c). Pin r_prev to
               get_res_of live0. *)
            assert (Hpin : r_prev = Ctrl.PG.Rp.get_res_of live0).
            { pose proof (Ctrl.PG.Rp.get_out_correct_on_traj live0 (S c') r_prev) as Hcorr.
              apply Hcorr.
              unfold Ctrl.PG.Rp.out, Ctrl.PG.Rp.step in Hout_c.
              change (Stor.get_out (iter (fun s' => Stor.step s' (Some tt) None) (S c') live0) (Some tt) None = Some r_prev) in Hout_c.
              exact Hout_c. }
            pose proof (get_response_gpair s Hidle Hsave_idle Hred) as Hgp.
            destruct Hgp as [a1 [a2 Hgp]].
            change (Ctrl.PG.Rp.get_res_of (Ctrl.PG.Rp.step (Ctrl.cu_stor s) None) = GPair a1 a2) in Hgp.
            change (Ctrl.PG.Rp.step (Ctrl.cu_stor s) None) with live0 in Hgp.
            rewrite Hgp in Hpin.
            assert (Haux_loaded : pg_is_loaded (fst (Ctrl.PG.PQ NotLoaded (Ctrl.cu_stor s)
                                            (Loader.rd_state (Ctrl.cu_load s)) live0 ((S c') + 1))) = true).
            { (* The phase at S c' is Done (Hdone). The Done phase preserves
               the aux, so the aux at S (S c') equals the aux at S c',
               which is Loaded (set by the Request->Done pstep). *)
              unfold pg_is_loaded.
              rewrite (Nat.add_1_r (S c')).
              pose proof (PQ_S NotLoaded (Ctrl.cu_stor s) (Loader.rd_state (Ctrl.cu_load s)) live0 (S c')) as Hexp2.
              rewrite Hexp2.
              repeat (rewrite let_pair_eq).
              (* Expand PQ (S c') one more level (Hexp) so the goal contains PQ c',
                 then substitute the concrete state at c' (Request/Wait, NotLoaded, ...). *)
              rewrite Hexp.
              repeat (rewrite let_pair_eq).
              unfold Ctrl.PG.pstep.
              cbn.
              (* Reduce the inner pstep (at c'): out = Some r_prev (Hr_prev),
                 so phase' = Done, rq' = step NotLoaded = NotLoaded. *)
              rewrite Hr_prev.
              cbn.
              (* The state at S c' is now (Done, NotLoaded, _stor, _rd) and the
                 outer pstep is in the Done phase with aux NotLoaded. Its aux is
                 consume NotLoaded s if Rp.out (Rp.step live_prev (Some tt))
                 (Some tt) = Some s, else NotLoaded. Show the live storage at
                 S c' is iter f (S c') live0. *)
              assert (iter_S : forall (A : Type) (f : A -> A) (n' : nat) (a : A),
                       iter f (S n') a = iter f n' (f a)).
              { intros. reflexivity. }
              assert (iter_comm : forall (A : Type) (h : A -> A) (k : nat) (a : A),
                       iter h k (h a) = h (iter h k a)).
              { intros A h k a.
                revert a. induction k; intros a; cbn; auto. }
              assert (HliveS : Ctrl.PG.Rp.step live_prev (Some tt) = iter f (S c') live0).
              { change (Ctrl.PG.Rp.step live_prev (Some tt)) with (f live_prev).
                rewrite Hlive.
                rewrite (iter_S _ f c' live0).
                rewrite (iter_comm _ f c' live0).
                reflexivity. }
              rewrite HliveS.
              (* The response at iter f (S c') live0 is GPair a1 a2. *)
              rewrite Hout_c.
              rewrite Hpin.
              cbn.
              reflexivity. }
            assert (Hloaded : P ((S c') + 2) = true).
            { unfold P.
              (* (S c') + 2 and S ((S c') + 1) are not definitionally equal (nat
                 addition recurses on the first argument), so align the goal's
                 count with Htraj's LHS count before applying the bridge. *)
              assert (Hcnt : (S c') + 2 = S ((S c') + 1)). { lia. }
              rewrite Hcnt.
              (* rewrite does not zeta/delta-reduce the gst set-binding when
                 matching Htraj's LHS, so make the explicit tuple appear. *)
              change (gst) with (Ctrl.PG.CheckReady, NotLoaded, Ctrl.cu_stor s,
                                 Loader.rd_state (Ctrl.cu_load s)).
              pose proof (get_traj_from_checkready (Ctrl.cu_stor s)
                       (Loader.rd_state (Ctrl.cu_load s)) (Ctrl.cu_stor s) ((S c') + 1)
                       Hreq Hidle) as Htraj.
              change (Ctrl.PG.Rp.step (Ctrl.cu_stor s) None) with live0 in Htraj.
              rewrite Htraj.
              exact Haux_loaded. }
            pose proof (first_true P ((S c') + 2) Hmono H0 Hloaded) as Hfirst.
            destruct Hfirst as [m [Hm [Hpm Hj]]].
            (* m > 0: P m = true and P 0 = false. Needed to relate j <= m - 1
               and j < m (nat subtraction truncates at 0). *)
            assert (Hmneq0 : m <> 0).
            { intro Hm0. subst m. rewrite H0 in Hpm. discriminate Hpm. }
            assert (Hmpos : 0 < m). { lia. }
            (* Narrow Hj (j < m) to the j <= m - 1 bound get_stay needs. *)
            assert (Haux_false : forall j, j <= m - 1 -> P j = false).
            { intros j Hjle.
              assert (Hjlt : j < m). { lia. }
              exact (Hj j Hjlt). }
            pose proof (get_stay_when_notloaded s gst (m - 1) Hctl Hproto Haux_false) as Hstay.
            assert (Hm1le : m - 1 <= m - 1). { lia. }
            pose proof (Hstay (m - 1) Hm1le) as Hctl_m1.
            exists m.
            set (CB := Ctrl.PG.Rp.cycle_bound (Ctrl.PG.Rp.step (Ctrl.cu_stor s) None) (Some tt)).
            change (Ctrl.PG.Rp.cycle_bound live0 (Some tt) + 5) with (CB + 5).
            change (Ctrl.PG.Rp.cycle_bound (Ctrl.PG.Rp.step (Ctrl.cu_stor s) None) (Some tt)) with CB in Hcb.
            repeat split.
            { assert (Hmid : S c' + 2 <= CB + 5). { lia. }
              exact (Nat.le_trans _ _ _ Hm Hmid). }
            { intros k Hk. apply (Hstay k). lia. }
            assert (HmS : m = S (m - 1)). { lia. }
              pose proof (get_bridge s gst (m - 1) Hctl Hproto Hstay) as Hbr.
              repeat (rewrite let_pair_eq in Hbr).
              cbn in Hbr.
              destruct Hbr as [Hproto_m1 Hstor_m1].
              assert (Hproto_drive : Ctrl.cu_proto (Ctrl.cu_drive (iter step (m - 1) s))
                               = Ctrl.PLGet (fst (get_traj gst (Ctrl.cu_stor s) m))).
              { unfold Ctrl.cu_drive.
                rewrite Hctl_m1, Hproto_m1, Hstor_m1.
                repeat (rewrite let_pair_eq).
                pose proof (get_traj_S gst (Ctrl.cu_stor s) (m - 1)) as HtrajS.
                assert (Htraj_m : get_traj gst (Ctrl.cu_stor s) m
                                 = get_traj gst (Ctrl.cu_stor s) (S (m - 1))).
                { f_equal. exact HmS. }
                rewrite Htraj_m.
                rewrite HtrajS.
                cbn.
                repeat (rewrite let_pair_eq).
                reflexivity. }
              assert (Hdone_drive : Ctrl.ctl_get_done (Ctrl.cu_drive (iter step (m - 1) s)) = true).
              { unfold Ctrl.ctl_get_done, Ctrl.get_aux.
                rewrite Hproto_drive.
                unfold P in Hpm.
                destruct (pg_aux (fst (get_traj gst (Ctrl.cu_stor s) m))) as [ | Hlp] eqn:Haux_eq.
                + unfold pg_is_loaded in Hpm.
                  rewrite Haux_eq in Hpm.
                  cbn in Hpm.
                  discriminate Hpm.
                + unfold pg_aux in Haux_eq.
                  rewrite Haux_eq.
                  cbn.
                  reflexivity. }
              assert (Hph : Ctrl.cu_ctl (Ctrl.cu_drive (iter step (m - 1) s)) = CtlGet).
              { unfold Ctrl.cu_drive.
                rewrite Hctl_m1, Hproto_m1.
                repeat (rewrite let_pair_eq).
                cbn.
                reflexivity. }
              assert (iter_comm : forall (A : Type) (h : A -> A) (k : nat) (a : A),
                       iter h k (h a) = h (iter h k a)).
              { intros A h k a. revert a. induction k; intros a; cbn; auto. }
              pose proof (step_get_eval (iter step (m - 1) s) Hph) as Hsge.
              rewrite HmS.
              cbn.
              rewrite (iter_comm _ step (m - 1) s).
              rewrite Hsge.
              rewrite Hdone_drive.
              cbn.
              reflexivity.
          - (* rq_c = Loaded: contradicts pq_req_wait_notloaded (the phase at
               step c' is Request/Wait by Hph_c', so the aux is NotLoaded). *)
            pose proof (pq_req_wait_notloaded' (Ctrl.cu_stor s)
                       (Loader.rd_state (Ctrl.cu_load s)) live0 c') as Hinv.
            rewrite Hdestr in Hinv.
            cbn in Hinv.
            discriminate Hinv.
        + (* Done: pstep goes to CheckReady, never Done. Contradiction. *)
          unfold Ctrl.PG.pstep in Hdone.
          cbn in Hdone.
          destruct (Ctrl.PG.Rp.out live_prev (Ctrl.PG.Rq.req rq_c));
          cbn in Hdone; exfalso; apply Hdone.
    Qed.
End MakeInfraGet.
