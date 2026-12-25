(**
 * InfraAlloc — the ALLOC/PA-concern sub-functor of the Organization phase
 * (issue #92).
 *
 * Extracted from [Infra] (which is rewritten as a thin composition in S18):
 * concern **C4 (ALLOC/PA)** — the alloc-protocol trajectory ([alloc_traj]) and
 * its laws ([alloc_traj_S], [PA_PQ_S]), the [pa_*] auxiliary predicates and
 * their monotonicity / progress / reachability lemmas, the alloc-phase
 * inflight / phase / pstep lemmas, and the alloc-trajectory shape lemma
 * ([traj_alloc_shape]).
 *
 * **[traj_alloc_shape] moved here from [InfraSave] (S15).** The shape lemma is
 * a C4 (alloc) lemma — it references the C4 alloc-protocol trajectory and its
 * laws ([alloc_traj], [pa_aux], [alloc_traj_from_checkready],
 * [pa_pq_no_done_before_impl_initial_aux], [PA_PQ_S]) — so it belongs in this
 * module, stated over [InfraAlloc]'s own local aliases (unqualified). It was
 * originally proved in [InfraSave] (instantiating [MakeInfraAlloc] as an [IA]
 * module) but has been relocated here to its C4 home; its sole consumer is the
 * C6 bridge [alloc1_endpoint_alloc_state] (in [InfraBridge]), which references
 * it via its own [IA] module alias.
 *
 * **Two interleaved fragments reunited.** In [Infra], the C4 content was
 * interleaved: the [alloc_traj] Fixpoint sat immediately before the FREE block
 * (C3), and the [pa_*] block was split into two sub-blocks (separated by the
 * SAVE + eval content, C5). This module reunites both fragments in one file
 * (the [alloc_traj] trajectory first, then the [pa_*] block), preserving their
 * internal order.
 *
 * **Why a separate module.** [MakeInfraAlloc] re-establishes the *identical*
 * local aliases from its *own* [Core.MakeCore] instantiation, so the C4
 * lemmas move here **verbatim** (their statements and proof bodies are
 * unchanged): the aliases are definitionally equal to [Infra]'s (same
 * [MakeCore] functor, same parameters). It is a self-contained functor over
 * the part Sigs (the same parameters as [MakeInfra]) and depends only on
 * [Core] — a node in the Organization-phase dependency graph.
 *
 * **No [InfraCore] dependency.** Unlike some sibling sub-functors, the C4
 * lemmas do not use the shared iteration helpers ([iter_S] / [iter_comm] /
 * [iter_add]) or the C1 basic props ([step_ctl] /
 * [cu_drive_preserves_consistent] / [proto_consistent_preserved]), so no
 * [InfraCore] instantiation ([IC] module) is needed.
 *
 * **Temporary duplication.** This subtask is *additive*: the C4 content
 * still lives in [Infra] until S18 deletes it. The two copies are in distinct
 * modules (no name collision) and the build stays green throughout.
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
Require Import ComputeUnitProto.
Require Import Core.

Open Scope nat_scope.
Open Scope bool_scope.

 Module MakeInfraAlloc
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
   Definition alloc_chain := Core.alloc_chain.
   Definition alloc_chain_ok := Core.alloc_chain_ok.
   Definition alloc_loop_bound := Core.alloc_loop_bound.
   Definition alloc_worst_bound := Core.alloc_worst_bound.

   (** [pf_cycle_bound_alloc_chain_mono]: allocating a whole size list does
       not decrease the free responder's [cycle_bound] (iteration of
       [Alloc.cycle_bound_alloc_free_mono] along [alloc_chain]). *)
   Lemma pf_cycle_bound_alloc_chain_mono (a : Alloc.t) (sizes : list nat) :
     Ctrl.PF.Rp.cycle_bound a (Some (0, 0))
       <= Ctrl.PF.Rp.cycle_bound (alloc_chain a sizes) (Some (0, 0)).
   Proof.
     revert a. induction sizes as [| n sizes IH]; intros a.
     - cbn. apply Nat.le_refl.
     - cbn. apply Nat.le_trans with (Ctrl.PF.Rp.cycle_bound (fst (Alloc.alloc a n)) (Some (0, 0))).
       + exact (Alloc.cycle_bound_alloc_free_mono a n (0, 0)).
       + exact (IH (fst (Alloc.alloc a n))).
   Qed.

   (** [pf_cycle_bound_alloc_eq]: the free responder's [cycle_bound] is
       **unchanged** by a pure-core [alloc]: [cycle_bound_step_mono] iterated
       along [corr_alloc]'s handling trajectory gives [<=], and
       [cycle_bound_alloc_free_mono] gives [>=]. Hence [alloc_chain] never
       changes it either (issue #76, A7b). *)
   Lemma pf_cycle_bound_alloc_iter_le (s : Alloc.t) (n k : nat) :
     Ctrl.PF.Rp.cycle_bound
       (iter (fun s' : Alloc.t => Alloc.step s' (Some n) None) k s) (Some (0, 0))
       <= Ctrl.PF.Rp.cycle_bound s (Some (0, 0)).
   Proof.
     induction k as [| k IH].
     - cbn. apply Nat.le_refl.
     - cbn. apply Nat.le_trans with
         (Ctrl.PF.Rp.cycle_bound
            (iter (fun s' : Alloc.t => Alloc.step s' (Some n) None) k s) (Some (0, 0))).
       + rewrite (iter_comm _ (fun s' : Alloc.t => Alloc.step s' (Some n) None) k s).
         unfold Ctrl.PF.Rp.cycle_bound, Ctrl.PF.Rp.step.
         exact (Alloc.cycle_bound_step_mono _ (Some n) None None (Some (0, 0))).
       + exact IH.
   Qed.
   Lemma pf_cycle_bound_alloc_eq (s : Alloc.t) (n : nat) :
     Ctrl.PF.Rp.cycle_bound (fst (Alloc.alloc s n)) (Some (0, 0))
       = Ctrl.PF.Rp.cycle_bound s (Some (0, 0)).
   Proof.
     apply Nat.le_antisymm.
     - destruct (Alloc.corr_alloc s n) as [k [_ [r' [_ [_ Hstate]]]]].
       rewrite <- Hstate. apply pf_cycle_bound_alloc_iter_le.
     - exact (Alloc.cycle_bound_alloc_free_mono s n (0, 0)).
   Qed.

   (** [pf_cycle_bound_alloc_chain_eq]: the free responder's [cycle_bound]
       is unchanged by a whole [alloc_chain] (iteration of
       [pf_cycle_bound_alloc_eq]). *)
   Lemma pf_cycle_bound_alloc_chain_eq (a : Alloc.t) (sizes : list nat) :
     Ctrl.PF.Rp.cycle_bound (alloc_chain a sizes) (Some (0, 0))
       = Ctrl.PF.Rp.cycle_bound a (Some (0, 0)).
   Proof.
     revert a. induction sizes as [| n sizes IH]; intros a.
     - cbn. reflexivity.
     - cbn. rewrite (IH (fst (Alloc.alloc a n))). exact (pf_cycle_bound_alloc_eq a n).
   Qed.

   (** [alloc_loop_bound_le_worst_of_length]: a size list of length at most
       [Rhs.max_agents] has [alloc_loop_bound] at most the worst case
       (each agent's bound is dominated by the placeholder bound, via
       [Alloc.cycle_bound_alloc_uniform]). *)
   Lemma alloc_loop_bound_le_worst_of_length (a : Alloc.t) (sizes : list nat) :
     length sizes <= Rhs.max_agents ->
     alloc_loop_bound a sizes <= alloc_worst_bound a.
   Proof.
     assert (Hstep : forall sizes, alloc_loop_bound a sizes
                     <= length sizes * (Ctrl.PA.Rp.cycle_bound a (Some 0) + 4)).
     { intro l. induction l as [| n l IH].
       - unfold alloc_loop_bound, Core.alloc_loop_bound. cbn. lia.
       - assert (Hn : Ctrl.PA.Rp.cycle_bound a (Some n) + 4
                      <= Ctrl.PA.Rp.cycle_bound a (Some 0) + 4).
         { unfold Ctrl.PA.Rp.cycle_bound.
           pose proof (Alloc.cycle_bound_alloc_uniform a n) as Hu. lia. }
         assert (Hn' : Core.Ctrl.PA.Rp.cycle_bound a (Some n) + 4
                       <= Core.Ctrl.PA.Rp.cycle_bound a (Some 0) + 4) by exact Hn.
         unfold alloc_loop_bound in IH |- *.
         unfold Core.alloc_loop_bound in IH |- *.
         cbn [length map].
         change (list_sum (Core.Ctrl.PA.Rp.cycle_bound a (Some n) + 4
                           :: map (fun n0 : nat => Core.Ctrl.PA.Rp.cycle_bound a (Some n0) + 4) l))
           with (Core.Ctrl.PA.Rp.cycle_bound a (Some n) + 4
                 + list_sum (map (fun n0 : nat => Core.Ctrl.PA.Rp.cycle_bound a (Some n0) + 4) l)).
         nia. }
     unfold alloc_worst_bound, Core.alloc_worst_bound.
     pose proof (Hstep sizes) as Hs.
     assert (Hs' : alloc_loop_bound a sizes
                   <= length sizes * (Core.Ctrl.PA.Rp.cycle_bound a (Some 0) + 4)) by exact Hs.
     nia.
   Qed.

   (** [alloc_loop_bound_alloc_sizes_le_worst]: the alloc bound at any
       state's [alloc_sizes] is at most the worst case: [nil] when [Rhs]
       has not emitted, or an [rhs_map] image (via [Rhs.out_in_map]) whose
       length is bounded by [Rhs.max_agents]. *)
   (** [alloc_sizes_length_le_max]: the [alloc_sizes] list at any state has
       length at most [Rhs.max_agents] (it is [nil] before emission, or an
       [rhs_map] image). *)
   Lemma alloc_sizes_length_le_max (s : t) :
     length (Ctrl.alloc_sizes s) <= Rhs.max_agents.
   Proof.
     unfold Ctrl.alloc_sizes.
     destruct (Rhs.out (Ctrl.cu_rhs s)) as [info | ] eqn:Hout.
     - pose proof (Rhs.out_in_map (Ctrl.cu_rhs s)) as Hin.
       rewrite Hout in Hin.
       destruct Hin as [lhs Hlhs].
       pose proof (Rhs.per_agent_length_bound lhs) as Hlen.
       rewrite Hlhs in Hlen. exact Hlen.
     - cbn. lia.
   Qed.

   Lemma alloc_loop_bound_alloc_sizes_le_worst (s : t) :
     alloc_loop_bound (Ctrl.cu_alloc s) (Ctrl.alloc_sizes s)
       <= alloc_worst_bound (Ctrl.cu_alloc s).
   Proof.
     unfold Ctrl.alloc_sizes.
     destruct (Rhs.out (Ctrl.cu_rhs s)) as [info | ] eqn:Hout.
     - apply alloc_loop_bound_le_worst_of_length.
       pose proof (Rhs.out_in_map (Ctrl.cu_rhs s)) as Hin.
       rewrite Hout in Hin.
       destruct Hin as [lhs Hlhs].
       pose proof (Rhs.per_agent_length_bound lhs) as Hlen.
       rewrite Hlhs in Hlen. exact Hlen.
     - unfold alloc_loop_bound, Core.alloc_loop_bound. cbn. lia.
   Qed.


   (**************************************************************************)
   (** ** Alloc-phase trajectory (alloc_traj + its laws) *)

   (** [alloc_traj] is the **alloc-protocol trajectory** (the joint state +
       live allocator after [n] [PA.pstep] + [PA.Rp.step] iterations). It is
       the shared-core definition ([Core.alloc_traj], issue #92 S29b),
       re-aliased here so the local references are unchanged. *)
   Definition alloc_traj := Core.alloc_traj.

    (** [pa_aux ast] is the alloc protocol's requester auxiliary state (the 2nd
        component of the joint state): [Waiting1 n] before the first alloc
        ack, [Waiting2 (a1, n)] after the first ack, [Ready (a1, n)] after the
        second ack. [pa_is_waiting2 ast] is its boolean form (progress >= 1),
        i.e. the [CtlAlloc -> CtlAlloc] completion window, and
        [pa_is_ready ast] is (progress >= 2), i.e. the [CtlAlloc ->
        CtlReduce] completion window. These are the windows the
        Alloc1/Alloc2-phase progress arguments reason about. *)
    Definition pa_aux (ast : Ctrl.PA.state) : Ctrl.PA.Rq.t := snd (fst ast).
    (** Issue #76: the alloc requester's progress is the **done-count** [n]
        (number of agents allocated so far). [pa_is_waiting2] (progress >= 1)
        means "at least one agent allocated"; [pa_is_ready] (progress >= 2)
        means "at least two". [pa_is_allocdone] is the **exit window**: the aux
        is [AllocDone] (every RHS agent allocated) — the [CtlAlloc -> CtlReduce]
        completion condition. *)
    Definition pa_is_waiting2 (ast : Ctrl.PA.state) : bool :=
      1 <=? Ctrl.PA.Rq.progress (pa_aux ast).
    Definition pa_is_ready (ast : Ctrl.PA.state) : bool :=
      2 <=? Ctrl.PA.Rq.progress (pa_aux ast).
    Definition pa_is_allocdone (ast : Ctrl.PA.state) : bool :=
      match pa_aux ast with
      | AllocDone _ => true
      | _ => false
      end.

    (** [pa_progress_mono]: the alloc requester's done-count [progress] is
        monotone (non-decreasing) through one protocol step [pstep]. [Rq.step]
        holds the count (or finalizes to [AllocDone (n, b)], the same count);
        [Rq.consume] on [AOk] raises it to [S n], on [AOom] holds it, and holds
        [AllocDone]. Hence the done-count is monotone along the whole
        [alloc_traj] trajectory. *)
    Lemma pa_progress_mono (ast : Ctrl.PA.state) (live : Alloc.t) :
      Ctrl.PA.Rq.progress (pa_aux ast) <=
      Ctrl.PA.Rq.progress (pa_aux (fst (Ctrl.PA.pstep ast live))).
    Proof.
      destruct ast as [[ph rq] alloc0].
      destruct rq as [[[n sizes] first] | [n b]].
      (* rq = Allocating (n, sizes, first): done-count n. Destruct the phase. *)
      destruct ph as [ | | | ].
      (* CheckReady: rq' = step rq, count held. *)
      cbn; repeat (rewrite let_pair_eq); cbn; destruct sizes as [sz |]; cbn; lia.
      (* Request: rq' = step rq, count held. *)
      cbn; repeat (rewrite let_pair_eq); cbn; destruct sizes as [sz |]; cbn; lia.
      (* Wait: rq' = step rq, count held. *)
      cbn; repeat (rewrite let_pair_eq); cbn; destruct sizes as [sz |]; cbn; lia.
      (* Done: rq' = consume rq (ack) or rq; count held or raised. *)
      cbn; repeat (rewrite let_pair_eq); cbn.
      destruct sizes as [sz |].
      (* sizes = nil: req = None. *)
      destruct (Ctrl.PA.Rp.out live None) as [resp |]; cbn; lia.
      (* sizes = n0 :: _: req = Some n0. *)
      destruct (Ctrl.PA.Rp.out live (Some n0)) as [resp |].
      (* Some s: consume raises (AOk) or holds (AOom). *)
      destruct resp as [b |]; cbn; lia.
      (* None: rq held. *)
      cbn; lia.
      (* rq = AllocDone (n, b): done-count n, held by step/consume. Destruct the phase. *)
      destruct ph as [ | | | ].
      (* CheckReady / Request / Wait: count held. *)
      cbn; repeat (rewrite let_pair_eq); cbn; lia.
      cbn; repeat (rewrite let_pair_eq); cbn; lia.
      cbn; repeat (rewrite let_pair_eq); cbn; lia.
      (* Done: count held. *)
      cbn; repeat (rewrite let_pair_eq); cbn.
      destruct (Ctrl.PA.Rp.out live None) as [resp |]; cbn; lia.
    Qed.

    (** [pa_is_waiting2_mono]: the aux state, once past [Waiting1]
        (progress >= 1), stays past [Waiting1] through one protocol step.
        [Rq.step] is the identity; [Rq.consume] advances [Waiting2 -> Ready]
        on [AOk] (holding [Waiting2] on [AOom]) and holds [Ready]. Hence the
        aux progress is monotone along the whole [alloc_traj] trajectory. *)
    Lemma pa_is_waiting2_mono (ast : Ctrl.PA.state) (live : Alloc.t) :
      pa_is_waiting2 ast = true ->
      pa_is_waiting2 (fst (Ctrl.PA.pstep ast live)) = true.
    Proof.
      intro Hwait.
      cbn in Hwait.
      destruct (Nat.leb_spec 1 (Ctrl.PA.Rq.progress (pa_aux ast))) as [Hle | Hlt].
      - (* Hle : 1 <= progress (pa_aux ast). Monotonicity gives the conclusion. *)
        apply Nat.leb_le.
        apply Nat.le_trans with (Ctrl.PA.Rq.progress (pa_aux ast)).
        + exact Hle.
        + exact (pa_progress_mono ast live).
      - (* Hlt : progress (pa_aux ast) < 1, contradicting Hwait. *)
        exfalso.
        destruct (Ctrl.PA.Rq.progress (pa_aux ast)) as [ | n'].
        + cbn in Hwait. discriminate Hwait.
        + lia.
    Qed.

    (** [pa_is_ready_mono]: the aux state, once [Ready] (progress >= 2), stays
        [Ready] through one protocol step. Clone of [pf_is_freed_mono]. *)
    Lemma pa_is_ready_mono (ast : Ctrl.PA.state) (live : Alloc.t) :
      pa_is_ready ast = true ->
      pa_is_ready (fst (Ctrl.PA.pstep ast live)) = true.
    Proof.
      intro Hready.
      cbn in Hready.
      destruct (Nat.leb_spec 2 (Ctrl.PA.Rq.progress (pa_aux ast))) as [Hle | Hlt].
      - (* Hle : 2 <= progress (pa_aux ast). Monotonicity gives the conclusion. *)
        apply Nat.leb_le.
        apply Nat.le_trans with (Ctrl.PA.Rq.progress (pa_aux ast)).
        + exact Hle.
        + exact (pa_progress_mono ast live).
      - (* Hlt : progress (pa_aux ast) < 2, contradicting Hready. *)
        exfalso.
        destruct (Ctrl.PA.Rq.progress (pa_aux ast)) as [ | n'].
        + (* n = 0: Hready : false = true. *)
          discriminate Hready.
        + (* n = S n': Hlt : S n' < 2 forces n' = 0; Hready says n' = S _. *)
          destruct n' as [ | n''].
          * cbn in Hready. discriminate Hready.
          * lia.
    Qed.

    (** [pa_is_allocdone_mono]: the aux state, once [AllocDone], stays [AllocDone]
        through one protocol step ([Rq.step] and [Rq.consume] both preserve
        [AllocDone]). This makes [pa_is_allocdone] monotone along [alloc_traj]
        (the [CtlAlloc -> CtlReduce] exit window, issue #76). *)
    Lemma pa_is_allocdone_mono (ast : Ctrl.PA.state) (live : Alloc.t) :
      pa_is_allocdone ast = true ->
      pa_is_allocdone (fst (Ctrl.PA.pstep ast live)) = true.
    Proof.
      intro Hdone.
      unfold pa_is_allocdone in Hdone.
      destruct ast as [[ph rq] alloc0].
      cbn in Hdone.
      destruct rq as [[[n sizes] first] | [n b]].
      - (* Allocating: Hdone : false = true. Contradiction. *)
        exfalso.
        cbn in Hdone.
        discriminate Hdone.
      - (* AllocDone (n, b)done: step/consume preserve AllocDone. *)
        destruct ph as [ | | | ].
        + (* CheckReady: aux' = step (AllocDone (n, b)done) = AllocDone (n, b)done. *)
          unfold Ctrl.PA.pstep. cbn. reflexivity.
        + (* Request: aux' = step (AllocDone (n, b)done) = AllocDone (n, b)done. *)
          unfold Ctrl.PA.pstep. cbn. reflexivity.
        + (* Wait: aux' = step (AllocDone (n, b)done) = AllocDone (n, b)done. *)
          unfold Ctrl.PA.pstep. cbn. reflexivity.
        + (* Done: aux' = consume (AllocDone (n, b)done) resp (or held) = AllocDone (n, b)done. *)
          unfold Ctrl.PA.pstep. cbn.
          destruct (Ctrl.PA.Rp.out live None) as [resp |].
          * cbn. reflexivity.
          * cbn. reflexivity.
    Qed.

    (** One-level expansions of the [alloc_traj] / [PA.PQ] fixpoints (keep the
        recursive call intact so the induction hypothesis can [rewrite] it). *)
    Lemma alloc_traj_S (ast0 : Ctrl.PA.state) (alloc0 : Alloc.t) (n : nat) :
      alloc_traj ast0 alloc0 (S n) =
        let (ast, alloc) := alloc_traj ast0 alloc0 n in
        let (ast', resp_in) := Ctrl.PA.pstep ast alloc in
        (ast', Ctrl.PA.Rp.step alloc resp_in).
    Proof. reflexivity. Qed.

    Lemma PA_PQ_S (rq : Ctrl.PA.Rq.t) (alloc0 : Alloc.t) (live : Alloc.t)
        (c : nat) :
      Ctrl.PA.PQ rq alloc0 live (S c) =
        let (st_prev, resp_prev) := Ctrl.PA.PQ rq alloc0 live c in
        let (st, resp_in) := Ctrl.PA.pstep st_prev resp_prev in
        (st, Ctrl.PA.Rp.step resp_prev resp_in).
    Proof. reflexivity. Qed.

    (** [pa_aux_sizes_one ast]: every per-agent size carried in the alloc-protocol
        aux is 1 (the size-1 oracle, issue #70). Vacuously true when the aux
        carries no pending sizes ([Allocating (n, nil, first)] / [AllocDone (n, b)]). *)
    Definition pa_aux_sizes_one (ast : Ctrl.PA.state) : Prop :=
      match pa_aux ast with
      | Allocating (n, sizes, _) => forall x, List.In x sizes -> x = 1
      | AllocDone _ => True
      end.

    (** [pa_aux_size_one_step]: the size-1 invariant of the alloc-protocol aux
        is preserved through one [pstep]. [Rq.step] is the identity (CheckReady /
        Request / Wait, except the [Allocating (n, nil, first)] finalize); [Rq.consume]
        drops the head size on [AOk] (a suffix of a list of 1s is a list of 1s)
        and holds on [AOom]/[None]. Stated for a single step so the [alloc_traj]
        fixpoint is never destructed (only expanded one level by [alloc_traj_S]). *)
    Lemma pa_aux_size_one_step (ast : Ctrl.PA.state) (alloc : Alloc.t) :
      pa_aux_sizes_one ast ->
      pa_aux_sizes_one (fst (Ctrl.PA.pstep ast alloc)).
    Proof.
      intro Hsz.
      destruct ast as [[ph aux] alloc0].
      destruct aux as [[[n sizes] first] | [n b]].
      (* aux = Allocating (n, sizes, first). Destruct the phase. *)
      destruct ph as [ | | | ].
      (* CheckReady: rq' = step rq (identity except the nil finalize). *)
      cbn; repeat (rewrite let_pair_eq); cbn.
      destruct sizes as [sz |].
      cbn; trivial.
      cbn in Hsz; cbn; exact Hsz.
      (* Request: rq' = step rq. *)
      cbn; repeat (rewrite let_pair_eq); cbn.
      destruct sizes as [sz |].
      cbn; trivial.
      cbn in Hsz; cbn; exact Hsz.
      (* Wait: rq' = step rq. *)
      cbn; repeat (rewrite let_pair_eq); cbn.
      destruct sizes as [sz |].
      cbn; trivial.
      cbn in Hsz; cbn; exact Hsz.
      (* Done: rq' = consume rq (ack) or rq. *)
      cbn; repeat (rewrite let_pair_eq); cbn.
      destruct sizes as [size |].
      (* sizes = nil: finalize to AllocDone (vacuous). *)
      destruct (Ctrl.PA.Rp.out alloc None) as [resp |]; cbn; trivial.
      (* sizes = n0 :: _: consume drops the head on AOk, holds on AOom/None. *)
      destruct (Ctrl.PA.Rp.out alloc (Some n0)) as [resp |].
      destruct resp as [b |].
      (* AOk: new sizes = suffix of a list of 1s. *)
      cbn in Hsz; cbn. intros x Hin. exact (Hsz x (or_intror Hin)).
      (* AOom: unchanged. *)
      cbn in Hsz; cbn; exact Hsz.
      (* None: unchanged. *)
      cbn in Hsz; cbn; exact Hsz.
      (* aux = AllocDone (n, b): step/consume hold it (vacuous). *)
      destruct ph as [ | | | ].
      cbn; trivial.
      cbn; trivial.
      cbn; trivial.
      cbn; repeat (rewrite let_pair_eq); cbn.
      destruct (Ctrl.PA.Rp.out alloc None) as [resp |]; cbn; trivial.
    Qed.

    (** [pa_aux_always_one]: if the initial aux is [Allocating (0, 1 :: 1 :: nil, None)] (the
        size-1 placeholder), every per-agent size in the aux is 1 along any
        [alloc_traj] trajectory. Built by induction on the step count, applying
        [pa_aux_size_one_step] at each step (so the [alloc_traj] fixpoint is
        never destructed, only expanded one level by [alloc_traj_S]). *)
    Lemma pa_aux_always_one (ast0 : Ctrl.PA.state) (alloc0 : Alloc.t) (n : nat) :
      pa_aux ast0 = Allocating (0, 1 :: 1 :: nil, None) ->
      forall k, k <= n ->
        pa_aux_sizes_one (fst (alloc_traj ast0 alloc0 k)).
    Proof.
      intro Haux0.
      intros k Hk.
      induction k as [| k' IHk]; intros.
      - (* k = 0: the aux is the initial aux = Allocating (0, 1 :: 1 :: nil, None). *)
        assert (Htraj0 : alloc_traj ast0 alloc0 0 = (ast0, alloc0)). { reflexivity. }
        rewrite Htraj0.
        assert (Hfst : fst (ast0, alloc0) = ast0). { reflexivity. }
        rewrite Hfst.
        unfold pa_aux_sizes_one.
        rewrite Haux0.
        cbn.
        intros x Hin.
        cbn in Hin.
        destruct Hin as [Hx | Hx];
          [ symmetry; exact Hx
          | destruct Hx as [Hx | Hx];
            [ symmetry; exact Hx
            | exfalso; apply Hx ] ].
      - (* k = S k': apply the one-step size-preservation fact. *)
        assert (Hk'le : k' <= n). { lia. }
        rewrite (alloc_traj_S ast0 alloc0 k').
        cbn.
        repeat (rewrite let_pair_eq).
        cbn.
        apply (pa_aux_size_one_step (fst (alloc_traj ast0 alloc0 k'))
                                   (snd (alloc_traj ast0 alloc0 k'))).
        exact (IHk Hk'le).
    Qed.

    (** [pa_aux_len_progress_step]: the length-progress invariant of the
        alloc-protocol aux is preserved through one [pstep]. For
        [Allocating (n, szs, first)] the invariant is [length szs + n = 2]; for
        [AllocDone (n, b)] it is [n = 2]. [Rq.step] holds the list (or finalizes
        [Allocating (n, nil, first)] to [AllocDone (n, b)], which forces [n = 2]);
        [Rq.consume] drops the head size on [AOk] (raising [n] to [S n], so
        [length szs' + S n = length szs + n]) and holds on [AOom]/[None]. *)
    Lemma pa_aux_len_progress_step (ast : Ctrl.PA.state) (alloc : Alloc.t) :
      (match pa_aux ast with
       | Allocating (n, szs, _) => length szs + n = 2
       | AllocDone (n, _) => n = 2
       end) ->
      (match pa_aux (fst (Ctrl.PA.pstep ast alloc)) with
       | Allocating (n', szs', _) => length szs' + n' = 2
       | AllocDone (n', _) => n' = 2
       end).
    Proof.
      intro Hinv.
      destruct ast as [[ph aux] alloc0].
      destruct aux as [[[n szs] first] | [n b]].
      (* aux = Allocating (n, szs, first). Destruct the phase. *)
      destruct ph as [ | | | ].
      (* CheckReady: rq' = step rq (identity, or finalizes nil to AllocDone (n, b)). *)
      cbn in Hinv.
      cbn; repeat (rewrite let_pair_eq); cbn; destruct szs as [sz |]; [cbn in *; lia | cbn in *; lia].
      (* Request: rq' = step rq. *)
      cbn in Hinv.
      cbn; repeat (rewrite let_pair_eq); cbn; destruct szs as [sz |]; [cbn in *; lia | cbn in *; lia].
      (* Wait: rq' = step rq. *)
      cbn in Hinv.
      cbn; repeat (rewrite let_pair_eq); cbn; destruct szs as [sz |]; [cbn in *; lia | cbn in *; lia].
      (* Done: rq' = consume rq (ack) or rq. *)
      cbn in Hinv.
      cbn; repeat (rewrite let_pair_eq); cbn.
      destruct szs as [sz |].
      (* szs = nil: req = None. *)
      destruct (Ctrl.PA.Rp.out alloc None) as [resp |].
      (* Some s: consume finalizes to AllocDone (n, b) (n = 2). *)
      cbn in *; lia.
      (* None: rq held (Allocating (n, nil, first), n = 2). *)
      cbn in *; lia.
      (* szs = n0 :: _: req = Some n0. *)
      destruct (Ctrl.PA.Rp.out alloc (Some n0)) as [resp |].
      (* Some s: consume. *)
      destruct resp as [b |].
      (* AOk: new sizes = suffix, n raised. *)
      cbn in *; lia.
      (* AOom: unchanged. *)
      cbn in *; lia.
      (* None: rq held. *)
      cbn in *; lia.
      (* aux = AllocDone (n, b). Destruct the phase. *)
      destruct ph as [ | | | ].
      (* CheckReady / Request / Wait: step is identity on AllocDone. *)
      cbn in Hinv.
      cbn; repeat (rewrite let_pair_eq); cbn; lia.
      cbn in Hinv.
      cbn; repeat (rewrite let_pair_eq); cbn; lia.
      cbn in Hinv.
      cbn; repeat (rewrite let_pair_eq); cbn; lia.
      (* Done: consume is identity on AllocDone. *)
      cbn in Hinv.
      cbn; repeat (rewrite let_pair_eq); cbn.
      destruct (Ctrl.PA.Rp.out alloc None) as [resp |].
      cbn in *; lia.
      cbn in *; lia.
    Qed.

    (** [pa_aux_len_progress]: if the initial aux is [Allocating (0, 1 :: 1 :: nil, None)]
        (the size-1 placeholder), then at every step [k] of the alloc trajectory
        the aux state satisfies the length-progress invariant: for
        [Allocating (n, szs, first)], [length szs + n = 2]; for [AllocDone (n, b)], [n = 2].
        Built by induction on the step count, applying [pa_aux_len_progress_step]
        at each step (so the [alloc_traj] fixpoint is never destructed, only
        expanded one level by [alloc_traj_S]). *)
    Lemma pa_aux_len_progress (ast0 : Ctrl.PA.state) (alloc0 : Alloc.t) (n : nat) :
      pa_aux ast0 = Allocating (0, 1 :: 1 :: nil, None) ->
      forall k, k <= n ->
        match pa_aux (fst (alloc_traj ast0 alloc0 k)) with
        | Allocating (n', szs, _) => length szs + n' = 2
        | AllocDone (n', _) => n' = 2
        end.
    Proof.
      intro Haux0.
      intros k Hk.
      induction k as [| k' IHk]; intros.
      - (* k = 0: the aux is the initial aux = Allocating (0, [1, 1], None). *)
        assert (Htraj0 : alloc_traj ast0 alloc0 0 = (ast0, alloc0)). { reflexivity. }
        rewrite Htraj0.
        assert (Hfst : fst (ast0, alloc0) = ast0). { reflexivity. }
        rewrite Hfst.
        rewrite Haux0.
        cbn.
        lia.
      - (* k = S k': apply the one-step length-progress preservation fact. *)
        assert (Hk'le : k' <= n). { lia. }
        rewrite (alloc_traj_S ast0 alloc0 k').
        cbn.
        repeat (rewrite let_pair_eq).
        cbn.
        apply (pa_aux_len_progress_step (fst (alloc_traj ast0 alloc0 k'))
                                       (snd (alloc_traj ast0 alloc0 k'))).
        exact (IHk Hk'le).
    Qed.

    (** [pa_phase_checkready_after_done]: a [PA.pstep] from the [Done] phase
        always lands in [CheckReady] (the [Done] case of [pstep] resets the
        phase to [CheckReady] whether or not the allocator responded). Pins the
        endpoint phase of the alloc1/alloc2 progress lemmas (GAP F). *)
    Lemma pa_phase_checkready_after_done (ast : Ctrl.PA.state) (live : Alloc.t) :
      fst (fst ast) = Done ->
      fst (fst (fst (Ctrl.PA.pstep ast live))) = CheckReady.
    Proof.
      intro Hdone.
      destruct ast as [[ph aux] alloc0].
      cbn in Hdone.
      unfold Ctrl.PA.pstep.
      rewrite Hdone.
      cbn.
      destruct (Ctrl.PA.Rp.out live (Ctrl.PA.Rq.req aux)) as [resp | ].
      - cbn. reflexivity.
      - cbn. reflexivity.
    Qed.

    (** [alloc_traj_cb_decreasing]: the [PA] responder [cycle_bound] along an
       [alloc_traj] trajectory does not increase (iteration of
       [Alloc.cycle_bound_step_mono] along [alloc_traj_S]). *)
   Lemma alloc_traj_cb_decreasing (ast0 : Ctrl.PA.state) (A0 : Alloc.t)
       (n : nat) (a : nat) :
     Ctrl.PA.Rp.cycle_bound (snd (alloc_traj ast0 A0 n)) (Some a)
       <= Ctrl.PA.Rp.cycle_bound A0 (Some a).
   Proof.
     induction n as [| n IH].
     - cbn. apply Nat.le_refl.
     - rewrite (alloc_traj_S ast0 A0 n). cbn.
       destruct (alloc_traj ast0 A0 n) as [ast alloc] eqn:Htraj. cbn.
       destruct (Ctrl.PA.pstep ast alloc) as [ast' resp_in] eqn:Hp. cbn.
       apply Nat.le_trans with (Ctrl.PA.Rp.cycle_bound alloc (Some a)).
       + unfold Ctrl.PA.Rp.cycle_bound, Ctrl.PA.Rp.step.
         exact (Alloc.cycle_bound_step_mono alloc resp_in None (Some a) None).
       + cbn in IH. exact IH.
   Qed.

   (** [in_flight_free_idle_alloc_traj]: the free-port in-flight window stays
        [false] over the [alloc_traj] trajectory (the free port is idle
        throughout, so [Alloc.idle_free_preserves_quiescence] applies at each
        step). Used for the [well_configured] carry-through at the CtlAlloc /
        CtlReduce entries (the free port is idle during the alloc phases). *)
    Lemma in_flight_free_idle_alloc_traj (ast0 : Ctrl.PA.state) (alloc0 : Alloc.t)
        (n : nat) :
      Alloc.in_flight_free alloc0 = false ->
      Alloc.in_flight_free (snd (alloc_traj ast0 alloc0 n)) = false.
    Proof.
      induction n as [| n' IHn]; intros Hq.
      - cbn. exact Hq.
      - rewrite (alloc_traj_S ast0 alloc0 n').
        cbn.
        destruct (alloc_traj ast0 alloc0 n') as [ast alloc].
        cbn.
        destruct (Ctrl.PA.pstep ast alloc) as [ast' resp_in].
        cbn.
        apply (Alloc.idle_free_preserves_quiescence _ resp_in).
        apply IHn. exact Hq.
    Qed.

    (** [alloc_traj_inflight_inv]: the alloc-port in-flight window along an
        [alloc_traj] trajectory from a **quiescent** entry ([in_flight_alloc =
        false] and [in_flight_free = false] at step 0) is determined by the
        phase: the window is **closed** ([in_flight_alloc = false]) except
        possibly in the [Wait] phase with a **held** request ([Rq.req = Some
        sz]), where it may be open. This is the alloc-port analogue of the
        free-port [free_traj_phase_inflight] invariant. The free port is idle
        throughout ([in_flight_free_idle_alloc_traj]), so the window dynamics
        follow the alloc-port handshake: it opens on the [Request] step (by
        [in_flight_alloc_consistent], 2nd conjunct), stays open through [Wait]
        (by [in_flight_alloc_held]), clears on the step a response is produced
        (by [in_flight_alloc_consistent], 3rd conjunct), and stays closed
        through [CheckReady] / [Done] (by [idle_alloc_preserves_quiescence],
        which thread [None]). The [Wait] disjunct records the only phase where
        the window may be open: a held request in flight. *)
    Lemma alloc_traj_inflight_inv (ast0 : Ctrl.PA.state) (alloc0 : Alloc.t)
        (Hqa : Alloc.in_flight_alloc alloc0 = false)
        (Hqf : Alloc.in_flight_free alloc0 = false) :
      forall k,
        let (ast, alloc) := alloc_traj ast0 alloc0 k in
        Alloc.in_flight_alloc alloc = false \/
          (fst (fst ast) = Wait /\
           exists sz, Ctrl.PA.Rq.req (snd (fst ast)) = Some sz).
    Proof.
      induction k as [| k IHk].
      - (* k = 0: the window is closed at the quiescent entry. *)
        cbn. left. exact Hqa.
      - (* k = S k': step from the state at step k. *)
        rewrite (alloc_traj_S ast0 alloc0 k).
        cbn.
        destruct (alloc_traj ast0 alloc0 k) as [ast alloc] eqn:Htraj.
        destruct ast as [[ph rq] alloc0'].
        (* The free port is idle at step k. *)
        assert (Hfree_k : Alloc.in_flight_free alloc = false).
        { pose proof (in_flight_free_idle_alloc_traj ast0 alloc0 k Hqf) as Hf.
          rewrite Htraj in Hf.
          cbn in Hf.
          exact Hf. }
        destruct ph.
        + (* CheckReady: the window is closed at step k (the IH right
             disjunct requires [Wait]). pstep threads [None]: quiescence
             is preserved. *)
          assert (Hq : Alloc.in_flight_alloc alloc = false).
          { destruct (IHk) as [Hq | [Hw _]]; [exact Hq | discriminate Hw]. }
          cbn.
          left.
          unfold Ctrl.PA.Rp.step.
          apply (Alloc.idle_alloc_preserves_quiescence alloc None).
          exact Hq.
        + (* Request: the window is closed at step k. *)
          assert (Hq : Alloc.in_flight_alloc alloc = false).
          { destruct (IHk) as [Hq | [Hw _]]; [exact Hq | discriminate Hw]. }
          cbn.
          destruct (Ctrl.PA.Rq.req rq) as [sz |] eqn:Hreq.
          * (* req = Some sz: the window opens (2nd conjunct). The phase
               is [Wait]: a quiescent state produces no response
               ([quiescent_no_response]). *)
            right. split.
            { cbn.
              destruct (Ctrl.PA.Rp.out alloc (Some sz)) as [s |] eqn:Hout.
              - exfalso.
                pose proof (Alloc.quiescent_no_response alloc sz Hq Hfree_k)
                  as Hno_resp.
                unfold Ctrl.PA.Rp.out in Hout.
                rewrite Hno_resp in Hout.
                discriminate Hout.
              - reflexivity. }
            { exists sz.
              transitivity (Ctrl.PA.Rq.req rq).
              - apply (Ctrl.PA.Rq.req_stable rq).
                intro Hnone.
                rewrite Hreq in Hnone.
                discriminate Hnone.
              - exact Hreq. }
          * (* req = None: the alloc port is idle: quiescence is preserved. *)
            left.
            unfold Ctrl.PA.Rp.step.
            apply (Alloc.idle_alloc_preserves_quiescence alloc None).
            exact Hq.
        + (* Wait: the window may be open (the IH right disjunct). *)
          cbn.
          destruct (Ctrl.PA.Rq.req rq) as [sz |] eqn:Hreq.
          * (* req = Some sz. *)
            destruct (Ctrl.PA.Rp.out alloc (Some sz)) as [s |] eqn:Hout.
            { (* out = Some s: the phase is [Done]. The window is open at
                 step k (a closed window produces no response, by
                 [quiescent_no_response]); the response clears it (3rd
                 conjunct). *)
              destruct (Alloc.in_flight_alloc alloc) eqn:Hwin.
              { (* Window open: the response clears it (3rd conjunct). *)
                left.
                unfold Ctrl.PA.Rp.step.
                apply (proj2 (proj2 Alloc.in_flight_alloc_consistent
                      alloc (Some sz) None)).
                - exact Hwin.
                - intro Hneq.
                  unfold Ctrl.PA.Rp.out in Hout.
                  rewrite Hout in Hneq.
                  discriminate Hneq. }
              { (* Window closed: a closed window produces no response
                   ([quiescent_no_response]). *)
                exfalso.
                pose proof (Alloc.quiescent_no_response alloc sz
                      Hwin Hfree_k) as Hno_resp.
                unfold Ctrl.PA.Rp.out in Hout.
                rewrite Hno_resp in Hout.
                discriminate Hout. } }
            { (* out = None: the phase is [Wait]. The window is open at
                 step k+1 (opened by the 2nd conjunct if closed, held by
                 [in_flight_alloc_held] if open) — but the right disjunct
                 only needs the phase and the held request. *)
              right. split.
              { reflexivity. }
              { exists sz.
                transitivity (Ctrl.PA.Rq.req rq).
                - apply (Ctrl.PA.Rq.req_stable rq).
                  intro Hnone.
                  rewrite Hreq in Hnone.
                  discriminate Hnone.
                - exact Hreq. } }
          * (* req = None: the alloc port is idle. *)
            destruct (IHk) as [Hq | [Hw Hsz]].
            { left.
              unfold Ctrl.PA.Rp.step.
              apply (Alloc.idle_alloc_preserves_quiescence alloc None).
              exact Hq. }
            { exfalso.
              destruct Hsz as [sz' Hsz'].
              cbn in Hsz'.
              rewrite Hreq in Hsz'.
              discriminate Hsz'. }
        + (* Done: the window is closed at step k (the IH right disjunct
             requires [Wait]). pstep threads [None] in both sub-branches:
             quiescence is preserved. Destruct the opaque [Rp.out]
             scrutinee so the let reduces. *)
          assert (Hq : Alloc.in_flight_alloc alloc = false).
          { destruct (IHk) as [Hq | [Hw _]]; [exact Hq | discriminate Hw]. }
          destruct (Ctrl.PA.Rp.out alloc (Ctrl.PA.Rq.req rq))
            as [s |] eqn:Hout.
          { cbn.
            rewrite Hout.
            cbn.
            left.
            unfold Ctrl.PA.Rp.step.
            apply (Alloc.idle_alloc_preserves_quiescence alloc None).
            exact Hq. }
          { cbn.
            rewrite Hout.
            cbn.
            left.
            unfold Ctrl.PA.Rp.step.
            apply (Alloc.idle_alloc_preserves_quiescence alloc None).
            exact Hq. }
    Qed.

    (** [alloc_traj_phase_inflight]: the alloc-port in-flight window is closed
        at every step of an [alloc_traj] where the phase is [CheckReady] or
        [Done]. This is the alloc-port analogue of [free_traj_phase_inflight].
        Follows from [alloc_traj_inflight_inv]: in [CheckReady] / [Done] the
        [Wait] disjunct is impossible, so the window is closed. *)
    Lemma alloc_traj_phase_inflight (ast0 : Ctrl.PA.state) (alloc0 : Alloc.t) (n : nat)
        (Hqa : Alloc.in_flight_alloc alloc0 = false)
        (Hqf : Alloc.in_flight_free alloc0 = false) :
      forall k, k <= n ->
        let (ast, alloc) := alloc_traj ast0 alloc0 k in
        (fst (fst ast) = CheckReady \/ fst (fst ast) = Done) ->
          Alloc.in_flight_alloc alloc = false.
    Proof.
      intros k Hkn.
      destruct (alloc_traj ast0 alloc0 k) as [ast alloc] eqn:Htraj.
      destruct ast as [[ph rq] alloc0'].
      cbn.
      intros Hphase.
      pose proof (alloc_traj_inflight_inv ast0 alloc0 Hqa Hqf k)
        as Hinflight.
      rewrite Htraj in Hinflight.
      cbn in Hinflight.
      destruct Hinflight as [Hq | [Hw Hsz]].
      - exact Hq.
      - (* The right disjunct requires [Wait], but the phase is
           [CheckReady] or [Done]. *)
        exfalso.
        destruct Hphase as [Hcr | Hd].
        + rewrite Hcr in Hw. discriminate Hw.
        + rewrite Hd in Hw. discriminate Hw.
    Qed.

    (** [pa_aux_progress_step_bound]: the alloc requester's done-count [progress]
        increases by **at most one** through a single [pstep] ([Rq.step] holds it;
        [Rq.consume] on [AOk] raises it by one, on [AOom]/[None] holds it). Together
        with [pa_progress_mono] (non-decreasing), the done-count advances by at most
        one per protocol step. This is the variable-count generalization of the old
        "a [Waiting1] step can never reach [Ready]" fact. *)
    Lemma pa_aux_progress_step_bound (ast : Ctrl.PA.state) (live : Alloc.t) :
      Ctrl.PA.Rq.progress (pa_aux (fst (Ctrl.PA.pstep ast live))) <=
      Ctrl.PA.Rq.progress (pa_aux ast) + 1.
    Proof.
      destruct ast as [[ph rq] alloc0].
      destruct rq as [[[n sizes] first] | [n b]].
      (* rq = Allocating (n, sizes, first): done-count n. Destruct the phase. *)
      destruct ph as [ | | | ].
      (* CheckReady / Request / Wait: rq' = step rq, count held (n <= n + 1). *)
      cbn; repeat (rewrite let_pair_eq); cbn; destruct sizes as [sz |]; cbn; lia.
      cbn; repeat (rewrite let_pair_eq); cbn; destruct sizes as [sz |]; cbn; lia.
      cbn; repeat (rewrite let_pair_eq); cbn; destruct sizes as [sz |]; cbn; lia.
      (* Done: rq' = consume rq (ack) or rq; count held or raised by one. *)
      cbn; repeat (rewrite let_pair_eq); cbn.
      destruct sizes as [sz |].
      (* sizes = nil: req = None. *)
      destruct (Ctrl.PA.Rp.out live None) as [resp |]; cbn; lia.
      (* sizes = n0 :: _: req = Some n0. *)
      destruct (Ctrl.PA.Rp.out live (Some n0)) as [resp |].
      (* Some s: consume raises (AOk) or holds (AOom). *)
      destruct resp as [b |]; cbn; lia.
      (* None: rq held. *)
      cbn; lia.
      (* rq = AllocDone (n, b): done-count n, held by step/consume. Destruct the phase. *)
      destruct ph as [ | | | ].
      cbn; repeat (rewrite let_pair_eq); cbn; lia.
      cbn; repeat (rewrite let_pair_eq); cbn; lia.
      cbn; repeat (rewrite let_pair_eq); cbn; lia.
      cbn; repeat (rewrite let_pair_eq); cbn.
      destruct (Ctrl.PA.Rp.out live None) as [resp |]; cbn; lia.
    Qed.

    (** [pa_aux_advances_impl_done]: if a [PA.pstep] strictly increases the alloc
        requester's done-count ([progress] goes from [n] to [S n]), the step was in
        the [Done] phase (the only phase whose [Rq.consume] can raise the count; the
        other phases hold it). Pins the pre-step phase for the
        [pa_phase_checkready_after_done] application. Variable-count generalization
        of the old "[Waiting1 -> Waiting2] implies [Done]" fact. *)
    Lemma pa_aux_advances_impl_done (ast : Ctrl.PA.state) (live : Alloc.t) (n : nat) :
      Ctrl.PA.Rq.progress (pa_aux ast) = n ->
      Ctrl.PA.Rq.progress (pa_aux (fst (Ctrl.PA.pstep ast live))) = S n ->
      fst (fst ast) = Done.
    Proof.
      intros Hprog0 Hprog1.
      destruct ast as [[ph aux] alloc0].
      destruct ph.
      - (* CheckReady: progress held, contradicts Hprog1. *)
        exfalso.
        cbn; repeat (rewrite let_pair_eq); cbn.
        destruct aux as [[[n' sizes] first] | [n' b]].
        cbn in Hprog0.
        destruct sizes as [sz |].
        unfold Ctrl.PA.pstep in Hprog1; cbn in Hprog1; repeat (rewrite let_pair_eq in Hprog1); cbn in Hprog1; lia.
        unfold Ctrl.PA.pstep in Hprog1; cbn in Hprog1; repeat (rewrite let_pair_eq in Hprog1); cbn in Hprog1; lia.
        cbn in Hprog0.
        unfold Ctrl.PA.pstep in Hprog1; cbn in Hprog1; repeat (rewrite let_pair_eq in Hprog1); cbn in Hprog1; lia.
      - (* Request: progress held, contradicts Hprog1. *)
        exfalso.
        cbn; repeat (rewrite let_pair_eq); cbn.
        destruct aux as [[[n' sizes] first] | [n' b]].
        cbn in Hprog0.
        destruct sizes as [sz |].
        unfold Ctrl.PA.pstep in Hprog1; cbn in Hprog1; repeat (rewrite let_pair_eq in Hprog1); cbn in Hprog1; lia.
        unfold Ctrl.PA.pstep in Hprog1; cbn in Hprog1; repeat (rewrite let_pair_eq in Hprog1); cbn in Hprog1; lia.
        cbn in Hprog0.
        unfold Ctrl.PA.pstep in Hprog1; cbn in Hprog1; repeat (rewrite let_pair_eq in Hprog1); cbn in Hprog1; lia.
      - (* Wait: progress held, contradicts Hprog1. *)
        exfalso.
        cbn; repeat (rewrite let_pair_eq); cbn.
        destruct aux as [[[n' sizes] first] | [n' b]].
        cbn in Hprog0.
        destruct sizes as [sz |].
        unfold Ctrl.PA.pstep in Hprog1; cbn in Hprog1; repeat (rewrite let_pair_eq in Hprog1); cbn in Hprog1; lia.
        unfold Ctrl.PA.pstep in Hprog1; cbn in Hprog1; repeat (rewrite let_pair_eq in Hprog1); cbn in Hprog1; lia.
        cbn in Hprog0.
        unfold Ctrl.PA.pstep in Hprog1; cbn in Hprog1; repeat (rewrite let_pair_eq in Hprog1); cbn in Hprog1; lia.
      - (* Done: the phase is Done. *)
        reflexivity.
    Qed.

    (** [alloc_traj_from_checkready]: [alloc_traj] from the [CheckReady] entry
        phase (with a pending request and an idle allocator) is [PA.PQ] (which
        starts in [Request]) shifted by one step, at the post-[CheckReady]
        live allocator. Generic over the requester aux [rq] (any aux with a
        pending request). This aligns the composite machine's [alloc_traj]
        trajectory with [PA.PQ] so that [PA.pprogress] (stated for [PQ])
        applies. Subsumes the old [Waiting1]/[Waiting2] specializations. *)
    Lemma alloc_traj_from_checkready (rq : Ctrl.PA.Rq.t) (sz : nat) (alloc0 : Alloc.t)
        (live : Alloc.t) (c : nat)
        (Hreq : Ctrl.PA.Rq.req rq = Some sz)
        (Hidle : Ctrl.PA.Rp.in_flight live = false) :
      alloc_traj (CheckReady, rq, alloc0) live (S c)
        = Ctrl.PA.PQ (Ctrl.PA.Rq.step rq) alloc0 (Ctrl.PA.Rp.step live None) c.
    Proof.
      induction c as [| c' IH].
      - (* c = 0: the CheckReady->Request transition fires (ready = true). *)
        cbn.
        repeat (rewrite let_pair_eq).
        rewrite Hidle.
        cbn.
        repeat (rewrite let_pair_eq).
        cbn.
        rewrite Hreq.
        cbn.
        reflexivity.
      - (* c = S c': expand both sides one level, rewrite the recursive call with IH. *)
        rewrite (alloc_traj_S (CheckReady, rq, alloc0) live (S c')).
        rewrite (PA_PQ_S (Ctrl.PA.Rq.step rq) alloc0 (Ctrl.PA.Rp.step live None) c').
        rewrite IH.
        cbn.
        repeat (rewrite let_pair_eq).
        cbn.
        reflexivity.
    Qed.

    (** [pa_pq_no_done_before_impl_initial_aux]: in the Alloc protocol
        trajectory [PQ], if **no** earlier cycle is [Done] and the initial aux
        [rq] is **stable under [Rq.step]** ([step rq = rq]), then the aux at
        cycle [c] is the **initial** aux [rq]. **Why.** The aux changes only
        on a [Done -> CheckReady] [pstep] (via [Rq.consume]); the
        [Request]/[Wait]/[CheckReady] [pstep]s apply [Rq.step], which holds
        [rq] by the stability hypothesis. Hence, before the first [Done], the
        aux is constant. (The stability hypothesis excludes the finalizable
        aux [Allocating (n, nil, first)], whose [step] is [AllocDone (n, b)]; every other
        aux — [Allocating (n, sz :: _, first)] and [AllocDone (n, b)] — is stable.)
        (Unlike the Get protocol, where [req (Loaded _) = None] traps the
        phase in [CheckReady] after the first [Done], the Alloc protocol has
        [req (Allocating (n, sz :: _, first)) = Some _], so the phase can return to
        [Request]/[Wait] with a non-initial aux **after** the first [Done] —
        the "no earlier Done" precondition is essential.) Used by
        [alloc_progress] to pin the held aux at the [pprogress] witness's
        predecessor (which is before the first [Done]). *)
    Lemma pa_pq_no_done_before_impl_initial_aux
        (rq : Ctrl.PA.Rq.t) (alloc0 : Alloc.t) (live : Alloc.t) (c : nat)
        (Hstep : Ctrl.PA.Rq.step rq = rq) :
      (forall c', c' < c -> ~ Ctrl.PA.is_done_at rq alloc0 live c') ->
      snd (fst (fst (Ctrl.PA.PQ rq alloc0 live c))) = rq.
    Proof.
      induction c as [| c' IH].
      - (* c = 0: PQ ... 0 = ((Request, rq, alloc0), live). aux = rq. *)
        intros Hprem.
        cbn. reflexivity.
      - (* c = S c'. *)
        intros Hprem.
        (* The aux at PQ c' is rq (no Done before c'). Asserted BEFORE destructing
           PQ c', so the IH's conclusion (which mentions PQ ... c') is intact. *)
        assert (Hprem' : forall c'', c'' < c' -> ~ Ctrl.PA.is_done_at rq alloc0 live c'').
        { intros c'' Hlt. apply Hprem. lia. }
        assert (Haux_c' : snd (fst (fst (Ctrl.PA.PQ rq alloc0 live c'))) = rq).
        { apply IH. exact Hprem'. }
        (* Destruct PQ c' to get the phase/aux. The destructs substitute into
           Haux_c', reducing it to rq_c = rq. *)
        destruct (Ctrl.PA.PQ rq alloc0 live c') as [st_c' live_c'] eqn:Hdestr.
        destruct st_c' as [ph_rq alloc_c].
        destruct ph_rq as [ph rq_c].
        cbn in Haux_c'.
        (* Now Haux_c' : rq_c = rq. The aux at PQ (S c') is the aux of one pstep
           from the state at PQ c'. Expand the S-case of PQ, substitute
           PQ c' = (st_c', live_c'). *)
        change (snd (fst (fst (Ctrl.PA.PQ rq alloc0 live (S c'))))) with
               (snd (fst (fst (let (st_prev, resp_prev) := Ctrl.PA.PQ rq alloc0 live c' in
                               let (st, resp_in) := Ctrl.PA.pstep st_prev resp_prev in
                               (st, Ctrl.PA.Rp.step resp_prev resp_in))))).
        rewrite Hdestr.
        cbn.
        repeat (rewrite let_pair_eq).
        cbn.
        (* Destruct the phase at PQ c'. In every non-Done phase the pstep applies
           step to the aux (held by Hstep, since rq_c = rq); the Done phase
           contradicts Hprem (c' < S c'). *)
        destruct ph as [ | | | ].
        + (* CheckReady: rq' = step rq_c = step rq = rq. *)
          cbn. repeat (rewrite let_pair_eq). cbn.
          rewrite Haux_c'.
          exact Hstep.
        + (* Request: rq' = step rq_c = step rq = rq. *)
          cbn. repeat (rewrite let_pair_eq). cbn.
          rewrite Haux_c'.
          exact Hstep.
        + (* Wait: rq' = step rq_c = step rq = rq. *)
          cbn. repeat (rewrite let_pair_eq). cbn.
          rewrite Haux_c'.
          exact Hstep.
        + (* Done: contradicts Hprem (c' < S c', ~ is_done_at c'). *)
          assert (Hdone : Ctrl.PA.is_done_at rq alloc0 live c').
          { unfold Ctrl.PA.is_done_at.
            rewrite Hdestr.
            cbn.
            exact I. }
          exfalso.
          assert (Hlt : c' < S c'). { lia. }
          apply (Hprem c' Hlt).
          exact Hdone.
    Qed.

    (** [pa_aux_allocdone_step]: an [AllocDone] aux is preserved through one
        [pstep] ([Rq.step] holds [AllocDone (n, b)]; [Rq.consume] on [AllocDone (n, b)]
        yields [AllocDone (n, b)] regardless of the response). *)
    Lemma pa_aux_allocdone_step (ast : Ctrl.PA.state) (live : Alloc.t) (n b : nat) :
      pa_aux ast = AllocDone (n, b) ->
      pa_aux (fst (Ctrl.PA.pstep ast live)) = AllocDone (n, b).
    Proof.
      intro Haux0.
      destruct ast as [[ph aux] alloc0].
      cbn in Haux0.
      destruct ph as [ | | | ].
      - cbn. repeat (rewrite let_pair_eq). cbn. rewrite Haux0. reflexivity.
      - cbn. repeat (rewrite let_pair_eq). cbn. rewrite Haux0. reflexivity.
      - cbn. repeat (rewrite let_pair_eq). cbn. rewrite Haux0. reflexivity.
      - cbn. repeat (rewrite let_pair_eq). cbn.
        destruct (Ctrl.PA.Rp.out live (Ctrl.PA.Rq.req aux)) as [resp | ].
        * destruct resp as [b' | ].
          + cbn. rewrite Haux0. reflexivity.
          + cbn. rewrite Haux0. reflexivity.
        * cbn. rewrite Haux0. reflexivity.
    Qed.

    (** [pa_aux_allocdone_persistent]: once the [alloc_traj] aux reaches
        [AllocDone (n, b)] at cycle [c], it stays [AllocDone (n, b)] at every later cycle
        [k >= c] (by [pa_aux_allocdone_step] + the [alloc_traj] recurrence). *)
    Lemma pa_aux_allocdone_persistent (ast0 : Ctrl.PA.state) (A0 : Alloc.t)
        (c : nat) (n b : nat) (k : nat) :
      c <= k ->
      pa_aux (fst (alloc_traj ast0 A0 c)) = AllocDone (n, b) ->
      pa_aux (fst (alloc_traj ast0 A0 k)) = AllocDone (n, b).
    Proof.
      intros Hle Hauxc.
      induction Hle as [| k' Hle' IH].
      - cbn. exact Hauxc.
      - rewrite (alloc_traj_S ast0 A0 k').
        cbn.
        repeat (rewrite let_pair_eq).
        cbn.
        apply (pa_aux_allocdone_step (fst (alloc_traj ast0 A0 k'))
                                     (snd (alloc_traj ast0 A0 k')) n b).
        apply IH.
    Qed.

    (** [pa_aux_checkready_finalizes]: if the [alloc_traj] aux at cycle [c] is
        [Allocating (n, nil, first)] (no remaining sizes) and the phase at [c] is
        [CheckReady], then the aux at cycle [S c] is
        [AllocDone (n, match first with Some b => b | None => 0 end)] (the
        [CheckReady] step applies [Rq.step], which finalizes an empty-sizes
        [Allocating] to [AllocDone], carrying the retained first base). *)
    Lemma pa_aux_checkready_finalizes (ast0 : Ctrl.PA.state) (A0 : Alloc.t)
        (c : nat) (n : nat) (first : option nat) :
      pa_aux (fst (alloc_traj ast0 A0 c)) = Allocating (n, nil, first) ->
      fst (fst (fst (alloc_traj ast0 A0 c))) = CheckReady ->
      pa_aux (fst (alloc_traj ast0 A0 (S c))) =
        AllocDone (n, match first with Some b => b | None => 0 end).
    Proof.
      intros Hauxc Hphc.
      rewrite (alloc_traj_S ast0 A0 c).
      cbn.
      destruct (alloc_traj ast0 A0 c) as [ast alloc].
      cbn.
      destruct ast as [[ph aux] alloc0].
      cbn in Hauxc.
      cbn in Hphc.
      rewrite Hphc.
      cbn.
      repeat (rewrite let_pair_eq).
      cbn.
      rewrite Hauxc.
      cbn.
      reflexivity.
    Qed.


    (** [pa_aux_first_base_step]: once the first base [Some b] is retained,
        one [pstep] never replaces it: an [Allocating] aux stays
        [Allocating] with first base [Some b] (popping at most one size on
        an [AOk] response), or finalizes to [AllocDone (n, b)] carrying
        [b]; an [AllocDone (n, b)] aux stays [AllocDone (n, b)]. *)
    Lemma pa_aux_first_base_step (ast : Ctrl.PA.state) (alloc : Alloc.t) (b : nat) :
      (exists n sizes, pa_aux ast = Allocating (n, sizes, Some b)) \/
      (exists n, pa_aux ast = AllocDone (n, b)) ->
      (exists n sizes, pa_aux (fst (Ctrl.PA.pstep ast alloc)) =
                       Allocating (n, sizes, Some b)) \/
      (exists n, pa_aux (fst (Ctrl.PA.pstep ast alloc)) = AllocDone (n, b)).
    Proof.
      intros [[n [sizes Haux]] | [n Haux]].
      - destruct ast as [[ph aux] alloc0]. cbn in Haux. subst aux.
        destruct ph as [ | | | ].
        + cbn; repeat (rewrite let_pair_eq); cbn.
          destruct sizes as [| hd tl].
          * right. eexists. reflexivity.
          * left. eexists. eexists. reflexivity.
        + cbn; repeat (rewrite let_pair_eq); cbn.
          destruct sizes as [| hd tl].
          * right. eexists. reflexivity.
          * left. eexists. eexists. reflexivity.
        + cbn; repeat (rewrite let_pair_eq); cbn.
          destruct sizes as [| hd tl].
          * right. eexists. reflexivity.
          * left. eexists. eexists. reflexivity.
        + cbn; repeat (rewrite let_pair_eq); cbn.
          destruct sizes as [| hd tl].
          * destruct (Ctrl.PA.Rp.out alloc None) as [resp | ].
            -- destruct resp as [b' | ].
               ++ right. eexists. cbn. reflexivity.
               ++ right. eexists. cbn. reflexivity.
            -- left. eexists. eexists. cbn. reflexivity.
          * destruct (Ctrl.PA.Rp.out alloc (Some hd)) as [resp | ].
            -- destruct resp as [b' | ].
               ++ left. eexists. eexists. cbn. reflexivity.
               ++ left. eexists. eexists. cbn. reflexivity.
            -- left. eexists. eexists. cbn. reflexivity.
      - destruct ast as [[ph aux] alloc0]. cbn in Haux. subst aux.
        destruct ph as [ | | | ].
        + cbn; repeat (rewrite let_pair_eq); cbn.
          right. eexists. reflexivity.
        + cbn; repeat (rewrite let_pair_eq); cbn.
          right. eexists. reflexivity.
        + cbn; repeat (rewrite let_pair_eq); cbn.
          right. eexists. reflexivity.
        + cbn; repeat (rewrite let_pair_eq); cbn.
          destruct (Ctrl.PA.Rp.out alloc None) as [resp | ].
          * right. eexists. cbn. reflexivity.
          * right. eexists. cbn. reflexivity.
    Qed.

    (** [alloc_first_base]: the retained first base is stable along the whole
        [alloc_traj] trajectory: from an [Allocating] aux with first base
        [Some b] (or an [AllocDone (n, b)] aux), every later aux is still
        [Allocating] with first base [Some b], or [AllocDone] carrying [b]. *)
    Lemma alloc_first_base (ast0 : Ctrl.PA.state) (A0 : Alloc.t) (n : nat) (b : nat) :
      (exists cnt sizes, pa_aux ast0 = Allocating (cnt, sizes, Some b)) \/
      (exists cnt, pa_aux ast0 = AllocDone (cnt, b)) ->
      forall k, k <= n ->
        (exists cnt sizes, pa_aux (fst (alloc_traj ast0 A0 k)) =
                           Allocating (cnt, sizes, Some b)) \/
        (exists cnt, pa_aux (fst (alloc_traj ast0 A0 k)) = AllocDone (cnt, b)).
    Proof.
      intros Haux0 k Hk.
      induction k as [| k' IH].
      - assert (Htraj0 : alloc_traj ast0 A0 0 = (ast0, A0)). { reflexivity. }
        rewrite Htraj0. cbn. exact Haux0.
      - assert (Hk'le : k' <= n). { lia. }
        rewrite (alloc_traj_S ast0 A0 k').
        cbn.
        repeat (rewrite let_pair_eq).
        cbn.
        apply (pa_aux_first_base_step (fst (alloc_traj ast0 A0 k'))
                                      (snd (alloc_traj ast0 A0 k')) b).
        exact (IH Hk'le).
    Qed.

    (** [aux_reachable]: the set of aux states reachable from the two-size entry
        aux [Allocating (0, 1 :: 1 :: nil, None)] along any [alloc_traj]
        trajectory. The done-count starts at 0 with the size list [1, 1] and
        no first base; it rises to 1 when the first size is consumed
        ([Allocating (1, 1 :: nil, Some b)] for the returned base [b]), to 2
        when the second is consumed ([Allocating (2, nil, Some b)]), and
        finally the aux is [AllocDone (2, b)] (the empty-list finalize,
        carrying the retained first base). In particular [AllocDone (0, _)]
        (and [AllocDone (1, _)]) are unreachable: the done-count only reaches
        [n] once [n] sizes have been consumed. *)
    Definition aux_reachable (aux : Ctrl.PA.Rq.t) : Prop :=
      aux = Allocating (0, 1 :: 1 :: nil, None) \/
      (exists b, aux = Allocating (1, 1 :: nil, Some b)) \/
      (exists b, aux = Allocating (2, nil, Some b)) \/
      (exists b, aux = AllocDone (2, b)).

    (** [pa_aux_reachable_step]: one [pstep] preserves [aux_reachable]. The
        request is [Some 1] while the size list is non-empty ([Allocating (0, [1,1], None)] / [Allocating (1, [1], Some b)]) and [None] once it is empty
        ([Allocating (2, [], Some b)] / [AllocDone (2, b)]). [Rq.step] is the identity except
        the empty-list finalize; [Rq.consume] drops the head size on [AOk] and
        holds on [AOom]/[None]. *)
    Lemma pa_aux_reachable_step (ast : Ctrl.PA.state) (alloc : Alloc.t) :
      aux_reachable (pa_aux ast) ->
      aux_reachable (pa_aux (fst (Ctrl.PA.pstep ast alloc))).
    Proof.
      intro Hreach.
      destruct ast as [[ph aux] alloc0].
      unfold aux_reachable in Hreach.
      destruct Hreach as [Haux | [[b Haux] | [[b Haux] | [b Haux]]]].
      - (* aux = Allocating (0, [1,1], None). *)
        cbn in Haux. subst aux.
        destruct ph as [ | | | ].
        + unfold aux_reachable. left. cbn. reflexivity.
        + unfold aux_reachable. left. cbn. reflexivity.
        + unfold aux_reachable. left. cbn. reflexivity.
        + cbn.
          destruct (Ctrl.PA.Rp.out alloc (Some 1)) as [resp | ].
          * destruct resp as [b' | ].
            -- unfold aux_reachable. right. left. exists b'. cbn. reflexivity.
            -- unfold aux_reachable. left. cbn. reflexivity.
          * unfold aux_reachable. left. cbn. reflexivity.
      - (* aux = Allocating (1, [1], Some b). *)
        cbn in Haux. subst aux.
        destruct ph as [ | | | ].
        + unfold aux_reachable. right. left. exists b. cbn. reflexivity.
        + unfold aux_reachable. right. left. exists b. cbn. reflexivity.
        + unfold aux_reachable. right. left. exists b. cbn. reflexivity.
        + cbn.
          destruct (Ctrl.PA.Rp.out alloc (Some 1)) as [resp | ].
          * destruct resp as [b' | ].
            -- unfold aux_reachable. right. right. left. exists b. cbn. reflexivity.
            -- unfold aux_reachable. right. left. exists b. cbn. reflexivity.
          * unfold aux_reachable. right. left. exists b. cbn. reflexivity.
      - (* aux = Allocating (2, [], Some b). *)
        cbn in Haux. subst aux.
        destruct ph as [ | | | ].
        + unfold aux_reachable. right. right. right. exists b. cbn. reflexivity.
        + unfold aux_reachable. right. right. right. exists b. cbn. reflexivity.
        + unfold aux_reachable. right. right. right. exists b. cbn. reflexivity.
        + cbn.
          destruct (Ctrl.PA.Rp.out alloc None) as [resp | ].
          * unfold aux_reachable. right. right. right. exists b. cbn. reflexivity.
          * unfold aux_reachable. right. right. left. exists b. cbn. reflexivity.
      - (* aux = AllocDone (2, b). *)
        cbn in Haux. subst aux.
        destruct ph as [ | | | ].
        + unfold aux_reachable. right. right. right. exists b. cbn. reflexivity.
        + unfold aux_reachable. right. right. right. exists b. cbn. reflexivity.
        + unfold aux_reachable. right. right. right. exists b. cbn. reflexivity.
        + cbn.
          destruct (Ctrl.PA.Rp.out alloc None) as [resp | ].
          * unfold aux_reachable. right. right. right. exists b. cbn. reflexivity.
          * unfold aux_reachable. right. right. right. exists b. cbn. reflexivity.
    Qed.

    (** [pa_aux_reachable]: from the size-1 entry aux, every aux on the
        [alloc_traj] trajectory is [aux_reachable] (hence never [AllocDone (0, b)]). *)
    Lemma pa_aux_reachable (ast0 : Ctrl.PA.state) (A0 : Alloc.t) (n : nat) :
      pa_aux ast0 = Allocating (0, 1 :: 1 :: nil, None) ->
      aux_reachable (pa_aux (fst (alloc_traj ast0 A0 n))).
    Proof.
      intro Haux0.
      induction n as [| n' IH].
      - unfold aux_reachable. left.
        assert (Htraj0 : alloc_traj ast0 A0 0 = (ast0, A0)). { reflexivity. }
        rewrite Htraj0. cbn. exact Haux0.
      - rewrite (alloc_traj_S ast0 A0 n').
        cbn.
        destruct (alloc_traj ast0 A0 n') as [ast alloc].
        cbn.
        repeat (rewrite let_pair_eq).
        cbn.
        apply (pa_aux_reachable_step ast alloc).
        apply IH.
    Qed.

    (** [pa_aux_no_allocdone0]: the size-1 entry trajectory never reaches
        [AllocDone (0, b)] for any [b] (corollary of [pa_aux_reachable]). *)
    Lemma pa_aux_no_allocdone0 (ast0 : Ctrl.PA.state) (A0 : Alloc.t) (n : nat) (b : nat) :
      pa_aux ast0 = Allocating (0, 1 :: 1 :: nil, None) ->
      pa_aux (fst (alloc_traj ast0 A0 n)) <> AllocDone (0, b).
    Proof.
      intros Haux0 Hcontra.
      assert (Hreach : aux_reachable (pa_aux (fst (alloc_traj ast0 A0 n)))).
      { apply (pa_aux_reachable ast0 A0 n). exact Haux0. }
      unfold aux_reachable in Hreach.
      destruct Hreach as [Hx | [[b' Hx] | [[b' Hx] | [b' Hx]]]].
      - rewrite Hx in Hcontra. discriminate Hcontra.
      - rewrite Hx in Hcontra. discriminate Hcontra.
      - rewrite Hx in Hcontra. discriminate Hcontra.
      - rewrite Hx in Hcontra. discriminate Hcontra.
    Qed.

   (** [traj_alloc_shape]: the **shape** of the [alloc_traj] trajectory from a
       [CheckReady] entry with a [Allocating (0, 1 :: 1 :: nil, None)] aux and a quiescent allocator,
       ending in a [CheckReady] / [Allocating (1, 1 :: nil, Some b)] state.
       **Why it holds.** The trajectory is [CheckReady -> Request -> Wait* ->
       Done -> CheckReady]. The aux advances [Waiting1 -> Waiting2] exactly once
       (on the [Done -> CheckReady] [consume]), and the endpoint is the **first**
       cycle where the aux is [Waiting2] (the [Haux_pre] premise: the aux is
       [Waiting1] at every earlier cycle). Aligning [alloc_traj] with [PA.PQ]
       (via [alloc_traj_from_checkready]) and applying [PA.pprogress] pins the
       first [Done] cycle [c_done]; the OOM guard + [corr_alloc] + [stable_alloc]
       force the response at [c_done] to be [AOk a1'], so the aux is
       [Allocating (1, 1 :: nil, Some b)] at [c_done + 1], which is the first [Waiting2] cycle;
       hence [n = c_done + 2], the final allocator is the [None]-step after
       [iter f c_done A0], and the response is first observable at
       [iter f (c_done - 1) A0]. *)
   Lemma traj_alloc_shape (ast0 : Ctrl.PA.state) (A0 : Alloc.t) (n : nat)
     (i : nat) (a : nat) (rest : list nat) (first : option nat) :
     fst (fst ast0) = CheckReady ->
     pa_aux ast0 = Allocating (i, a :: rest, first) ->
     Alloc.in_flight_alloc A0 = false ->
     Alloc.in_flight_free A0 = false ->
     (forall k, k < n -> pa_aux (fst (alloc_traj ast0 A0 k)) = Allocating (i, a :: rest, first)) ->
     (exists b, pa_aux (fst (alloc_traj ast0 A0 n)) =
                Allocating (S i, rest, keep_first first b)) ->
     fst (fst (fst (alloc_traj ast0 A0 n))) = CheckReady ->
     snd (Alloc.alloc A0 a) <> Allocator.AOom ->
     exists m, n = m + 2
       /\ snd (alloc_traj ast0 A0 n) = Alloc.step (iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) m A0) None None
       /\ Alloc.alloc_out (iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) (m - 1) A0) (Some a) None <> None
       /\ (forall j, j < m - 1 -> Alloc.alloc_out (iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) j A0) (Some a) None = None).
   Proof.
     set (f := fun s' : Alloc.t => Alloc.step s' (Some a) None).
     intros Hph0 Haux0 Hqa Hqf Haux_pre Hauxn Hphn Hoomb.
     destruct ast0 as [[ph aux] snap].
     cbn in Hph0. cbn in Haux0.
     destruct n as [| n'].
     - (* n = 0: the aux at cycle 0 is the entry aux = Allocating (i, a :: rest, first), not Waiting2. *)
       destruct Hauxn as [b Hauxn].
       cbn in Hauxn.
       rewrite Haux0 in Hauxn.
       cbn in Hauxn.
       inversion Hauxn. lia.
     - (* n = S n'. Bridge alloc_traj to PQ and apply pprogress. *)
       assert (Hreq : Ctrl.PA.Rq.req (Allocating (i, a :: rest, first)) = Some a). { cbn. reflexivity. }
        assert (Hstep_aux : Ctrl.PA.Rq.step (Allocating (i, a :: rest, first)) = Allocating (i, a :: rest, first)). { cbn. reflexivity. }
       assert (Hidle : Ctrl.PA.Rp.in_flight A0 = false).
       { change (Ctrl.PA.Rp.in_flight A0) with (Alloc.in_flight_alloc A0). exact Hqa. }
       assert (Hstep_idle : Ctrl.PA.Rp.step A0 None = A0).
       { change (Ctrl.PA.Rp.step A0 None) with (Alloc.step A0 None None).
         apply (Alloc.idle_preserves_alloc_state A0).
         * exact Hqa.
         * exact Hqf. }
       assert (Hbridge : alloc_traj (ph, aux, snap) A0 (S n')
                  = Ctrl.PA.PQ (Allocating (i, a :: rest, first)) snap A0 n').
       { rewrite Hph0. rewrite Haux0.
         transitivity (Ctrl.PA.PQ (Allocating (i, a :: rest, first)) snap (Ctrl.PA.Rp.step A0 None) n').
         - apply (alloc_traj_from_checkready (Allocating (i, a :: rest, first)) a snap A0 n' Hreq Hidle).
         - f_equal. exact Hstep_idle. }
       assert (Hauxn_pq : exists b, pa_aux (fst (Ctrl.PA.PQ (Allocating (i, a :: rest, first)) snap A0 n')) = Allocating (S i, rest, keep_first first b)).
       { rewrite Hbridge in Hauxn. exact Hauxn. }
       assert (Hphn_pq : fst (fst (fst (Ctrl.PA.PQ (Allocating (i, a :: rest, first)) snap A0 n'))) = CheckReady).
       { rewrite Hbridge in Hphn. exact Hphn. }
       assert (Haux_pre_pq : forall k', k' < n' ->
                pa_aux (fst (Ctrl.PA.PQ (Allocating (i, a :: rest, first)) snap A0 k')) = Allocating (i, a :: rest, first)).
       { intros k' Hk'lt.
         assert (Hk'S : S k' < S n'). { lia. }
         specialize (Haux_pre (S k') Hk'S).
         assert (Hbr_k' : alloc_traj (ph, aux, snap) A0 (S k')
                    = Ctrl.PA.PQ (Allocating (i, a :: rest, first)) snap A0 k').
         { rewrite Hph0. rewrite Haux0.
           transitivity (Ctrl.PA.PQ (Allocating (i, a :: rest, first)) snap (Ctrl.PA.Rp.step A0 None) k').
           - apply (alloc_traj_from_checkready (Allocating (i, a :: rest, first)) a snap A0 k' Hreq Hidle).
           - f_equal. exact Hstep_idle. }
         rewrite Hbr_k' in Haux_pre.
         cbn in Haux_pre.
         exact Haux_pre. }
       pose proof (Ctrl.PA.pprogress (Allocating (i, a :: rest, first)) snap A0 a Hreq Hidle) as Hpp.
       destruct Hpp as [c_done [Hcb [Hdone [Hcpos [Hconn [Hph_c' Hfirst]]]]]].
       assert (Haux_cdone : pa_aux (fst (Ctrl.PA.PQ (Allocating (i, a :: rest, first)) snap A0 c_done)) = Allocating (i, a :: rest, first)).
       { apply (pa_pq_no_done_before_impl_initial_aux (Allocating (i, a :: rest, first)) snap A0 c_done Hstep_aux).
         intros c'' Hc''lt.
         apply Hfirst. exact Hc''lt. }
       (* Before the first Done, the phase is always handshake (Request/Wait). *)
       assert (Hhs_before : forall j, j < c_done ->
                Ctrl.PA.is_handshake_at (Allocating (i, a :: rest, first)) snap A0 j).
       { intros j Hjlt.
         induction j as [| j' IH].
         - unfold Ctrl.PA.is_handshake_at.
           cbn. repeat (rewrite let_pair_eq). cbn.
           exact I.
         - assert (Hj'lt : j' < c_done). { lia. }
           assert (HIH : Ctrl.PA.is_handshake_at (Allocating (i, a :: rest, first)) snap A0 j').
           { apply IH. exact Hj'lt. }
           unfold Ctrl.PA.is_handshake_at in HIH.
           change (match fst (fst (fst (Ctrl.PA.PQ (Allocating (i, a :: rest, first)) snap A0 j'))) with
                  | Request => True
                  | Wait => True
                  | _ => False end) in HIH.
           unfold Ctrl.PA.is_handshake_at.
           change (match fst (fst (fst (Ctrl.PA.PQ (Allocating (i, a :: rest, first)) snap A0 (S j')))) with
                  | Request => True
                  | Wait => True
                  | _ => False end).
           change (match fst (fst (fst (let (st_prev, resp_prev) := Ctrl.PA.PQ (Allocating (i, a :: rest, first)) snap A0 j' in
                                        let (st, resp_in) := Ctrl.PA.pstep st_prev resp_prev in
                                        (st, Ctrl.PA.Rp.step resp_prev resp_in)))) with
                  | Request => True
                  | Wait => True
                  | _ => False end).
           cbn.
           repeat (rewrite let_pair_eq).
           cbn.
           destruct (Ctrl.PA.PQ (Allocating (i, a :: rest, first)) snap A0 j') as [st_j' live_j'] eqn:Hdestr_hs.
           destruct st_j' as [[ph_j' aux_j'] snap_j'].
           cbn in HIH.
           destruct ph_j'.
           + exfalso. cbn in HIH. inversion HIH.
           + cbn. repeat (rewrite let_pair_eq). cbn.
             destruct (Ctrl.PA.Rp.out live_j' (Ctrl.PA.Rq.req aux_j')) as [resp | ] eqn:Hout_j'.
             * exfalso.
               assert (Hdone_j1 : Ctrl.PA.is_done_at (Allocating (i, a :: rest, first)) snap A0 (S j')).
               { unfold Ctrl.PA.is_done_at.
                 change (match fst (let (st_prev, resp_prev) := Ctrl.PA.PQ (Allocating (i, a :: rest, first)) snap A0 j' in
                                    let (st, resp_in) := Ctrl.PA.pstep st_prev resp_prev in
                                    (st, Ctrl.PA.Rp.step resp_prev resp_in)) with
                         | (Done, _, _) => True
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
             destruct (Ctrl.PA.Rp.out live_j' (Ctrl.PA.Rq.req aux_j')) as [resp | ] eqn:Hout_j'.
             * exfalso.
               assert (Hdone_j1 : Ctrl.PA.is_done_at (Allocating (i, a :: rest, first)) snap A0 (S j')).
               { unfold Ctrl.PA.is_done_at.
                 change (match fst (let (st_prev, resp_prev) := Ctrl.PA.PQ (Allocating (i, a :: rest, first)) snap A0 j' in
                                    let (st, resp_in) := Ctrl.PA.pstep st_prev resp_prev in
                                    (st, Ctrl.PA.Rp.step resp_prev resp_in)) with
                         | (Done, _, _) => True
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
             assert (Hdone_j' : Ctrl.PA.is_done_at (Allocating (i, a :: rest, first)) snap A0 j').
             { unfold Ctrl.PA.is_done_at.
               rewrite Hdestr_hs. cbn. exact I. }
             apply (Hfirst j'). lia.
             exact Hdone_j'. }
       (* Before the first Done, the PQ allocator threads by f. *)
       assert (Halloc_before : forall j, j < c_done ->
                snd (Ctrl.PA.PQ (Allocating (i, a :: rest, first)) snap A0 j) = iter f j A0).
       { intros j Hjlt.
         induction j as [| j' IH].
         - cbn. reflexivity.
         - assert (Hj'lt : j' < c_done). { lia. }
           assert (HIH : snd (Ctrl.PA.PQ (Allocating (i, a :: rest, first)) snap A0 j') = iter f j' A0).
           { apply IH. exact Hj'lt. }
           rewrite (PA_PQ_S (Allocating (i, a :: rest, first)) snap A0 j').
           cbn.
           repeat (rewrite let_pair_eq).
           cbn.
           (* The phase at j' is handshake (Hhs_before) and the aux is
              [Allocating (i, a :: rest, first)], so the resp_in of the pstep at j' is [Some a].
              Stated in terms of [PQ j'] so it rewrites the main goal. *)
           assert (Hresp : snd (Ctrl.PA.pstep (fst (Ctrl.PA.PQ (Allocating (i, a :: rest, first)) snap A0 j'))
                                      (snd (Ctrl.PA.PQ (Allocating (i, a :: rest, first)) snap A0 j')))
                     = Some a).
           { destruct (Ctrl.PA.PQ (Allocating (i, a :: rest, first)) snap A0 j') as [st_j' live_j'] eqn:Hdestr.
             destruct st_j' as [ph_aux snap_j'].
             destruct ph_aux as [ph_j' aux_j'].
             (* The phase at j' is handshake (Request or Wait). *)
             assert (Hph_hs : ph_j' = Request \/ ph_j' = Wait).
             { assert (HHs : Ctrl.PA.is_handshake_at (Allocating (i, a :: rest, first)) snap A0 j').
               { apply (Hhs_before j'). exact Hj'lt. }
               unfold Ctrl.PA.is_handshake_at in HHs.
               change (match fst (fst (fst (Ctrl.PA.PQ (Allocating (i, a :: rest, first)) snap A0 j'))) with
                      | Request => True
                      | Wait => True
                      | _ => False end) in HHs.
               rewrite Hdestr in HHs.
               cbn in HHs.
               destruct ph_j'.
               + exfalso. cbn in HHs. inversion HHs.
               + left. reflexivity.
               + right. reflexivity.
               + exfalso. cbn in HHs. inversion HHs. }
             (* The aux at j' is [Allocating (i, a :: rest, first)] (no Done before j'). *)
             assert (Haux : aux_j' = Allocating (i, a :: rest, first)).
             { assert (Haux_pq : snd (fst (fst (Ctrl.PA.PQ (Allocating (i, a :: rest, first)) snap A0 j'))) = Allocating (i, a :: rest, first)).
               { apply (pa_pq_no_done_before_impl_initial_aux (Allocating (i, a :: rest, first)) snap A0 j' Hstep_aux).
                 intros c'' Hc''lt. apply Hfirst. lia. }
               assert (Haux_proj : snd (fst (fst (Ctrl.PA.PQ (Allocating (i, a :: rest, first)) snap A0 j'))) = aux_j').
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
           unfold Ctrl.PA.Rp.step.
           rewrite (iter_comm _ f j' A0).
           reflexivity. }
       (* The PQ allocator at c_done = iter f c_done A0 (handshake step). *)
        assert (Halloc_cd : snd (Ctrl.PA.PQ (Allocating (i, a :: rest, first)) snap A0 c_done) = iter f c_done A0).
        { assert (Hcd_S : c_done = S (c_done - 1)). { lia. }
          rewrite Hcd_S.
          rewrite (PA_PQ_S (Allocating (i, a :: rest, first)) snap A0 (c_done - 1)).
          cbn.
          repeat (rewrite let_pair_eq).
          cbn.
          (* The resp_in at (c_done - 1) is [Some a] (handshake + aux [Allocating (i, a :: rest, first)]).
             Stated in terms of [PQ (c_done - 1)] so it rewrites the main goal. *)
          assert (Hresp : snd (Ctrl.PA.pstep (fst (Ctrl.PA.PQ (Allocating (i, a :: rest, first)) snap A0 (c_done - 1)))
                                     (snd (Ctrl.PA.PQ (Allocating (i, a :: rest, first)) snap A0 (c_done - 1))))
                     = Some a).
          { destruct (Ctrl.PA.PQ (Allocating (i, a :: rest, first)) snap A0 (c_done - 1)) as [st_c' live_c'] eqn:Hdestr.
            destruct st_c' as [ph_aux snap_c'].
            destruct ph_aux as [ph_c' aux_c'].
            (* The phase at (c_done - 1) is handshake (Request or Wait). *)
            assert (Hph_hs : ph_c' = Request \/ ph_c' = Wait).
            { assert (HHs : Ctrl.PA.is_handshake_at (Allocating (i, a :: rest, first)) snap A0 (c_done - 1)).
              { exact Hph_c'. }
              unfold Ctrl.PA.is_handshake_at in HHs.
              change (match fst (fst (fst (Ctrl.PA.PQ (Allocating (i, a :: rest, first)) snap A0 (c_done - 1)))) with
                     | Request => True
                     | Wait => True
                     | _ => False end) in HHs.
              rewrite Hdestr in HHs.
              cbn in HHs.
              destruct ph_c'.
              + exfalso. cbn in HHs. inversion HHs.
              + left. reflexivity.
              + right. reflexivity.
              + exfalso. cbn in HHs. inversion HHs. }
            (* The aux at (c_done - 1) is [Allocating (i, a :: rest, first)] (no Done before c_done). *)
            assert (Haux : aux_c' = Allocating (i, a :: rest, first)).
            { assert (Haux_pq : snd (fst (fst (Ctrl.PA.PQ (Allocating (i, a :: rest, first)) snap A0 (c_done - 1)))) = Allocating (i, a :: rest, first)).
              { apply (pa_pq_no_done_before_impl_initial_aux (Allocating (i, a :: rest, first)) snap A0 (c_done - 1) Hstep_aux).
                intros c'' Hc''lt. apply Hfirst. lia. }
              assert (Haux_proj : snd (fst (fst (Ctrl.PA.PQ (Allocating (i, a :: rest, first)) snap A0 (c_done - 1)))) = aux_c').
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
          assert (Halloc_c' : snd (Ctrl.PA.PQ (Allocating (i, a :: rest, first)) snap A0 (c_done - 1)) = iter f (c_done - 1) A0).
          { apply Halloc_before. lia. }
          rewrite Hresp.
          rewrite Halloc_c'.
          unfold Ctrl.PA.Rp.step.
          rewrite (iter_comm _ f (c_done - 1) A0).
          reflexivity. }
       (* The response at c_done is AOk a1' (corr_alloc + OOM + stability). *)
       pose proof (Alloc.corr_alloc A0 a) as Hcorr.
       destruct Hcorr as [k [Hkb [r [Hout_k [Hr_eq _]]]]].
       destruct r as [a1' | ].
       + (* r = AOk a1'. *)
         (* The response at c_done - 1 is Some _ (the Done phase at c_done). *)
         assert (Hresp_c1_some : Alloc.alloc_out (iter f (c_done - 1) A0) (Some a) None <> None).
         { intros Hcontra.
           exfalso.
           unfold Ctrl.PA.is_done_at in Hdone.
           assert (Hcd_S : c_done = S (c_done - 1)). { lia. }
           rewrite Hcd_S in Hdone.
           cbn in Hdone.
           cbn in Hdone.
           destruct (Ctrl.PA.PQ (Allocating (i, a :: rest, first)) snap A0 (c_done - 1)) as [st_c' live_c'] eqn:Hdestr2.
           destruct st_c' as [[ph_c' aux_c'] snap_c'].
           cbn in Hdone.
           cbn in Hdone.
           unfold Ctrl.PA.pstep in Hdone.
           cbn in Hdone.
           cbn in Hdone.
           (* The phase at (c_done - 1) is handshake (Request or Wait). *)
           assert (Hph_hs : ph_c' = Request \/ ph_c' = Wait).
           { unfold Ctrl.PA.is_handshake_at in Hph_c'.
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
             destruct (Ctrl.PA.Rp.out live_c' (Ctrl.PA.Rq.req aux_c')) as [resp | ] eqn:Hout_destr.
             - cbn in Hdone.
               assert (Hlive_c' : live_c' = iter f (c_done - 1) A0).
               { cbn in Hconn.
                 exact Hconn. }
               assert (Haux_c' : aux_c' = Allocating (i, a :: rest, first)).
               { assert (Haux_pq : snd (fst (fst (Ctrl.PA.PQ (Allocating (i, a :: rest, first)) snap A0 (c_done - 1)))) = Allocating (i, a :: rest, first)).
                 { apply (pa_pq_no_done_before_impl_initial_aux (Allocating (i, a :: rest, first)) snap A0 (c_done - 1) Hstep_aux).
                   intros c'' Hc''lt. apply Hfirst. lia. }
                 assert (Haux_proj : snd (fst (fst (Ctrl.PA.PQ (Allocating (i, a :: rest, first)) snap A0 (c_done - 1)))) = aux_c').
                 { rewrite Hdestr2. cbn. reflexivity. }
                 rewrite Haux_proj in Haux_pq.
                 exact Haux_pq. }
               rewrite Hlive_c' in Hout_destr. rewrite Haux_c' in Hout_destr.
               unfold Ctrl.PA.Rp.out in Hout_destr.
               cbn in Hout_destr.
               rewrite Hcontra in Hout_destr.
               discriminate Hout_destr.
             - cbn in Hdone.
               exact Hdone.
           + rewrite Hph_wait in Hdone.
             cbn in Hdone.
             destruct (Ctrl.PA.Rp.out live_c' (Ctrl.PA.Rq.req aux_c')) as [resp | ] eqn:Hout_destr.
             - cbn in Hdone.
               assert (Hlive_c' : live_c' = iter f (c_done - 1) A0).
               { cbn in Hconn.
                 exact Hconn. }
               assert (Haux_c' : aux_c' = Allocating (i, a :: rest, first)).
               { assert (Haux_pq : snd (fst (fst (Ctrl.PA.PQ (Allocating (i, a :: rest, first)) snap A0 (c_done - 1)))) = Allocating (i, a :: rest, first)).
                 { apply (pa_pq_no_done_before_impl_initial_aux (Allocating (i, a :: rest, first)) snap A0 (c_done - 1) Hstep_aux).
                   intros c'' Hc''lt. apply Hfirst. lia. }
                 assert (Haux_proj : snd (fst (fst (Ctrl.PA.PQ (Allocating (i, a :: rest, first)) snap A0 (c_done - 1)))) = aux_c').
                 { rewrite Hdestr2. cbn. reflexivity. }
                 rewrite Haux_proj in Haux_pq.
                 exact Haux_pq. }
               rewrite Hlive_c' in Hout_destr. rewrite Haux_c' in Hout_destr.
               unfold Ctrl.PA.Rp.out in Hout_destr.
               cbn in Hout_destr.
               rewrite Hcontra in Hout_destr.
               discriminate Hout_destr.
             - cbn in Hdone.
               exact Hdone. }
         (* By stability, the response at c_done - 1 is AOk a1'. *)
         assert (Hresp_c1 : Alloc.alloc_out (iter f (c_done - 1) A0) (Some a) None = Some (Allocator.AOk a1')).
         { destruct (Alloc.alloc_out (iter f (c_done - 1) A0) (Some a) None) as [r1 | ] eqn:Hdestr_resp.
            + assert (Hord : k <= c_done - 1 \/ c_done - 1 <= k). { lia. }
              destruct Hord as [Hk_le | Hc1_le].
              - pose proof (Alloc.stable_alloc A0 (Some a) None k (c_done - 1) Hk_le) as Hstable.
                rewrite Hout_k in Hstable.
                simpl in Hstable.
                rewrite <- Hdestr_resp.
                exact Hstable.
              - change (Alloc.alloc_out (iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) (c_done - 1) A0) (Some a) None = Some r1) in Hdestr_resp.
                pose proof (Alloc.stable_alloc A0 (Some a) None (c_done - 1) k Hc1_le) as Hstable.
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
          assert (Hresp_cd : Alloc.alloc_out (iter f c_done A0) (Some a) None = Some (Allocator.AOk a1')).
          { assert (Hcd_S2 : c_done = S (c_done - 1)). { lia. }
            pose proof (Alloc.stable_alloc A0 (Some a) None (c_done - 1) (S (c_done - 1)) (le_S (c_done - 1) (c_done - 1) (le_n (c_done - 1)))) as Hstable.
            change (Alloc.alloc_out (iter (fun s' : Alloc.t => Alloc.step s' (Some a) None) (c_done - 1) A0) (Some a) None = Some (Allocator.AOk a1')) in Hresp_c1.
            rewrite Hresp_c1 in Hstable.
            simpl in Hstable.
            rewrite Hcd_S2.
            exact Hstable. }
         (* The aux at c_done + 1 is Allocating (S i, rest, keep_first first b) (the consume at c_done). *)
         assert (Haux_cd1 : exists b, pa_aux (fst (Ctrl.PA.PQ (Allocating (i, a :: rest, first)) snap A0 (S c_done))) = Allocating (S i, rest, keep_first first b)).
          { exists a1'. rewrite (PA_PQ_S (Allocating (i, a :: rest, first)) snap A0 c_done).
            cbn.
            repeat (rewrite let_pair_eq).
            cbn.
            destruct (Ctrl.PA.PQ (Allocating (i, a :: rest, first)) snap A0 c_done) as [st_cd live_cd] eqn:Hdestr3.
            destruct st_cd as [[ph_cd aux_cd] snap_cd].
            (* The phase at c_done is Done (Hdone). *)
            assert (Hph_cd_done : ph_cd = Done).
            { unfold Ctrl.PA.is_done_at in Hdone.
              change (match fst (Ctrl.PA.PQ (Allocating (i, a :: rest, first)) snap A0 c_done) with
                     | (Done, _, _) => True
                     | _ => False end) in Hdone.
              rewrite Hdestr3 in Hdone.
              cbn in Hdone.
              destruct ph_cd.
              + exfalso. cbn in Hdone. inversion Hdone.
              + exfalso. cbn in Hdone. inversion Hdone.
              + exfalso. cbn in Hdone. inversion Hdone.
              + reflexivity. }
            (* The aux at c_done is Allocating (i, a :: rest, first) (Haux_cdone). *)
            assert (Haux_cd : aux_cd = Allocating (i, a :: rest, first)).
            { cbn in Haux_cdone.
              exact Haux_cdone. }
            (* The allocator at c_done is iter f c_done A0 (Halloc_cd). *)
            assert (Hlive_cd : live_cd = iter f c_done A0).
            { cbn in Halloc_cd.
              exact Halloc_cd. }
            rewrite Hph_cd_done.
            rewrite Haux_cd.
            rewrite Hlive_cd.
            unfold pa_aux.
            cbn.
            repeat (rewrite let_pair_eq).
            cbn.
            unfold Ctrl.PA.pstep.
            cbn.
            repeat (rewrite let_pair_eq).
            cbn.
            unfold Ctrl.PA.Rp.out.
            rewrite Hresp_cd.
            cbn.
            repeat (rewrite let_pair_eq).
            cbn.
            reflexivity. }         (* The aux is Waiting1 for all k < c_done + 1 (no Done before c_done). *)
         assert (Haux_pre_cd1 : forall k2, k2 < S c_done ->
                  pa_aux (fst (Ctrl.PA.PQ (Allocating (i, a :: rest, first)) snap A0 k2)) = Allocating (i, a :: rest, first)).
         { intros k2 Hk2lt.
           apply (pa_pq_no_done_before_impl_initial_aux (Allocating (i, a :: rest, first)) snap A0 k2 Hstep_aux).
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
               assert (Hauxn_w1 : pa_aux (fst (Ctrl.PA.PQ (Allocating (i, a :: rest, first)) snap A0 n')) = Allocating (i, a :: rest, first)).
               { apply Haux_pre_cd1. lia. }
               rewrite Hauxn_w1 in Hauxn_pq.
               destruct Hauxn_pq as [b Hauxn_pq].
               cbn in Hauxn_pq.
               inversion Hauxn_pq. lia. }
           assert (Hn'_le : n' <= S c_done).
           { destruct (classic (n' <= S c_done)) as [Hle | Hgt].
             - exact Hle.
             - exfalso.
               assert (Haux_cd1_w1 : pa_aux (fst (Ctrl.PA.PQ (Allocating (i, a :: rest, first)) snap A0 (S c_done))) = Allocating (i, a :: rest, first)).
               { apply (Haux_pre_pq (S c_done)). lia. }
               rewrite Haux_cd1_w1 in Haux_cd1.
               destruct Haux_cd1 as [b Haux_cd1].
               cbn in Haux_cd1.
               inversion Haux_cd1. lia. }
           lia. }
         (* Set m = c_done. Extract the 4 conjuncts. *)
         exists c_done.
         split.
         rewrite Hn'_eq. lia.
         split.
         (* snd (alloc_traj ast0 A0 n) = Alloc.step (iter f c_done A0) None None. *)
           rewrite Hbridge.
           rewrite Hn'_eq.
           rewrite (PA_PQ_S (Allocating (i, a :: rest, first)) snap A0 c_done).
           cbn.
           repeat (rewrite let_pair_eq).
           cbn.
           rewrite Halloc_cd.
           (* The state at [c_done] is in the [Done] phase ([Hdone]); the [Done]
              branch of [pstep] returns [None] as resp_in. *)
           assert (Hresp_none : snd (Ctrl.PA.pstep (fst (Ctrl.PA.PQ (Allocating (i, a :: rest, first)) snap A0 c_done)) (iter f c_done A0)) = None).
           { unfold Ctrl.PA.pstep.
             destruct (Ctrl.PA.PQ (Allocating (i, a :: rest, first)) snap A0 c_done) as [st_cd live_cd] eqn:Hdestr4.
             destruct st_cd as [[ph_cd aux_cd] snap_cd].
             unfold Ctrl.PA.is_done_at in Hdone.
             change (match fst (Ctrl.PA.PQ (Allocating (i, a :: rest, first)) snap A0 c_done) with
                    | (Done, _, _) => True
                    | _ => False end) in Hdone.
             rewrite Hdestr4 in Hdone.
             cbn in Hdone.
             destruct ph_cd.
             + exfalso. cbn in Hdone. inversion Hdone.
             + exfalso. cbn in Hdone. inversion Hdone.
             + exfalso. cbn in Hdone. inversion Hdone.
             + cbn.
               destruct (Ctrl.PA.Rp.out (iter f c_done A0) (Ctrl.PA.Rq.req aux_cd)) as [resp | ].
               * cbn. reflexivity.
               * cbn. reflexivity. }
           rewrite Hresp_none.
           cbn.
           reflexivity.
         split.
         (* alloc_out (iter f (c_done - 1) A0) (Some a) None <> None. *)
           exact Hresp_c1_some.
         (* forall j < c_done - 1, alloc_out (iter f j A0) (Some a) None = None. *)
           intros j Hjlt.
           assert (Hsj_lt : S j < c_done). { lia. }
           assert (Hno_done : ~ Ctrl.PA.is_done_at (Allocating (i, a :: rest, first)) snap A0 (S j)).
           { apply Hfirst. exact Hsj_lt. }
           assert (Hhs_j : Ctrl.PA.is_handshake_at (Allocating (i, a :: rest, first)) snap A0 j).
           { apply Hhs_before. lia. }
           assert (Halloc_j : snd (Ctrl.PA.PQ (Allocating (i, a :: rest, first)) snap A0 j) = iter f j A0).
           { apply Halloc_before. lia. }
           destruct (Alloc.alloc_out (iter f j A0) (Some a) None) as [r | ] eqn:Hresp.
           * (* Response at cycle j => Done phase at cycle S j: contradicts Hno_done. *)
             exfalso.
             apply Hno_done.
             assert (Hdone_Sj : Ctrl.PA.is_done_at (Allocating (i, a :: rest, first)) snap A0 (S j)).
             {
               unfold Ctrl.PA.is_done_at.
               change (match fst (let (st_prev, resp_prev) := Ctrl.PA.PQ (Allocating (i, a :: rest, first)) snap A0 j in
                                    let (st, resp_in) := Ctrl.PA.pstep st_prev resp_prev in
                                    (st, Ctrl.PA.Rp.step resp_prev resp_in)) with
                       | (Done, _, _) => True
                       | _ => False end).
               destruct (Ctrl.PA.PQ (Allocating (i, a :: rest, first)) snap A0 j) as [st_j live_j] eqn:Hdestr_j.
               cbn.
               repeat (rewrite let_pair_eq).
               cbn.
               destruct st_j as [[ph_j aux_j] snap_j].
               cbn in Halloc_j.
               assert (Hjn' : j < n'). { lia. }
               assert (Haux_j : aux_j = Allocating (i, a :: rest, first)).
               { specialize (Haux_pre_pq j Hjn').
                 rewrite Hdestr_j in Haux_pre_pq.
                 cbn in Haux_pre_pq.
                 exact Haux_pre_pq. }
               destruct ph_j.
               + (* CheckReady: contradicts Hhs_j. *)
                 exfalso.
                 unfold Ctrl.PA.is_handshake_at in Hhs_j.
                 rewrite Hdestr_j in Hhs_j.
                 cbn in Hhs_j.
                 inversion Hhs_j.
               + (* Request: out = Some r => phase' = Done. *)
                 cbn.
                 assert (Hreq_j : Ctrl.PA.Rq.req aux_j = Some a).
                 { rewrite Haux_j. cbn. reflexivity. }
                 rewrite Hreq_j.
                 unfold Ctrl.PA.Rp.out.
                 rewrite Halloc_j.
                 rewrite Hresp.
                 cbn.
                 exact I.
               + (* Wait: same. *)
                 cbn.
                 assert (Hreq_j : Ctrl.PA.Rq.req aux_j = Some a).
                 { rewrite Haux_j. cbn. reflexivity. }
                 rewrite Hreq_j.
                 unfold Ctrl.PA.Rp.out.
                 rewrite Halloc_j.
                 rewrite Hresp.
                 cbn.
                 exact I.
               + (* Done: contradicts Hhs_j. *)
                 exfalso.
                 unfold Ctrl.PA.is_handshake_at in Hhs_j.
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

End MakeInfraAlloc.
