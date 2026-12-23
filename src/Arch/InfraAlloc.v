(**
 * InfraAlloc — the ALLOC/PA-concern sub-functor of the Organization phase
 * (issue #92).
 *
 * Extracted from [Infra] (which is rewritten as a thin composition in S18):
 * concern **C4 (ALLOC/PA)** — the alloc-protocol trajectory ([alloc_traj]) and
 * its laws ([alloc_traj_S], [PA_PQ_S]), the [pa_*] auxiliary predicates and
 * their monotonicity / progress / reachability lemmas, and the alloc-phase
 * inflight / phase / pstep lemmas.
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

 Module MakeInfraAlloc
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


   (**************************************************************************)
   (** ** Alloc-phase trajectory (alloc_traj + its laws) *)

   (** [alloc_traj ast0 alloc0 n] is the **alloc-protocol trajectory**: the
       joint state + live allocator after [n] iterations of one [PA.pstep] +
       one [PA.Rp.step], starting from the entry joint state [ast0] and entry
       allocator [alloc0]. This is the **generalized** [PA.PQ] trajectory:
       unlike [PA.PQ] (which starts in [PA.Request] at [c = 0]), [alloc_traj]
       starts in **any** phase (the entry phase of the composite machine's
       alloc protocol), so it models the composite trajectory from an
       arbitrary entry state. The allocator is threaded by [PA.Rp.step]
       (= [Alloc.step _ _ None], the alloc port driven, the free port held
       idle), the same step the composite drive applies to the allocator in
       [CtlAlloc] / [CtlAlloc]. *)
   Fixpoint alloc_traj (ast0 : Ctrl.PA.state) (alloc0 : Alloc.t) (n : nat)
     : Ctrl.PA.state * Alloc.t :=
     match n with
     | 0 => (ast0, alloc0)
     | S n' =>
         let (ast, alloc) := alloc_traj ast0 alloc0 n' in
         let (ast', resp_in) := Ctrl.PA.pstep ast alloc in
         (ast', Ctrl.PA.Rp.step alloc resp_in)
     end.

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
        holds the count (or finalizes to [AllocDone n], the same count);
        [Rq.consume] on [AOk] raises it to [S n], on [AOom] holds it, and holds
        [AllocDone]. Hence the done-count is monotone along the whole
        [alloc_traj] trajectory. *)
    Lemma pa_progress_mono (ast : Ctrl.PA.state) (live : Alloc.t) :
      Ctrl.PA.Rq.progress (pa_aux ast) <=
      Ctrl.PA.Rq.progress (pa_aux (fst (Ctrl.PA.pstep ast live))).
    Proof.
      destruct ast as [[ph rq] alloc0].
      destruct rq as [[n sizes] | n].
      (* rq = Allocating (n, sizes): done-count n. Destruct the phase. *)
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
      (* rq = AllocDone n: done-count n, held by step/consume. Destruct the phase. *)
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
      destruct rq as [n_sz | ndone].
      - (* Allocating: Hdone : false = true. Contradiction. *)
        exfalso.
        cbn in Hdone.
        discriminate Hdone.
      - (* AllocDone ndone: step/consume preserve AllocDone. *)
        destruct ph as [ | | | ].
        + (* CheckReady: aux' = step (AllocDone ndone) = AllocDone ndone. *)
          unfold Ctrl.PA.pstep. cbn. reflexivity.
        + (* Request: aux' = step (AllocDone ndone) = AllocDone ndone. *)
          unfold Ctrl.PA.pstep. cbn. reflexivity.
        + (* Wait: aux' = step (AllocDone ndone) = AllocDone ndone. *)
          unfold Ctrl.PA.pstep. cbn. reflexivity.
        + (* Done: aux' = consume (AllocDone ndone) resp (or held) = AllocDone ndone. *)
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
        carries no pending sizes ([Allocating (n, nil)] / [AllocDone n]). *)
    Definition pa_aux_sizes_one (ast : Ctrl.PA.state) : Prop :=
      match pa_aux ast with
      | Allocating (n, sizes) => forall x, List.In x sizes -> x = 1
      | AllocDone n => True
      end.

    (** [pa_aux_size_one_step]: the size-1 invariant of the alloc-protocol aux
        is preserved through one [pstep]. [Rq.step] is the identity (CheckReady /
        Request / Wait, except the [Allocating (n, nil)] finalize); [Rq.consume]
        drops the head size on [AOk] (a suffix of a list of 1s is a list of 1s)
        and holds on [AOom]/[None]. Stated for a single step so the [alloc_traj]
        fixpoint is never destructed (only expanded one level by [alloc_traj_S]). *)
    Lemma pa_aux_size_one_step (ast : Ctrl.PA.state) (alloc : Alloc.t) :
      pa_aux_sizes_one ast ->
      pa_aux_sizes_one (fst (Ctrl.PA.pstep ast alloc)).
    Proof.
      intro Hsz.
      destruct ast as [[ph aux] alloc0].
      destruct aux as [[n sizes] | n].
      (* aux = Allocating (n, sizes). Destruct the phase. *)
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
      (* aux = AllocDone n: step/consume hold it (vacuous). *)
      destruct ph as [ | | | ].
      cbn; trivial.
      cbn; trivial.
      cbn; trivial.
      cbn; repeat (rewrite let_pair_eq); cbn.
      destruct (Ctrl.PA.Rp.out alloc None) as [resp |]; cbn; trivial.
    Qed.

    (** [pa_aux_always_one]: if the initial aux is [Allocating (0, 1 :: 1 :: nil)] (the
        size-1 placeholder), every per-agent size in the aux is 1 along any
        [alloc_traj] trajectory. Built by induction on the step count, applying
        [pa_aux_size_one_step] at each step (so the [alloc_traj] fixpoint is
        never destructed, only expanded one level by [alloc_traj_S]). *)
    Lemma pa_aux_always_one (ast0 : Ctrl.PA.state) (alloc0 : Alloc.t) (n : nat) :
      pa_aux ast0 = Allocating (0, 1 :: 1 :: nil) ->
      forall k, k <= n ->
        pa_aux_sizes_one (fst (alloc_traj ast0 alloc0 k)).
    Proof.
      intro Haux0.
      intros k Hk.
      induction k as [| k' IHk]; intros.
      - (* k = 0: the aux is the initial aux = Allocating (0, 1 :: 1 :: nil). *)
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
        [Allocating (n, szs)] the invariant is [length szs + n = 2]; for
        [AllocDone n] it is [n = 2]. [Rq.step] holds the list (or finalizes
        [Allocating (n, nil)] to [AllocDone n], which forces [n = 2]);
        [Rq.consume] drops the head size on [AOk] (raising [n] to [S n], so
        [length szs' + S n = length szs + n]) and holds on [AOom]/[None]. *)
    Lemma pa_aux_len_progress_step (ast : Ctrl.PA.state) (alloc : Alloc.t) :
      (match pa_aux ast with
       | Allocating (n, szs) => length szs + n = 2
       | AllocDone n => n = 2
       end) ->
      (match pa_aux (fst (Ctrl.PA.pstep ast alloc)) with
       | Allocating (n', szs') => length szs' + n' = 2
       | AllocDone n' => n' = 2
       end).
    Proof.
      intro Hinv.
      destruct ast as [[ph aux] alloc0].
      destruct aux as [[n szs] | n].
      (* aux = Allocating (n, szs). Destruct the phase. *)
      destruct ph as [ | | | ].
      (* CheckReady: rq' = step rq (identity, or finalizes nil to AllocDone n). *)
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
      (* Some s: consume finalizes to AllocDone n (n = 2). *)
      cbn in *; lia.
      (* None: rq held (Allocating (n, nil), n = 2). *)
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
      (* aux = AllocDone n. Destruct the phase. *)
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

    (** [pa_aux_len_progress]: if the initial aux is [Allocating (0, 1 :: 1 :: nil)]
        (the size-1 placeholder), then at every step [k] of the alloc trajectory
        the aux state satisfies the length-progress invariant: for
        [Allocating (n, szs)], [length szs + n = 2]; for [AllocDone n], [n = 2].
        Built by induction on the step count, applying [pa_aux_len_progress_step]
        at each step (so the [alloc_traj] fixpoint is never destructed, only
        expanded one level by [alloc_traj_S]). *)
    Lemma pa_aux_len_progress (ast0 : Ctrl.PA.state) (alloc0 : Alloc.t) (n : nat) :
      pa_aux ast0 = Allocating (0, 1 :: 1 :: nil) ->
      forall k, k <= n ->
        match pa_aux (fst (alloc_traj ast0 alloc0 k)) with
        | Allocating (n', szs) => length szs + n' = 2
        | AllocDone n' => n' = 2
        end.
    Proof.
      intro Haux0.
      intros k Hk.
      induction k as [| k' IHk]; intros.
      - (* k = 0: the aux is the initial aux = Allocating (0, [1, 1]). *)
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
      fst (fst ast) = Ctrl.PA.Done ->
      fst (fst (fst (Ctrl.PA.pstep ast live))) = Ctrl.PA.CheckReady.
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
          (fst (fst ast) = Ctrl.PA.Wait /\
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
        (fst (fst ast) = Ctrl.PA.CheckReady \/ fst (fst ast) = Ctrl.PA.Done) ->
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
      destruct rq as [[n sizes] | n].
      (* rq = Allocating (n, sizes): done-count n. Destruct the phase. *)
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
      (* rq = AllocDone n: done-count n, held by step/consume. Destruct the phase. *)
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
      fst (fst ast) = Ctrl.PA.Done.
    Proof.
      intros Hprog0 Hprog1.
      destruct ast as [[ph aux] alloc0].
      destruct ph.
      - (* CheckReady: progress held, contradicts Hprog1. *)
        exfalso.
        cbn; repeat (rewrite let_pair_eq); cbn.
        destruct aux as [[n' sizes] | n'].
        cbn in Hprog0.
        destruct sizes as [sz |].
        unfold Ctrl.PA.pstep in Hprog1; cbn in Hprog1; repeat (rewrite let_pair_eq in Hprog1); cbn in Hprog1; lia.
        unfold Ctrl.PA.pstep in Hprog1; cbn in Hprog1; repeat (rewrite let_pair_eq in Hprog1); cbn in Hprog1; lia.
        cbn in Hprog0.
        unfold Ctrl.PA.pstep in Hprog1; cbn in Hprog1; repeat (rewrite let_pair_eq in Hprog1); cbn in Hprog1; lia.
      - (* Request: progress held, contradicts Hprog1. *)
        exfalso.
        cbn; repeat (rewrite let_pair_eq); cbn.
        destruct aux as [[n' sizes] | n'].
        cbn in Hprog0.
        destruct sizes as [sz |].
        unfold Ctrl.PA.pstep in Hprog1; cbn in Hprog1; repeat (rewrite let_pair_eq in Hprog1); cbn in Hprog1; lia.
        unfold Ctrl.PA.pstep in Hprog1; cbn in Hprog1; repeat (rewrite let_pair_eq in Hprog1); cbn in Hprog1; lia.
        cbn in Hprog0.
        unfold Ctrl.PA.pstep in Hprog1; cbn in Hprog1; repeat (rewrite let_pair_eq in Hprog1); cbn in Hprog1; lia.
      - (* Wait: progress held, contradicts Hprog1. *)
        exfalso.
        cbn; repeat (rewrite let_pair_eq); cbn.
        destruct aux as [[n' sizes] | n'].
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
      alloc_traj (Ctrl.PA.CheckReady, rq, alloc0) live (S c)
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
        rewrite (alloc_traj_S (Ctrl.PA.CheckReady, rq, alloc0) live (S c')).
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
        aux [Allocating (n, nil)], whose [step] is [AllocDone n]; every other
        aux — [Allocating (n, sz :: _)] and [AllocDone n] — is stable.)
        (Unlike the Get protocol, where [req (Loaded _) = None] traps the
        phase in [CheckReady] after the first [Done], the Alloc protocol has
        [req (Allocating (n, sz :: _)) = Some _], so the phase can return to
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
        [pstep] ([Rq.step] holds [AllocDone n]; [Rq.consume] on [AllocDone n]
        yields [AllocDone n] regardless of the response). *)
    Lemma pa_aux_allocdone_step (ast : Ctrl.PA.state) (live : Alloc.t) (n : nat) :
      pa_aux ast = AllocDone n ->
      pa_aux (fst (Ctrl.PA.pstep ast live)) = AllocDone n.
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
        * destruct resp as [b | ].
          + cbn. rewrite Haux0. reflexivity.
          + cbn. rewrite Haux0. reflexivity.
        * cbn. rewrite Haux0. reflexivity.
    Qed.

    (** [pa_aux_allocdone_persistent]: once the [alloc_traj] aux reaches
        [AllocDone n] at cycle [c], it stays [AllocDone n] at every later cycle
        [k >= c] (by [pa_aux_allocdone_step] + the [alloc_traj] recurrence). *)
    Lemma pa_aux_allocdone_persistent (ast0 : Ctrl.PA.state) (A0 : Alloc.t)
        (c : nat) (n : nat) (k : nat) :
      c <= k ->
      pa_aux (fst (alloc_traj ast0 A0 c)) = AllocDone n ->
      pa_aux (fst (alloc_traj ast0 A0 k)) = AllocDone n.
    Proof.
      intros Hle Hauxc.
      induction Hle as [| k' Hle' IH].
      - cbn. exact Hauxc.
      - rewrite (alloc_traj_S ast0 A0 k').
        cbn.
        repeat (rewrite let_pair_eq).
        cbn.
        apply (pa_aux_allocdone_step (fst (alloc_traj ast0 A0 k'))
                                     (snd (alloc_traj ast0 A0 k')) n).
        apply IH.
    Qed.

    (** [pa_aux_checkready_finalizes]: if the [alloc_traj] aux at cycle [c] is
        [Allocating (n, nil)] (no remaining sizes) and the phase at [c] is
        [CheckReady], then the aux at cycle [S c] is [AllocDone n] (the
        [CheckReady] step applies [Rq.step], which finalizes an empty-sizes
        [Allocating] to [AllocDone]). *)
    Lemma pa_aux_checkready_finalizes (ast0 : Ctrl.PA.state) (A0 : Alloc.t)
        (c : nat) (n : nat) :
      pa_aux (fst (alloc_traj ast0 A0 c)) = Allocating (n, nil) ->
      fst (fst (fst (alloc_traj ast0 A0 c))) = Ctrl.PA.CheckReady ->
      pa_aux (fst (alloc_traj ast0 A0 (S c))) = AllocDone n.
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


    (** [aux_reachable]: the set of aux states reachable from the two-size entry
        aux [Allocating (0, 1 :: 1 :: nil)] along any [alloc_traj] trajectory.
        The done-count starts at 0 with the size list [1, 1]; it rises to 1 when
        the first size is consumed ([Allocating (1, 1 :: nil)]), to 2 when the
        second is consumed ([Allocating (2, nil)]), and finally the aux is
        [AllocDone 2] (the empty-list finalize). In particular [AllocDone 0]
        (and [AllocDone 1]) are unreachable: the done-count only reaches [n]
        once [n] sizes have been consumed. *)
    Definition aux_reachable (aux : Ctrl.PA.Rq.t) : Prop :=
      aux = Allocating (0, 1 :: 1 :: nil) \/
      aux = Allocating (1, 1 :: nil) \/
      aux = Allocating (2, nil) \/
      aux = AllocDone 2.

    (** [pa_aux_reachable_step]: one [pstep] preserves [aux_reachable]. The
        request is [Some 1] while the size list is non-empty ([Allocating (0,
        [1,1])] / [Allocating (1, [1])]) and [None] once it is empty
        ([Allocating (2, [])] / [AllocDone 2]). [Rq.step] is the identity except
        the empty-list finalize; [Rq.consume] drops the head size on [AOk] and
        holds on [AOom]/[None]. *)
    Lemma pa_aux_reachable_step (ast : Ctrl.PA.state) (alloc : Alloc.t) :
      aux_reachable (pa_aux ast) ->
      aux_reachable (pa_aux (fst (Ctrl.PA.pstep ast alloc))).
    Proof.
      intro Hreach.
      destruct ast as [[ph aux] alloc0].
      unfold aux_reachable in Hreach.
      destruct Hreach as [Haux | Hbc].
      - (* aux = Allocating (0, [1,1]). *)
        cbn in Haux. subst aux.
        destruct ph as [ | | | ];
        [ simpl; left; reflexivity
        | simpl; left; reflexivity
        | simpl; left; reflexivity
        | simpl;
          destruct (Ctrl.PA.Rp.out alloc (Some 1)) as [resp | ];
            [ destruct resp as [b | ];
              [ simpl; change (aux_reachable (Allocating (1, 1 :: nil))); unfold aux_reachable; tauto
              | simpl; left; reflexivity ]
            | simpl; left; reflexivity ] ].
      - destruct Hbc as [Haux | Hbc2].
        + (* aux = Allocating (1, [1]). *)
          cbn in Haux. subst aux.
          destruct ph as [ | | | ];
          [ simpl; change (aux_reachable (Allocating (1, 1 :: nil))); unfold aux_reachable; tauto
          | simpl; change (aux_reachable (Allocating (1, 1 :: nil))); unfold aux_reachable; tauto
          | simpl; change (aux_reachable (Allocating (1, 1 :: nil))); unfold aux_reachable; tauto
          | simpl;
            destruct (Ctrl.PA.Rp.out alloc (Some 1)) as [resp | ];
              [ destruct resp as [b | ];
                [ simpl; change (aux_reachable (Allocating (2, nil))); unfold aux_reachable; tauto
                | simpl; change (aux_reachable (Allocating (1, 1 :: nil))); unfold aux_reachable; tauto ]
              | simpl; change (aux_reachable (Allocating (1, 1 :: nil))); unfold aux_reachable; tauto ] ].
        + destruct Hbc2 as [Haux | Haux].
          * (* aux = Allocating (2, []). *)
            cbn in Haux. subst aux.
            destruct ph as [ | | | ];
            [ simpl; change (aux_reachable (AllocDone 2)); unfold aux_reachable; tauto
            | simpl; change (aux_reachable (AllocDone 2)); unfold aux_reachable; tauto
            | simpl; change (aux_reachable (AllocDone 2)); unfold aux_reachable; tauto
            | simpl;
              destruct (Ctrl.PA.Rp.out alloc None) as [resp | ];
                [ simpl; change (aux_reachable (AllocDone 2)); unfold aux_reachable; tauto
                | simpl; change (aux_reachable (Allocating (2, nil))); unfold aux_reachable; tauto ] ].
          * (* aux = AllocDone 2. *)
            cbn in Haux. subst aux.
            destruct ph as [ | | | ];
            [ simpl; change (aux_reachable (AllocDone 2)); unfold aux_reachable; tauto
            | simpl; change (aux_reachable (AllocDone 2)); unfold aux_reachable; tauto
            | simpl; change (aux_reachable (AllocDone 2)); unfold aux_reachable; tauto
            | simpl;
              destruct (Ctrl.PA.Rp.out alloc None) as [resp | ];
                [ simpl; change (aux_reachable (AllocDone 2)); unfold aux_reachable; tauto
                | simpl; change (aux_reachable (AllocDone 2)); unfold aux_reachable; tauto ] ].
    Qed.

    (** [pa_aux_reachable]: from the size-1 entry aux, every aux on the
        [alloc_traj] trajectory is [aux_reachable] (hence never [AllocDone 0]). *)
    Lemma pa_aux_reachable (ast0 : Ctrl.PA.state) (A0 : Alloc.t) (n : nat) :
      pa_aux ast0 = Allocating (0, 1 :: 1 :: nil) ->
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
        [AllocDone 0] (corollary of [pa_aux_reachable]). *)
    Lemma pa_aux_no_allocdone0 (ast0 : Ctrl.PA.state) (A0 : Alloc.t) (n : nat) :
      pa_aux ast0 = Allocating (0, 1 :: 1 :: nil) ->
      pa_aux (fst (alloc_traj ast0 A0 n)) <> AllocDone 0.
    Proof.
      intros Haux0 Hcontra.
      assert (Hreach : aux_reachable (pa_aux (fst (alloc_traj ast0 A0 n)))).
      { apply (pa_aux_reachable ast0 A0 n). exact Haux0. }
      unfold aux_reachable in Hreach.
      destruct Hreach as [Hx | Hbc].
      - rewrite Hx in Hcontra. discriminate Hcontra.
      - destruct Hbc as [Hx | Hbc2].
        + rewrite Hx in Hcontra. discriminate Hcontra.
        + destruct Hbc2 as [Hx | Hx].
          * rewrite Hx in Hcontra. discriminate Hcontra.
          * rewrite Hx in Hcontra. discriminate Hcontra.
    Qed.

End MakeInfraAlloc.
