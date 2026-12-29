(**
 * CUAlloc — the [CtlAlloc] phase functor ([MakeAlloc]).
 *
 * Entry: [Inf.Core.well_configured] and [Inf.Ctrl.cu_ctl s = CtlAlloc],
 * with the loaded-pair hypothesis of [unit_progress_CtlAlloc]. Exit:
 * a [completed_reduction] within [Inf.Core.global_cycle_bound].
 * Discharges [unit_progress_CtlAlloc], via its [_tight] and [_suffix]
 * forms. Reuses [Inf]'s alloc trajectory and bounds, [CUHelpers] ([H]),
 * and [CUReduce]'s [reduce_suffix_tight] ([R]).
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Lists.List.
Import ListNotations.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Logic.Classical_Prop.
Require Import LamaGraph.Basics.
Require Import ClockDomain.
Require Import Util.
Require Import LamaGraph.Arch.Tactics.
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
Require Import MemContents.
Require Import Core.
Require Import Infra.
Require Import CUHelpers.
Require Import CUReduce.

Open Scope nat_scope.
Open Scope bool_scope.

Module MakeAlloc
    (clk : ClockCfg)
    (ctx : ComputeUnitContext)
    (alloc_cfg : RegionCfg) (Alloc : AllocatorSig clk alloc_cfg)
    (ap_alloc_cfg : RegionCfg) (ApAlloc : AllocatorSig clk ap_alloc_cfg)
    (ap_mem_cfg : MemCfg) (ApMem : Mem.MemorySig clk ap_mem_cfg)
    (Stor : ActivePairsStorageSig clk ap_alloc_cfg ApAlloc ap_mem_cfg ApMem)
    (mem_cfg : MemCfg)
    (MemClk : LamaGraph.Arch.Mem.MemorySig clk mem_cfg) (Dec : DecodeSig ctx mem_cfg)
    (Loader : LoaderSig clk ctx mem_cfg MemClk Dec)
    (reducer_cfg : ReducerParams ctx) (Reducer : ReducerSig clk ctx reducer_cfg)
    (Processor : ReductionResultProcessorSig clk ctx mem_cfg MemClk Dec
                     ap_alloc_cfg ApAlloc ap_mem_cfg ApMem Stor)
    (Rhs : RhsShapeSig clk ctx)
    (agent_size : AgentSizeSig) (agent_tag : AgentTag ctx agent_size)
    (align : RhsSizeAlignment clk ctx reducer_cfg agent_size agent_tag Rhs)
    (Inf : Infra.InfraSig clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
         ap_mem_cfg ApMem Stor mem_cfg MemClk Dec Loader reducer_cfg Reducer
         Processor Rhs agent_size agent_tag align).
   Module H := CUHelpers.MakeHelpers clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc ap_mem_cfg ApMem Stor mem_cfg MemClk Dec Loader reducer_cfg Reducer Processor Rhs agent_size agent_tag align Inf.
   Module R := CUReduce.MakeReduce clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc ap_mem_cfg ApMem Stor mem_cfg MemClk Dec Loader reducer_cfg Reducer Processor Rhs agent_size agent_tag align Inf.


   Tactic Notation "wc_reestablish" ident(s1) constr(Hctl) :=
     unfold Inf.Core.well_configured;
     first [ rewrite Hctl | unfold s1; rewrite Hctl ];
     simpl;
     repeat split.

  Lemma alloc2_exit_alloc_eq_traj (s : Inf.t) (ast0 : Inf.Ctrl.PA.state) (n1 : nat) :
    Inf.Ctrl.cu_ctl s = CtlAlloc ->
    Inf.Ctrl.cu_proto s = Inf.Ctrl.PLAlloc ast0 ->
    (forall k, k < n1 -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlAlloc) ->
    Inf.Ctrl.cu_ctl (iter Inf.step n1 s) = CtlReduce ->
    Inf.Ctrl.cu_alloc (iter Inf.step n1 s) = snd (Inf.alloc_traj ast0 (Inf.Ctrl.cu_alloc s) n1).
  Proof.
    intros Hctl Hproto Hstay Hctl1.
    (* n1 > 0 (the machine transitions to CtlReduce at step n1). *)
    assert (Hn1nz : n1 <> 0).
    { intro Hn1z. subst n1. cbn in Hctl1. rewrite Hctl in Hctl1. discriminate Hctl1. }
    assert (HmS : n1 = S (n1 - 1)).
    { destruct n1 as [| n1'].
      - exfalso. apply Hn1nz. reflexivity.
      - lia. }
    (* Bridge at n1 - 1 (the machine stays in CtlAlloc for all k <= n1 - 1). *)
    assert (Hstay_b : forall k, k <= n1 - 1 -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlAlloc).
    { intros k Hk.
      apply Hstay. lia. }
    pose proof (Inf.Core.joint_wiring_alloc s ast0 (n1 - 1) Hctl Hproto Hstay_b) as Hbr.
    repeat (rewrite let_pair_eq in Hbr).
    cbn in Hbr.
    destruct Hbr as [Hproto_b Halloc_b].
    change (Inf.Core.cu_sig s (n1 - 1)) with (iter Inf.step (n1 - 1) s) in Hproto_b.
    change (Inf.Core.cu_sig s (n1 - 1)) with (iter Inf.step (n1 - 1) s) in Halloc_b.
    (* s1 = step (iter step (n1 - 1) s). *)
    assert (Hs1 : iter Inf.step n1 s = Inf.step (iter Inf.step (n1 - 1) s)).
    { rewrite HmS at 1.
      rewrite (iter_step _ Inf.step (n1 - 1) s).
      reflexivity. }
    rewrite Hs1.
    assert (Hprev : Inf.Ctrl.cu_ctl (iter Inf.step (n1 - 1) s) = CtlAlloc).
    { apply Hstay. lia. }
    assert (Hprev_drive : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive (iter Inf.step (n1 - 1) s)) = CtlAlloc).
    { rewrite (Inf.cu_drive_preserves_ctl (iter Inf.step (n1 - 1) s)). exact Hprev. }
    (* In CtlAlloc, cu_alloc (step t) = cu_alloc (cu_drive t) regardless of
       [done] (both the advance and the stay case carry cu_alloc from cu_drive). *)
    assert (Halloc_step : Inf.Ctrl.cu_alloc (Inf.step (iter Inf.step (n1 - 1) s))
                         = Inf.Ctrl.cu_alloc (Inf.Ctrl.cu_drive (iter Inf.step (n1 - 1) s))).
    { pose proof (Inf.step_alloc_eval (iter Inf.step (n1 - 1) s) Hprev_drive) as Hsae.
      rewrite Hsae.
      destruct (Inf.Ctrl.ctl_alloc_done (Inf.Ctrl.cu_drive (iter Inf.step (n1 - 1) s))) eqn:Hd.
      - cbn. unfold Inf.Ctrl.cu_alloc. reflexivity.
      - cbn. unfold Inf.Ctrl.cu_alloc. reflexivity. }
    rewrite Halloc_step.
    (* cu_alloc (cu_drive (iter step (n1-1) s)) = Alloc.step (cu_alloc ...) resp_in None. *)
    unfold Inf.Ctrl.cu_drive.
    cbn.
    rewrite Hprev.
    rewrite Hproto_b.
    cbn.
    repeat (rewrite let_pair_eq).
    cbn.
    (* = Alloc.step (cu_alloc (iter step (n1-1) s))
            (snd (PA.pstep (fst (alloc_traj ... (n1-1))) (cu_alloc ...))) None. *)
    rewrite Halloc_b.
    (* Match the [alloc_traj] endpoint (n1 = S (n1 - 1)); rewrite only the
       RHS occurrence (the LHS contains [n1 - 1] subterms). *)
    rewrite HmS at 4.
    rewrite (Inf.alloc_traj_S ast0 (Inf.Ctrl.cu_alloc s) (n1 - 1)).
    repeat (rewrite let_pair_eq).
    cbn.
    reflexivity.
  Qed.

  Lemma alloc2_exit_proto_none (s : Inf.t) (n : nat) :
    Inf.Ctrl.cu_ctl s = CtlAlloc ->
    (forall k, k < n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlAlloc) ->
    Inf.Ctrl.cu_ctl (iter Inf.step n s) = CtlReduce ->
    Inf.Ctrl.cu_proto (iter Inf.step n s) = Inf.Ctrl.PLNone.
  Proof.
    intros Hctl Hstay Hctl1.
    assert (Hnnz : n <> 0).
    { intro Hnz. subst n. cbn in Hctl1. rewrite Hctl in Hctl1. discriminate Hctl1. }
    assert (Hs1 : iter Inf.step n s = Inf.step (iter Inf.step (n - 1) s)).
    { assert (Hadd : S (n - 1) = n). { lia. }
      assert (Hlhs : iter Inf.step n s = iter Inf.step (S (n - 1)) s).
      { f_equal. symmetry. exact Hadd. }
      rewrite Hlhs.
      rewrite (iter_step _ Inf.step (n - 1) s).
      reflexivity. }
    rewrite Hs1.
    assert (Hprev : Inf.Ctrl.cu_ctl (iter Inf.step (n - 1) s) = CtlAlloc).
    { apply Hstay. lia. }
    assert (Hprev_drive : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive (iter Inf.step (n - 1) s)) = CtlAlloc).
    { rewrite (Inf.cu_drive_preserves_ctl (iter Inf.step (n - 1) s)). exact Hprev. }
    pose proof (Inf.step_alloc_eval (iter Inf.step (n - 1) s) Hprev_drive) as Hsae.
    rewrite Hsae.
    destruct (Inf.Ctrl.ctl_alloc_done (Inf.Ctrl.cu_drive (iter Inf.step (n - 1) s))) eqn:Hd.
    + cbn. reflexivity.
    + exfalso.
      assert (Hs1d : iter Inf.step n s = Inf.Ctrl.cu_drive (iter Inf.step (n - 1) s)).
      { rewrite Hs1. exact Hsae. }
      assert (Hctl_s1_alloc2 : Inf.Ctrl.cu_ctl (iter Inf.step n s) = CtlAlloc).
      { rewrite Hs1d. exact Hprev_drive. }
      rewrite Hctl_s1_alloc2 in Hctl1.
      discriminate Hctl1.
  Qed.

  Lemma alloc_traj_ready_quiescent (ast0 : Inf.Ctrl.PA.state) (A0 : Alloc.t) (n : nat) :
    n > 1 ->
    Alloc.in_flight_free A0 = false ->
    Alloc.in_flight_alloc A0 = false ->
    Inf.pa_is_allocdone (fst (Inf.alloc_traj ast0 A0 n)) = true ->
    (forall k, k < n -> Inf.pa_is_allocdone (fst (Inf.alloc_traj ast0 A0 k)) = false) ->
    Alloc.in_flight_alloc (snd (Inf.alloc_traj ast0 A0 n)) = false.
  Proof.
    intros Hn Hqf Hqa Hauxn Haux_pre.
    (* The free port stays idle throughout the trajectory. *)
    assert (Hfree : forall k, Alloc.in_flight_free (snd (Inf.alloc_traj ast0 A0 k)) = false).
    { intros k. apply (Inf.in_flight_free_idle_alloc_traj ast0 A0 k). exact Hqf. }
    (* The aux at step n-1 is not AllocDone (n-1 < n). *)
    assert (Haux_n1 : Inf.pa_is_allocdone (fst (Inf.alloc_traj ast0 A0 (n - 1))) = false).
    { apply Haux_pre. lia. }
    (* Destruct the trajectory at step n-1. *)
    destruct (Inf.alloc_traj ast0 A0 (n - 1)) as [ast_n1 A_n1] eqn:Htraj_n1.
    (* Destruct the PA state at step n-1. *)
    destruct ast_n1 as [[ph_n1 rq_n1] alloc0_n1] eqn:Hast_n1.
    change (Inf.pa_is_allocdone (ph_n1, rq_n1, alloc0_n1) = false) in Haux_n1.
    (* Destruct the phase at step n-1. *)
    destruct ph_n1.
    - (* CheckReady: rq_n = Rq.step rq_n1. For rq_n = AllocDone _, rq_n1 = Allocating (k, nil). *)
      destruct rq_n1 as [[[n1 sizes] first_n1] | [ndone ndone_b]].
      + (* rq_n1 = Allocating (n1, sizes). *)
        destruct sizes as [| sz].
        ++ (* rq_n1 = Allocating (n1, nil, first_n1): the main case. *)
           (* The CheckReady phase feeds None to the allocator. *)
           assert (Hsnd_n : snd (Inf.alloc_traj ast0 A0 n) = Alloc.step A_n1 None None).
           {
             assert (HnS : n = S (n - 1)). { lia. }
             rewrite HnS.
             rewrite (Inf.alloc_traj_S ast0 A0 (n - 1)).
             repeat (rewrite let_pair_eq).
             rewrite Htraj_n1.
             cbn.
             unfold Inf.Ctrl.PA.pstep.
             cbn.
             reflexivity.
           }
           rewrite Hsnd_n.
           apply (Alloc.idle_alloc_preserves_quiescence A_n1 None).
           (* rq_n1 = Allocating (n1, nil, first_n1) is produced only by Rq.consume in a Done step, *)
           (* so the predecessor phase (step n-2) is Done. Pin it. *)
           destruct (Inf.alloc_traj ast0 A0 (n - 2)) as [ast_n2 A_n2] eqn:Htraj_n2.
           destruct ast_n2 as [[ph_n2 rq_n2] alloc0_n2] eqn:Hast_n2.
           destruct ph_n2.
           +++ (* CheckReady: Rq.step never yields Allocating (n1, nil, first_n1). Contradiction. *)
               exfalso.
               assert (Haux_eq : Inf.Ctrl.PA.Rq.step rq_n2 = Allocating (n1, nil, first_n1)).
               {
                 assert (HnS2 : n - 1 = S (n - 2)). { lia. }
                 rewrite HnS2 in Htraj_n1.
                 rewrite (Inf.alloc_traj_S ast0 A0 (n - 2)) in Htraj_n1.
                 repeat (rewrite let_pair_eq in Htraj_n1).
                 rewrite Htraj_n2 in Htraj_n1.
                 cbn in Htraj_n1.
                 unfold Inf.Ctrl.PA.pstep in Htraj_n1.
                 cbn in Htraj_n1.
                 injection Htraj_n1 as _ Haux _ _.
                 exact Haux.
               }
               destruct rq_n2 as [[[n2 sizes2] first2] | [ndone2 ndone2_b]].
               --- destruct sizes2 as [| sz2].
                   cbn in Haux_eq. discriminate Haux_eq.
                   cbn in Haux_eq. discriminate Haux_eq.
               --- cbn in Haux_eq. discriminate Haux_eq.
           +++ (* Request: Rq.step never yields Allocating (n1, nil, first_n1). Contradiction. *)
               exfalso.
               assert (Haux_eq : Inf.Ctrl.PA.Rq.step rq_n2 = Allocating (n1, nil, first_n1)).
               {
                 assert (HnS2 : n - 1 = S (n - 2)). { lia. }
                 rewrite HnS2 in Htraj_n1.
                 rewrite (Inf.alloc_traj_S ast0 A0 (n - 2)) in Htraj_n1.
                 repeat (rewrite let_pair_eq in Htraj_n1).
                 rewrite Htraj_n2 in Htraj_n1.
                 cbn in Htraj_n1.
                 unfold Inf.Ctrl.PA.pstep in Htraj_n1.
                 cbn in Htraj_n1.
                 injection Htraj_n1 as _ Haux _ _.
                 exact Haux.
               }
               destruct rq_n2 as [[[n2 sizes2] first2] | [ndone2 ndone2_b]].
               --- destruct sizes2 as [| sz2].
                   cbn in Haux_eq. discriminate Haux_eq.
                   cbn in Haux_eq. discriminate Haux_eq.
               --- cbn in Haux_eq. discriminate Haux_eq.
           +++ (* Wait: Rq.step never yields Allocating (n1, nil, first_n1). Contradiction. *)
               exfalso.
               assert (Haux_eq : Inf.Ctrl.PA.Rq.step rq_n2 = Allocating (n1, nil, first_n1)).
               {
                 assert (HnS2 : n - 1 = S (n - 2)). { lia. }
                 rewrite HnS2 in Htraj_n1.
                 rewrite (Inf.alloc_traj_S ast0 A0 (n - 2)) in Htraj_n1.
                 repeat (rewrite let_pair_eq in Htraj_n1).
                 rewrite Htraj_n2 in Htraj_n1.
                 cbn in Htraj_n1.
                 unfold Inf.Ctrl.PA.pstep in Htraj_n1.
                 cbn in Htraj_n1.
                 injection Htraj_n1 as _ Haux _ _.
                 exact Haux.
               }
               destruct rq_n2 as [[[n2 sizes2] first2] | [ndone2 ndone2_b]].
               --- destruct sizes2 as [| sz2].
                   cbn in Haux_eq. discriminate Haux_eq.
                   cbn in Haux_eq. discriminate Haux_eq.
               --- cbn in Haux_eq. discriminate Haux_eq.
           +++ (* Done: the predecessor is Done. The Done step feeds None to the allocator. *)
               assert (Hsnd_n1 : A_n1 = Alloc.step A_n2 None None).
               {
                 assert (HnS2 : n - 1 = S (n - 2)). { lia. }
                 rewrite HnS2 in Htraj_n1.
                 rewrite (Inf.alloc_traj_S ast0 A0 (n - 2)) in Htraj_n1.
                 repeat (rewrite let_pair_eq in Htraj_n1).
                 rewrite Htraj_n2 in Htraj_n1.
                 cbn in Htraj_n1.
                 unfold Inf.Ctrl.PA.pstep in Htraj_n1.
                 cbn in Htraj_n1.
                 destruct (Inf.Ctrl.PA.Rp.out A_n2 (Inf.Ctrl.PA.Rq.req rq_n2)) as [s |].
                 - cbn in Htraj_n1.
                   injection Htraj_n1 as _ _ H4.
                   change (Alloc.step A_n2 None None = A_n1) in H4.
                   exact (eq_sym H4).
                 - cbn in Htraj_n1.
                   injection Htraj_n1 as _ _ H4.
                   change (Alloc.step A_n2 None None = A_n1) in H4.
                   exact (eq_sym H4).
               }
               rewrite Hsnd_n1.
               apply (Alloc.idle_alloc_preserves_quiescence A_n2 None).
               (* Pin the trajectory at step n-3. *)
               destruct (Inf.alloc_traj ast0 A0 (n - 3)) as [ast_n3 A_n3] eqn:Htraj_n3.
               destruct ast_n3 as [[ph_n3 rq_n3] alloc0_n3] eqn:Hast_n3.
               (* in_flight_free A_n3 = false. *)
               assert (Hfree_n3 : Alloc.in_flight_free A_n3 = false).
               {
                 pose proof (Hfree (n - 3)) as Hf.
                 rewrite Htraj_n3 in Hf.
                 cbn in Hf.
                 exact Hf.
               }
               destruct ph_n3.
               ++++ (* CheckReady: cannot reach Done. *)
                   exfalso.
                   destruct (n - 2) as [ | n2'] eqn:Hn2.
                   +++++ (* n - 2 = 0: with n > 1, n = 2, so n - 3 = 0 = n - 2: *)
                         (* steps n-2 and n-3 are the same step, Done <> CheckReady. *)
                       assert (Hn3 : n - 3 = 0). { lia. }
                       rewrite Hn3 in Htraj_n3.
                       rewrite Htraj_n2 in Htraj_n3.
                       injection Htraj_n3 as Haux _.
                       discriminate Haux.
                   +++++ (* n - 2 = S n2' (n >= 3): the usual window law. *)
                       assert (Hn2' : n2' = n - 3). { lia. }
                       rewrite Hn2' in Htraj_n2.
                       rewrite (Inf.alloc_traj_S ast0 A0 (n - 3)) in Htraj_n2.
                       repeat (rewrite let_pair_eq in Htraj_n2).
                       rewrite Htraj_n3 in Htraj_n2.
                       cbn in Htraj_n2.
                       unfold Inf.Ctrl.PA.pstep in Htraj_n2.
                       cbn in Htraj_n2.
                       injection Htraj_n2 as H1 _ _ _.
                       destruct (Inf.Ctrl.PA.Rq.req rq_n3) as [sz3 |].
                       ++++++ destruct (Inf.Ctrl.PA.Rp.in_flight A_n3) eqn:Hinf.
                              +++++++ cbn in H1. discriminate H1.
                              +++++++ cbn in H1. discriminate H1.
                       ++++++ cbn in H1. discriminate H1.
               ++++ (* Request: the request step. Window laws. *)
                   (* n >= 3: if n - 2 = 0 then n = 2 and steps n-2, n-3 coincide, *)
                   (* so ph_n2 = ph_n3, but Done <> Request. *)
                   assert (HnS3 : n - 2 = S (n - 3)).
                   {
                     destruct (n - 2) as [ | n2'] eqn:Hn2.
                     - (* n - 2 = 0: n = 2, so n - 3 = 0 = n - 2: same step. *)
                       exfalso.
                       assert (Hn3 : n - 3 = 0). { lia. }
                       rewrite Hn3 in Htraj_n3.
                       rewrite Htraj_n2 in Htraj_n3.
                       injection Htraj_n3 as Haux _.
                       discriminate Haux.
                     - lia.
                   }
                   (* The request step feeds Some sz to the allocator. *)
                   assert (Hsnd_n2 : A_n2 = Alloc.step A_n3 (Inf.Ctrl.PA.Rq.req rq_n3) None).
                   {
                     rewrite HnS3 in Htraj_n2.
                     rewrite (Inf.alloc_traj_S ast0 A0 (n - 3)) in Htraj_n2.
                     repeat (rewrite let_pair_eq in Htraj_n2).
                     rewrite Htraj_n3 in Htraj_n2.
                     cbn in Htraj_n2.
                     unfold Inf.Ctrl.PA.pstep in Htraj_n2.
                     cbn in Htraj_n2.
                     injection Htraj_n2 as _ _ _ H4.
                     exact (eq_sym H4).
                   }
                   (* The phase became Done, so the response was Some. *)
                   assert (Hreq : Inf.Ctrl.PA.Rq.req rq_n3 <> None).
                   {
                     intro Hreq_none.
                     (* ph_n2 = Done implies pa_is_allocdone at step n-2 is true,
                        which contradicts Haux_pre (false for all k < n). *)
                     assert (Hdone_n2 : Inf.pa_is_allocdone (fst (Inf.alloc_traj ast0 A0 (n - 2))) = true).
                     {
                       (* rq_n2 = Rq.step rq_n3 (the Request phase feeds step rq_n3
                          to the next state). *)
                       assert (Hrq_n2 : rq_n2 = Inf.Ctrl.PA.Rq.step rq_n3).
                       {
                         rewrite HnS3 in Htraj_n2.
                         rewrite (Inf.alloc_traj_S ast0 A0 (n - 3)) in Htraj_n2.
                         repeat (rewrite let_pair_eq in Htraj_n2).
                         rewrite Htraj_n3 in Htraj_n2.
                         cbn in Htraj_n2.
                         unfold Inf.Ctrl.PA.pstep in Htraj_n2.
                         cbn in Htraj_n2.
                         injection Htraj_n2 as _ Hrq _ _.
                         exact (eq_sym Hrq).
                       }
                       unfold Inf.pa_is_allocdone.
                       rewrite Htraj_n2.
                       cbn.
                       rewrite Hrq_n2.
                       (* Hreq_none (req rq_n3 = None) pins rq_n3 to
                          Allocating (n3, nil) or AllocDone n3; in both cases
                          Rq.step rq_n3 = AllocDone _, hence rq_n2 is AllocDone. *)
                       destruct rq_n3 as [[[n3 sizes3] first3] | [n3done n3done_b]].
                       { (* rq_n3 = Allocating (n3, sizes3). *)
                         destruct sizes3 as [ | sz3 sizes3'].
                         { (* sizes3 = nil: step finalizes to AllocDone n3. *)
                           cbn. reflexivity. }
                         { (* sizes3 = sz3 :: _: req rq_n3 = Some sz3, contradicts Hreq_none. *)
                           exfalso.
                           cbn in Hreq_none.
                           discriminate Hreq_none. }
                       }
                       { (* rq_n3 = AllocDone n3done: step is the identity. *)
                         cbn. reflexivity. }
                     }
                     assert (Hnotdone : Inf.pa_is_allocdone (fst (Inf.alloc_traj ast0 A0 (n - 2))) = false).
                     { apply (Haux_pre (n - 2)). lia. }
                     rewrite Hdone_n2 in Hnotdone.
                     discriminate Hnotdone.
                   }
                   destruct (Inf.Ctrl.PA.Rq.req rq_n3) as [sz3 |] eqn:Hreq_destr.
                   +++++ (* Some sz3: the main case. *)
                   assert (Hout : Inf.Ctrl.PA.Rp.out A_n3 (Some sz3) <> None).
                   {
                     intro Heq.
                     rewrite HnS3 in Htraj_n2.
                     rewrite (Inf.alloc_traj_S ast0 A0 (n - 3)) in Htraj_n2.
                     repeat (rewrite let_pair_eq in Htraj_n2).
                     rewrite Htraj_n3 in Htraj_n2.
                     cbn in Htraj_n2.
                     unfold Inf.Ctrl.PA.pstep in Htraj_n2.
                     cbn in Htraj_n2.
                     rewrite Hreq_destr in Htraj_n2.
                     rewrite Heq in Htraj_n2.
                     cbn in Htraj_n2.
                     injection Htraj_n2 as H1 _ _ _.
                     cbn in H1. discriminate H1.
                   }
                   unfold Inf.Ctrl.PA.Rp.out in Hout.
                   (* in_flight_alloc A_n3 = true (quiescent_no_response, contraposed). *)
                   assert (Hnot_false : Alloc.in_flight_alloc A_n3 = false -> False).
                   {
                     intro Hcontra.
                     apply Hout.
                     apply (Alloc.quiescent_no_response A_n3 sz3).
                     - exact Hcontra.
                     - exact Hfree_n3.
                   }
                   assert (Halloc_true : Alloc.in_flight_alloc A_n3 = true).
                   {
                     destruct (Alloc.in_flight_alloc A_n3) eqn:Hia.
                     - reflexivity.
                     - exfalso. apply Hnot_false. reflexivity.
                   }
                   (* in_flight_alloc A_n2 = false (clearing conjunct). *)
                   assert (Halloc_false : Alloc.in_flight_alloc A_n2 = false).
                   {
                     rewrite Hsnd_n2.
                     exact (proj2 (proj2 (Alloc.in_flight_alloc_consistent)
                       A_n3 (Some sz3) None) Halloc_true Hout).
                   }
                   exact Halloc_false.
                   +++++ (* None: contradicts Hreq. *)
                   exfalso.
                   apply Hreq.
                   reflexivity.
               ++++ (* Wait: the request step. Window laws. *)
                   (* Same as Request. *)
                   assert (HnS3 : n - 2 = S (n - 3)).
                   {
                     destruct (n - 2) as [ | n2'] eqn:Hn2.
                     - (* n - 2 = 0: n = 2, so n - 3 = 0 = n - 2: same step. *)
                       exfalso.
                       assert (Hn3 : n - 3 = 0). { lia. }
                       rewrite Hn3 in Htraj_n3.
                       rewrite Htraj_n2 in Htraj_n3.
                       injection Htraj_n3 as Haux _.
                       discriminate Haux.
                     - lia.
                   }
                   (* The request step feeds Some sz to the allocator. *)
                   assert (Hsnd_n2 : A_n2 = Alloc.step A_n3 (Inf.Ctrl.PA.Rq.req rq_n3) None).
                   {
                     rewrite HnS3 in Htraj_n2.
                     rewrite (Inf.alloc_traj_S ast0 A0 (n - 3)) in Htraj_n2.
                     repeat (rewrite let_pair_eq in Htraj_n2).
                     rewrite Htraj_n3 in Htraj_n2.
                     cbn in Htraj_n2.
                     unfold Inf.Ctrl.PA.pstep in Htraj_n2.
                     cbn in Htraj_n2.
                     injection Htraj_n2 as _ _ _ H4.
                     exact (eq_sym H4).
                   }
                   (* The phase became Done, so the response was Some. *)
                   assert (Hreq : Inf.Ctrl.PA.Rq.req rq_n3 <> None).
                   {
                     intro Hreq_none.
                     (* ph_n2 = Done implies pa_is_allocdone at step n-2 is true,
                        which contradicts Haux_pre (false for all k < n). *)
                     assert (Hdone_n2 : Inf.pa_is_allocdone (fst (Inf.alloc_traj ast0 A0 (n - 2))) = true).
                     {
                       (* rq_n2 = Rq.step rq_n3 (the Wait phase feeds step rq_n3
                          to the next state). *)
                       assert (Hrq_n2 : rq_n2 = Inf.Ctrl.PA.Rq.step rq_n3).
                       {
                         rewrite HnS3 in Htraj_n2.
                         rewrite (Inf.alloc_traj_S ast0 A0 (n - 3)) in Htraj_n2.
                         repeat (rewrite let_pair_eq in Htraj_n2).
                         rewrite Htraj_n3 in Htraj_n2.
                         cbn in Htraj_n2.
                         unfold Inf.Ctrl.PA.pstep in Htraj_n2.
                         cbn in Htraj_n2.
                         injection Htraj_n2 as _ Hrq _ _.
                         exact (eq_sym Hrq).
                       }
                       unfold Inf.pa_is_allocdone.
                       rewrite Htraj_n2.
                       cbn.
                       rewrite Hrq_n2.
                       (* Hreq_none (req rq_n3 = None) pins rq_n3 to
                          Allocating (n3, nil) or AllocDone n3; in both cases
                          Rq.step rq_n3 = AllocDone _, hence rq_n2 is AllocDone. *)
                       destruct rq_n3 as [[[n3 sizes3] first3] | [n3done n3done_b]].
                       { (* rq_n3 = Allocating (n3, sizes3). *)
                         destruct sizes3 as [ | sz3 sizes3'].
                         { (* sizes3 = nil: step finalizes to AllocDone n3. *)
                           cbn. reflexivity. }
                         { (* sizes3 = sz3 :: _: req rq_n3 = Some sz3, contradicts Hreq_none. *)
                           exfalso.
                           cbn in Hreq_none.
                           discriminate Hreq_none. }
                       }
                       { (* rq_n3 = AllocDone n3done: step is the identity. *)
                         cbn. reflexivity. }
                     }
                     assert (Hnotdone : Inf.pa_is_allocdone (fst (Inf.alloc_traj ast0 A0 (n - 2))) = false).
                     { apply (Haux_pre (n - 2)). lia. }
                     rewrite Hdone_n2 in Hnotdone.
                     discriminate Hnotdone.
                   }
                   destruct (Inf.Ctrl.PA.Rq.req rq_n3) as [sz3 |] eqn:Hreq_destr.
                   +++++ (* Some sz3: the main case. *)
                   assert (Hout : Inf.Ctrl.PA.Rp.out A_n3 (Some sz3) <> None).
                   {
                     intro Heq.
                     rewrite HnS3 in Htraj_n2.
                     rewrite (Inf.alloc_traj_S ast0 A0 (n - 3)) in Htraj_n2.
                     repeat (rewrite let_pair_eq in Htraj_n2).
                     rewrite Htraj_n3 in Htraj_n2.
                     cbn in Htraj_n2.
                     unfold Inf.Ctrl.PA.pstep in Htraj_n2.
                     cbn in Htraj_n2.
                     rewrite Hreq_destr in Htraj_n2.
                     rewrite Heq in Htraj_n2.
                     cbn in Htraj_n2.
                     injection Htraj_n2 as H1 _ _ _.
                     cbn in H1. discriminate H1.
                   }
                   unfold Inf.Ctrl.PA.Rp.out in Hout.
                   (* in_flight_alloc A_n3 = true (quiescent_no_response, contraposed). *)
                   assert (Hnot_false : Alloc.in_flight_alloc A_n3 = false -> False).
                   {
                     intro Hcontra.
                     apply Hout.
                     apply (Alloc.quiescent_no_response A_n3 sz3).
                     - exact Hcontra.
                     - exact Hfree_n3.
                   }
                   assert (Halloc_true : Alloc.in_flight_alloc A_n3 = true).
                   {
                     destruct (Alloc.in_flight_alloc A_n3) eqn:Hia.
                     - reflexivity.
                     - exfalso. apply Hnot_false. reflexivity.
                   }
                   (* in_flight_alloc A_n2 = false (clearing conjunct). *)
                   assert (Halloc_false : Alloc.in_flight_alloc A_n2 = false).
                   {
                     rewrite Hsnd_n2.
                     exact (proj2 (proj2 (Alloc.in_flight_alloc_consistent)
                       A_n3 (Some sz3) None) Halloc_true Hout).
                   }
                   exact Halloc_false.
                   +++++ (* None: contradicts Hreq. *)
                   exfalso.
                   apply Hreq.
                   reflexivity.
               ++++ (* Done: cannot reach Done from Done. *)
                   destruct (n - 2) as [ | n2'] eqn:Hn2.
                   +++++ (* n - 2 = 0: n = 2, so A_n2 = A0 and the goal is Hqa. *)
                       cbn in Htraj_n2.
                       injection Htraj_n2 as _ HA.
                       rewrite <- HA.
                       exact Hqa.
                   +++++ (* n - 2 = S n2' (n >= 3): Done never follows Done. *)
                       exfalso.
                       assert (Hn2' : n2' = n - 3). { lia. }
                       rewrite Hn2' in Htraj_n2.
                       rewrite (Inf.alloc_traj_S ast0 A0 (n - 3)) in Htraj_n2.
                       repeat (rewrite let_pair_eq in Htraj_n2).
                       rewrite Htraj_n3 in Htraj_n2.
                       cbn in Htraj_n2.
                       unfold Inf.Ctrl.PA.pstep in Htraj_n2.
                       cbn in Htraj_n2.
                       destruct (Inf.Ctrl.PA.Rp.out A_n3 (Inf.Ctrl.PA.Rq.req rq_n3)) as [ds |].
                       ++++++ cbn in Htraj_n2.
                              injection Htraj_n2 as H1 _ _ _.
                              discriminate H1.
                       ++++++ cbn in Htraj_n2.
                              injection Htraj_n2 as H1 _ _ _.
                              discriminate H1.
        ++ (* rq_n1 = Allocating (n1, sz::_): Rq.step is identity, not AllocDone. Contradiction. *)
           exfalso.
           assert (Hrq_n : Inf.pa_aux (fst (Inf.alloc_traj ast0 A0 n)) = Allocating (n1, sz :: sizes, first_n1)).
           {
             assert (HnS : n = S (n - 1)). { lia. }
             rewrite HnS.
             rewrite (Inf.alloc_traj_S ast0 A0 (n - 1)).
             repeat (rewrite let_pair_eq).
             rewrite Htraj_n1.
             subst ast_n1.
             cbn.
             reflexivity.
           }
           unfold Inf.pa_is_allocdone in Hauxn.
           rewrite Hrq_n in Hauxn.
           cbn in Hauxn.
           discriminate Hauxn.
      + (* rq_n1 = AllocDone ndone: contradicts Haux_n1. *)
        exfalso.
        cbn in Haux_n1. discriminate Haux_n1.
    - (* Request: rq_n = Rq.step rq_n1. For rq_n = AllocDone _, rq_n1 = Allocating (k, nil), *)
      (* which implies ph_n1 = CheckReady. Contradiction. *)
      exfalso.
      destruct rq_n1 as [[[n1 sizes] first_n1] | [ndone ndone_b]].
      + destruct sizes as [| sz].
        ++ (* nil: rq_n1 = Allocating (n1, nil, first_n1) implies ph_n1 = CheckReady. *)
           (* rq_n1 = Allocating (n1, nil, first_n1) is produced only by Rq.consume in a Done step, *)
           (* so ph_n2 = Done, which implies ph_n1 = CheckReady. Contradiction. *)
           destruct (Inf.alloc_traj ast0 A0 (n - 2)) as [ast_n2 A_n2] eqn:Htraj_n2.
           destruct ast_n2 as [[ph_n2 rq_n2] alloc0_n2] eqn:Hast_n2.
           destruct ph_n2.
           +++ (* CheckReady/Request/Wait: Rq.step never yields Allocating (n1, nil, first_n1). *)
               exfalso.
               assert (Haux_eq : Inf.Ctrl.PA.Rq.step rq_n2 = Allocating (n1, nil, first_n1)).
               {
                 assert (HnS2 : n - 1 = S (n - 2)). { lia. }
                 rewrite HnS2 in Htraj_n1.
                 rewrite (Inf.alloc_traj_S ast0 A0 (n - 2)) in Htraj_n1.
                 repeat (rewrite let_pair_eq in Htraj_n1).
                 rewrite Htraj_n2 in Htraj_n1.
                 cbn in Htraj_n1.
                 unfold Inf.Ctrl.PA.pstep in Htraj_n1.
                 cbn in Htraj_n1.
                 injection Htraj_n1 as _ Haux _ _.
                 exact Haux.
               }
               destruct rq_n2 as [[[n2 sizes2] first2] | [ndone2 ndone2_b]].
               --- destruct sizes2 as [| sz2].
                   cbn in Haux_eq. discriminate Haux_eq.
                   cbn in Haux_eq. discriminate Haux_eq.
               --- cbn in Haux_eq. discriminate Haux_eq.
           +++ (* Request: same. *)
               exfalso.
               assert (Haux_eq : Inf.Ctrl.PA.Rq.step rq_n2 = Allocating (n1, nil, first_n1)).
               {
                 assert (HnS2 : n - 1 = S (n - 2)). { lia. }
                 rewrite HnS2 in Htraj_n1.
                 rewrite (Inf.alloc_traj_S ast0 A0 (n - 2)) in Htraj_n1.
                 repeat (rewrite let_pair_eq in Htraj_n1).
                 rewrite Htraj_n2 in Htraj_n1.
                 cbn in Htraj_n1.
                 unfold Inf.Ctrl.PA.pstep in Htraj_n1.
                 cbn in Htraj_n1.
                 injection Htraj_n1 as _ Haux _ _.
                 exact Haux.
               }
               destruct rq_n2 as [[[n2 sizes2] first2] | [ndone2 ndone2_b]].
               --- destruct sizes2 as [| sz2].
                   cbn in Haux_eq. discriminate Haux_eq.
                   cbn in Haux_eq. discriminate Haux_eq.
               --- cbn in Haux_eq. discriminate Haux_eq.
           +++ (* Wait: same. *)
               exfalso.
               assert (Haux_eq : Inf.Ctrl.PA.Rq.step rq_n2 = Allocating (n1, nil, first_n1)).
               {
                 assert (HnS2 : n - 1 = S (n - 2)). { lia. }
                 rewrite HnS2 in Htraj_n1.
                 rewrite (Inf.alloc_traj_S ast0 A0 (n - 2)) in Htraj_n1.
                 repeat (rewrite let_pair_eq in Htraj_n1).
                 rewrite Htraj_n2 in Htraj_n1.
                 cbn in Htraj_n1.
                 unfold Inf.Ctrl.PA.pstep in Htraj_n1.
                 cbn in Htraj_n1.
                 injection Htraj_n1 as _ Haux _ _.
                 exact Haux.
               }
               destruct rq_n2 as [[[n2 sizes2] first2] | [ndone2 ndone2_b]].
               --- destruct sizes2 as [| sz2].
                   cbn in Haux_eq. discriminate Haux_eq.
                   cbn in Haux_eq. discriminate Haux_eq.
               --- cbn in Haux_eq. discriminate Haux_eq.
           +++ (* Done: ph_n1 = CheckReady. Contradiction (ph_n1 = Request). *)
               exfalso.
               assert (HnS2 : n - 1 = S (n - 2)). { lia. }
               rewrite HnS2 in Htraj_n1.
               rewrite (Inf.alloc_traj_S ast0 A0 (n - 2)) in Htraj_n1.
               repeat (rewrite let_pair_eq in Htraj_n1).
               rewrite Htraj_n2 in Htraj_n1.
               cbn in Htraj_n1.
               unfold Inf.Ctrl.PA.pstep in Htraj_n1.
               cbn in Htraj_n1.
               destruct (Inf.Ctrl.PA.Rp.out A_n2 (Inf.Ctrl.PA.Rq.req rq_n2)) as [s |].
               { cbn in Htraj_n1.
                 injection Htraj_n1 as H1 _ _ _.
                 cbn in H1. discriminate H1. }
               { cbn in Htraj_n1.
                 injection Htraj_n1 as H1 _ _ _.
                 cbn in H1. discriminate H1. }
        ++ (* sz::_: Rq.step is identity, not AllocDone. Contradiction. *)
           exfalso.
           assert (Hrq_n : Inf.pa_aux (fst (Inf.alloc_traj ast0 A0 n)) = Allocating (n1, sz :: sizes, first_n1)).
           {
             assert (HnS : n = S (n - 1)). { lia. }
             rewrite HnS.
             rewrite (Inf.alloc_traj_S ast0 A0 (n - 1)).
             repeat (rewrite let_pair_eq).
             rewrite Htraj_n1.
             subst ast_n1.
             cbn.
             reflexivity.
           }
           unfold Inf.pa_is_allocdone in Hauxn.
           rewrite Hrq_n in Hauxn.
           cbn in Hauxn.
           discriminate Hauxn.
      + (* AllocDone: contradicts Haux_n1. *)
        exfalso.
        cbn in Haux_n1. discriminate Haux_n1.
    - (* Wait: same as Request. *)
      exfalso.
      destruct rq_n1 as [[[n1 sizes] first_n1] | [ndone ndone_b]].
      + destruct sizes as [| sz].
        ++ (* nil: rq_n1 = Allocating (n1, nil, first_n1) implies ph_n1 = CheckReady. Contradiction. *)
           destruct (Inf.alloc_traj ast0 A0 (n - 2)) as [ast_n2 A_n2] eqn:Htraj_n2.
           destruct ast_n2 as [[ph_n2 rq_n2] alloc0_n2] eqn:Hast_n2.
           destruct ph_n2.
           +++ exfalso.
               assert (Haux_eq : Inf.Ctrl.PA.Rq.step rq_n2 = Allocating (n1, nil, first_n1)).
               {
                 assert (HnS2 : n - 1 = S (n - 2)). { lia. }
                 rewrite HnS2 in Htraj_n1.
                 rewrite (Inf.alloc_traj_S ast0 A0 (n - 2)) in Htraj_n1.
                 repeat (rewrite let_pair_eq in Htraj_n1).
                 rewrite Htraj_n2 in Htraj_n1.
                 cbn in Htraj_n1.
                 unfold Inf.Ctrl.PA.pstep in Htraj_n1.
                 cbn in Htraj_n1.
                 injection Htraj_n1 as _ Haux _ _.
                 exact Haux.
               }
               destruct rq_n2 as [[[n2 sizes2] first2] | [ndone2 ndone2_b]].
               --- destruct sizes2 as [| sz2].
                   cbn in Haux_eq. discriminate Haux_eq.
                   cbn in Haux_eq. discriminate Haux_eq.
               --- cbn in Haux_eq. discriminate Haux_eq.
           +++ exfalso.
               assert (Haux_eq : Inf.Ctrl.PA.Rq.step rq_n2 = Allocating (n1, nil, first_n1)).
               {
                 assert (HnS2 : n - 1 = S (n - 2)). { lia. }
                 rewrite HnS2 in Htraj_n1.
                 rewrite (Inf.alloc_traj_S ast0 A0 (n - 2)) in Htraj_n1.
                 repeat (rewrite let_pair_eq in Htraj_n1).
                 rewrite Htraj_n2 in Htraj_n1.
                 cbn in Htraj_n1.
                 unfold Inf.Ctrl.PA.pstep in Htraj_n1.
                 cbn in Htraj_n1.
                 injection Htraj_n1 as _ Haux _ _.
                 exact Haux.
               }
               destruct rq_n2 as [[[n2 sizes2] first2] | [ndone2 ndone2_b]].
               --- destruct sizes2 as [| sz2].
                   cbn in Haux_eq. discriminate Haux_eq.
                   cbn in Haux_eq. discriminate Haux_eq.
               --- cbn in Haux_eq. discriminate Haux_eq.
           +++ exfalso.
               assert (Haux_eq : Inf.Ctrl.PA.Rq.step rq_n2 = Allocating (n1, nil, first_n1)).
               {
                 assert (HnS2 : n - 1 = S (n - 2)). { lia. }
                 rewrite HnS2 in Htraj_n1.
                 rewrite (Inf.alloc_traj_S ast0 A0 (n - 2)) in Htraj_n1.
                 repeat (rewrite let_pair_eq in Htraj_n1).
                 rewrite Htraj_n2 in Htraj_n1.
                 cbn in Htraj_n1.
                 unfold Inf.Ctrl.PA.pstep in Htraj_n1.
                 cbn in Htraj_n1.
                 injection Htraj_n1 as _ Haux _ _.
                 exact Haux.
               }
               destruct rq_n2 as [[[n2 sizes2] first2] | [ndone2 ndone2_b]].
               --- destruct sizes2 as [| sz2].
                   cbn in Haux_eq. discriminate Haux_eq.
                   cbn in Haux_eq. discriminate Haux_eq.
               --- cbn in Haux_eq. discriminate Haux_eq.
           +++ (* Done: ph_n1 = CheckReady. Contradiction (ph_n1 = Wait). *)
               exfalso.
               assert (HnS2 : n - 1 = S (n - 2)). { lia. }
               rewrite HnS2 in Htraj_n1.
               rewrite (Inf.alloc_traj_S ast0 A0 (n - 2)) in Htraj_n1.
               repeat (rewrite let_pair_eq in Htraj_n1).
               rewrite Htraj_n2 in Htraj_n1.
               cbn in Htraj_n1.
               unfold Inf.Ctrl.PA.pstep in Htraj_n1.
               cbn in Htraj_n1.
               destruct (Inf.Ctrl.PA.Rp.out A_n2 (Inf.Ctrl.PA.Rq.req rq_n2)) as [s |].
               { cbn in Htraj_n1.
                 injection Htraj_n1 as H1 _ _ _.
                 cbn in H1. discriminate H1. }
               { cbn in Htraj_n1.
                 injection Htraj_n1 as H1 _ _ _.
                 cbn in H1. discriminate H1. }
        ++ (* sz::_: Rq.step is identity, not AllocDone. Contradiction. *)
           exfalso.
           assert (Hrq_n : Inf.pa_aux (fst (Inf.alloc_traj ast0 A0 n)) = Allocating (n1, sz :: sizes, first_n1)).
           {
             assert (HnS : n = S (n - 1)). { lia. }
             rewrite HnS.
             rewrite (Inf.alloc_traj_S ast0 A0 (n - 1)).
             repeat (rewrite let_pair_eq).
             rewrite Htraj_n1.
             subst ast_n1.
             cbn.
             reflexivity.
           }
           unfold Inf.pa_is_allocdone in Hauxn.
           rewrite Hrq_n in Hauxn.
           cbn in Hauxn.
           discriminate Hauxn.
      + (* AllocDone: contradicts Haux_n1. *)
        exfalso.
        cbn in Haux_n1. discriminate Haux_n1.
    - (* Done: rq_n = Rq.consume rq_n1 s or rq_n1. *)
      (* rq_n = AllocDone _. If out = None, rq_n = rq_n1 = AllocDone _, contradicting Haux_n1. *)
      (* If out = Some s, rq_n = Rq.consume rq_n1 s = AllocDone _, so rq_n1 = Allocating (k, nil) *)
      (* (since rq_n1 not AllocDone). This implies ph_n1 = CheckReady. Contradiction. *)
      exfalso.
      destruct (Inf.Ctrl.PA.Rp.out A_n1 (Inf.Ctrl.PA.Rq.req rq_n1)) as [s |] eqn:Hout.
      + (* Some s: rq_n = Rq.consume rq_n1 s = AllocDone _. *)
        destruct rq_n1 as [[[n1 sizes] first_n1] | [ndone ndone_b]].
        { (* Allocating (n1, sizes). *)
          destruct sizes as [| sz].
          ++ (* nil: rq_n1 = Allocating (n1, nil, first_n1). Rq.consume gives AllocDone n1. *)
             (* rq_n1 = Allocating (n1, nil, first_n1) implies ph_n1 = CheckReady. Contradiction. *)
             destruct (Inf.alloc_traj ast0 A0 (n - 2)) as [ast_n2 A_n2] eqn:Htraj_n2.
             destruct ast_n2 as [[ph_n2 rq_n2] alloc0_n2] eqn:Hast_n2.
             destruct ph_n2.
             +++ exfalso.
                 assert (Haux_eq : Inf.Ctrl.PA.Rq.step rq_n2 = Allocating (n1, nil, first_n1)).
                 {
                   assert (HnS2 : n - 1 = S (n - 2)). { lia. }
                   rewrite HnS2 in Htraj_n1.
                   rewrite (Inf.alloc_traj_S ast0 A0 (n - 2)) in Htraj_n1.
                   repeat (rewrite let_pair_eq in Htraj_n1).
                   rewrite Htraj_n2 in Htraj_n1.
                   cbn in Htraj_n1.
                   unfold Inf.Ctrl.PA.pstep in Htraj_n1.
                   cbn in Htraj_n1.
                   injection Htraj_n1 as _ Haux _ _.
                   exact Haux.
                 }
                 destruct rq_n2 as [[[n2 sizes2] first2] | [ndone2 ndone2_b]].
                 --- destruct sizes2 as [| sz2].
                     cbn in Haux_eq. discriminate Haux_eq.
                     cbn in Haux_eq. discriminate Haux_eq.
                 --- cbn in Haux_eq. discriminate Haux_eq.
             +++ exfalso.
                 assert (Haux_eq : Inf.Ctrl.PA.Rq.step rq_n2 = Allocating (n1, nil, first_n1)).
                 {
                   assert (HnS2 : n - 1 = S (n - 2)). { lia. }
                   rewrite HnS2 in Htraj_n1.
                   rewrite (Inf.alloc_traj_S ast0 A0 (n - 2)) in Htraj_n1.
                   repeat (rewrite let_pair_eq in Htraj_n1).
                   rewrite Htraj_n2 in Htraj_n1.
                   cbn in Htraj_n1.
                   unfold Inf.Ctrl.PA.pstep in Htraj_n1.
                   cbn in Htraj_n1.
                   injection Htraj_n1 as _ Haux _ _.
                   exact Haux.
                 }
                 destruct rq_n2 as [[[n2 sizes2] first2] | [ndone2 ndone2_b]].
                 --- destruct sizes2 as [| sz2].
                     cbn in Haux_eq. discriminate Haux_eq.
                     cbn in Haux_eq. discriminate Haux_eq.
                 --- cbn in Haux_eq. discriminate Haux_eq.
             +++ exfalso.
                 assert (Haux_eq : Inf.Ctrl.PA.Rq.step rq_n2 = Allocating (n1, nil, first_n1)).
                 {
                   assert (HnS2 : n - 1 = S (n - 2)). { lia. }
                   rewrite HnS2 in Htraj_n1.
                   rewrite (Inf.alloc_traj_S ast0 A0 (n - 2)) in Htraj_n1.
                   repeat (rewrite let_pair_eq in Htraj_n1).
                   rewrite Htraj_n2 in Htraj_n1.
                   cbn in Htraj_n1.
                   unfold Inf.Ctrl.PA.pstep in Htraj_n1.
                   cbn in Htraj_n1.
                   injection Htraj_n1 as _ Haux _ _.
                   exact Haux.
                 }
                 destruct rq_n2 as [[[n2 sizes2] first2] | [ndone2 ndone2_b]].
                 --- destruct sizes2 as [| sz2].
                     cbn in Haux_eq. discriminate Haux_eq.
                     cbn in Haux_eq. discriminate Haux_eq.
                 --- cbn in Haux_eq. discriminate Haux_eq.
             +++ (* Done: ph_n1 = CheckReady. Contradiction (ph_n1 = Done). *)
                 exfalso.
                 assert (HnS2 : n - 1 = S (n - 2)). { lia. }
                 rewrite HnS2 in Htraj_n1.
                 rewrite (Inf.alloc_traj_S ast0 A0 (n - 2)) in Htraj_n1.
                 repeat (rewrite let_pair_eq in Htraj_n1).
                 rewrite Htraj_n2 in Htraj_n1.
                 cbn in Htraj_n1.
                 unfold Inf.Ctrl.PA.pstep in Htraj_n1.
                 cbn in Htraj_n1.
                 destruct (Inf.Ctrl.PA.Rp.out A_n2 (Inf.Ctrl.PA.Rq.req rq_n2)) as [s2 |].
                 - cbn in Htraj_n1.
                   injection Htraj_n1 as H1 _ _ _.
                   cbn in H1. discriminate H1.
                 - cbn in Htraj_n1.
                   injection Htraj_n1 as H1 _ _ _.
                   cbn in H1. discriminate H1.
          ++ (* sz::_: Rq.consume gives Allocating (S n1, sz::_) or Allocating (n1, sz::_), not AllocDone. *)
             exfalso.
             assert (Hrq_n : Inf.pa_aux (fst (Inf.alloc_traj ast0 A0 n)) =
               match Inf.Ctrl.PA.Rp.out A_n1 (Some sz) with
               | Some s' => Inf.Ctrl.PA.Rq.consume (Allocating (n1, sz :: sizes, first_n1)) s'
               | None => Allocating (n1, sz :: sizes, first_n1)
               end).
             {
               assert (HnS : n = S (n - 1)). { lia. }
               rewrite HnS.
               rewrite (Inf.alloc_traj_S ast0 A0 (n - 1)).
               repeat (rewrite let_pair_eq).
               rewrite Htraj_n1.
               subst ast_n1.
               unfold Inf.pa_aux.
               cbn.
               destruct (Inf.Ctrl.PA.Rp.out A_n1 (Some sz)) as [s0 |].
               - reflexivity.
               - reflexivity.
             }
             unfold Inf.pa_is_allocdone in Hauxn.
             rewrite Hrq_n in Hauxn.
             destruct (Inf.Ctrl.PA.Rp.out A_n1 (Some sz)) as [s' |].
             - destruct s' as [aok |].
               + cbn in Hauxn. discriminate Hauxn.
               + cbn in Hauxn. discriminate Hauxn.
             - cbn in Hauxn. discriminate Hauxn.
        }
        { (* AllocDone ndone: contradicts Haux_n1. *)
          exfalso.
          cbn in Haux_n1. discriminate Haux_n1.
        }
      + (* None: rq_n = rq_n1. Hauxn and Haux_n1 contradict. *)
        exfalso.
        assert (Hrq_n : Inf.pa_aux (fst (Inf.alloc_traj ast0 A0 n)) =
          match Inf.Ctrl.PA.Rp.out A_n1 (Inf.Ctrl.PA.Rq.req rq_n1) with
          | Some s' => Inf.Ctrl.PA.Rq.consume rq_n1 s'
          | None => rq_n1
          end).
        {
          assert (HnS : n = S (n - 1)). { lia. }
          rewrite HnS.
          rewrite (Inf.alloc_traj_S ast0 A0 (n - 1)).
          repeat (rewrite let_pair_eq).
          rewrite Htraj_n1.
          subst ast_n1.
          unfold Inf.pa_aux.
          cbn.
          destruct (Inf.Ctrl.PA.Rp.out A_n1 (Inf.Ctrl.PA.Rq.req rq_n1)) as [s0 |].
          - reflexivity.
          - reflexivity.
        }
        unfold Inf.pa_is_allocdone in Hauxn, Haux_n1.
        rewrite Hrq_n in Hauxn.
        rewrite Hout in Hauxn.
        cbn in Hauxn, Haux_n1.
        rewrite Hauxn in Haux_n1.
        discriminate Haux_n1.
  Qed.

  Lemma alloc_step_done_false_of_stay (t : Inf.t) :
    Inf.Ctrl.cu_ctl t = CtlAlloc ->
    Inf.Ctrl.cu_ctl (Inf.step t) = CtlAlloc ->
    Inf.Ctrl.ctl_alloc_done (Inf.Ctrl.cu_drive t) = false.
  Proof.
    intros Hctl Hnext.
    assert (Hdrive : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive t) = CtlAlloc).
    { rewrite <- Hctl. exact (Inf.cu_drive_preserves_ctl t). }
    pose proof (Inf.step_alloc_eval t Hdrive) as Hsae.
    rewrite Hsae in Hnext.
    destruct (Inf.Ctrl.ctl_alloc_done (Inf.Ctrl.cu_drive t)) eqn:Hd.
    - cbn in Hnext. discriminate Hnext.
    - reflexivity.
  Qed.

  Lemma alloc_cu_load_drive (t : Inf.t) :
    Inf.Ctrl.cu_ctl t = CtlAlloc ->
    Inf.Ctrl.cu_load (Inf.Ctrl.cu_drive t) = Inf.Ctrl.cu_load t.
  Proof.
    intro Hctl.
    unfold Inf.Ctrl.cu_drive.
    destruct (Inf.Ctrl.cu_proto t) eqn:Hpr.
    - cbn. rewrite Hctl. cbn. reflexivity.
    - cbn. rewrite Hctl. cbn. reflexivity.
    - cbn. rewrite Hctl. cbn.
      set (Hpair := Inf.Ctrl.PA.pstep s (Inf.Ctrl.cu_alloc t)).
      change (Inf.Ctrl.PA.pstep s (Inf.Ctrl.cu_alloc t)) with Hpair.
      destruct Hpair as [ast2 resp2]. cbn. reflexivity.
    - cbn. rewrite Hctl. cbn. reflexivity.
    - cbn. rewrite Hctl. cbn. reflexivity.
  Qed.

  Lemma alloc_cu_load_invariant_lt (s : Inf.t) (n : nat) :
    Inf.Ctrl.cu_ctl s = CtlAlloc ->
    (forall k, k < n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlAlloc) ->
    Inf.Ctrl.cu_load (iter Inf.step n s) = Inf.Ctrl.cu_load s.
  Proof.
    intros Hctl Hstay.
    induction n as [| n' IH].
    - cbn. reflexivity.
    - assert (Hstay' : forall k, k < n' -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlAlloc).
      { intros k Hk. apply Hstay. lia. }
      pose proof (IH Hstay') as Hload'.
      assert (Hctln' : Inf.Ctrl.cu_ctl (iter Inf.step n' s) = CtlAlloc).
      { apply Hstay. lia. }
      assert (Hdrive : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive (iter Inf.step n' s)) = CtlAlloc).
      { rewrite <- Hctln'. exact (Inf.cu_drive_preserves_ctl (iter Inf.step n' s)). }
      pose proof (Inf.step_alloc_eval (iter Inf.step n' s) Hdrive) as Hsae.
      assert (Hiter_S : iter Inf.step (S n') s = Inf.step (iter Inf.step n' s)).
      { exact (iter_step _ Inf.step n' s). }
      rewrite Hiter_S. rewrite Hsae.
      destruct (Inf.Ctrl.ctl_alloc_done (Inf.Ctrl.cu_drive (iter Inf.step n' s))) eqn:Hd.
      + cbn. rewrite (alloc_cu_load_drive (iter Inf.step n' s) Hctln'). exact Hload'.
      + rewrite (alloc_cu_load_drive (iter Inf.step n' s) Hctln'). exact Hload'.
  Qed.

  Lemma alloc_exit_red_init (s : Inf.t) (n : nat) :
    Inf.Ctrl.cu_ctl s = CtlAlloc ->
    (forall k, k < n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlAlloc) ->
    Inf.Ctrl.cu_ctl (iter Inf.step n s) = CtlReduce ->
    (exists pa1 pa2, Loader.out (Inf.Ctrl.cu_load s) = Some (PPair _ _ pa1 pa2)) ->
    exists pa1 pa2 ba, Inf.Ctrl.cu_red (iter Inf.step n s) = Reducer.init pa1 pa2 ba.
  Proof.
    intros Hctl Hstay Hctl1 Hppair.
    destruct Hppair as [pa1 [pa2 Hout]].
    assert (Hnnz : n <> 0).
    { intro Hz. subst n. cbn in Hctl1. rewrite Hctl in Hctl1. discriminate Hctl1. }
    assert (HmS : n = S (n - 1)).
    { destruct n as [| n'].
      - exfalso. apply Hnnz. reflexivity.
      - lia. }
    assert (Hs1 : iter Inf.step n s = Inf.step (iter Inf.step (n - 1) s)).
    { rewrite HmS at 1.
      rewrite (iter_step _ Inf.step (n - 1) s).
      reflexivity. }
    assert (Hprev : Inf.Ctrl.cu_ctl (iter Inf.step (n - 1) s) = CtlAlloc).
    { apply Hstay. lia. }
    assert (Hprev_drive : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive (iter Inf.step (n - 1) s)) = CtlAlloc).
    { rewrite (Inf.cu_drive_preserves_ctl (iter Inf.step (n - 1) s)). exact Hprev. }
    assert (Hdone_true : Inf.Ctrl.ctl_alloc_done (Inf.Ctrl.cu_drive (iter Inf.step (n - 1) s)) = true).
    { destruct (Inf.Ctrl.ctl_alloc_done (Inf.Ctrl.cu_drive (iter Inf.step (n - 1) s))) eqn:Hd.
      - reflexivity.
      - exfalso.
        pose proof (Inf.step_alloc_eval (iter Inf.step (n - 1) s) Hprev_drive) as Hsae.
        rewrite Hd in Hsae.
        rewrite Hs1 in Hctl1. rewrite Hsae in Hctl1.
        rewrite (Inf.cu_drive_preserves_ctl (iter Inf.step (n - 1) s)) in Hctl1.
        rewrite Hprev in Hctl1. discriminate Hctl1. }
    pose proof (Inf.Ctrl.ctl_alloc_done_allocdone (Inf.Ctrl.cu_drive (iter Inf.step (n - 1) s)) Hdone_true) as Haux.
    destruct Haux as [n0 [ba Haux]].
    assert (Hload_prev : Loader.out (Inf.Ctrl.cu_load (iter Inf.step (n - 1) s)) = Some (PPair _ _ pa1 pa2)).
    { assert (Hk : forall k, k < n - 1 -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlAlloc).
      { intros k Hk. apply Hstay. lia. }
      pose proof (alloc_cu_load_invariant_lt s (n - 1) Hctl Hk) as Hload_eq.
      rewrite Hload_eq. exact Hout. }
    assert (Hload_drive : Loader.out (Inf.Ctrl.cu_load (Inf.Ctrl.cu_drive (iter Inf.step (n - 1) s))) = Some (PPair _ _ pa1 pa2)).
    { rewrite (alloc_cu_load_drive (iter Inf.step (n - 1) s) Hprev). exact Hload_prev. }
    pose proof (Inf.step_alloc_eval (iter Inf.step (n - 1) s) Hprev_drive) as Hsae.
    rewrite Hs1. rewrite Hsae. rewrite Hdone_true. cbn.
    exists pa1, pa2, ba.
    exact (Inf.Ctrl.seed_red_ppair_allocdone (Inf.Ctrl.cu_drive (iter Inf.step (n - 1) s)) pa1 pa2 n0 ba Hload_drive Haux).
  Qed.

  Lemma alloc2_red_proc_stor_invariant_lt (s : Inf.t) (n : nat) :
    Inf.Ctrl.cu_ctl s = CtlAlloc ->
    (forall k, k < n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlAlloc) ->
    Inf.Ctrl.cu_proc (iter Inf.step n s) = Inf.Ctrl.cu_proc s /\
    Inf.Ctrl.cu_stor (iter Inf.step n s) = Inf.Ctrl.cu_stor s.
  Proof.
    intros Hctl Hstay.
    induction n as [| n' IH].
    - cbn. split; reflexivity.
    - (* n = S n'. *)
      assert (Hstay' : forall k, k < n' ->
        Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlAlloc).
      { intros k Hk.
        apply Hstay. lia. }
      pose proof (IH Hstay') as Hrp'.
      destruct Hrp' as [Hproc' Hstor'].
      assert (Hctln' : Inf.Ctrl.cu_ctl (iter Inf.step n' s) = CtlAlloc).
      { apply Hstay. lia. }
      pose proof (Inf.step_preserves_red_proc_stor_in_alloc2 (iter Inf.step n' s) Hctln') as Hone.
      destruct Hone as [Hproc_one Hstor_one].
      assert (Hiter_S : iter Inf.step (S n') s = Inf.step (iter Inf.step n' s)).
      { exact (iter_step _ Inf.step n' s). }
      split.
      + rewrite Hiter_S. rewrite Hproc_one. exact Hproc'.
      + rewrite Hiter_S. rewrite Hstor_one. exact Hstor'.
  Qed.

  Lemma alloc2_red_proc_stor_invariant_le (s : Inf.t) (n : nat) :
    Inf.Ctrl.cu_ctl s = CtlAlloc ->
    (forall k, k <= n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlAlloc) ->
    Inf.Ctrl.cu_red (iter Inf.step n s) = Inf.Ctrl.cu_red s /\
    Inf.Ctrl.cu_proc (iter Inf.step n s) = Inf.Ctrl.cu_proc s /\
    Inf.Ctrl.cu_stor (iter Inf.step n s) = Inf.Ctrl.cu_stor s.
  Proof.
    intros Hctl Hstay.
    induction n as [| n' IH].
    - cbn. repeat split; reflexivity.
    - assert (Hstay' : forall k, k <= n' ->
        Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlAlloc).
      { intros k Hk. apply Hstay. lia. }
      pose proof (IH Hstay') as Hrp'.
      destruct Hrp' as [Hred' [Hproc' Hstor']].
      assert (Hctln' : Inf.Ctrl.cu_ctl (iter Inf.step n' s) = CtlAlloc).
      { apply Hstay. lia. }
      assert (Hnext : Inf.Ctrl.cu_ctl (iter Inf.step (S n') s) = CtlAlloc).
      { apply Hstay. lia. }
      assert (Hiter_S : iter Inf.step (S n') s = Inf.step (iter Inf.step n' s)).
      { exact (iter_step _ Inf.step n' s). }
      assert (Hdone : Inf.Ctrl.ctl_alloc_done (Inf.Ctrl.cu_drive (iter Inf.step n' s)) = false).
      { apply (alloc_step_done_false_of_stay (iter Inf.step n' s) Hctln').
        rewrite <- Hiter_S. exact Hnext. }
      pose proof (Inf.step_preserves_red_proc_stor_in_alloc2_stay (iter Inf.step n' s) Hctln' Hdone) as Hone.
      destruct Hone as [Hred_one [Hproc_one Hstor_one]].
      split.
      + rewrite Hiter_S. rewrite Hred_one. exact Hred'.
      + split.
        * rewrite Hiter_S. rewrite Hproc_one. exact Hproc'.
        * rewrite Hiter_S. rewrite Hstor_one. exact Hstor'.
  Qed.

  Lemma alloc2_ready_at_transition (s : Inf.t) (ast0 : Inf.Ctrl.PA.state) (n : nat) :
    Inf.Ctrl.cu_ctl s = CtlAlloc ->
    Inf.Ctrl.cu_proto s = Inf.Ctrl.PLAlloc ast0 ->
    (forall k, k < n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlAlloc) ->
    Inf.Ctrl.cu_ctl (iter Inf.step n s) = CtlReduce ->
    n <> 0 ->
    Inf.pa_is_allocdone (fst (Inf.alloc_traj ast0 (Inf.Ctrl.cu_alloc s) n)) = true.
  Proof.
    intros Hctl Hproto_eq Hstay Hctl1 Hnnz.
    set (s1 := iter Inf.step n s).
    (* s1 = step (iter step (n-1) s) (the transition step). *)
    assert (Hs1 : s1 = Inf.step (iter Inf.step (n - 1) s)).
    { change (s1) with (iter Inf.step n s).
      assert (Hadd : S (n - 1) = n). { lia. }
      assert (Hlhs : iter Inf.step n s = iter Inf.step (S (n - 1)) s).
      { f_equal. symmetry. exact Hadd. }
      rewrite Hlhs.
      rewrite (iter_step _ Inf.step (n - 1) s).
      reflexivity. }
    assert (Hprev : Inf.Ctrl.cu_ctl (iter Inf.step (n - 1) s) = CtlAlloc).
    { apply Hstay. lia. }
    assert (Hprev_drive : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive (iter Inf.step (n - 1) s)) = CtlAlloc).
    { rewrite (Inf.cu_drive_preserves_ctl (iter Inf.step (n - 1) s)). exact Hprev. }
    pose proof (Inf.step_alloc_eval (iter Inf.step (n - 1) s) Hprev_drive) as Hsae.
    (* The PA/alloc state at step n-1 (the machine stays in CtlAlloc up to n-1). *)
    assert (Hstay_n1 : forall k, k <= n - 1 -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlAlloc).
    { intros k Hk. apply Hstay. lia. }
    pose proof (Inf.Core.joint_wiring_alloc s ast0 (n - 1) Hctl Hproto_eq Hstay_n1) as HB.
    repeat (rewrite let_pair_eq in HB).
    destruct HB as [Hproto_n1 Halloc_n1].
    change (Inf.Core.cu_sig s (n - 1)) with (iter Inf.step (n - 1) s) in Hproto_n1.
    change (Inf.Core.cu_sig s (n - 1)) with (iter Inf.step (n - 1) s) in Halloc_n1.
    (* The PA state in cu_drive (iter step (n-1) s) is fst (alloc_traj ast0 (cu_alloc s) n). *)
    assert (Hproto_drive : Inf.Ctrl.cu_proto (Inf.Ctrl.cu_drive (iter Inf.step (n - 1) s)) = Inf.Ctrl.PLAlloc (fst (Inf.alloc_traj ast0 (Inf.Ctrl.cu_alloc s) n))).
    { unfold Inf.Ctrl.cu_drive.
      rewrite Hprev.
      rewrite Hproto_n1.
      cbn.
      repeat (rewrite let_pair_eq).
      rewrite Halloc_n1.
      cbn.
      repeat (rewrite let_pair_eq).
      f_equal.
      assert (Htraj_n : Inf.alloc_traj ast0 (Inf.Ctrl.cu_alloc s) n = Inf.alloc_traj ast0 (Inf.Ctrl.cu_alloc s) (S (n - 1))).
      { f_equal. lia. }
      rewrite Htraj_n.
      rewrite (Inf.alloc_traj_S ast0 (Inf.Ctrl.cu_alloc s) (n - 1)).
      repeat (rewrite let_pair_eq).
      reflexivity. }
    (* ctl_alloc2_done on the driven state checks pa_is_allocdone on the step-n PA state. *)
    assert (Hlink : Inf.Ctrl.ctl_alloc_done (Inf.Ctrl.cu_drive (iter Inf.step (n - 1) s)) = Inf.pa_is_allocdone (fst (Inf.alloc_traj ast0 (Inf.Ctrl.cu_alloc s) n))).
    { unfold Inf.Ctrl.ctl_alloc_done, Inf.Ctrl.alloc_aux.
      rewrite Hproto_drive.
      cbn.
      unfold Inf.pa_is_allocdone, Inf.pa_aux.
      cbn.
      reflexivity. }
    rewrite <- Hlink.
    (* The transition to CtlReduce requires ctl_alloc2_done = true at the drive of
       step n-1; if it were false we would stay in CtlAlloc (contradiction). *)
    destruct (Inf.Ctrl.ctl_alloc_done (Inf.Ctrl.cu_drive (iter Inf.step (n - 1) s))) eqn:Hd.
    - cbn. reflexivity.
    - exfalso.
      (* In this branch Hsae reduces to step (iter step (n-1) s) = cu_drive (iter step (n-1) s). *)
      assert (Hs1d : s1 = Inf.Ctrl.cu_drive (iter Inf.step (n - 1) s)).
      { rewrite Hs1. exact Hsae. }
      assert (Hctl_s1_alloc2 : Inf.Ctrl.cu_ctl s1 = CtlAlloc).
      { rewrite Hs1d. exact Hprev_drive. }
      change (Inf.Ctrl.cu_ctl (iter Inf.step n s)) with (Inf.Ctrl.cu_ctl s1) in Hctl1.
      rewrite Hctl_s1_alloc2 in Hctl1.
      discriminate Hctl1.
  Qed.

  Lemma alloc1_red_proc_stor_invariant_lt (s : Inf.t) (n : nat) :
    Inf.Ctrl.cu_ctl s = CtlAlloc ->
    (forall k, k < n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlAlloc) ->
    Inf.Ctrl.cu_proc (iter Inf.step n s) = Inf.Ctrl.cu_proc s /\
    Inf.Ctrl.cu_stor (iter Inf.step n s) = Inf.Ctrl.cu_stor s.
  Proof.
    intros Hctl Hstay.
    induction n as [| n' IH].
    - cbn. split; reflexivity.
    - (* n = S n'. *)
      assert (Hstay' : forall k, k < n' ->
        Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlAlloc).
      { intros k Hk.
        apply Hstay. lia. }
      pose proof (IH Hstay') as Hrp'.
      destruct Hrp' as [Hproc' Hstor'].
      assert (Hctln' : Inf.Ctrl.cu_ctl (iter Inf.step n' s) = CtlAlloc).
      { apply Hstay. lia. }
      pose proof (Inf.step_preserves_red_proc_stor_in_alloc2 (iter Inf.step n' s) Hctln') as Hone.
      destruct Hone as [Hproc_one Hstor_one].
      assert (Hiter_S : iter Inf.step (S n') s = Inf.step (iter Inf.step n' s)).
      { exact (iter_step _ Inf.step n' s). }
      split.
      + rewrite Hiter_S. rewrite Hproc_one. exact Hproc'.
      + rewrite Hiter_S. rewrite Hstor_one. exact Hstor'.
  Qed.

  Lemma alloc1_red_proc_stor_invariant_le (s : Inf.t) (n : nat) :
    Inf.Ctrl.cu_ctl s = CtlAlloc ->
    (forall k, k <= n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlAlloc) ->
    Inf.Ctrl.cu_red (iter Inf.step n s) = Inf.Ctrl.cu_red s /\
    Inf.Ctrl.cu_proc (iter Inf.step n s) = Inf.Ctrl.cu_proc s /\
    Inf.Ctrl.cu_stor (iter Inf.step n s) = Inf.Ctrl.cu_stor s.
  Proof.
    intros Hctl Hstay.
    induction n as [| n' IH].
    - cbn. repeat split; reflexivity.
    - assert (Hstay' : forall k, k <= n' ->
        Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlAlloc).
      { intros k Hk. apply Hstay. lia. }
      pose proof (IH Hstay') as Hrp'.
      destruct Hrp' as [Hred' [Hproc' Hstor']].
      assert (Hctln' : Inf.Ctrl.cu_ctl (iter Inf.step n' s) = CtlAlloc).
      { apply Hstay. lia. }
      assert (Hnext : Inf.Ctrl.cu_ctl (iter Inf.step (S n') s) = CtlAlloc).
      { apply Hstay. lia. }
      assert (Hiter_S : iter Inf.step (S n') s = Inf.step (iter Inf.step n' s)).
      { exact (iter_step _ Inf.step n' s). }
      assert (Hdone : Inf.Ctrl.ctl_alloc_done (Inf.Ctrl.cu_drive (iter Inf.step n' s)) = false).
      { apply (alloc_step_done_false_of_stay (iter Inf.step n' s) Hctln').
        rewrite <- Hiter_S. exact Hnext. }
      pose proof (Inf.step_preserves_red_proc_stor_in_alloc2_stay (iter Inf.step n' s) Hctln' Hdone) as Hone.
      destruct Hone as [Hred_one [Hproc_one Hstor_one]].
      split.
      + rewrite Hiter_S. rewrite Hred_one. exact Hred'.
      + split.
        * rewrite Hiter_S. rewrite Hproc_one. exact Hproc'.
        * rewrite Hiter_S. rewrite Hstor_one. exact Hstor'.
  Qed.

  Lemma alloc_rhs_preserved_lt (s : Inf.t) (n : nat) :
    Inf.Ctrl.cu_ctl s = CtlAlloc ->
    (forall k, k < n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlAlloc) ->
    Inf.Ctrl.cu_rhs (iter Inf.step n s) = Inf.Ctrl.cu_rhs s.
  Proof.
    intros Hctl Hstay.
    induction n as [| n' IH].
    - cbn. reflexivity.
    - assert (Hstay' : forall k, k < n' ->
        Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlAlloc).
      { intros k Hk. apply Hstay. lia. }
      pose proof (IH Hstay') as Hrhs'.
      assert (Hctln' : Inf.Ctrl.cu_ctl (iter Inf.step n' s) = CtlAlloc).
      { apply Hstay. lia. }
      pose proof (Inf.step_preserves_rhs_in_alloc (iter Inf.step n' s) Hctln') as Hone.
      assert (Hiter_S : iter Inf.step (S n') s = Inf.step (iter Inf.step n' s)).
      { exact (iter_step _ Inf.step n' s). }
      rewrite Hiter_S. rewrite Hone. exact Hrhs'.
  Qed.

  Lemma pf_cycle_bound_alloc_traj_mono (ast0 : Inf.Ctrl.PA.state) (A0 : Alloc.t)
      (n : nat) :
    Inf.Ctrl.PF.Rp.cycle_bound (snd (Inf.alloc_traj ast0 A0 n)) (Some (0, 0))
      <= Inf.Ctrl.PF.Rp.cycle_bound A0 (Some (0, 0)).
  Proof.
    apply (traj_snd_mono Inf.alloc_traj Inf.Ctrl.PA.pstep Inf.Ctrl.PA.Rp.step
              (fun l : Alloc.t => Inf.Ctrl.PF.Rp.cycle_bound l (Some (0, 0))) ast0 A0).
    - reflexivity.
    - intros n'. apply Inf.alloc_traj_S.
    - intros l resp. unfold Inf.Ctrl.PF.Rp.cycle_bound, Inf.Ctrl.PA.Rp.step.
      exact (Alloc.cycle_bound_step_mono l resp None None (Some (0, 0))).
  Qed.

  Lemma alloc_traj_1_not_done (i a : nat) (bases_rev : list nat) (snap A0 : Alloc.t) :
    Inf.Ctrl.PA.Rp.in_flight A0 = false ->
    Inf.pa_is_allocdone (fst (Inf.alloc_traj (CheckReady, Allocating (i, a :: nil, bases_rev), snap) A0 1)) = false.
  Proof.
    intro Hpa.
    change (Inf.Ctrl.PA.Rp.in_flight A0) with (Alloc.in_flight_alloc A0) in Hpa.
    rewrite (Inf.alloc_traj_S _ A0 0). cbn.
    unfold Inf.Ctrl.PA.pstep. cbn.
    unfold Inf.pa_is_allocdone, Inf.pa_aux. cbn.
    reflexivity.
  Qed.

  Lemma alloc_traj_1_empty_quiescent (i : nat) (bases_rev : list nat) (snap A0 : Alloc.t) :
    Alloc.in_flight_alloc A0 = false ->
    Alloc.in_flight_alloc (snd (Inf.alloc_traj (CheckReady, Allocating (i, nil, bases_rev), snap) A0 1)) = false.
  Proof.
    intro Hqa.
    rewrite (Inf.alloc_traj_S _ A0 0). cbn.
    unfold Inf.Ctrl.PA.pstep. cbn.
    apply (Alloc.idle_alloc_preserves_quiescence A0 None). exact Hqa.
  Qed.

  Lemma alloc_loop_bound_append_le (a : Alloc.t) (prefix rem : list nat) :
    Inf.alloc_loop_bound a rem <= Inf.alloc_loop_bound a (prefix ++ rem).
  Proof.
    revert rem. induction prefix as [| x prefix IH]; intros rem.
    - rewrite app_nil_l. apply Nat.le_refl.
    - change ((x :: prefix) ++ rem) with (x :: (prefix ++ rem)).
      assert (Hsplit : Inf.alloc_loop_bound a (x :: (prefix ++ rem))
                  = (Inf.Ctrl.PA.Rp.cycle_bound a (Some x) + 4)
                    + Inf.alloc_loop_bound a (prefix ++ rem)).
      { unfold Inf.alloc_loop_bound. cbn. reflexivity. }
      rewrite Hsplit. specialize (IH rem). lia.
  Qed.

  (** [alloc_loop_to_reduce]: induction on the remaining size list [rem]. From
      a well-configured [CtlAlloc] entry with proto
      [(CheckReady, Allocating (i, rem, bases_rev), snap)], [alloc_sizes s = prefix ++ rem]
      and [length prefix = i], the machine reaches a well-configured
      [CtlReduce] entry within [alloc_loop_bound (cu_alloc s) rem] steps,
      staying in [CtlAlloc], preserving [cu_proc], seeding [cu_red] on the
      loaded pair at the [CtlReduce] entry, and with the free
      [cycle_bound] at the entry bounded by the one at [s]. *)
  Lemma alloc_loop_to_reduce (rem : list nat) :
    forall (s : Inf.t) (i : nat) (prefix : list nat) (snap : Alloc.t) (bases_rev : list nat),
      Inf.Core.well_configured s ->
      Inf.Ctrl.cu_ctl s = CtlAlloc ->
      Inf.Ctrl.cu_proto s = Inf.Ctrl.PLAlloc (CheckReady, Allocating (i, rem, bases_rev), snap) ->
      Inf.Ctrl.alloc_sizes s = prefix ++ rem ->
      length prefix = i ->
      Inf.alloc_chain_ok (Inf.Ctrl.cu_alloc s) rem ->
      (exists pa1 pa2, Loader.out (Inf.Ctrl.cu_load s) = Some (PPair _ _ pa1 pa2)) ->
      exists n, n <= Inf.alloc_loop_bound (Inf.Ctrl.cu_alloc s) rem + 1
        /\ Inf.Ctrl.cu_ctl (iter Inf.step n s) = CtlReduce
        /\ (forall k, k < n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlAlloc)
        /\ Inf.Core.well_configured (iter Inf.step n s)
        /\ (exists pa1 pa2 ba, Inf.Ctrl.cu_red (iter Inf.step n s) = Reducer.init pa1 pa2 ba)
        /\ Inf.Ctrl.cu_proc (iter Inf.step n s) = Inf.Ctrl.cu_proc s
        /\ Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc (iter Inf.step n s)) (Some (0, 0))
           <= Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s) (Some (0, 0)).
  Proof.
    induction rem as [| a rem IH]; intros s i prefix snap bases_rev Hwc Hctl Hproto Hsizes Hlen Hchain Hppair.
    - (* rem = nil: one finalize step to [CtlReduce]. *)
      assert (Hwc_orig : Inf.Core.well_configured s). { exact Hwc. }
      pose proof (Inf.alloc_empty_progress s snap i bases_rev Hwc_orig Hctl Hproto) as Hp.
      destruct Hp as [n [Hn [Hctl1 [Hstay Hfirst]]]].
      assert (Hnnz : n <> 0).
      { intro Hz. subst n. cbn in Hctl1. rewrite Hctl in Hctl1. discriminate Hctl1. }
      assert (Hn1 : n = 1). { lia. }
      subst n.
      unfold Inf.Core.well_configured in Hwc. rewrite Hctl in Hwc. cbn in Hwc.
      destruct Hwc as [Hpa [Hpa2 [Hpf [Hbusy [Hproc [Hdone [Hpf2 [Hpf2_2 [_ [_ [Hwr [Hrd Hparts]]]]]]]]]]]].
      pose proof (alloc1_red_proc_stor_invariant_lt s 1 Hctl Hstay) as Hrp.
      destruct Hrp as [Hproc1 _].
      pose proof (alloc_exit_red_init s 1 Hctl Hstay Hctl1 Hppair) as Hseed.
      destruct Hseed as [pa1 [pa2 [ba Hseed_eq]]].
      pose proof (alloc2_exit_alloc_eq_traj s (CheckReady, Allocating (i, nil, bases_rev), snap) 1
                    Hctl Hproto Hstay Hctl1) as Hexit.
      assert (Hmem1 : Inf.Ctrl.cu_mem (iter Inf.step 1 s) = Inf.Ctrl.cu_mem s).
      { apply (H.iter_mem_carry s 1). intros k Hk. assert (k = 0) by lia. subst k.
        cbn. rewrite Hctl. split; discriminate. }
      assert (Hparts1 : Inf.Core.parts_reachable (iter Inf.step 1 s)).
      { exact (H.parts_reachable_iter s 1 Hparts). }
      destruct Hparts1 as [Hreach_alloc1 [Hreach_stor1 Hreach_rhs1]].
      assert (Hwc1 : Inf.Core.well_configured (iter Inf.step 1 s)).
      { unfold Inf.Core.well_configured. rewrite Hctl1. simpl. repeat split.
        - change (Inf.Core.Ctrl.cu_red (Inf.step s)) with (Inf.Ctrl.cu_red (iter Inf.step 1 s)).
          rewrite Hseed_eq. exact (Reducer.init_busy pa1 pa2 ba).
        - change (Inf.Core.Ctrl.cu_red (Inf.step s)) with (Inf.Ctrl.cu_red (iter Inf.step 1 s)).
          rewrite Hseed_eq. exact (Reducer.init_done_false pa1 pa2 ba).
        - change (Inf.Core.Ctrl.cu_proc (Inf.step s)) with (Inf.Ctrl.cu_proc (iter Inf.step 1 s)).
          rewrite Hproc1. exact Hproc.
        - change (Inf.Core.Ctrl.PF.Rp.in_flight (Inf.Core.Ctrl.cu_alloc (Inf.step s)))
            with (Alloc.in_flight_free (Inf.Ctrl.cu_alloc (iter Inf.step 1 s))).
          rewrite Hexit.
          exact (Inf.in_flight_free_idle_alloc_traj (CheckReady, Allocating (i, nil, bases_rev), snap)
                   (Inf.Ctrl.cu_alloc s) 1 Hpf).
        - change (Inf.Core.Ctrl.PF.Rp.in_flight (Inf.Core.Ctrl.PF.Rp.step (Inf.Core.Ctrl.cu_alloc (Inf.step s)) None))
            with (Alloc.in_flight_free (Alloc.step (Inf.Ctrl.cu_alloc (iter Inf.step 1 s)) None None)).
          rewrite Hexit.
          assert (Hqf : Alloc.in_flight_free
                          (snd (Inf.alloc_traj (CheckReady, Allocating (i, nil, bases_rev), snap)
                                  (Inf.Ctrl.cu_alloc s) 1)) = false).
          { exact (Inf.in_flight_free_idle_alloc_traj (CheckReady, Allocating (i, nil, bases_rev), snap)
                     (Inf.Ctrl.cu_alloc s) 1 Hpf). }
          exact (Alloc.idle_free_preserves_quiescence
                   (snd (Inf.alloc_traj (CheckReady, Allocating (i, nil, bases_rev), snap)
                           (Inf.Ctrl.cu_alloc s) 1)) None Hqf).
        - exact (alloc2_exit_proto_none s 1 Hctl Hstay Hctl1).
        - change (Inf.Core.Ctrl.PA.Rp.in_flight (Inf.Core.Ctrl.cu_alloc (Inf.step s)))
            with (Alloc.in_flight_alloc (Inf.Ctrl.cu_alloc (iter Inf.step 1 s))).
          rewrite Hexit.
          apply (alloc_traj_1_empty_quiescent i bases_rev snap (Inf.Ctrl.cu_alloc s)).
          change (Alloc.in_flight_alloc (Inf.Ctrl.cu_alloc s) = false) with
            (Inf.Ctrl.PA.Rp.in_flight (Inf.Ctrl.cu_alloc s) = false). exact Hpa.
        - exists pa1, pa2, ba. exact Hseed_eq.
        - change (Inf.Core.Ctrl.cu_mem (Inf.step s)) with (Inf.Ctrl.cu_mem (iter Inf.step 1 s)).
          rewrite Hmem1. exact Hwr.
        - change (Inf.Core.Ctrl.cu_mem (Inf.step s)) with (Inf.Ctrl.cu_mem (iter Inf.step 1 s)).
          rewrite Hmem1. exact Hrd.
        - exact Hreach_alloc1.
        - exact Hreach_stor1.
        - exact Hreach_rhs1. }
      exists 1.
      assert (Hsplit : Inf.alloc_loop_bound (Inf.Ctrl.cu_alloc s) nil = 0).
      { unfold Inf.alloc_loop_bound. cbn. lia. }
      repeat split.
      + rewrite Hsplit. lia.
      + exact Hctl1.
      + intros k Hk. assert (k = 0) by lia. subst k. exact Hctl.
      + exact Hwc1.
      + exists pa1, pa2, ba. exact Hseed_eq.
      + exact Hproc1.
      + rewrite Hexit.
        apply Nat.le_trans with (Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s) (Some (0, 0))).
        * exact (pf_cycle_bound_alloc_traj_mono (CheckReady, Allocating (i, nil, bases_rev), snap)
                   (Inf.Ctrl.cu_alloc s) 1).
        * apply Nat.le_refl.
    - (* rem = a :: rem. *)
      destruct rem as [| a2 rem2].
      + (* rem = [a]: the last agent. *)
        destruct Hchain as [Hoomb _].
        assert (Hwc_orig : Inf.Core.well_configured s). { exact Hwc. }
        pose proof (Inf.alloc_last_progress s snap i a bases_rev Hwc_orig Hctl Hproto Hoomb) as Hp.
        destruct Hp as [n [Hn [Hctl1 [Hstay Hfirst]]]].
        assert (Hnnz : n <> 0).
        { intro Hz. subst n. cbn in Hctl1. rewrite Hctl in Hctl1. discriminate Hctl1. }
        assert (Hn_gt1 : n > 1).
        { assert (Hne1 : n <> 1).
          { intro H1. subst n.
            pose proof (alloc2_ready_at_transition s (CheckReady, Allocating (i, a :: nil, bases_rev), snap) 1
                          Hctl Hproto Hstay Hctl1 Hnnz) as Hready.
            pose proof (alloc_traj_1_not_done i a bases_rev snap (Inf.Ctrl.cu_alloc s)) as Hnd.
            unfold Inf.Core.well_configured in Hwc_orig. rewrite Hctl in Hwc_orig. cbn in Hwc_orig.
            destruct Hwc_orig as [Hpa0 _].
            specialize (Hnd Hpa0).
            rewrite Hready in Hnd. discriminate Hnd. }
          lia. }
        unfold Inf.Core.well_configured in Hwc. rewrite Hctl in Hwc. cbn in Hwc.
        destruct Hwc as [Hpa [Hpa2 [Hpf [Hbusy [Hproc [Hdone [Hpf2 [Hpf2_2 [_ [_ [Hwr [Hrd Hparts]]]]]]]]]]]].
        pose proof (alloc1_red_proc_stor_invariant_lt s n Hctl Hstay) as Hrp.
        destruct Hrp as [Hproc1 _].
        pose proof (alloc_exit_red_init s n Hctl Hstay Hctl1 Hppair) as Hseed.
        destruct Hseed as [pa1 [pa2 [ba Hseed_eq]]].
        pose proof (alloc2_exit_alloc_eq_traj s (CheckReady, Allocating (i, a :: nil, bases_rev), snap) n
                      Hctl Hproto Hstay Hctl1) as Hexit.
        assert (Hmem1 : Inf.Ctrl.cu_mem (iter Inf.step n s) = Inf.Ctrl.cu_mem s).
        { apply (H.iter_mem_carry s n). intros k Hk. rewrite (Hstay k Hk). split; discriminate. }
        assert (Hparts1 : Inf.Core.parts_reachable (iter Inf.step n s)).
        { exact (H.parts_reachable_iter s n Hparts). }
        destruct Hparts1 as [Hreach_alloc1 [Hreach_stor1 Hreach_rhs1]].
        assert (Hwc1 : Inf.Core.well_configured (iter Inf.step n s)).
        { unfold Inf.Core.well_configured. rewrite Hctl1. simpl. repeat split.
          - change (Inf.Core.Ctrl.cu_red (iter Inf.step n s)) with (Inf.Ctrl.cu_red (iter Inf.step n s)).
            rewrite Hseed_eq. exact (Reducer.init_busy pa1 pa2 ba).
          - change (Inf.Core.Ctrl.cu_red (iter Inf.step n s)) with (Inf.Ctrl.cu_red (iter Inf.step n s)).
            rewrite Hseed_eq. exact (Reducer.init_done_false pa1 pa2 ba).
          - change (Inf.Core.Ctrl.cu_proc (iter Inf.step n s)) with (Inf.Ctrl.cu_proc (iter Inf.step n s)).
            rewrite Hproc1. exact Hproc.
          - change (Inf.Core.Ctrl.PF.Rp.in_flight (Inf.Core.Ctrl.cu_alloc (iter Inf.step n s)))
              with (Alloc.in_flight_free (Inf.Ctrl.cu_alloc (iter Inf.step n s))).
            rewrite Hexit.
            exact (Inf.in_flight_free_idle_alloc_traj (CheckReady, Allocating (i, a :: nil, bases_rev), snap)
                     (Inf.Ctrl.cu_alloc s) n Hpf).
          - change (Inf.Core.Ctrl.PF.Rp.in_flight (Inf.Core.Ctrl.PF.Rp.step (Inf.Core.Ctrl.cu_alloc (iter Inf.step n s)) None))
              with (Alloc.in_flight_free (Alloc.step (Inf.Ctrl.cu_alloc (iter Inf.step n s)) None None)).
            rewrite Hexit.
            assert (Hqf : Alloc.in_flight_free
                            (snd (Inf.alloc_traj (CheckReady, Allocating (i, a :: nil, bases_rev), snap)
                                    (Inf.Ctrl.cu_alloc s) n)) = false).
            { exact (Inf.in_flight_free_idle_alloc_traj (CheckReady, Allocating (i, a :: nil, bases_rev), snap)
                       (Inf.Ctrl.cu_alloc s) n Hpf). }
            exact (Alloc.idle_free_preserves_quiescence
                     (snd (Inf.alloc_traj (CheckReady, Allocating (i, a :: nil, bases_rev), snap)
                             (Inf.Ctrl.cu_alloc s) n)) None Hqf).
          - exact (alloc2_exit_proto_none s n Hctl Hstay Hctl1).
          - change (Inf.Core.Ctrl.PA.Rp.in_flight (Inf.Core.Ctrl.cu_alloc (iter Inf.step n s)))
              with (Alloc.in_flight_alloc (Inf.Ctrl.cu_alloc (iter Inf.step n s))).
            rewrite Hexit.
            apply (alloc_traj_ready_quiescent (CheckReady, Allocating (i, a :: nil, bases_rev), snap)
                     (Inf.Ctrl.cu_alloc s) n).
            + lia.
            + exact Hpf.
            + change (Alloc.in_flight_alloc (Inf.Ctrl.cu_alloc s) = false) with
                (Inf.Ctrl.PA.Rp.in_flight (Inf.Ctrl.cu_alloc s) = false). exact Hpa.
            + exact (alloc2_ready_at_transition s (CheckReady, Allocating (i, a :: nil, bases_rev), snap) n
                       Hctl Hproto Hstay Hctl1 Hnnz).
            + exact Hfirst.
          - exists pa1, pa2, ba. exact Hseed_eq.
          - rewrite Hmem1. exact Hwr.
          - rewrite Hmem1. exact Hrd.
          - exact Hreach_alloc1.
          - exact Hreach_stor1.
          - exact Hreach_rhs1. }
        exists n.
        assert (Hsplit : Inf.alloc_loop_bound (Inf.Ctrl.cu_alloc s) (a :: nil)
                    = (Inf.Ctrl.PA.Rp.cycle_bound (Inf.Ctrl.cu_alloc s) (Some a) + 4)).
        { unfold Inf.alloc_loop_bound. cbn. lia. }
        assert (Hstep_le : Inf.Ctrl.PA.Rp.cycle_bound
                             (Inf.Ctrl.PA.Rp.step (Inf.Ctrl.cu_alloc s) None) (Some a)
            <= Inf.Ctrl.PA.Rp.cycle_bound (Inf.Ctrl.cu_alloc s) (Some a)).
        { unfold Inf.Ctrl.PA.Rp.cycle_bound, Inf.Ctrl.PA.Rp.step.
          exact (Alloc.cycle_bound_step_mono (Inf.Ctrl.cu_alloc s) None None (Some a) None). }
        repeat split.
        * rewrite Hsplit. lia.
        * exact Hctl1.
        * exact Hstay.
        * exact Hwc1.
        * exists pa1, pa2, ba. exact Hseed_eq.
        * exact Hproc1.
        * rewrite Hexit.
          apply Nat.le_trans with (Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s) (Some (0, 0))).
          -- exact (pf_cycle_bound_alloc_traj_mono (CheckReady, Allocating (i, a :: nil, bases_rev), snap)
                      (Inf.Ctrl.cu_alloc s) n).
          -- apply Nat.le_refl.
      + (* rem = a :: a2 :: rem2: allocate [a], then recurse on the suffix. *)
        destruct Hchain as [Hoomb Hchain_rest].
        assert (Hwc_orig : Inf.Core.well_configured s). { exact Hwc. }
        pose proof (Inf.alloc_one_progress s snap i a a2 rem2 bases_rev Hwc_orig Hctl Hproto Hoomb) as Hp.
        destruct Hp as [n [Hn [Hctl1 [Hstay [Haux_pre Hendpoint]]]]].
        destruct Hendpoint as [ast0' [Hproto1 [Haux Hphase]]].
        destruct ast0' as [[ph rq] snap'].
        cbn in Haux, Hphase. destruct Haux as [b Hb]. subst ph rq.
        set (s1 := iter Inf.step n s).
        assert (Hctl_s1 : Inf.Ctrl.cu_ctl s1 = CtlAlloc). { exact Hctl1. }
        assert (Hrange : forall k, k <= n ->
            Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlAlloc \/
            Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlAlloc).
        { intros k Hk.
          destruct (Nat.lt_ge_cases k n) as [Hlt | Hge].
          - left. apply Hstay. lia.
          - right. assert (k = n) by lia. subst k. exact Hctl1. }
        assert (Hrange_le : forall k, k <= n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlAlloc).
        { intros k Hk. destruct (Hrange k Hk) as [H | H]; [exact H | exact H]. }
        assert (Hend_aux : exists b0, Inf.pa_aux (CheckReady, Allocating (S i, a2 :: rem2, b :: bases_rev), snap')
                     = Allocating (S i, a2 :: rem2, b0 :: bases_rev)).
        { exists b. reflexivity. }
        pose proof (Inf.alloc_suffix_endpoint_alloc_state s n (CheckReady, Allocating (S i, a2 :: rem2, b :: bases_rev), snap')
                      i snap a (a2 :: rem2) bases_rev Hwc_orig Hctl Hproto Hoomb Hrange Hstay Hctl1
                      Hproto1 Hend_aux (eq_refl _) Haux_pre) as Hend_alloc.
        assert (Hqa1 : Alloc.in_flight_alloc (Inf.Ctrl.cu_alloc (iter Inf.step n s)) = false).
        { rewrite Hend_alloc. exact (proj1 (Alloc.alloc_result_quiescent (Inf.Ctrl.cu_alloc s) a)). }
        assert (Hqf1 : Alloc.in_flight_free (Inf.Ctrl.cu_alloc (iter Inf.step n s)) = false).
        { rewrite Hend_alloc. exact (proj2 (Alloc.alloc_result_quiescent (Inf.Ctrl.cu_alloc s) a)). }
        assert (Hrhs1 : Inf.Ctrl.cu_rhs s1 = Inf.Ctrl.cu_rhs s).
        { change (Inf.Ctrl.cu_rhs s1) with (Inf.Ctrl.cu_rhs (iter Inf.step n s)).
          exact (alloc_rhs_preserved_lt s n Hctl Hstay). }
        assert (Hsizes1 : Inf.Ctrl.alloc_sizes s1 = (prefix ++ [a]) ++ (a2 :: rem2)).
        { unfold Inf.Ctrl.alloc_sizes. rewrite Hrhs1.
          unfold Inf.Ctrl.alloc_sizes in Hsizes. rewrite Hsizes.
          change (a :: a2 :: rem2) with ([a] ++ (a2 :: rem2)).
          rewrite app_assoc. reflexivity. }
        assert (Hlen1 : length (prefix ++ [a]) = S i).
        { rewrite app_length, Hlen. cbn. lia. }
        assert (Hstay_le : forall k, k <= n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlAlloc).
        { intros k Hk.
          destruct (Nat.lt_ge_cases k n) as [Hlt | Hge].
          - apply Hstay. lia.
          - assert (k = n) by lia. subst k. exact Hctl1. }
        assert (Hppair1 : exists pa1 pa2, Loader.out (Inf.Ctrl.cu_load s1) = Some (PPair _ _ pa1 pa2)).
        { pose proof (alloc_cu_load_invariant_lt s n Hctl Hstay) as Hload_eq.
          change (Inf.Ctrl.cu_load s1) with (Inf.Ctrl.cu_load (iter Inf.step n s)).
          rewrite Hload_eq. exact Hppair. }
        pose proof (alloc1_red_proc_stor_invariant_le s n Hctl Hstay_le) as Hrp.
        destruct Hrp as [Hred1 [Hproc1 _]].
        unfold Inf.Core.well_configured in Hwc. rewrite Hctl in Hwc. cbn in Hwc.
        destruct Hwc as [Hpa [Hpa2 [Hpf [Hbusy [Hproc [Hdone [Hpf2 [Hpf2_2 [_ [_ [Hwr [Hrd Hparts]]]]]]]]]]]].
        assert (Hparts_s1 : Inf.Core.parts_reachable s1).
        { unfold s1. exact (H.parts_reachable_iter s n Hparts). }
        destruct Hparts_s1 as [Hreach_alloc1 [Hreach_stor1 Hreach_rhs1]].
        assert (Hmem_s1 : Inf.Ctrl.cu_mem s1 = Inf.Ctrl.cu_mem s).
        { unfold s1. apply (H.iter_mem_carry s n). intros k Hk. rewrite (Hstay k Hk). split; discriminate. }
        assert (Hwc_s1 : Inf.Core.well_configured s1).
        { unfold Inf.Core.well_configured. rewrite Hctl_s1. simpl. repeat split.
          - change (Inf.Core.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
            change (Inf.Core.Ctrl.PA.Rp.in_flight (Inf.Core.Ctrl.cu_alloc (iter Inf.step n s))) with
              (Alloc.in_flight_alloc (Inf.Ctrl.cu_alloc (iter Inf.step n s))). exact Hqa1.
          - change (Inf.Ctrl.PA.Rp.in_flight (Inf.Ctrl.PA.Rp.step (Inf.Ctrl.cu_alloc s1) None))
              with (Alloc.in_flight_alloc (Alloc.step (Inf.Ctrl.cu_alloc s1) None None)).
            change (Inf.Core.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)) in Hqa1 |- *.
            exact (Alloc.idle_alloc_preserves_quiescence (Inf.Ctrl.cu_alloc (iter Inf.step n s)) None Hqa1).
          - change (Inf.Core.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
            change (Alloc.in_flight_free (Inf.Ctrl.cu_alloc (iter Inf.step n s)) = false) with
              (Alloc.in_flight_free (Inf.Ctrl.cu_alloc (iter Inf.step n s)) = false). exact Hqf1.
          - change (Inf.Core.Ctrl.cu_red s1) with (Inf.Ctrl.cu_red (iter Inf.step n s)).
            rewrite Hred1. exact Hbusy.
          - change (Inf.Core.Ctrl.cu_proc s1) with (Inf.Ctrl.cu_proc (iter Inf.step n s)).
            rewrite Hproc1. exact Hproc.
          - change (Inf.Core.Ctrl.cu_red s1) with (Inf.Ctrl.cu_red (iter Inf.step n s)).
            rewrite Hred1. exact Hdone.
          - change (Inf.Ctrl.PF.Rp.in_flight (Inf.Ctrl.cu_alloc s1))
              with (Alloc.in_flight_free (Inf.Ctrl.cu_alloc s1)).
            change (Inf.Core.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
            exact Hqf1.
          - change (Inf.Ctrl.PF.Rp.in_flight (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s1) None))
              with (Alloc.in_flight_free (Alloc.step (Inf.Ctrl.cu_alloc s1) None None)).
            change (Inf.Core.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)) in Hqf1 |- *.
            exact (Alloc.idle_free_preserves_quiescence (Inf.Ctrl.cu_alloc (iter Inf.step n s)) None Hqf1).
          - right. exists (CheckReady, Allocating (S i, a2 :: rem2, b :: bases_rev), snap'), (prefix ++ [a]), (a2 :: rem2), (b :: bases_rev).
            split; [exact Hproto1|].
            split.
            + change (snd (fst (CheckReady, Allocating (S i, a2 :: rem2, b :: bases_rev), snap')))
                with (Allocating (S i, a2 :: rem2, b :: bases_rev)).
              rewrite Hlen1. reflexivity.
            + split; [cbn; reflexivity|].
              split.
              * change (Inf.Core.Ctrl.alloc_sizes s1) with (Inf.Ctrl.alloc_sizes s1).
                exact Hsizes1.
              * change (Inf.Core.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
                rewrite Hend_alloc. exact Hchain_rest.
          - exact Hppair1.
          - rewrite Hmem_s1. exact Hwr.
          - rewrite Hmem_s1. exact Hrd.
          - exact Hreach_alloc1.
          - exact Hreach_stor1.
          - exact Hreach_rhs1. }
        assert (Hchain1 : Inf.alloc_chain_ok (Inf.Ctrl.cu_alloc s1) (a2 :: rem2)).
        { change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
          rewrite Hend_alloc. exact Hchain_rest. }
        destruct (IH s1 (S i) (prefix ++ [a]) snap' (b :: bases_rev) Hwc_s1 Hctl_s1 Hproto1 Hsizes1 Hlen1
                    Hchain1 Hppair1) as [n2 [Hn2 [Hctl2 [Hstay2 [Hwc2 [Hseed2 [Hproc2 Hpfb2]]]]]]].
        assert (Hdec : Inf.alloc_loop_bound (Inf.Ctrl.cu_alloc s1) (a2 :: rem2)
                  <= Inf.alloc_loop_bound (Inf.Ctrl.cu_alloc s) (a2 :: rem2)).
        { change (Inf.Core.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
          apply (Inf.alloc_loop_bound_decreasing s (CheckReady, Allocating (i, a :: a2 :: rem2, bases_rev), snap)
                   n (a2 :: rem2) Hctl Hproto Hrange_le). }
        assert (Hstep_le : Inf.Ctrl.PA.Rp.cycle_bound
                             (Inf.Ctrl.PA.Rp.step (Inf.Ctrl.cu_alloc s) None) (Some a)
            <= Inf.Ctrl.PA.Rp.cycle_bound (Inf.Ctrl.cu_alloc s) (Some a)).
        { unfold Inf.Ctrl.PA.Rp.cycle_bound, Inf.Ctrl.PA.Rp.step.
          exact (Alloc.cycle_bound_step_mono (Inf.Ctrl.cu_alloc s) None None (Some a) None). }
        assert (Hsplit : Inf.alloc_loop_bound (Inf.Ctrl.cu_alloc s) (a :: a2 :: rem2)
                    = (Inf.Ctrl.PA.Rp.cycle_bound (Inf.Ctrl.cu_alloc s) (Some a) + 4)
                      + Inf.alloc_loop_bound (Inf.Ctrl.cu_alloc s) (a2 :: rem2)).
        { unfold Inf.alloc_loop_bound. cbn. lia. }
        assert (Hiter : iter Inf.step (n + n2) s = iter Inf.step n2 s1).
        { rewrite (iter_add _ Inf.step n n2 s).
          change (iter Inf.step n s) with s1. reflexivity. }
        exists (n + n2).
        repeat split.
        * rewrite Hsplit. lia.
        * rewrite Hiter. exact Hctl2.
        * intros k Hk.
          destruct (Nat.lt_ge_cases k n) as [Hlt | Hge].
          -- apply Hstay. lia.
          -- assert (Hk' : k - n < n2) by lia.
             assert (Hkeq : iter Inf.step k s = iter Inf.step (k - n) s1).
             { change s1 with (iter Inf.step n s).
               rewrite <- (iter_add _ Inf.step n (k - n) s).
               replace (n + (k - n)) with k by lia. reflexivity. }
             rewrite Hkeq. apply Hstay2. lia.
        * rewrite Hiter. exact Hwc2.
        * rewrite Hiter. exact Hseed2.
        * rewrite Hiter. rewrite Hproc2.
          change (Inf.Core.Ctrl.cu_proc s1) with (Inf.Ctrl.cu_proc (iter Inf.step n s)).
          exact Hproc1.
        * rewrite Hiter.
          apply Nat.le_trans with (Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s1) (Some (0, 0))).
          -- exact Hpfb2.
          -- change (Inf.Core.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
             rewrite Hend_alloc.
             rewrite (Inf.pf_cycle_bound_alloc_eq (Inf.Ctrl.cu_alloc s) a).
             apply Nat.le_refl.
  Qed.

  Lemma alloc_loop_completed (s : Inf.t) (n1 : nat) :
    Inf.Core.well_configured (iter Inf.step n1 s) ->
    Inf.Ctrl.cu_ctl s = CtlAlloc ->
    Inf.Ctrl.cu_ctl (iter Inf.step n1 s) = CtlReduce ->
    (exists pa1 pa2 ba, Inf.Ctrl.cu_red (iter Inf.step n1 s) = Reducer.init pa1 pa2 ba) ->
    Inf.Ctrl.cu_proc (iter Inf.step n1 s) = Inf.Ctrl.cu_proc s ->
    Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc (iter Inf.step n1 s)) (Some (0, 0))
      <= Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s) (Some (0, 0)) ->
    n1 <= Inf.alloc_loop_bound (Inf.Ctrl.cu_alloc s) (Inf.Ctrl.alloc_sizes s) + 1 ->
    exists n, n <= Inf.alloc_loop_bound (Inf.Ctrl.cu_alloc s) (Inf.Ctrl.alloc_sizes s)
               + Reducer.init_cycle_bound
               + S (Processor.init_cycle_bound) * S (MemClk.write_cap)
               + 2 * Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s) (Some (0, 0)) + 8
              /\ Inf.Core.completed_reduction s (iter Inf.step n s).
  Proof.
    intros Hwc1 Hctl Hctl1 Hseed Hproc1 Hpfb Hn1.
    destruct Hseed as [pa1 [pa2 [ba Hseed_eq]]].
    assert (Hcb_red : Reducer.cycle_bound (Inf.Ctrl.cu_red (iter Inf.step n1 s))
                      <= Reducer.init_cycle_bound).
    { rewrite Hseed_eq. exact (Reducer.cycle_bound_init pa1 pa2 ba). }
    pose proof (R.reduce_suffix_tight (iter Inf.step n1 s) Hwc1 Hctl1) as Hsuf.
    destruct Hsuf as [n2 [Hn2 Hcomp]].
    assert (Hiter : iter Inf.step (n1 + n2) s = iter Inf.step n2 (iter Inf.step n1 s)).
    { rewrite (iter_add _ Inf.step n1 n2 s). reflexivity. }
    assert (Hn1pos : 0 < n1).
    { destruct n1 as [| n1'].
      - cbn in Hctl1. rewrite Hctl in Hctl1. discriminate Hctl1.
      - lia. }
    assert (Hnonidle : Inf.Ctrl.cu_ctl s <> CtlIdle).
    { intro Heq. rewrite Hctl in Heq. discriminate Heq. }
    assert (HIdle : Inf.Ctrl.cu_ctl (iter Inf.step (n1 + n2) s) = CtlIdle).
    { rewrite Hiter.
      exact (H.completed_reduction_idle (iter Inf.step n1 s) (iter Inf.step n2 (iter Inf.step n1 s)) Hcomp). }
    destruct (H.first_idle_completed s (n1 + n2) Hnonidle ltac:(lia) HIdle) as [m [Hmle Hmcomp]].
    exists m. split.
    - lia.
    - exact Hmcomp.
  Qed.

  Lemma alloc_completed_from_loop (s : Inf.t) (i : nat) (prefix rem : list nat)
      (snap : Alloc.t) (bases_rev : list nat) :
    Inf.Core.well_configured s ->
    Inf.Ctrl.cu_ctl s = CtlAlloc ->
    Inf.Ctrl.cu_proto s = Inf.Ctrl.PLAlloc (CheckReady, Allocating (i, rem, bases_rev), snap) ->
    Inf.Ctrl.alloc_sizes s = prefix ++ rem ->
    length prefix = i ->
    Inf.alloc_chain_ok (Inf.Ctrl.cu_alloc s) rem ->
    (exists pa1 pa2, Loader.out (Inf.Ctrl.cu_load s) = Some (PPair _ _ pa1 pa2)) ->
    exists n, n <= Inf.alloc_loop_bound (Inf.Ctrl.cu_alloc s) (Inf.Ctrl.alloc_sizes s)
               + Reducer.init_cycle_bound
               + S (Processor.init_cycle_bound) * S (MemClk.write_cap)
               + 2 * Inf.Ctrl.PF.Rp.cycle_bound
                   (Inf.alloc_chain (Inf.Ctrl.cu_alloc s) (Inf.Ctrl.alloc_sizes s)) (Some (0, 0)) + 8
              /\ Inf.Core.completed_reduction s (iter Inf.step n s).
  Proof.
    intros Hwc Hctl Hproto Hsizes Hlen Hchain Hppair.
    destruct (alloc_loop_to_reduce rem s i prefix snap bases_rev Hwc Hctl Hproto Hsizes Hlen Hchain Hppair)
      as [n1 [Hn1 [Hctl1 [Hstay [Hwc1 [Hseed [Hproc1 Hpfb]]]]]]].
    assert (Hn1' : n1 <= Inf.alloc_loop_bound (Inf.Ctrl.cu_alloc s) (Inf.Ctrl.alloc_sizes s) + 1).
    { rewrite Hsizes. apply Nat.le_trans with (Inf.alloc_loop_bound (Inf.Ctrl.cu_alloc s) rem + 1).
      - exact Hn1.
      - pose proof (alloc_loop_bound_append_le (Inf.Ctrl.cu_alloc s) prefix rem). lia. }
    destruct (alloc_loop_completed s n1 Hwc1 Hctl Hctl1 Hseed Hproc1 Hpfb Hn1') as [n [Hn Hcomp]].
    exists n. split.
    - pose proof (Inf.pf_cycle_bound_alloc_chain_mono (Inf.Ctrl.cu_alloc s)
                    (Inf.Ctrl.alloc_sizes s)) as Hmono. lia.
    - exact Hcomp.
  Qed.

  Lemma unit_progress_CtlAlloc_tight (s : Inf.t) :
    Inf.Core.well_configured s ->
    Inf.Ctrl.cu_ctl s = CtlAlloc ->
    Inf.Ctrl.cu_proto s = Inf.Ctrl.PLAlloc (Inf.Ctrl.init_alloc_proto s) ->
    (exists pa1 pa2, Loader.out (Inf.Ctrl.cu_load s) = Some (PPair _ _ pa1 pa2)) ->
    exists n, n <= Inf.alloc_loop_bound (Inf.Ctrl.cu_alloc s) (Inf.Ctrl.alloc_sizes s)
               + Reducer.init_cycle_bound
               + S (Processor.init_cycle_bound) * S (MemClk.write_cap)
               + 2 * Inf.Ctrl.PF.Rp.cycle_bound
                   (Inf.alloc_chain (Inf.Ctrl.cu_alloc s) (Inf.Ctrl.alloc_sizes s)) (Some (0, 0)) + 8
              /\ Inf.Core.completed_reduction s (iter Inf.step n s).
  Proof.
    intros Hwc Hctl Hproto_init Hppair.
    assert (Hwc_orig : Inf.Core.well_configured s). { exact Hwc. }
    unfold Inf.Core.well_configured in Hwc. rewrite Hctl in Hwc. cbn in Hwc.
    destruct Hwc as [_ [_ [_ [_ [_ [_ [_ [_ [Hdisj _]]]]]]]]].
    destruct Hdisj as [Hleft | Hright].
    - destruct Hleft as [_ Hchain].
      unfold Inf.Ctrl.init_alloc_proto in Hproto_init.
      apply (alloc_completed_from_loop s 0 nil (Inf.Ctrl.alloc_sizes s) (Inf.Ctrl.cu_alloc s) nil
               Hwc_orig Hctl Hproto_init).
      + rewrite app_nil_l. reflexivity.
      + cbn. reflexivity.
      + exact Hchain.
      + exact Hppair.
    - destruct Hright as [ast0 [prefix [rem [bases_rev Hright]]]].
      destruct Hright as [Hproto_r [Haux_r [Hphase_r [Hsizes_r Hchain_r]]]].
      destruct ast0 as [[ph rq] snap]. cbn in Haux_r, Hphase_r. subst ph rq.
      unfold Inf.Ctrl.init_alloc_proto in Hproto_init.
      apply (alloc_completed_from_loop s (length prefix) prefix rem snap bases_rev
               Hwc_orig Hctl Hproto_r Hsizes_r).
      + reflexivity.
      + exact Hchain_r.
      + exact Hppair.
  Qed.

  Lemma unit_progress_CtlAlloc_suffix (s : Inf.t) :
    Inf.Core.well_configured s ->
    Inf.Ctrl.cu_ctl s = CtlAlloc ->
    (exists pa1 pa2, Loader.out (Inf.Ctrl.cu_load s) = Some (PPair _ _ pa1 pa2)) ->
    (exists (ast0 : Inf.Ctrl.PA.state) (prefix rem : list nat) (bases_rev : list nat),
        Inf.Ctrl.cu_proto s = Inf.Ctrl.PLAlloc ast0 /\
        Inf.pa_aux ast0 = Allocating (length prefix, rem, bases_rev) /\
        fst (fst ast0) = CheckReady /\
        Inf.Ctrl.alloc_sizes s = prefix ++ rem /\
        Inf.alloc_chain_ok (Inf.Ctrl.cu_alloc s) rem) ->
    exists n, n <= Inf.Core.global_cycle_bound s /\
              Inf.Core.completed_reduction s (iter Inf.step n s).
  Proof.
    intros Hwc Hctl Hppair Hadv.
    assert (Hparts : Inf.Core.parts_reachable s).
    { assert (Hwc_parts : Inf.Core.well_configured s). { exact Hwc. }
      unfold Inf.Core.well_configured in Hwc_parts. rewrite Hctl in Hwc_parts. cbn in Hwc_parts.
      destruct Hwc_parts as [_ Hwc_parts].
      destruct Hwc_parts as [_ Hwc_parts].
      destruct Hwc_parts as [_ Hwc_parts].
      destruct Hwc_parts as [_ Hwc_parts].
      destruct Hwc_parts as [_ Hwc_parts].
      destruct Hwc_parts as [_ Hwc_parts].
      destruct Hwc_parts as [_ Hwc_parts].
      destruct Hwc_parts as [_ Hwc_parts].
      destruct Hwc_parts as [_ Hwc_parts].
      destruct Hwc_parts as [_ Hwc_parts].
      destruct Hwc_parts as [_ Hwc_parts].
      destruct Hwc_parts as [_ Hwc_parts].
      exact Hwc_parts. }
    destruct Hadv as [ast0 Hadv].
    destruct Hadv as [prefix Hadv].
    destruct Hadv as [rem Hadv].
    destruct Hadv as [bases_rev Hadv].
    destruct Hadv as [Hproto Hadv].
    destruct Hadv as [Haux Hadv].
    destruct Hadv as [Hphase Hadv].
    destruct Hadv as [Hsizes Hchain].
    destruct ast0 as [[ph rq] snap]. cbn in Haux, Hphase. subst ph rq.
    destruct (alloc_completed_from_loop s (length prefix) prefix rem snap bases_rev
                Hwc Hctl Hproto Hsizes (eq_refl (length prefix)) Hchain Hppair) as [n [Hn Hcomp]].
    exists n. split.
    - destruct Hparts as [Hreach_alloc [Hreach_stor Hreach_rhs]].
      assert (Hworst_cap : Inf.alloc_worst_bound (Inf.Ctrl.cu_alloc s)
          <= Rhs.max_agents * (Alloc.init_cycle_bound + 4)).
      { unfold Inf.alloc_worst_bound.
        unfold Inf.Core.alloc_worst_bound.
        unfold Inf.Core.Ctrl.PA.Rp.cycle_bound.
        pose proof (Alloc.cycle_bound_reachable_le (Inf.Ctrl.cu_alloc s) Hreach_alloc (Some 0) None) as Hcap.
        apply Nat.mul_le_mono; lia. }
      pose proof (Inf.alloc_loop_bound_alloc_sizes_le_worst s) as Hworst.
      assert (Hpf_cap : Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s) (Some (0, 0)) <= Alloc.init_cycle_bound).
      { unfold Inf.Ctrl.PF.Rp.cycle_bound.
        exact (Alloc.cycle_bound_reachable_le (Inf.Ctrl.cu_alloc s) Hreach_alloc None (Some (0, 0))). }
      pose proof (Inf.pf_cycle_bound_alloc_chain_eq (Inf.Ctrl.cu_alloc s) (Inf.Ctrl.alloc_sizes s)) as Heq_chain.
      unfold Inf.Core.global_cycle_bound.
      lia.
    - exact Hcomp.
  Qed.

  Lemma unit_progress_CtlAlloc (s : Inf.t) :
    Inf.Core.well_configured s ->
    Inf.Ctrl.cu_ctl s = CtlAlloc ->
    (exists pa1 pa2, Loader.out (Inf.Ctrl.cu_load s) = Some (PPair _ _ pa1 pa2)) ->
    exists n, n <= Inf.Core.global_cycle_bound s /\
              Inf.Core.completed_reduction s (iter Inf.step n s).
  Proof.
    intros Hwc Hctl Hppair.
    assert (Hwc_orig : Inf.Core.well_configured s). { exact Hwc. }
    assert (Hparts : Inf.Core.parts_reachable s).
    { assert (Hwc_parts : Inf.Core.well_configured s). { exact Hwc. }
      unfold Inf.Core.well_configured in Hwc_parts. rewrite Hctl in Hwc_parts. cbn in Hwc_parts.
      destruct Hwc_parts as [_ Hwc_parts].
      destruct Hwc_parts as [_ Hwc_parts].
      destruct Hwc_parts as [_ Hwc_parts].
      destruct Hwc_parts as [_ Hwc_parts].
      destruct Hwc_parts as [_ Hwc_parts].
      destruct Hwc_parts as [_ Hwc_parts].
      destruct Hwc_parts as [_ Hwc_parts].
      destruct Hwc_parts as [_ Hwc_parts].
      destruct Hwc_parts as [_ Hwc_parts].
      destruct Hwc_parts as [_ Hwc_parts].
      destruct Hwc_parts as [_ Hwc_parts].
      destruct Hwc_parts as [_ Hwc_parts].
      exact Hwc_parts. }
    unfold Inf.Core.well_configured in Hwc. rewrite Hctl in Hwc. cbn in Hwc.
    destruct Hwc as [_ [_ [_ [_ [_ [_ [_ [_ [Hdisj _]]]]]]]]].
    destruct Hdisj as [Hleft | Hright].
    - destruct Hleft as [Hproto Hchain].
      unfold Inf.Ctrl.init_alloc_proto in Hproto.
      assert (Hsizes0 : Inf.Ctrl.alloc_sizes s = nil ++ Inf.Ctrl.alloc_sizes s)
        by (rewrite app_nil_l; reflexivity).
      destruct (alloc_completed_from_loop s 0 nil (Inf.Ctrl.alloc_sizes s) (Inf.Ctrl.cu_alloc s) nil
                  Hwc_orig Hctl Hproto Hsizes0 (eq_refl 0) Hchain Hppair) as [n [Hn Hcomp]].
      exists n. split.
      + destruct Hparts as [Hreach_alloc [Hreach_stor Hreach_rhs]].
        assert (Hworst_cap : Inf.alloc_worst_bound (Inf.Ctrl.cu_alloc s)
            <= Rhs.max_agents * (Alloc.init_cycle_bound + 4)).
        { unfold Inf.alloc_worst_bound.
          unfold Inf.Core.alloc_worst_bound.
          unfold Inf.Core.Ctrl.PA.Rp.cycle_bound.
          pose proof (Alloc.cycle_bound_reachable_le (Inf.Ctrl.cu_alloc s) Hreach_alloc (Some 0) None) as Hcap.
          apply Nat.mul_le_mono; lia. }
        pose proof (Inf.alloc_loop_bound_alloc_sizes_le_worst s) as Hworst.
        assert (Hpf_cap : Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s) (Some (0, 0)) <= Alloc.init_cycle_bound).
        { unfold Inf.Ctrl.PF.Rp.cycle_bound.
          exact (Alloc.cycle_bound_reachable_le (Inf.Ctrl.cu_alloc s) Hreach_alloc None (Some (0, 0))). }
        pose proof (Inf.pf_cycle_bound_alloc_chain_eq (Inf.Ctrl.cu_alloc s) (Inf.Ctrl.alloc_sizes s)) as Heq_chain.
        unfold Inf.Core.global_cycle_bound.
        lia.
      + exact Hcomp.
    - destruct Hright as [ast0 [prefix [rem [bases_rev Hright]]]].
      destruct Hright as [Hproto_r [Haux_r [Hphase_r [Hsizes_r Hchain_r]]]].
      destruct ast0 as [[ph rq] snap]. cbn in Haux_r, Hphase_r. subst ph rq.
      destruct (alloc_completed_from_loop s (length prefix) prefix rem snap bases_rev
                  Hwc_orig Hctl Hproto_r Hsizes_r (eq_refl (length prefix)) Hchain_r Hppair)
        as [n [Hn Hcomp]].
      exists n. split.
      + destruct Hparts as [Hreach_alloc [Hreach_stor Hreach_rhs]].
        assert (Hworst_cap : Inf.alloc_worst_bound (Inf.Ctrl.cu_alloc s)
            <= Rhs.max_agents * (Alloc.init_cycle_bound + 4)).
        { unfold Inf.alloc_worst_bound.
          unfold Inf.Core.alloc_worst_bound.
          unfold Inf.Core.Ctrl.PA.Rp.cycle_bound.
          pose proof (Alloc.cycle_bound_reachable_le (Inf.Ctrl.cu_alloc s) Hreach_alloc (Some 0) None) as Hcap.
          apply Nat.mul_le_mono; lia. }
        pose proof (Inf.alloc_loop_bound_alloc_sizes_le_worst s) as Hworst.
        assert (Hpf_cap : Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s) (Some (0, 0)) <= Alloc.init_cycle_bound).
        { unfold Inf.Ctrl.PF.Rp.cycle_bound.
          exact (Alloc.cycle_bound_reachable_le (Inf.Ctrl.cu_alloc s) Hreach_alloc None (Some (0, 0))). }
        pose proof (Inf.pf_cycle_bound_alloc_chain_eq (Inf.Ctrl.cu_alloc s) (Inf.Ctrl.alloc_sizes s)) as Heq_chain.
        unfold Inf.Core.global_cycle_bound.
        lia.
      + exact Hcomp.
  Qed.

End MakeAlloc.
