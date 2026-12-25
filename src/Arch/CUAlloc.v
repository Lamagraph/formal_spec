Require Import Stdlib.Arith.PeanoNat.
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
    (ap_mem_cfg : MemCfg) (ApMem : MemSig clk ap_mem_cfg)
    (Stor : ActivePairsStorageSig clk ap_alloc_cfg ApAlloc ap_mem_cfg ApMem)
    (loader_cfg : LoaderParams ctx) (Rd : MemoryReaderSig clk ctx loader_cfg)
    (Loader : LoaderSig clk ctx loader_cfg Rd)
    (reducer_cfg : ReducerParams ctx) (Reducer : ReducerSig clk ctx reducer_cfg)
    (proc_cfg : ProcessorParams ctx) (Wr : MemoryWriterSig clk ctx proc_cfg)
    (Processor : ReductionResultProcessorSig clk ctx proc_cfg Wr
                 ap_alloc_cfg ApAlloc ap_mem_cfg ApMem Stor)
    (Rhs : RhsShapeSig clk ctx)
    (agent_size : AgentSizeSig) (agent_tag : AgentTag agent_size)
    (Inf : Infra.InfraSig clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc
         ap_mem_cfg ApMem Stor loader_cfg Rd Loader reducer_cfg Reducer
         proc_cfg Wr Processor Rhs agent_size agent_tag).
   Module H := CUHelpers.MakeHelpers clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc ap_mem_cfg ApMem Stor loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr Processor Rhs agent_size agent_tag Inf.
   Module R := CUReduce.MakeReduce clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc ap_mem_cfg ApMem Stor loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr Processor Rhs agent_size agent_tag Inf.


   Tactic Notation "wc_reestablish" ident(s1) constr(Hctl) :=
     unfold Inf.Core.well_configured;
     first [ rewrite Hctl | unfold s1; rewrite Hctl ];
     simpl;
     repeat split.

   Tactic Notation "cr_split" :=
     unfold Inf.Core.completed_reduction;
     split.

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
      rewrite (iter_S _ Inf.step (n1 - 1) s).
      rewrite (iter_comm _ Inf.step (n1 - 1) s).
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
      rewrite (iter_S _ Inf.step (n - 1) s).
      rewrite (iter_comm _ Inf.step (n - 1) s).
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
      destruct rq_n1 as [[n1 sizes] | ndone].
      + (* rq_n1 = Allocating (n1, sizes). *)
        destruct sizes as [| sz].
        ++ (* rq_n1 = Allocating (n1, nil): the main case. *)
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
           (* rq_n1 = Allocating (n1, nil) is produced only by Rq.consume in a Done step, *)
           (* so the predecessor phase (step n-2) is Done. Pin it. *)
           destruct (Inf.alloc_traj ast0 A0 (n - 2)) as [ast_n2 A_n2] eqn:Htraj_n2.
           destruct ast_n2 as [[ph_n2 rq_n2] alloc0_n2] eqn:Hast_n2.
           destruct ph_n2.
           +++ (* CheckReady: Rq.step never yields Allocating (n1, nil). Contradiction. *)
               exfalso.
               assert (Haux_eq : Inf.Ctrl.PA.Rq.step rq_n2 = Allocating (n1, nil)).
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
               destruct rq_n2 as [[n2 sizes2] | ndone2].
               --- destruct sizes2 as [| sz2].
                   cbn in Haux_eq. discriminate Haux_eq.
                   cbn in Haux_eq. discriminate Haux_eq.
               --- cbn in Haux_eq. discriminate Haux_eq.
           +++ (* Request: Rq.step never yields Allocating (n1, nil). Contradiction. *)
               exfalso.
               assert (Haux_eq : Inf.Ctrl.PA.Rq.step rq_n2 = Allocating (n1, nil)).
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
               destruct rq_n2 as [[n2 sizes2] | ndone2].
               --- destruct sizes2 as [| sz2].
                   cbn in Haux_eq. discriminate Haux_eq.
                   cbn in Haux_eq. discriminate Haux_eq.
               --- cbn in Haux_eq. discriminate Haux_eq.
           +++ (* Wait: Rq.step never yields Allocating (n1, nil). Contradiction. *)
               exfalso.
               assert (Haux_eq : Inf.Ctrl.PA.Rq.step rq_n2 = Allocating (n1, nil)).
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
               destruct rq_n2 as [[n2 sizes2] | ndone2].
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
                       destruct rq_n3 as [[n3 sizes3] | n3done].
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
                       destruct rq_n3 as [[n3 sizes3] | n3done].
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
           assert (Hrq_n : Inf.pa_aux (fst (Inf.alloc_traj ast0 A0 n)) = Allocating (n1, sz :: sizes)).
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
      destruct rq_n1 as [[n1 sizes] | ndone].
      + destruct sizes as [| sz].
        ++ (* nil: rq_n1 = Allocating (n1, nil) implies ph_n1 = CheckReady. *)
           (* rq_n1 = Allocating (n1, nil) is produced only by Rq.consume in a Done step, *)
           (* so ph_n2 = Done, which implies ph_n1 = CheckReady. Contradiction. *)
           destruct (Inf.alloc_traj ast0 A0 (n - 2)) as [ast_n2 A_n2] eqn:Htraj_n2.
           destruct ast_n2 as [[ph_n2 rq_n2] alloc0_n2] eqn:Hast_n2.
           destruct ph_n2.
           +++ (* CheckReady/Request/Wait: Rq.step never yields Allocating (n1, nil). *)
               exfalso.
               assert (Haux_eq : Inf.Ctrl.PA.Rq.step rq_n2 = Allocating (n1, nil)).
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
               destruct rq_n2 as [[n2 sizes2] | ndone2].
               --- destruct sizes2 as [| sz2].
                   cbn in Haux_eq. discriminate Haux_eq.
                   cbn in Haux_eq. discriminate Haux_eq.
               --- cbn in Haux_eq. discriminate Haux_eq.
           +++ (* Request: same. *)
               exfalso.
               assert (Haux_eq : Inf.Ctrl.PA.Rq.step rq_n2 = Allocating (n1, nil)).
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
               destruct rq_n2 as [[n2 sizes2] | ndone2].
               --- destruct sizes2 as [| sz2].
                   cbn in Haux_eq. discriminate Haux_eq.
                   cbn in Haux_eq. discriminate Haux_eq.
               --- cbn in Haux_eq. discriminate Haux_eq.
           +++ (* Wait: same. *)
               exfalso.
               assert (Haux_eq : Inf.Ctrl.PA.Rq.step rq_n2 = Allocating (n1, nil)).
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
               destruct rq_n2 as [[n2 sizes2] | ndone2].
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
           assert (Hrq_n : Inf.pa_aux (fst (Inf.alloc_traj ast0 A0 n)) = Allocating (n1, sz :: sizes)).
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
      destruct rq_n1 as [[n1 sizes] | ndone].
      + destruct sizes as [| sz].
        ++ (* nil: rq_n1 = Allocating (n1, nil) implies ph_n1 = CheckReady. Contradiction. *)
           destruct (Inf.alloc_traj ast0 A0 (n - 2)) as [ast_n2 A_n2] eqn:Htraj_n2.
           destruct ast_n2 as [[ph_n2 rq_n2] alloc0_n2] eqn:Hast_n2.
           destruct ph_n2.
           +++ exfalso.
               assert (Haux_eq : Inf.Ctrl.PA.Rq.step rq_n2 = Allocating (n1, nil)).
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
               destruct rq_n2 as [[n2 sizes2] | ndone2].
               --- destruct sizes2 as [| sz2].
                   cbn in Haux_eq. discriminate Haux_eq.
                   cbn in Haux_eq. discriminate Haux_eq.
               --- cbn in Haux_eq. discriminate Haux_eq.
           +++ exfalso.
               assert (Haux_eq : Inf.Ctrl.PA.Rq.step rq_n2 = Allocating (n1, nil)).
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
               destruct rq_n2 as [[n2 sizes2] | ndone2].
               --- destruct sizes2 as [| sz2].
                   cbn in Haux_eq. discriminate Haux_eq.
                   cbn in Haux_eq. discriminate Haux_eq.
               --- cbn in Haux_eq. discriminate Haux_eq.
           +++ exfalso.
               assert (Haux_eq : Inf.Ctrl.PA.Rq.step rq_n2 = Allocating (n1, nil)).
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
               destruct rq_n2 as [[n2 sizes2] | ndone2].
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
           assert (Hrq_n : Inf.pa_aux (fst (Inf.alloc_traj ast0 A0 n)) = Allocating (n1, sz :: sizes)).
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
        destruct rq_n1 as [[n1 sizes] | ndone].
        { (* Allocating (n1, sizes). *)
          destruct sizes as [| sz].
          ++ (* nil: rq_n1 = Allocating (n1, nil). Rq.consume gives AllocDone n1. *)
             (* rq_n1 = Allocating (n1, nil) implies ph_n1 = CheckReady. Contradiction. *)
             destruct (Inf.alloc_traj ast0 A0 (n - 2)) as [ast_n2 A_n2] eqn:Htraj_n2.
             destruct ast_n2 as [[ph_n2 rq_n2] alloc0_n2] eqn:Hast_n2.
             destruct ph_n2.
             +++ exfalso.
                 assert (Haux_eq : Inf.Ctrl.PA.Rq.step rq_n2 = Allocating (n1, nil)).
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
                 destruct rq_n2 as [[n2 sizes2] | ndone2].
                 --- destruct sizes2 as [| sz2].
                     cbn in Haux_eq. discriminate Haux_eq.
                     cbn in Haux_eq. discriminate Haux_eq.
                 --- cbn in Haux_eq. discriminate Haux_eq.
             +++ exfalso.
                 assert (Haux_eq : Inf.Ctrl.PA.Rq.step rq_n2 = Allocating (n1, nil)).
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
                 destruct rq_n2 as [[n2 sizes2] | ndone2].
                 --- destruct sizes2 as [| sz2].
                     cbn in Haux_eq. discriminate Haux_eq.
                     cbn in Haux_eq. discriminate Haux_eq.
                 --- cbn in Haux_eq. discriminate Haux_eq.
             +++ exfalso.
                 assert (Haux_eq : Inf.Ctrl.PA.Rq.step rq_n2 = Allocating (n1, nil)).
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
                 destruct rq_n2 as [[n2 sizes2] | ndone2].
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
               | Some s' => Inf.Ctrl.PA.Rq.consume (Allocating (n1, sz :: sizes)) s'
               | None => Allocating (n1, sz :: sizes)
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

  Lemma alloc2_red_proc_stor_invariant_lt (s : Inf.t) (n : nat) :
    Inf.Ctrl.cu_ctl s = CtlAlloc ->
    (forall k, k < n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlAlloc) ->
    Inf.Ctrl.cu_red (iter Inf.step n s) = Inf.Ctrl.cu_red s /\
    Inf.Ctrl.cu_proc (iter Inf.step n s) = Inf.Ctrl.cu_proc s /\
    Inf.Ctrl.cu_stor (iter Inf.step n s) = Inf.Ctrl.cu_stor s.
  Proof.
    intros Hctl Hstay.
    induction n as [| n' IH].
    - cbn. repeat split; reflexivity.
    - (* n = S n'. *)
      assert (Hstay' : forall k, k < n' ->
        Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlAlloc).
      { intros k Hk.
        apply Hstay. lia. }
      pose proof (IH Hstay') as Hrp'.
      destruct Hrp' as [Hred' [Hproc' Hstor']].
      (* Hred' : cu_red (iter step n' s) = cu_red s. *)
      (* Hproc' : cu_proc (iter step n' s) = cu_proc s. *)
      (* Hstor' : cu_stor (iter step n' s) = cu_stor s. *)
      assert (Hctln' : Inf.Ctrl.cu_ctl (iter Inf.step n' s) = CtlAlloc).
      { apply Hstay. lia. }
      pose proof (Inf.step_preserves_red_proc_stor_in_alloc2 (iter Inf.step n' s) Hctln') as Hone.
      destruct Hone as [Hred_one [Hproc_one Hstor_one]].
      (* iter step (S n') s = step (iter step n' s) by iter_S + iter_comm. *)
      assert (Hiter_S : iter Inf.step (S n') s = Inf.step (iter Inf.step n' s)).
      { rewrite (iter_S _ Inf.step n' s).
        rewrite (iter_comm _ Inf.step n' s).
        reflexivity. }
      split.
      + rewrite Hiter_S. rewrite Hred_one. exact Hred'.
      + split.
        * rewrite Hiter_S. rewrite Hproc_one. exact Hproc'.
        * rewrite Hiter_S. rewrite Hstor_one. exact Hstor'.
  Qed.

  Lemma alloc2_not_ready_at_1 (ast0 : Inf.Ctrl.PA.state) (A0 : Alloc.t) (a1 : nat) :
    Inf.pa_aux ast0 = Allocating (1, 1 :: nil) ->
    fst (fst ast0) = CheckReady ->
    Alloc.in_flight_alloc A0 = false ->
    Inf.pa_is_allocdone (fst (Inf.alloc_traj ast0 A0 1)) = false.
  Proof.
    intros Haux Hphase Hq.
    destruct ast0 as [[phase rq_act] alloc0_in].
    cbn in Haux, Hphase.
    subst phase rq_act.
    unfold Inf.pa_is_allocdone.
    cbn.
    repeat (rewrite let_pair_eq).
    cbn.
    cbn.
    reflexivity.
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
      rewrite (iter_S _ Inf.step (n - 1) s).
      rewrite (iter_comm _ Inf.step (n - 1) s).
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

  Lemma traj_alloc_shape2 (ast0 : Inf.Ctrl.PA.state) (A0 : Alloc.t) (n : nat) (a1 : nat) :
    fst (fst ast0) = CheckReady ->
    Inf.pa_aux ast0 = Allocating (1, 1 :: nil) ->
    Alloc.in_flight_alloc A0 = false ->
    Alloc.in_flight_free A0 = false ->
    (forall k, k < n -> Inf.pa_is_allocdone (fst (Inf.alloc_traj ast0 A0 k)) = false) ->
    Inf.pa_is_allocdone (fst (Inf.alloc_traj ast0 A0 n)) = true ->
    snd (Alloc.alloc A0 1) <> Allocator.AOom ->
    exists m, n = m + 3
      /\ snd (Inf.alloc_traj ast0 A0 n) = Alloc.step (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) m A0) None None
      /\ Alloc.alloc_out (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) (m - 1) A0) (Some 1) None <> None
      /\ (forall j, j < m - 1 -> Alloc.alloc_out (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) j A0) (Some 1) None = None).
  Proof.
    set (f := fun s' : Alloc.t => Alloc.step s' (Some 1) None).
    intros Hph0 Haux0 Hqa Hqf Haux_pre Hauxn Hoomb.
    destruct ast0 as [[ph aux] snap].
    cbn in Hph0. cbn in Haux0.
    destruct n as [| n'].
    - (* n = 0: the aux at cycle 0 is the entry aux = Allocating (1, 1 :: nil), not Ready. *)
      cbn in Hauxn.
      rewrite Haux0 in Hauxn.
      cbn in Hauxn.
      discriminate Hauxn.
    - (* n = S n'. Bridge alloc_traj to PQ and apply pprogress. *)
      assert (Hreq : Inf.Ctrl.PA.Rq.req (Allocating (1, 1 :: nil)) = Some 1). { cbn. reflexivity. }
      assert (Hidle : Inf.Ctrl.PA.Rp.in_flight A0 = false).
      { change (Inf.Ctrl.PA.Rp.in_flight A0) with (Alloc.in_flight_alloc A0). exact Hqa. }
      assert (Hstep_idle : Inf.Ctrl.PA.Rp.step A0 None = A0).
      { change (Inf.Ctrl.PA.Rp.step A0 None) with (Alloc.step A0 None None).
        apply (Alloc.idle_preserves_alloc_state A0).
        * exact Hqa.
        * exact Hqf. }
      assert (Hbridge : Inf.alloc_traj (ph, aux, snap) A0 (S n')
                 = Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 n').
      { rewrite Hph0. rewrite Haux0.
        transitivity (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap (Inf.Ctrl.PA.Rp.step A0 None) n').
        - apply (Inf.alloc_traj_from_checkready (Allocating (1, 1 :: nil)) 1 snap A0 n' Hreq Hidle).
        - f_equal. exact Hstep_idle. }
      assert (Hauxn_pq : Inf.pa_is_allocdone (fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 n')) = true).
      { rewrite Hbridge in Hauxn. exact Hauxn. }
      assert (Haux_pre_pq : forall k', k' < n' ->
               Inf.pa_is_allocdone (fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 k')) = false).
      { intros k' Hk'lt.
        assert (Hk'S : S k' < S n'). { lia. }
        specialize (Haux_pre (S k') Hk'S).
        assert (Hbr_k' : Inf.alloc_traj (ph, aux, snap) A0 (S k')
                   = Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 k').
        { rewrite Hph0. rewrite Haux0.
          transitivity (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap (Inf.Ctrl.PA.Rp.step A0 None) k').
          - apply (Inf.alloc_traj_from_checkready (Allocating (1, 1 :: nil)) 1 snap A0 k' Hreq Hidle).
          - f_equal. exact Hstep_idle. }
        rewrite Hbr_k' in Haux_pre.
        cbn in Haux_pre.
        exact Haux_pre. }
      pose proof (Inf.Ctrl.PA.pprogress (Allocating (1, 1 :: nil)) snap A0 1 Hreq Hidle) as Hpp.
      destruct Hpp as [c_done [Hcb [Hdone [Hcpos [Hconn [Hph_c' Hfirst]]]]]].
      assert (Hstep_aux : Inf.Ctrl.PA.Rq.step (Allocating (1, 1 :: nil)) = Allocating (1, 1 :: nil)). { cbn. reflexivity. }
      assert (Haux_cdone : Inf.pa_aux (fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 c_done)) = Allocating (1, 1 :: nil)).
      { apply (Inf.pa_pq_no_done_before_impl_initial_aux (Allocating (1, 1 :: nil)) snap A0 c_done Hstep_aux).
        intros c'' Hc''lt.
        apply Hfirst. exact Hc''lt. }
      (* Before the first Done, the phase is always handshake (Request/Wait). *)
      assert (Hhs_before : forall j, j < c_done ->
               Inf.Ctrl.PA.is_handshake_at (Allocating (1, 1 :: nil)) snap A0 j).
      { intros j Hjlt.
        induction j as [| j' IH].
        - unfold Inf.Ctrl.PA.is_handshake_at.
          cbn. repeat (rewrite let_pair_eq). cbn.
          exact I.
        - assert (Hj'lt : j' < c_done). { lia. }
          assert (HIH : Inf.Ctrl.PA.is_handshake_at (Allocating (1, 1 :: nil)) snap A0 j').
          { apply IH. exact Hj'lt. }
          unfold Inf.Ctrl.PA.is_handshake_at in HIH.
          change (match fst (fst (fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 j'))) with
                 | Request => True
                 | Wait => True
                 | _ => False end) in HIH.
          unfold Inf.Ctrl.PA.is_handshake_at.
          change (match fst (fst (fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 (S j')))) with
                 | Request => True
                 | Wait => True
                 | _ => False end).
          change (match fst (fst (fst (let (st_prev, resp_prev) := Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 j' in
                                       let (st, resp_in) := Inf.Ctrl.PA.pstep st_prev resp_prev in
                                       (st, Inf.Ctrl.PA.Rp.step resp_prev resp_in)))) with
                 | Request => True
                 | Wait => True
                 | _ => False end).
          cbn.
          repeat (rewrite let_pair_eq).
          cbn.
          destruct (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 j') as [st_j' live_j'] eqn:Hdestr_hs.
          destruct st_j' as [[ph_j' aux_j'] snap_j'].
          cbn in HIH.
          destruct ph_j'.
          + exfalso. cbn in HIH. inversion HIH.
          + cbn. repeat (rewrite let_pair_eq). cbn.
            destruct (Inf.Ctrl.PA.Rp.out live_j' (Inf.Ctrl.PA.Rq.req aux_j')) as [resp | ] eqn:Hout_j'.
            * exfalso.
              assert (Hdone_j1 : Inf.Ctrl.PA.is_done_at (Allocating (1, 1 :: nil)) snap A0 (S j')).
              { unfold Inf.Ctrl.PA.is_done_at.
                change (match fst (let (st_prev, resp_prev) := Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 j' in
                                     let (st, resp_in) := Inf.Ctrl.PA.pstep st_prev resp_prev in
                                     (st, Inf.Ctrl.PA.Rp.step resp_prev resp_in)) with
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
            destruct (Inf.Ctrl.PA.Rp.out live_j' (Inf.Ctrl.PA.Rq.req aux_j')) as [resp | ] eqn:Hout_j'.
            * exfalso.
              assert (Hdone_j1 : Inf.Ctrl.PA.is_done_at (Allocating (1, 1 :: nil)) snap A0 (S j')).
              { unfold Inf.Ctrl.PA.is_done_at.
                change (match fst (let (st_prev, resp_prev) := Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 j' in
                                     let (st, resp_in) := Inf.Ctrl.PA.pstep st_prev resp_prev in
                                     (st, Inf.Ctrl.PA.Rp.step resp_prev resp_in)) with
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
            assert (Hdone_j' : Inf.Ctrl.PA.is_done_at (Allocating (1, 1 :: nil)) snap A0 j').
            { unfold Inf.Ctrl.PA.is_done_at.
              rewrite Hdestr_hs. cbn. exact I. }
            apply (Hfirst j'). lia.
            exact Hdone_j'. }
      (* Before the first Done, the PQ allocator threads by f. *)
      assert (Halloc_before : forall j, j < c_done ->
               snd (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 j) = iter f j A0).
      { intros j Hjlt.
        induction j as [| j' IH].
        - cbn. reflexivity.
        - assert (Hj'lt : j' < c_done). { lia. }
          assert (HIH : snd (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 j') = iter f j' A0).
          { apply IH. exact Hj'lt. }
          rewrite (Inf.PA_PQ_S (Allocating (1, 1 :: nil)) snap A0 j').
          cbn.
          repeat (rewrite let_pair_eq).
          cbn.
          (* The phase at j' is handshake (Hhs_before) and the aux is
             [Allocating (1, 1 :: nil)], so the resp_in of the pstep at j' is [Some 1].
             Stated in terms of [PQ j'] so it rewrites the main goal. *)
          assert (Hresp : snd (Inf.Ctrl.PA.pstep (fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 j'))
                                     (snd (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 j')))
                     = Some 1).
          { destruct (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 j') as [st_j' live_j'] eqn:Hdestr.
            destruct st_j' as [ph_aux snap_j'].
            destruct ph_aux as [ph_j' aux_j'].
            (* The phase at j' is handshake (Request or Wait). *)
            assert (Hph_hs : ph_j' = Request \/ ph_j' = Wait).
            { assert (HHs : Inf.Ctrl.PA.is_handshake_at (Allocating (1, 1 :: nil)) snap A0 j').
              { apply (Hhs_before j'). exact Hj'lt. }
              unfold Inf.Ctrl.PA.is_handshake_at in HHs.
              change (match fst (fst (fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 j'))) with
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
            (* The aux at j' is [Allocating (1, 1 :: nil)] (no Done before j'). *)
            assert (Haux : aux_j' = Allocating (1, 1 :: nil)).
            { assert (Haux_pq : snd (fst (fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 j'))) = Allocating (1, 1 :: nil)).
              { apply (Inf.pa_pq_no_done_before_impl_initial_aux (Allocating (1, 1 :: nil)) snap A0 j' Hstep_aux).
                intros c'' Hc''lt. apply Hfirst. lia. }
              assert (Haux_proj : snd (fst (fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 j'))) = aux_j').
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
          unfold Inf.Ctrl.PA.Rp.step.
          rewrite (iter_comm _ f j' A0).
          reflexivity. }
      (* The PQ allocator at c_done = iter f c_done A0 (handshake step). *)
       assert (Halloc_cd : snd (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 c_done) = iter f c_done A0).
       { assert (Hcd_S : c_done = S (c_done - 1)). { lia. }
         rewrite Hcd_S.
         rewrite (Inf.PA_PQ_S (Allocating (1, 1 :: nil)) snap A0 (c_done - 1)).
         cbn.
         repeat (rewrite let_pair_eq).
         cbn.
         (* The resp_in at (c_done - 1) is [Some 1] (handshake + aux [Allocating (1, 1 :: nil)]).
            Stated in terms of [PQ (c_done - 1)] so it rewrites the main goal. *)
         assert (Hresp : snd (Inf.Ctrl.PA.pstep (fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 (c_done - 1)))
                                    (snd (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 (c_done - 1))))
                    = Some 1).
         { destruct (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 (c_done - 1)) as [st_c' live_c'] eqn:Hdestr.
           destruct st_c' as [ph_aux snap_c'].
           destruct ph_aux as [ph_c' aux_c'].
           (* The phase at (c_done - 1) is handshake (Request or Wait). *)
           assert (Hph_hs : ph_c' = Request \/ ph_c' = Wait).
           { assert (HHs : Inf.Ctrl.PA.is_handshake_at (Allocating (1, 1 :: nil)) snap A0 (c_done - 1)).
             { exact Hph_c'. }
             unfold Inf.Ctrl.PA.is_handshake_at in HHs.
             change (match fst (fst (fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 (c_done - 1)))) with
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
           (* The aux at (c_done - 1) is [Allocating (1, 1 :: nil)] (no Done before c_done). *)
           assert (Haux : aux_c' = Allocating (1, 1 :: nil)).
           { assert (Haux_pq : snd (fst (fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 (c_done - 1)))) = Allocating (1, 1 :: nil)).
             { apply (Inf.pa_pq_no_done_before_impl_initial_aux (Allocating (1, 1 :: nil)) snap A0 (c_done - 1) Hstep_aux).
               intros c'' Hc''lt. apply Hfirst. lia. }
             assert (Haux_proj : snd (fst (fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 (c_done - 1)))) = aux_c').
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
         assert (Halloc_c' : snd (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 (c_done - 1)) = iter f (c_done - 1) A0).
         { apply Halloc_before. lia. }
         rewrite Hresp.
         rewrite Halloc_c'.
         unfold Inf.Ctrl.PA.Rp.step.
         rewrite (iter_comm _ f (c_done - 1) A0).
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
          unfold Inf.Ctrl.PA.is_done_at in Hdone.
          assert (Hcd_S : c_done = S (c_done - 1)). { lia. }
          rewrite Hcd_S in Hdone.
          cbn in Hdone.
          cbn in Hdone.
          destruct (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 (c_done - 1)) as [st_c' live_c'] eqn:Hdestr2.
          destruct st_c' as [[ph_c' aux_c'] snap_c'].
          cbn in Hdone.
          cbn in Hdone.
          unfold Inf.Ctrl.PA.pstep in Hdone.
          cbn in Hdone.
          cbn in Hdone.
          (* The phase at (c_done - 1) is handshake (Request or Wait). *)
          assert (Hph_hs : ph_c' = Request \/ ph_c' = Wait).
          { unfold Inf.Ctrl.PA.is_handshake_at in Hph_c'.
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
            destruct (Inf.Ctrl.PA.Rp.out live_c' (Inf.Ctrl.PA.Rq.req aux_c')) as [resp | ] eqn:Hout_destr.
            - cbn in Hdone.
              assert (Hlive_c' : live_c' = iter f (c_done - 1) A0).
              { cbn in Hconn.
                exact Hconn. }
              assert (Haux_c' : aux_c' = Allocating (1, 1 :: nil)).
              { assert (Haux_pq : snd (fst (fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 (c_done - 1)))) = Allocating (1, 1 :: nil)).
                { apply (Inf.pa_pq_no_done_before_impl_initial_aux (Allocating (1, 1 :: nil)) snap A0 (c_done - 1) Hstep_aux).
                  intros c'' Hc''lt. apply Hfirst. lia. }
                assert (Haux_proj : snd (fst (fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 (c_done - 1)))) = aux_c').
                { rewrite Hdestr2. cbn. reflexivity. }
                rewrite Haux_proj in Haux_pq.
                exact Haux_pq. }
              rewrite Hlive_c' in Hout_destr. rewrite Haux_c' in Hout_destr.
              unfold Inf.Ctrl.PA.Rp.out in Hout_destr.
              cbn in Hout_destr.
              rewrite Hcontra in Hout_destr.
              discriminate Hout_destr.
            - cbn in Hdone.
              exact Hdone.
          + rewrite Hph_wait in Hdone.
            cbn in Hdone.
            destruct (Inf.Ctrl.PA.Rp.out live_c' (Inf.Ctrl.PA.Rq.req aux_c')) as [resp | ] eqn:Hout_destr.
            - cbn in Hdone.
              assert (Hlive_c' : live_c' = iter f (c_done - 1) A0).
              { cbn in Hconn.
                exact Hconn. }
              assert (Haux_c' : aux_c' = Allocating (1, 1 :: nil)).
              { assert (Haux_pq : snd (fst (fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 (c_done - 1)))) = Allocating (1, 1 :: nil)).
                { apply (Inf.pa_pq_no_done_before_impl_initial_aux (Allocating (1, 1 :: nil)) snap A0 (c_done - 1) Hstep_aux).
                  intros c'' Hc''lt. apply Hfirst. lia. }
                assert (Haux_proj : snd (fst (fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 (c_done - 1)))) = aux_c').
                { rewrite Hdestr2. cbn. reflexivity. }
                rewrite Haux_proj in Haux_pq.
                exact Haux_pq. }
              rewrite Hlive_c' in Hout_destr. rewrite Haux_c' in Hout_destr.
              unfold Inf.Ctrl.PA.Rp.out in Hout_destr.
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
        (** The aux at c_done + 2 is AllocDone 2: the consume at c_done gives
            Allocating (2, nil), and the CheckReady step at c_done + 1 finalizes
            it to AllocDone 2. *)
        assert (Haux_cd1 : Inf.pa_is_allocdone (fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 (S (S c_done)))) = true).
          { pose proof (Inf.PA_PQ_S (Allocating (1, 1 :: nil)) snap A0 (S c_done)) as Hpq.
            rewrite Hpq.
            cbn.
            unfold Inf.pa_is_allocdone, Inf.pa_aux.
            cbn.
            repeat (rewrite let_pair_eq).
            cbn.
            destruct (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 c_done) as [st_cd live_cd] eqn:Hdestr_cd.
            destruct st_cd as [[ph_cd aux_cd] snap_cd].
            assert (Hph_cd_done : ph_cd = Done).
            { unfold Inf.Ctrl.PA.is_done_at in Hdone.
              rewrite Hdestr_cd in Hdone.
              cbn in Hdone.
              destruct ph_cd.
              + exfalso. cbn in Hdone. inversion Hdone.
              + exfalso. cbn in Hdone. inversion Hdone.
              + exfalso. cbn in Hdone. inversion Hdone.
              + reflexivity. }
            assert (Haux_cd : aux_cd = Allocating (1, 1 :: nil)).
            { cbn in Haux_cdone.
              exact Haux_cdone. }
            rewrite Hph_cd_done, Haux_cd.
            unfold Inf.Ctrl.PA.pstep.
            cbn.
            assert (Hlive_cd : live_cd = iter f c_done A0).
            { cbn in Halloc_cd.
              exact Halloc_cd. }
            assert (Hout_cd : Inf.Ctrl.PA.Rp.out live_cd (Some 1) = Some (AOk a1')).
            { unfold Inf.Ctrl.PA.Rp.out.
              rewrite Hlive_cd.
              exact Hresp_cd. }
            rewrite Hout_cd.
            cbn.
            reflexivity. }
        (* The aux is not AllocDone for all k < c_done + 2 (no Done before
           c_done; at c_done the aux is Allocating (1, 1 :: nil); at c_done + 1
           the aux is Allocating (2, nil); neither is AllocDone). *)
        assert (Haux_pre_cd1 : forall k2, k2 < S (S c_done) ->
                 Inf.pa_is_allocdone (fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 k2)) = false).
        { intros k2 Hk2lt.
          assert (Hk2_split : k2 < c_done \/ k2 = c_done \/ k2 = S c_done). { lia. }
          destruct Hk2_split as [Hk2lt_cd | Hk2rest].
          - (* k2 < c_done: aux = Allocating (1, 1 :: nil) (no Done before c_done). *)
            assert (Haux_k2 : snd (fst (fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 k2))) = Allocating (1, 1 :: nil)).
            { apply (Inf.pa_pq_no_done_before_impl_initial_aux (Allocating (1, 1 :: nil)) snap A0 k2 Hstep_aux).
              intros c'' Hc''lt.
              apply Hfirst.
              lia. }
            unfold Inf.pa_is_allocdone, Inf.pa_aux.
            rewrite Haux_k2.
            cbn.
            reflexivity.
          - (* k2 = c_done \/ k2 = S c_done: split. *)
            destruct Hk2rest as [Hk2eq_cd | Hk2eq_sc].
            + (* k2 = c_done: aux = Allocating (1, 1 :: nil) (Haux_cdone). *)
              subst k2.
              unfold Inf.pa_is_allocdone.
              rewrite Haux_cdone.
              cbn.
              reflexivity.
            + (* k2 = S c_done: aux = Allocating (2, nil) (the consume at c_done). *)
              subst k2.
              unfold Inf.pa_is_allocdone, Inf.pa_aux.
              cbn.
              repeat (rewrite let_pair_eq).
              cbn.
              destruct (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 c_done) as [st_cd live_cd] eqn:Hdestr3c.
              cbn.
              destruct st_cd as [[ph_cd aux_cd] snap_cd].
              cbn.
              assert (Hph_cd_done : ph_cd = Done).
              { unfold Inf.Ctrl.PA.is_done_at in Hdone.
                rewrite Hdestr3c in Hdone.
                cbn in Hdone.
                destruct ph_cd.
                + exfalso. cbn in Hdone. inversion Hdone.
                + exfalso. cbn in Hdone. inversion Hdone.
                + exfalso. cbn in Hdone. inversion Hdone.
                + reflexivity. }
              assert (Haux_cd : aux_cd = Allocating (1, 1 :: nil)).
              { cbn in Haux_cdone.
                exact Haux_cdone. }
              assert (Hlive_cd : live_cd = iter f c_done A0).
              { cbn in Halloc_cd.
                exact Halloc_cd. }
              rewrite Hph_cd_done.
              rewrite Haux_cd.
              unfold Inf.Ctrl.PA.pstep.
              cbn.
              repeat (rewrite let_pair_eq).
              cbn.
              unfold Inf.Ctrl.PA.Rp.out.
              rewrite Hlive_cd.
              rewrite Hresp_cd.
              cbn.
              repeat (rewrite let_pair_eq).
              cbn.
              reflexivity. }
        (* n' is the first cycle where the aux is AllocDone; c_done + 2 is
           such a cycle; so n' = c_done + 2. *)
        assert (Hn'_eq : n' = S (S c_done)).
        { assert (Hn'_ge : S (S c_done) <= n').
          { destruct (classic (S (S c_done) <= n')) as [Hle | Hlt].
            - exact Hle.
            - exfalso.
              assert (Hauxn_notready : Inf.pa_is_allocdone (fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 n')) = false).
              { apply Haux_pre_cd1. lia. }
              rewrite Hauxn_notready in Hauxn_pq.
              discriminate Hauxn_pq. }
          assert (Hn'_le : n' <= S (S c_done)).
          { destruct (classic (n' <= S (S c_done))) as [Hle | Hgt].
            - exact Hle.
            - exfalso.
              assert (Haux_cd1_notready : Inf.pa_is_allocdone (fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 (S (S c_done)))) = false).
              { apply (Haux_pre_pq (S (S c_done))). lia. }
              rewrite Haux_cd1_notready in Haux_cd1.
              discriminate Haux_cd1. }
          lia. }
        (* Set m = c_done. Extract the 4 conjuncts. *)
        exists c_done.
        split.
        rewrite Hn'_eq. lia.
        split.
        (* snd (alloc_traj ast0 A0 n) = Alloc.step (iter f c_done A0) None None. *)
          rewrite Hbridge.
          rewrite Hn'_eq.
          (* The allocator at c_done is quiescent (the response was handled). *)
          assert (Hqa_cd : Alloc.in_flight_alloc (iter f c_done A0) = false).
          { (* The window is open at c_done - 1. *)
            assert (Hm2 : 2 <= c_done).
            { (* c_done = 0 is excluded by Hcpos; c_done = 1 would make the
                 response observable at the quiescent entry A0, contradicting
                 quiescent_no_response. *)
              destruct (classic (2 <= c_done)) as [Hle | Hcontra].
              - exact Hle.
              - exfalso.
                assert (Hc1 : c_done = 1). { lia. }
                subst c_done.
                assert (Hqnr : Alloc.alloc_out A0 (Some 1) None = None).
                { apply (Alloc.quiescent_no_response A0 1). exact Hqa. exact Hqf. }
                cbn in Hresp_c1.
                rewrite Hqnr in Hresp_c1.
                discriminate Hresp_c1. }
            assert (Hfirst_alloc : forall j, j < c_done - 1 ->
                    Alloc.alloc_out (iter f j A0) (Some 1) None = None).
            { intros j Hjlt.
              assert (Hsj_lt : S j < c_done). { lia. }
              assert (Hno_done : ~ Inf.Ctrl.PA.is_done_at (Allocating (1, 1 :: nil)) snap A0 (S j)).
              { apply Hfirst. exact Hsj_lt. }
              assert (Hhs_j : Inf.Ctrl.PA.is_handshake_at (Allocating (1, 1 :: nil)) snap A0 j).
              { apply Hhs_before. lia. }
              assert (Halloc_j : snd (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 j) = iter f j A0).
              { apply Halloc_before. lia. }
              destruct (Alloc.alloc_out (iter f j A0) (Some 1) None) as [r | ] eqn:Hresp.
              * exfalso.
                apply Hno_done.
                assert (Hdone_Sj : Inf.Ctrl.PA.is_done_at (Allocating (1, 1 :: nil)) snap A0 (S j)).
                { unfold Inf.Ctrl.PA.is_done_at.
                  change (match fst (let (st_prev, resp_prev) := Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 j in
                                       let (st, resp_in) := Inf.Ctrl.PA.pstep st_prev resp_prev in
                                       (st, Inf.Ctrl.PA.Rp.step resp_prev resp_in)) with
                         | (Done, _, _) => True
                         | _ => False end).
                  destruct (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 j) as [st_j live_j] eqn:Hdestr_j.
                  cbn.
                  repeat (rewrite let_pair_eq).
                  cbn.
                  destruct st_j as [[ph_j aux_j] snap_j].
                  cbn in Halloc_j.
                  assert (Haux_j : aux_j = Allocating (1, 1 :: nil)).
                  { assert (Haux_pq : snd (fst (fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 j))) = Allocating (1, 1 :: nil)).
                    { apply (Inf.pa_pq_no_done_before_impl_initial_aux (Allocating (1, 1 :: nil)) snap A0 j Hstep_aux).
                      intros c'' Hc''lt. apply Hfirst. lia. }
                    assert (Haux_proj : snd (fst (fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 j))) = aux_j).
                    { rewrite Hdestr_j. cbn. reflexivity. }
                    rewrite Haux_proj in Haux_pq.
                    exact Haux_pq. }
                  destruct ph_j.
                  + exfalso.
                    unfold Inf.Ctrl.PA.is_handshake_at in Hhs_j.
                    rewrite Hdestr_j in Hhs_j.
                    cbn in Hhs_j.
                    inversion Hhs_j.
                  + cbn.
                    assert (Hreq_j : Inf.Ctrl.PA.Rq.req aux_j = Some 1).
                    { rewrite Haux_j. cbn. reflexivity. }
                    rewrite Hreq_j.
                    unfold Inf.Ctrl.PA.Rp.out.
                    rewrite Halloc_j.
                    rewrite Hresp.
                    cbn.
                    exact I.
                  + cbn.
                    assert (Hreq_j : Inf.Ctrl.PA.Rq.req aux_j = Some 1).
                    { rewrite Haux_j. cbn. reflexivity. }
                    rewrite Hreq_j.
                    unfold Inf.Ctrl.PA.Rp.out.
                    rewrite Halloc_j.
                    rewrite Hresp.
                    cbn.
                    exact I.
                  + exfalso.
                    unfold Inf.Ctrl.PA.is_handshake_at in Hhs_j.
                    rewrite Hdestr_j in Hhs_j.
                    cbn in Hhs_j.
                    inversion Hhs_j. }
                exact Hdone_Sj.
              * reflexivity. }
            assert (Hinflight_c1 : Alloc.in_flight_alloc (iter f (c_done - 1) A0) = true).
            { exact (Inf.in_flight_open_until_handling A0 c_done Hqa Hm2 Hresp_c1_some Hfirst_alloc). }
            pose proof (proj2 (proj2 (Alloc.in_flight_alloc_consistent)
                       (iter f (c_done - 1) A0) (Some 1) None)) as Hcons3.
            assert (Hcd_S : c_done = S (c_done - 1)). { lia. }
            rewrite Hcd_S.
            rewrite (iter_S Alloc.t f (c_done - 1) A0).
            assert (Hout_some : Alloc.alloc_out (iter f (c_done - 1) A0) (Some 1) None <> None).
            { exact Hresp_c1_some. }
            (* Bridge iter f (c_done - 1) (f A0) to f (iter f (c_done - 1) A0)
               to match the clearing clause of in_flight_alloc_consistent. *)
            rewrite (iter_comm Alloc.t f (c_done - 1) A0).
            cbn.
            apply Hcons3.
            - exact Hinflight_c1.
            - exact Hout_some. }
          assert (Hqf_cd : Alloc.in_flight_free (iter f c_done A0) = false).
          { (* The free port is idle throughout (no free requests are issued). *)
            assert (Hqf_iter : forall kq, Alloc.in_flight_free (iter f kq A0) = false).
            { intros kq.
              induction kq as [| kq' IHkq'].
              + exact Hqf.
              + rewrite (iter_S Alloc.t f kq' A0).
                rewrite (iter_comm Alloc.t f kq' A0).
                cbn.
                apply (Alloc.idle_free_preserves_quiescence (iter f kq' A0) (Some 1)).
                exact IHkq'. }
            exact (Hqf_iter c_done). }
          assert (Hidle_cd : Alloc.step (iter f c_done A0) None None = iter f c_done A0).
          { apply (Alloc.idle_preserves_alloc_state (iter f c_done A0)).
            - exact Hqa_cd.
            - exact Hqf_cd. }
          (* The allocator at S (S c_done) is iter f c_done A0 (idle steps preserve). *)
          assert (Hlhs : snd (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 (S (S c_done))) = iter f c_done A0).
          { rewrite (Inf.PA_PQ_S (Allocating (1, 1 :: nil)) snap A0 (S c_done)).
            cbn.
            repeat (rewrite let_pair_eq).
            cbn.
            (* The cbn above already expanded the recursive PQ ... (S c_done)
               down to PQ ... c_done, so no second PA_PQ_S rewrite is needed. *)
            rewrite Halloc_cd.
            (* The response at c_done is None (Done phase). *)
            assert (Hresp_none_cd : snd (Inf.Ctrl.PA.pstep (fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 c_done)) (iter f c_done A0)) = None).
            { unfold Inf.Ctrl.PA.pstep.
              destruct (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 c_done) as [st_cd live_cd] eqn:Hdestr4.
              destruct st_cd as [[ph_cd aux_cd] snap_cd].
              unfold Inf.Ctrl.PA.is_done_at in Hdone.
              change (match fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 c_done) with
                     | (Done, _, _) => True
                     | _ => False end) in Hdone.
              rewrite Hdestr4 in Hdone.
              cbn in Hdone.
              destruct ph_cd.
              + exfalso. cbn in Hdone. inversion Hdone.
              + exfalso. cbn in Hdone. inversion Hdone.
              + exfalso. cbn in Hdone. inversion Hdone.
              + cbn.
                destruct (Inf.Ctrl.PA.Rp.out (iter f c_done A0) (Inf.Ctrl.PA.Rq.req aux_cd)) as [resp | ].
                * cbn. reflexivity.
                * cbn. reflexivity. }
            rewrite Hresp_none_cd.
            cbn.
            (* The response at S c_done is None (CheckReady phase). *)
            assert (Hresp_none_sc : snd (Inf.Ctrl.PA.pstep (fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 (S c_done))) (snd (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 (S c_done)))) = None).
            { (* The phase at S c_done is CheckReady (the Done->CheckReady transition). *)
              unfold Inf.Ctrl.PA.pstep.
              destruct (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 (S c_done)) as [st_sc live_sc] eqn:Hdestr_sc3.
              destruct st_sc as [[ph_sc aux_sc] snap_sc].
              assert (Hph_sc_cr : ph_sc = CheckReady).
              { rewrite (Inf.PA_PQ_S (Allocating (1, 1 :: nil)) snap A0 c_done) in Hdestr_sc3.
                cbn in Hdestr_sc3.
                repeat (rewrite let_pair_eq in Hdestr_sc3).
                cbn in Hdestr_sc3.
                destruct (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 c_done) as [st_cd live_cd] eqn:Hdestr3d.
                destruct st_cd as [[ph_cd aux_cd] snap_cd].
                assert (Hph_cd_done : ph_cd = Done).
                { unfold Inf.Ctrl.PA.is_done_at in Hdone.
                  rewrite Hdestr3d in Hdone.
                  cbn in Hdone.
                  destruct ph_cd.
                  + exfalso. cbn in Hdone. inversion Hdone.
                  + exfalso. cbn in Hdone. inversion Hdone.
                  + exfalso. cbn in Hdone. inversion Hdone.
                  + reflexivity. }
                (* Extract ph_sc = phase of (pstep (ph_cd, aux_cd, snap_cd) live_cd)
                   from the pair equality Hdestr_sc3 via two f_equal projections. *)
                pose proof (f_equal (fun x => fst (fst x)) Hdestr_sc3) as Htmp.
                cbn in Htmp.
                pose proof (f_equal fst Htmp) as Hph_eq.
                cbn in Hph_eq.
                symmetry in Hph_eq.
                rewrite Hph_eq.
                rewrite Hph_cd_done.
                cbn.
                destruct (Inf.Ctrl.PA.Rp.out live_cd (Inf.Ctrl.PA.Rq.req aux_cd)) as [resp | ].
                + cbn. reflexivity.
                + cbn. reflexivity. }
              rewrite Hph_sc_cr.
              cbn.
              repeat (rewrite let_pair_eq).
              cbn.
              reflexivity. }
            (* The response of the second pstep is None (Done->CheckReady->CheckReady). *)
            unfold Inf.Ctrl.PA.pstep.
            destruct (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 c_done) as [st_cd live_cd] eqn:Hdestr_cd2.
            destruct st_cd as [[ph_cd aux_cd] snap_cd].
            unfold Inf.Ctrl.PA.is_done_at in Hdone.
            rewrite Hdestr_cd2 in Hdone.
            cbn in Hdone.
            destruct ph_cd.
            + exfalso. cbn in Hdone. inversion Hdone.
            + exfalso. cbn in Hdone. inversion Hdone.
            + exfalso. cbn in Hdone. inversion Hdone.
            + cbn.
              repeat (rewrite let_pair_eq).
              cbn.
              destruct (Inf.Ctrl.PA.Rp.out (iter f c_done A0) (Inf.Ctrl.PA.Rq.req aux_cd)) as [resp | ].
              * cbn.
                unfold Inf.Ctrl.PA.Rp.step.
                transitivity (Alloc.step (iter f c_done A0) None None).
                - f_equal. exact Hidle_cd.
                - exact Hidle_cd.
              * cbn.
                unfold Inf.Ctrl.PA.Rp.step.
                transitivity (Alloc.step (iter f c_done A0) None None).
                - f_equal. exact Hidle_cd.
                - exact Hidle_cd. }
          assert (Hrhs : Alloc.step (iter f c_done A0) None None = iter f c_done A0).
          { exact Hidle_cd. }
          rewrite Hlhs.
          rewrite Hrhs.
          reflexivity.
        split.
        (* alloc_out (iter f (c_done - 1) A0) (Some 1) None <> None. *)
          exact Hresp_c1_some.
        (* forall j < c_done - 1, alloc_out (iter f j A0) (Some 1) None = None. *)
          intros j Hjlt.
          assert (Hsj_lt : S j < c_done). { lia. }
          assert (Hno_done : ~ Inf.Ctrl.PA.is_done_at (Allocating (1, 1 :: nil)) snap A0 (S j)).
          { apply Hfirst. exact Hsj_lt. }
          assert (Hhs_j : Inf.Ctrl.PA.is_handshake_at (Allocating (1, 1 :: nil)) snap A0 j).
          { apply Hhs_before. lia. }
          assert (Halloc_j : snd (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 j) = iter f j A0).
          { apply Halloc_before. lia. }
          destruct (Alloc.alloc_out (iter f j A0) (Some 1) None) as [r | ] eqn:Hresp.
          * (* Response at cycle j => Done phase at cycle S j: contradicts Hno_done. *)
            exfalso.
            apply Hno_done.
            assert (Hdone_Sj : Inf.Ctrl.PA.is_done_at (Allocating (1, 1 :: nil)) snap A0 (S j)).
            {
              unfold Inf.Ctrl.PA.is_done_at.
              change (match fst (let (st_prev, resp_prev) := Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 j in
                                   let (st, resp_in) := Inf.Ctrl.PA.pstep st_prev resp_prev in
                                   (st, Inf.Ctrl.PA.Rp.step resp_prev resp_in)) with
                      | (Done, _, _) => True
                      | _ => False end).
              destruct (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 j) as [st_j live_j] eqn:Hdestr_j.
              cbn.
              repeat (rewrite let_pair_eq).
              cbn.
              destruct st_j as [[ph_j aux_j] snap_j].
              cbn in Halloc_j.
              assert (Haux_j : aux_j = Allocating (1, 1 :: nil)).
              { assert (Haux_pq : snd (fst (fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 j))) = Allocating (1, 1 :: nil)).
                { apply (Inf.pa_pq_no_done_before_impl_initial_aux (Allocating (1, 1 :: nil)) snap A0 j Hstep_aux).
                  intros c'' Hc''lt. apply Hfirst. lia. }
                assert (Haux_proj : snd (fst (fst (Inf.Ctrl.PA.PQ (Allocating (1, 1 :: nil)) snap A0 j))) = aux_j).
                { rewrite Hdestr_j. cbn. reflexivity. }
                rewrite Haux_proj in Haux_pq.
                exact Haux_pq. }
              destruct ph_j.
              + (* CheckReady: contradicts Hhs_j. *)
                exfalso.
                unfold Inf.Ctrl.PA.is_handshake_at in Hhs_j.
                rewrite Hdestr_j in Hhs_j.
                cbn in Hhs_j.
                inversion Hhs_j.
              + (* Request: out = Some r => phase' = Done. *)
                cbn.
                assert (Hreq_j : Inf.Ctrl.PA.Rq.req aux_j = Some 1).
                { rewrite Haux_j. cbn. reflexivity. }
                rewrite Hreq_j.
                unfold Inf.Ctrl.PA.Rp.out.
                rewrite Halloc_j.
                rewrite Hresp.
                cbn.
                exact I.
              + (* Wait: same. *)
                cbn.
                assert (Hreq_j : Inf.Ctrl.PA.Rq.req aux_j = Some 1).
                { rewrite Haux_j. cbn. reflexivity. }
                rewrite Hreq_j.
                unfold Inf.Ctrl.PA.Rp.out.
                rewrite Halloc_j.
                rewrite Hresp.
                cbn.
                exact I.
              + (* Done: contradicts Hhs_j. *)
                exfalso.
                unfold Inf.Ctrl.PA.is_handshake_at in Hhs_j.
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

  Lemma alloc2_endpoint_alloc_state (s : Inf.t) (n : nat) (ast0 : Inf.Ctrl.PA.state) (a1 : nat) :
    Inf.Core.well_configured s ->
    Inf.Ctrl.cu_ctl s = CtlAlloc ->
    Inf.Ctrl.cu_proto s = Inf.Ctrl.PLAlloc ast0 ->
    Inf.pa_aux ast0 = Allocating (1, 1 :: nil) ->
    fst (fst ast0) = CheckReady ->
    (forall k, k < n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlAlloc) ->
    Inf.Ctrl.cu_ctl (iter Inf.step n s) = CtlReduce ->
    Inf.Ctrl.cu_alloc (iter Inf.step n s) = fst (Alloc.alloc (Inf.Ctrl.cu_alloc s) 1).
  Proof.
    intros Hwc Hctl Hproto Haux0 Hphase Hstay Hctln.
    set (A0 := Inf.Ctrl.cu_alloc s).
    set (A1 := fst (Alloc.alloc A0 1)).
    set (f := fun s' => Alloc.step s' (Some 1) None).
    unfold Inf.Core.well_configured in Hwc.
    rewrite Hctl in Hwc.
    cbn in Hwc.
    destruct Hwc as [Hidle Hrest].
    destruct Hrest as [Hidle2 Hrest2].
    destruct Hrest2 as [Hidle_free Ha1ok Hbusy Hpd Hdone Hpf1 Hpf2 _].
    pose proof (alloc2_exit_alloc_eq_traj s ast0 n Hctl Hproto Hstay Hctln) as Hexit_traj.
    rewrite Hexit_traj.
    change (Inf.Ctrl.cu_alloc s) with A0.
    change (fst (Alloc.alloc A0 1)) with A1.
    (* n > 0 *)
    assert (Hnnz : n <> 0).
    { intro Hnz. subst n. cbn in Hctln. rewrite Hctl in Hctln. discriminate Hctln. }
    (* The endpoint is ready *)
    pose proof (alloc2_ready_at_transition s ast0 n Hctl Hproto Hstay Hctln Hnnz) as Hready_raw.
    change (Inf.Ctrl.cu_alloc s) with A0 in Hready_raw.
    rename Hready_raw into Hready.
    (* Generalized link: ctl_alloc2_done at step k' = pa_is_allocdone at step S k' *)
    assert (Hlink_gen : forall k', k' < n ->
      Inf.Ctrl.ctl_alloc_done (Inf.Ctrl.cu_drive (iter Inf.step k' s)) =
      Inf.pa_is_allocdone (fst (Inf.alloc_traj ast0 A0 (S k')))).
    {
      intros k' Hk'lt.
      assert (Hstay_k' : forall kk, kk <= k' -> Inf.Ctrl.cu_ctl (iter Inf.step kk s) = CtlAlloc).
      { intros kk Hkk. apply Hstay. lia. }
      pose proof (Inf.Core.joint_wiring_alloc s ast0 k' Hctl Hproto Hstay_k') as Hbr.
      repeat (rewrite let_pair_eq in Hbr).
      destruct Hbr as [Hproto_k' Halloc_k'].
      change (Inf.Core.cu_sig s k') with (iter Inf.step k' s) in Hproto_k'.
      change (Inf.Core.cu_sig s k') with (iter Inf.step k' s) in Halloc_k'.
      change (Inf.Ctrl.cu_alloc s) with A0 in Hproto_k'.
      change (Inf.Ctrl.cu_alloc s) with A0 in Halloc_k'.
      assert (Hproto_drive : Inf.Ctrl.cu_proto (Inf.Ctrl.cu_drive (iter Inf.step k' s)) =
                 Inf.Ctrl.PLAlloc (fst (Inf.alloc_traj ast0 A0 (S k')))).
      { unfold Inf.Ctrl.cu_drive.
        cbn.
        rewrite (Hstay k' Hk'lt).
        rewrite Hproto_k'.
        cbn.
        repeat (rewrite let_pair_eq).
        rewrite Halloc_k'.
        cbn.
        repeat (rewrite let_pair_eq).
        f_equal. }
      unfold Inf.Ctrl.ctl_alloc_done, Inf.Ctrl.alloc_aux.
      rewrite Hproto_drive.
      cbn.
      unfold Inf.pa_is_allocdone, Inf.pa_aux.
      cbn.
      reflexivity.
    }
    (* Not ready before n *)
    assert (Hnotready : forall k, k < n -> Inf.pa_is_allocdone (fst (Inf.alloc_traj ast0 A0 k)) = false).
    {
      intros k Hklt.
      induction k as [| k' IH].
      - (* k = 0: the aux is Allocating (1, 1 :: nil) at step 0 (progress 1 < 2). *)
        assert (Hbase : Inf.alloc_traj ast0 A0 0 = (ast0, A0)).
        { reflexivity. }
        rewrite Hbase.
        cbn.
        simpl in Haux0.
        unfold Inf.pa_is_allocdone.
        rewrite Haux0.
        cbn.
        reflexivity.
      - (* k = S k': the controller is in CtlAlloc at step S k',
             so the transition to CtlReduce did NOT happen at step S k'. *)
        assert (Hk'lt : k' < n). { lia. }
        assert (Hctl_Sk' : Inf.Ctrl.cu_ctl (iter Inf.step (S k') s) = CtlAlloc).
        { exact (Hstay (S k') Hklt). }
        assert (Hph : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive (iter Inf.step k' s)) = CtlAlloc).
        { rewrite (Inf.cu_drive_preserves_ctl (iter Inf.step k' s)).
          exact (Hstay k' Hk'lt). }
        rewrite (iter_S _ Inf.step k' s) in Hctl_Sk'.
        rewrite (iter_comm _ Inf.step k' s) in Hctl_Sk'.
        rewrite (Inf.step_alloc_eval (iter Inf.step k' s) Hph) in Hctl_Sk'.
        destruct (Inf.Ctrl.ctl_alloc_done (Inf.Ctrl.cu_drive (iter Inf.step k' s))) eqn:Hdone.
        + exfalso.
          cbn in Hctl_Sk'.
          discriminate Hctl_Sk'.
        + rewrite (Hlink_gen k' Hk'lt) in Hdone.
          cbn in Hdone.
          exact Hdone.
    }
    (* Apply traj_alloc_shape2 *)
    change (Inf.Ctrl.cu_alloc s) with A0 in Hidle.
    change (Inf.Ctrl.cu_alloc s) with A0 in Hidle_free.
    change (Inf.Ctrl.cu_alloc s) with A0 in Ha1ok.
    pose proof (proj1 (proj2 (proj2 Ha1ok))) as Hoomb.
    pose proof (traj_alloc_shape2 ast0 A0 n a1
      Hphase Haux0 Hidle Hidle_free Hnotready Hready Hoomb) as Hshape.
    destruct Hshape as [m [Hnm [Hshape_alloc [Hresp Hfirst]]]].
    rewrite Hshape_alloc.
    (* The response is not observable at the quiescent entry A0 (cycle 0). *)
    assert (Hnoobs0 : Alloc.alloc_out A0 (Some 1) None = None).
    { exact (Alloc.quiescent_no_response A0 1 Hidle Hidle_free). }
    (* m >= 2 (the response is not observable at the quiescent entry A0). *)
    assert (Hm2 : 2 <= m).
    {
      destruct (classic (m - 1 = 0)) as [Hm1_0 | Hm1_ne0].
      - exfalso.
        rewrite Hm1_0 in Hresp.
        cbn in Hresp.
        apply Hresp.
        exact Hnoobs0.
      - lia.
    }
    (* iter f m A0 = step (iter f (m-1) A0) (Some 1) None. *)
    assert (Hiter_m :
             iter f m A0
             = Alloc.step (iter f (m - 1) A0) (Some 1) None).
    {
      assert (HmS : m = S (m - 1)). { lia. }
      rewrite HmS.
      assert (Hsub : S (m - 1) - 1 = m - 1). { lia. }
      rewrite Hsub.
      rewrite (iter_S Alloc.t f (m - 1) A0).
      rewrite (iter_comm Alloc.t f (m - 1) A0).
      reflexivity.
    }
    (* The window is open at m-1. *)
    assert (Hinflight_m1 : Alloc.in_flight_alloc (iter f (m - 1) A0) = true).
    { exact (Inf.in_flight_open_until_handling A0 m Hidle Hm2 Hresp Hfirst). }
    (* The window clears on the step m-1 -> m. *)
    assert (Hqa_m : Alloc.in_flight_alloc (iter f m A0) = false).
    {
      pose proof (proj2 (proj2 (Alloc.in_flight_alloc_consistent)
                 (iter f (m - 1) A0) (Some 1) None)) as Hcons3.
      rewrite Hiter_m.
      apply Hcons3.
      - exact Hinflight_m1.
      - exact Hresp.
    }
    (* The free port is idle throughout the f-trajectory. *)
    assert (Hqf_all : forall j, Alloc.in_flight_free (iter f j A0) = false).
    {
      intros j.
      induction j as [| j' IH].
      - cbn. exact Hidle_free.
      - cbn.
        rewrite (iter_comm Alloc.t f j' A0).
        exact (Alloc.idle_free_preserves_quiescence (iter f j' A0) (Some 1) IH).
    }
    assert (Hqf_m : Alloc.in_flight_free (iter f m A0) = false).
    { exact (Hqf_all m). }
    (* corr_alloc pins the handling state to A1. *)
    pose proof (Alloc.corr_alloc A0 1) as Hcorr.
    destruct Hcorr as [k [Hkcb [r' [Hout_k [Hr_eq Hstate_k]]]]].
    (* The response is first observable at m-1, so k >= m-1. *)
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
      assert (Hm1_A1 : iter f (m - 1) A0 = A1).
      { rewrite Hk_m1 in Hstate_k. exact Hstate_k. }
      assert (Hif_A1 : Alloc.in_flight_alloc A1 = true).
      { rewrite Hm1_A1 in Hinflight_m1. exact Hinflight_m1. }
      assert (Hq_A1 : Alloc.in_flight_alloc A1 = false).
      { exact (proj1 (Alloc.alloc_result_quiescent A0 1)). }
      rewrite Hq_A1 in Hif_A1.
      discriminate Hif_A1.
    }
    assert (Hk_ge_m : S (m - 1) <= k).
    { lia. }
    (* The allocator state is stable from the post-handling cycle onward. *)
    pose proof (Alloc.alloc_state_stable_after_handling A0 1 (m - 1) k Hk_ge_m) as Hstable2.
    destruct (Alloc.alloc_out (iter f (m - 1) A0) (Some 1) None) as [r | ] eqn:Hdestr.
    - (* Some r: the response is observable at m-1. *)
      change (Alloc.alloc_out (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) (m - 1) A0) (Some 1) None)
        with (Alloc.alloc_out (iter f (m - 1) A0) (Some 1) None) in Hstable2.
      rewrite Hdestr in Hstable2.
      simpl in Hstable2.
      (* Hstable2 : iter (fun s' => ...) k A0 = iter (fun s' => ...) (m-1) (f A0)
           (simpl iota-reduced the S (m-1) in the RHS). Rewrite the RHS to
           iter (fun s' => ...) m A0 via iter_comm + Hiter_m_l. *)
      assert (Hiter_m_l :
               iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) m A0
               = Alloc.step
                   (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) (m - 1) A0)
                   (Some 1) None).
      {
        assert (HmS : m = S (m - 1)). { lia. }
        rewrite HmS.
        assert (Hsub : S (m - 1) - 1 = m - 1). { lia. }
        rewrite Hsub.
        rewrite (iter_S Alloc.t
                   (fun s' : Alloc.t => Alloc.step s' (Some 1) None) (m - 1) A0).
        rewrite (iter_comm Alloc.t
                   (fun s' : Alloc.t => Alloc.step s' (Some 1) None) (m - 1) A0).
        reflexivity.
      }
      rewrite (iter_comm Alloc.t
                 (fun s' : Alloc.t => Alloc.step s' (Some 1) None) (m - 1) A0)
        in Hstable2.
      rewrite <- Hiter_m_l in Hstable2.
      rewrite Hstable2 in Hstate_k.
      (* The final None-step collapses (G1): iter f m A0 is quiescent. *)
      pose proof (Alloc.idle_preserves_alloc_state
                 (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) m A0)
                 Hqa_m Hqf_m) as Hg1.
      rewrite Hg1.
      exact Hstate_k.
    - (* None: contradicts Hresp. *)
      exfalso. apply Hresp. exact Hdestr.
  Qed.

  Lemma alloc1_red_proc_stor_invariant_lt (s : Inf.t) (n : nat) :
    Inf.Ctrl.cu_ctl s = CtlAlloc ->
    (forall k, k < n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlAlloc) ->
    Inf.Ctrl.cu_red (iter Inf.step n s) = Inf.Ctrl.cu_red s /\
    Inf.Ctrl.cu_proc (iter Inf.step n s) = Inf.Ctrl.cu_proc s /\
    Inf.Ctrl.cu_stor (iter Inf.step n s) = Inf.Ctrl.cu_stor s.
  Proof.
    intros Hctl Hstay.
    induction n as [| n' IH].
    - cbn. repeat split; reflexivity.
    - (* n = S n'. *)
      assert (Hstay' : forall k, k < n' ->
        Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlAlloc).
      { intros k Hk.
        apply Hstay. lia. }
      pose proof (IH Hstay') as Hrp'.
      destruct Hrp' as [Hred' [Hproc' Hstor']].
      (* Hred' : cu_red (iter step n' s) = cu_red s. *)
      (* Hproc' : cu_proc (iter step n' s) = cu_proc s. *)
      (* Hstor' : cu_stor (iter step n' s) = cu_stor s. *)
      assert (Hctln' : Inf.Ctrl.cu_ctl (iter Inf.step n' s) = CtlAlloc).
      { apply Hstay. lia. }
      pose proof (Inf.step_preserves_red_proc_stor_in_alloc1 (iter Inf.step n' s) Hctln') as Hone.
      destruct Hone as [Hred_one [Hproc_one Hstor_one]].
      (* iter step (S n') s = step (iter step n' s) by iter_S + iter_comm. *)
      assert (Hiter_S : iter Inf.step (S n') s = Inf.step (iter Inf.step n' s)).
      { rewrite (iter_S _ Inf.step n' s).
        rewrite (iter_comm _ Inf.step n' s).
        reflexivity. }
      split.
      + rewrite Hiter_S. rewrite Hred_one. exact Hred'.
      + split.
        * rewrite Hiter_S. rewrite Hproc_one. exact Hproc'.
        * rewrite Hiter_S. rewrite Hstor_one. exact Hstor'.
  Qed.

  Lemma unit_progress_CtlAlloc_suffix (s : Inf.t) :
    Inf.Core.well_configured s ->
    Inf.Ctrl.cu_ctl s = CtlAlloc ->
    (exists (ast0 : Inf.Ctrl.PA.state),
       Inf.Ctrl.cu_proto s = Inf.Ctrl.PLAlloc ast0 /\
       Inf.pa_aux ast0 = Allocating (1, 1 :: nil) /\
       fst (fst ast0) = CheckReady) ->
    exists n, n <= Inf.Core.global_cycle_bound s /\
              Inf.Core.completed_reduction s (iter Inf.step n s).
  Proof.
    intros Hwc Hctl Hadv.
    (* Keep a copy of Hwc for alloc2_progress. *)
    assert (Hwc_orig : Inf.Core.well_configured s).
    { exact Hwc. }
    (* Extract the conjuncts from Inf.Core.well_configured (CtlAlloc case: 11 conjuncts). *)
    unfold Inf.Core.well_configured in Hwc.
    rewrite Hctl in Hwc.
    cbn in Hwc.
    destruct Hwc as [Hpa [Hpa2 [Hpf [Hbusy [Hproc [Ha1ok [Ha2ok_imp [Hdone [Hpf2 [Hpf2_2 Hproto_disj]]]]]]]]]].
    (* Extract the advanced state facts from the 4th premise. *)
    destruct Hadv as [s0 Hadv_rest].
    destruct Hadv_rest as [Hproto Haux].
    destruct Haux as [Haux_eq Hphase].
    (* Hproto : cu_proto s = PLAlloc s0. *)
    (* Haux_eq : pa_aux s0 = Allocating (1, 1 :: nil). *)
    (* Hphase : fst (fst s0) = CheckReady. *)
    (* alloc2_progress: CtlAlloc -> CtlReduce (with bound + stay + first-ready). *)
    pose proof (Inf.alloc2_progress s s0 1 Hwc_orig Hctl Hproto Haux_eq Hphase) as Hp.
    destruct Hp as [n Hrest_p].
    destruct Hrest_p as [Hn Hrest_p2].
    destruct Hrest_p2 as [Hctl1 Hrest_p3].
    destruct Hrest_p3 as [Hstay Hfirst_ready].
    (* s1 = iter step n s is the CtlReduce entry. *)
    set (s1 := iter Inf.step n s).
    assert (Hctl_s1 : Inf.Ctrl.cu_ctl s1 = CtlReduce).
    { exact Hctl1. }
    (* n > 0 (the machine transitions to CtlReduce at step n). *)
    assert (Hnnz : n <> 0).
    { intro Hnz. subst n. cbn in Hctl1. rewrite Hctl in Hctl1. discriminate Hctl1. }
    (* Carry-through: cu_red/cu_proc/cu_stor preserved during CtlAlloc. *)
    pose proof (alloc2_red_proc_stor_invariant_lt s n Hctl Hstay) as Hrp.
    destruct Hrp as [Hred_s1 [Hproc_s1 Hstor_s1]].
    (* Carry-through: Inf.Core.well_configured s1 (at the CtlReduce entry, 7 conjuncts). *)
    assert (Hwc_s1 : Inf.Core.well_configured s1).
    {
      unfold Inf.Core.well_configured.
      rewrite Hctl_s1.
      simpl.
      repeat split.
      - (* Reducer.busy (cu_red s1) = true. *)
        change (Inf.Ctrl.cu_red s1) with (Inf.Ctrl.cu_red (iter Inf.step n s)).
        rewrite Hred_s1. exact Hbusy.
      - (* Reducer.done (cu_red s1) = false. *)
        change (Inf.Ctrl.cu_red s1) with (Inf.Ctrl.cu_red (iter Inf.step n s)).
        rewrite Hred_s1. exact Hdone.
      - (* Processor.done (cu_proc s1) = false. *)
        change (Inf.Ctrl.cu_proc s1) with (Inf.Ctrl.cu_proc (iter Inf.step n s)).
        rewrite Hproc_s1. exact Hproc.
      - (* PF.Rp.in_flight (cu_alloc s1) = false. *)
        change (Inf.Ctrl.PF.Rp.in_flight (Inf.Ctrl.cu_alloc s1)) with (Alloc.in_flight_free (Inf.Ctrl.cu_alloc s1)).
        change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
        pose proof (alloc2_exit_alloc_eq_traj s s0 n Hctl Hproto Hstay Hctl1) as Hexit.
        rewrite Hexit.
        exact (Inf.in_flight_free_idle_alloc_traj s0 (Inf.Ctrl.cu_alloc s) n Hpf).
      - (* PF.Rp.in_flight (PF.Rp.step (cu_alloc s1) None) = false. *)
        change (Inf.Ctrl.PF.Rp.in_flight (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s1) None))
          with (Alloc.in_flight_free (Alloc.step (Inf.Ctrl.cu_alloc s1) None None)).
        change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
        pose proof (alloc2_exit_alloc_eq_traj s s0 n Hctl Hproto Hstay Hctl1) as Hexit.
        rewrite Hexit.
        assert (Hqf : Alloc.in_flight_free (snd (Inf.alloc_traj s0 (Inf.Ctrl.cu_alloc s) n)) = false).
        { exact (Inf.in_flight_free_idle_alloc_traj s0 (Inf.Ctrl.cu_alloc s) n Hpf). }
        exact (Alloc.idle_free_preserves_quiescence (snd (Inf.alloc_traj s0 (Inf.Ctrl.cu_alloc s) n)) None Hqf).
      - (* cu_proto s1 = PLNone (the CtlAlloc -> CtlReduce transition). *)
        exact (alloc2_exit_proto_none s n Hctl Hstay Hctl1).
      - (* PA.Rp.in_flight (cu_alloc s1) = false. The alloc protocol has just
          completed (reached AllocDone) at the CtlReduce entry, so the PA port is
          quiescent. The first-done is at step n: not done before (Hfirst_ready),
          done at n (alloc2_ready_at_transition), and n > 1 (not done at step 1). *)
        change (Inf.Ctrl.PA.Rp.in_flight (Inf.Ctrl.cu_alloc s1)) with (Alloc.in_flight_alloc (Inf.Ctrl.cu_alloc s1)).
        change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
        pose proof (alloc2_exit_alloc_eq_traj s s0 n Hctl Hproto Hstay Hctl1) as Hexit.
        rewrite Hexit.
        apply (alloc_traj_ready_quiescent s0 (Inf.Ctrl.cu_alloc s) n).
        + (* n > 1: n <> 0 (Hnnz) and n <> 1 (done at n contradicts not-done at 1). *)
          assert (Hn_ne_1 : n <> 1).
          { intro Hn1. subst n.
            pose proof (alloc2_ready_at_transition s s0 1 Hctl Hproto Hstay Hctl1 Hnnz) as Hauxn1.
            pose proof (alloc2_not_ready_at_1 s0 (Inf.Ctrl.cu_alloc s) 1 Haux_eq Hphase Hpa) as Hnr1.
            rewrite Hnr1 in Hauxn1.
            discriminate Hauxn1. }
          lia.
        + (* in_flight_free (cu_alloc s) = false. *)
          exact Hpf.
        + (* in_flight_alloc (cu_alloc s) = false. *)
          change (Alloc.in_flight_alloc (Inf.Ctrl.cu_alloc s) = false) with
            (Inf.Ctrl.PA.Rp.in_flight (Inf.Ctrl.cu_alloc s) = false).
          exact Hpa.
        + (* pa_is_allocdone (fst (alloc_traj s0 (cu_alloc s) n)) = true. *)
          pose proof (alloc2_ready_at_transition s s0 n Hctl Hproto Hstay Hctl1 Hnnz) as Hauxn.
          exact Hauxn.
        + (* forall k < n, pa_is_allocdone ... = false. *)
          exact Hfirst_ready.
    }
    (* R.reduce_suffix_tight: CtlReduce -> completed reduction (tight bound). *)
    pose proof (R.reduce_suffix_tight s1 Hwc_s1 Hctl_s1) as Hsuf.
    destruct Hsuf as [n2 Hrest_suf].
    destruct Hrest_suf as [Hn2 Hcomp].
    (* n = n + n2. *)
    exists (n + n2).
    split.
    - (* n + n2 <= Inf.Core.global_cycle_bound s. *)
      unfold Inf.Core.global_cycle_bound, Inf.Core.global_cycle_bound.
      cbn.
      (* Crux: cu_alloc s1 = fst (alloc (cu_alloc s) 1) (one alloc ahead at the
         CtlReduce entry). *)
      assert (Halloc_s1 : Inf.Ctrl.cu_alloc s1 = fst (Alloc.alloc (Inf.Ctrl.cu_alloc s) 1)).
      { pose proof (alloc2_endpoint_alloc_state s n s0 1 Hwc_orig Hctl Hproto Haux_eq Hphase Hstay Hctl1) as Hcrux.
        change (Inf.Ctrl.cu_alloc (iter Inf.step n s)) with (Inf.Ctrl.cu_alloc s1) in Hcrux.
        exact Hcrux. }
      (* Free-budget monotone: the one-alloc-ahead free budget is <= the
         two-alloc-ahead free budget (the A2 proxy in Inf.Core.global_cycle_bound). *)
      assert (HXmono :
        Inf.Ctrl.PF.Rp.cycle_bound (fst (Alloc.alloc (Inf.Ctrl.cu_alloc s) 1)) (Some (0, 0))
        <= Inf.Ctrl.PF.Rp.cycle_bound (fst (Alloc.alloc (fst (Alloc.alloc (Inf.Ctrl.cu_alloc s) 1)) 1)) (Some (0, 0))).
      { exact (Alloc.cycle_bound_alloc_free_mono (fst (Alloc.alloc (Inf.Ctrl.cu_alloc s) 1)) 1 (0, 0)). }
      (* Expose the s1 red/proc projections as iter step n s so the carry-through
         rewrites match (the alloc projection stays as s1 for Halloc_s1). *)
      change (Inf.Ctrl.cu_red s1) with (Inf.Ctrl.cu_red (iter Inf.step n s)) in Hn2.
      change (Inf.Ctrl.cu_proc s1) with (Inf.Ctrl.cu_proc (iter Inf.step n s)) in Hn2.
      (* Rewrite the suffix bound to the entry-state parts and the one-alloc-ahead
         proxy. *)
      rewrite Hred_s1 in Hn2.
      rewrite Hproc_s1 in Hn2.
      rewrite Halloc_s1 in Hn2.
      (* n + n2 <= Inf.Core.global_cycle_bound s (unfolded): the prefix (Hn) + suffix (Hn2)
         fit, with the free budget bounded by the two-alloc-ahead proxy via HXmono. *)
      lia.
    - (* Inf.Core.completed_reduction s (iter step (n + n2) s). *)
      cr_split.
      + (* cu_ctl (iter step (n + n2) s) = CtlIdle. *)
        unfold Inf.Core.completed_reduction in Hcomp.
        destruct Hcomp as [Hidle _].
        assert (Hiter : iter Inf.step (n + n2) s = iter Inf.step n2 s1).
        {
          rewrite (iter_add _ Inf.step n n2 s).
          change (iter Inf.step n2 (iter Inf.step n s)) with (iter Inf.step n2 s1).
          reflexivity. }
        rewrite Hiter.
        exact Hidle.
      + (* s <> iter step (n + n2) s. *)
        intro Heq.
        unfold Inf.Core.completed_reduction in Hcomp.
        destruct Hcomp as [Hidle _].
        assert (Hiter : iter Inf.step (n + n2) s = iter Inf.step n2 s1).
        {
          rewrite (iter_add _ Inf.step n n2 s).
          change (iter Inf.step n2 (iter Inf.step n s)) with (iter Inf.step n2 s1).
          reflexivity. }
        assert (Hctl_s_idle : Inf.Ctrl.cu_ctl s = CtlIdle).
        { rewrite Heq. rewrite Hiter. exact Hidle. }
        rewrite Hctl in Hctl_s_idle.
        discriminate Hctl_s_idle.
  Qed.

  Lemma unit_progress_CtlAlloc_tight (s : Inf.t) :
    Inf.Core.well_configured s ->
    Inf.Ctrl.cu_ctl s = CtlAlloc ->
    Inf.Ctrl.cu_proto s = Inf.Ctrl.PLAlloc (Inf.Ctrl.init_alloc_proto s) ->
    exists n, n <= (Inf.Ctrl.PA.Rp.cycle_bound (Inf.Ctrl.PA.Rp.step (Inf.Ctrl.cu_alloc s) None) (Some 1)
                   + Inf.Ctrl.PA.Rp.cycle_bound (fst (Alloc.alloc (Inf.Ctrl.cu_alloc s) 1)) (Some 1)
                   + Reducer.cycle_bound (Inf.Ctrl.cu_red s)
                   + Processor.cycle_bound (Inf.Ctrl.cu_proc s)
                   + 2 * Inf.Ctrl.PF.Rp.cycle_bound
                       (fst (Alloc.alloc (fst (Alloc.alloc (Inf.Ctrl.cu_alloc s) 1)) 1))
                       (Some (0, 0))
                   + 14) /\
              Inf.Core.completed_reduction s (iter Inf.step n s).
  Proof.
    intros Hwc Hctl Hproto_init.
    (* Keep a copy of Hwc for alloc1_progress. *)
    assert (Hwc_orig : Inf.Core.well_configured s).
    { exact Hwc. }
    (* Extract the conjuncts from Inf.Core.well_configured (CtlAlloc case: 11 conjuncts). *)
    unfold Inf.Core.well_configured in Hwc.
    rewrite Hctl in Hwc.
    cbn in Hwc.
    destruct Hwc as [Hpa [Hpa2 [Hpf [Hbusy [Hproc [Ha1ok [Ha2ok_imp [Hdone [Hpf2 [Hpf2_2 Hproto_disj]]]]]]]]]].
    (* Derive alloc_size s = 1 from the disjunction (left branch). *)
    assert (Hsz : Inf.Ctrl.alloc_size s = 1).
    { destruct Hproto_disj as [Hd1 | Hd2].
      - destruct Hd1 as [_ Hsz']. exact Hsz'.
      - exfalso.
        destruct Hd2 as [ast0 Hconj].
        destruct Hconj as [Heq Haux_conj].
        destruct Haux_conj as [Haux_eq _].
        rewrite Hproto_init in Heq.
        injection Heq as Hinj.
        subst ast0.
        unfold Inf.Ctrl.init_alloc_proto in Haux_eq.
        cbn in Haux_eq.
        discriminate Haux_eq. }
    (* alloc1_progress: CtlAlloc -> CtlAlloc (with bound + stay + endpoint). *)
    pose proof (Inf.alloc1_progress s Hwc_orig Hctl Hproto_init Hsz) as Hp.
    destruct Hp as [n Hrest_p].
    destruct Hrest_p as [Hn Hrest_p2].
    destruct Hrest_p2 as [Hctl1 Hrest_p3].
    destruct Hrest_p3 as [Hstay Hrest_p4].
    destruct Hrest_p4 as [Hfirst_ready Hendpoint].
    (* s1 = iter step n s is the CtlAlloc entry. *)
    set (s1 := iter Inf.step n s).
    assert (Hctl_s1 : Inf.Ctrl.cu_ctl s1 = CtlAlloc).
    { exact Hctl1. }
    (* Endpoint: cu_proto s1 = PLAlloc ast0' /\ pa_aux ast0' = Allocating (1, 1 :: nil) /\
       fst (fst ast0') = CheckReady. *)
    destruct Hendpoint as [ast0' Hproto1].
    destruct Hproto1 as [Hproto_eq Hrest_e].
    destruct Hrest_e as [Haux Hphase].
    (* No-full-cycle fact: within n steps the controller is in CtlAlloc (k < n) or
       CtlAlloc (k = n), never CtlReduce. Immediate from Hstay + Hctl1. *)
    assert (Hnofull : forall k, k <= n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) <> CtlReduce).
    { intros k Hk.
      assert (Hcase : k < n \/ k = n). { lia. }
      destruct Hcase as [Hkl|Hke].
      - intro Heq. apply Hstay in Hkl. rewrite Hkl in Heq. discriminate Heq.
      - subst k. intro Heq. rewrite Hctl1 in Heq. discriminate Heq. }
    (* Range fact: within n steps the controller is in CtlAlloc or CtlAlloc. *)
    pose proof (H.ctl_alloc12_range s n Hctl Hnofull) as Hrange.
    (* Derive the aux-stays-at-initial fact from Hfirst_ready. *)
    assert (Haux_pre : forall k, k < n ->
      Inf.pa_aux (fst (Inf.alloc_traj (Inf.Ctrl.init_alloc_proto s) (Inf.Ctrl.cu_alloc s) k))
      = Allocating (0, 1 :: 1 :: nil)).
    {
      intros k Hk.
      pose proof (Hfirst_ready k Hk) as Hwait.
      unfold Inf.pa_is_waiting2 in Hwait.
      (* The initial aux is Allocating (0, [1, 1]) (alloc_size s = 1). *)
      assert (Haux0 : Inf.pa_aux (Inf.Ctrl.init_alloc_proto s) = Allocating (0, 1 :: 1 :: nil)).
      { unfold Inf.pa_aux, Inf.Ctrl.init_alloc_proto. cbn. rewrite Hsz. reflexivity. }
      assert (Hkle : k <= n). { lia. }
      (* The length-progress and all-sizes-one invariants at step k. Unfold
         Hone so the aux term appears directly (the destruct below inlines it). *)
      pose proof (Inf.pa_aux_len_progress (Inf.Ctrl.init_alloc_proto s) (Inf.Ctrl.cu_alloc s) n Haux0 k Hkle) as Hlen.
      pose proof (Inf.pa_aux_always_one (Inf.Ctrl.init_alloc_proto s) (Inf.Ctrl.cu_alloc s) n Haux0 k Hkle) as Hone.
      unfold Inf.pa_aux_sizes_one in Hone.
      (* Case analysis on the aux state. *)
      destruct (Inf.pa_aux (fst (Inf.alloc_traj (Inf.Ctrl.init_alloc_proto s) (Inf.Ctrl.cu_alloc s) k))) as [Halloc | Hdone_case].
      - (* Allocating (n_sz, szs). Rq.progress = n_sz. Hwait says n_sz = 0. *)
        destruct Halloc as [n_sz szs].
        assert (Hn_sz : n_sz = 0).
        { unfold Inf.Ctrl.PA.Rq.progress in Hwait. simpl in Hwait.
          destruct n_sz; simpl in Hwait; [reflexivity | discriminate Hwait]. }
        subst n_sz.
        (* Hlen (inlined): length szs = 2. Hone (inlined): every element of
           szs is 1. A list of length 2 with all elements 1 is [1, 1]. *)
        assert (Hszs : szs = 1 :: 1 :: nil).
        { rewrite Nat.add_0_r in Hlen.
          destruct szs as [| x szs1].
          simpl in Hlen. inversion Hlen.
          destruct szs1 as [| y szs2].
          simpl in Hlen. inversion Hlen.
          destruct szs2 as [| z szs3].
          + simpl in Hlen.
            assert (Hx : x = 1). { apply Hone. left. reflexivity. }
            assert (Hy : y = 1). { apply Hone. right. left. reflexivity. }
            subst x y.
            reflexivity.
          + simpl in Hlen. inversion Hlen. }
        subst szs.
        reflexivity.
      - (* AllocDone Hdone_case. Hwait says Hdone_case = 0, but Hlen (inlined)
          says Hdone_case = 2. Contradiction. *)
        exfalso.
        assert (Hn_done : Hdone_case = 0).
        { unfold Inf.Ctrl.PA.Rq.progress in Hwait. simpl in Hwait.
          destruct Hdone_case; simpl in Hwait; [reflexivity | discriminate Hwait]. }
        rewrite Hn_done in Hlen.
        discriminate Hlen.
    }
    (* Carry-through: Inf.Core.well_configured s1 (at the CtlAlloc entry, 11 conjuncts). *)
    assert (Hwc_s1 : Inf.Core.well_configured s1).
    {
      unfold Inf.Core.well_configured.
      rewrite Hctl_s1.
      simpl.
      (* Preservation of red/proc/stor along the CtlAlloc trajectory
         (the controller is CtlAlloc at the start and for every k < n). *)
      pose proof (alloc1_red_proc_stor_invariant_lt s n Hctl Hstay) as Hrp_s1.
      destruct Hrp_s1 as [Hred_s1 [Hproc_s1 _]].
      repeat split.
      - (* PA.Rp.in_flight (cu_alloc s1) = false. *)
        change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
        exact (Inf.alloc2_entry_pa_quiescent s n ast0' Hwc_orig Hctl Hproto_init Hsz Hrange Hstay Hctl1 Hproto_eq Haux Hphase Haux_pre).
      - (* PA.Rp.in_flight (PA.Rp.step (cu_alloc s1) None) = false. *)
        change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
        assert (Hpa_q : Inf.Ctrl.PA.Rp.in_flight (Inf.Ctrl.cu_alloc (iter Inf.step n s)) = false).
        { exact (Inf.alloc2_entry_pa_quiescent s n ast0' Hwc_orig Hctl Hproto_init Hsz Hrange Hstay Hctl1 Hproto_eq Haux Hphase Haux_pre). }
        change (Inf.Ctrl.PA.Rp.in_flight (Inf.Ctrl.PA.Rp.step (Inf.Ctrl.cu_alloc (iter Inf.step n s)) None))
          with (Alloc.in_flight_alloc (Alloc.step (Inf.Ctrl.cu_alloc (iter Inf.step n s)) None None)).
        exact (Alloc.idle_alloc_preserves_quiescence (Inf.Ctrl.cu_alloc (iter Inf.step n s)) None Hpa_q).
      - (* Alloc.in_flight_free (cu_alloc s1) = false. *)
        change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
        exact (Inf.alloc2_entry_pf_quiescent s n ast0' Hwc_orig Hctl Hproto_init Hsz Hrange Hstay Hctl1 Hproto_eq Haux Hphase Haux_pre).
      - (* Reducer.busy (cu_red s1) = true. *)
        change (Inf.Ctrl.cu_red s1) with (Inf.Ctrl.cu_red (iter Inf.step n s)).
        rewrite Hred_s1.
         exact Hbusy.
      - (* Processor.done (cu_proc s1) = false. *)
        change (Inf.Ctrl.cu_proc s1) with (Inf.Ctrl.cu_proc (iter Inf.step n s)).
        rewrite Hproc_s1.
        exact Hproc.
      - (* snd (Alloc.alloc (cu_alloc s1) 1) <> AOom. *)
        change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
        exact (Inf.alloc2_entry_oom_guard s n ast0' Hwc_orig Hctl Hproto_init Hsz Hrange Hstay Hctl1 Hproto_eq Haux Hphase Haux_pre).
      - (* a2ok implication: vacuously true (s1 is not the initial state). *)
        intros Hproto_s1_init.
        exfalso.
        (* s1 has aux = Allocating (1, [1]) (Haux), but init_alloc_proto s1
           has aux = Allocating (0, [1, 1]). Contradiction. *)
        unfold Inf.Ctrl.init_alloc_proto in Hproto_s1_init.
        cbn in Hproto_s1_init.
        change (Inf.Core.Ctrl.cu_proto s1) with (Inf.Ctrl.cu_proto (iter Inf.step n s)) in Hproto_s1_init.
        rewrite Hproto_eq in Hproto_s1_init.
        injection Hproto_s1_init as Heq.
        subst ast0'.
        cbn in Haux.
        inversion Haux.
      - (* Reducer.done (cu_red s1) = false. *)
        change (Inf.Ctrl.cu_red s1) with (Inf.Ctrl.cu_red (iter Inf.step n s)).
        rewrite Hred_s1.
        exact Hdone.
      - (* PF.Rp.in_flight (cu_alloc s1) = false. *)
        change (Inf.Ctrl.PF.Rp.in_flight (Inf.Ctrl.cu_alloc s1)) with (Alloc.in_flight_free (Inf.Ctrl.cu_alloc s1)).
        change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
        exact (Inf.alloc2_entry_pf_quiescent s n ast0' Hwc_orig Hctl Hproto_init Hsz Hrange Hstay Hctl1 Hproto_eq Haux Hphase Haux_pre).
      - (* PF.Rp.in_flight (PF.Rp.step (cu_alloc s1) None) = false. *)
        change (Inf.Ctrl.PF.Rp.in_flight (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s1) None))
          with (Alloc.in_flight_free (Alloc.step (Inf.Ctrl.cu_alloc s1) None None)).
        change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
        assert (Hpf_q : Alloc.in_flight_free (Inf.Ctrl.cu_alloc (iter Inf.step n s)) = false).
        { exact (Inf.alloc2_entry_pf_quiescent s n ast0' Hwc_orig Hctl Hproto_init Hsz Hrange Hstay Hctl1 Hproto_eq Haux Hphase Haux_pre). }
        exact (Alloc.idle_free_preserves_quiescence (Inf.Ctrl.cu_alloc (iter Inf.step n s)) None Hpf_q).
      - (* Disjunction: s1 is in the advanced state (right branch). *)
        right.
        exists ast0'.
        repeat split.
        + exact Hproto_eq.
        + change (snd (fst ast0')) with (Inf.pa_aux ast0').
          exact Haux.
        + exact Hphase.
    }
    (* Suffix: from the CtlAlloc entry s1, complete the reduction.
       Chain: CtlAlloc phase (alloc2_progress) -> CtlReduce entry s2 ->
       reduce suffix (R.reduce_suffix_tight). *)
    pose proof (Inf.alloc2_progress s1 ast0' 1 Hwc_s1 Hctl_s1 Hproto_eq Haux Hphase) as Hp2.
    destruct Hp2 as [n2 Hrest2].
    destruct Hrest2 as [Hn2 Hrest2b].
    destruct Hrest2b as [Hctl2 Hrest2c].
    destruct Hrest2c as [Hstay2 Hfirst_ready2].
    set (s2 := iter Inf.step n2 s1).
    (* Carry-through: cu_red/cu_proc/cu_stor preserved during CtlAlloc (s1 -> s2). *)
    pose proof (alloc2_red_proc_stor_invariant_lt s1 n2 Hctl_s1 Hstay2) as Hrp2.
    destruct Hrp2 as [Hred_s2 [Hproc_s2 Hstor_s2]].
    (* Carry-through: cu_red/cu_proc/cu_stor preserved during CtlAlloc (s -> s1). *)
    pose proof (alloc1_red_proc_stor_invariant_lt s n Hctl Hstay) as Hrp1.
    destruct Hrp1 as [Hred_s1 [Hproc_s1 Hstor_s1]].
    (* Chained storage equality: cu_stor s2 = cu_stor s. *)
    assert (Hstor_s2_s : Inf.Ctrl.cu_stor s2 = Inf.Ctrl.cu_stor s).
    { change (Inf.Ctrl.cu_stor s2) with (Inf.Ctrl.cu_stor (iter Inf.step n2 s1)).
      rewrite Hstor_s2.
      change (Inf.Ctrl.cu_stor s1) with (Inf.Ctrl.cu_stor (iter Inf.step n s)).
      rewrite Hstor_s1.
      reflexivity. }
    (* Chained red/proc equalities: cu_red s2 = cu_red s, cu_proc s2 = cu_proc s. *)
    assert (Hred_s2_s : Inf.Ctrl.cu_red s2 = Inf.Ctrl.cu_red s).
    { change (Inf.Ctrl.cu_red s2) with (Inf.Ctrl.cu_red (iter Inf.step n2 s1)).
      rewrite Hred_s2.
      change (Inf.Ctrl.cu_red s1) with (Inf.Ctrl.cu_red (iter Inf.step n s)).
      rewrite Hred_s1.
      reflexivity. }
    assert (Hproc_s2_s : Inf.Ctrl.cu_proc s2 = Inf.Ctrl.cu_proc s).
    { change (Inf.Ctrl.cu_proc s2) with (Inf.Ctrl.cu_proc (iter Inf.step n2 s1)).
      rewrite Hproc_s2.
      change (Inf.Ctrl.cu_proc s1) with (Inf.Ctrl.cu_proc (iter Inf.step n s)).
      rewrite Hproc_s1.
      reflexivity. }
    (* Extract the quiescence facts from Inf.Core.well_configured s1 (CtlAlloc entry). *)
    assert (Hwc_s1_copy : Inf.Core.well_configured s1). { exact Hwc_s1. }
    unfold Inf.Core.well_configured in Hwc_s1_copy.
    rewrite Hctl_s1 in Hwc_s1_copy.
    cbn in Hwc_s1_copy.
    destruct Hwc_s1_copy as [Hpa_s1 [Hpa2_s1 [Hpf_s1 [Hbusy_s1 [Hproc_s1b [Ha1ok_s1 [Ha2ok_imp_s1 [Hdone_s1 [Hpf2_s1 [Hpf2_2_s1 Hproto_disj_s1]]]]]]]]]].
    (* n2 > 0 (the machine transitions to CtlReduce at step n2). *)
    assert (Hnnz2 : n2 <> 0).
    { intro Hnz. subst n2. cbn in Hctl2. rewrite Hctl_s1 in Hctl2. discriminate Hctl2. }
    (* s2 is the CtlReduce entry. *)
    assert (Hctl_s2 : Inf.Ctrl.cu_ctl s2 = CtlReduce). { exact Hctl2. }
    (* Carry-through: Inf.Core.well_configured s2 (at the CtlReduce entry, 7 conjuncts). *)
    assert (Hwc_s2 : Inf.Core.well_configured s2).
    {
      unfold Inf.Core.well_configured.
      rewrite Hctl_s2.
      simpl.
      repeat split.
      - change (Inf.Ctrl.cu_red s2) with (Inf.Ctrl.cu_red (iter Inf.step n2 s1)).
        rewrite Hred_s2.
        change (Inf.Ctrl.cu_red s1) with (Inf.Ctrl.cu_red (iter Inf.step n s)).
        rewrite Hred_s1. exact Hbusy.
      - change (Inf.Ctrl.cu_red s2) with (Inf.Ctrl.cu_red (iter Inf.step n2 s1)).
        rewrite Hred_s2.
        change (Inf.Ctrl.cu_red s1) with (Inf.Ctrl.cu_red (iter Inf.step n s)).
        rewrite Hred_s1. exact Hdone.
      - change (Inf.Ctrl.cu_proc s2) with (Inf.Ctrl.cu_proc (iter Inf.step n2 s1)).
        rewrite Hproc_s2.
        change (Inf.Ctrl.cu_proc s1) with (Inf.Ctrl.cu_proc (iter Inf.step n s)).
        rewrite Hproc_s1. exact Hproc.
      - change (Inf.Ctrl.PF.Rp.in_flight (Inf.Ctrl.cu_alloc s2)) with (Alloc.in_flight_free (Inf.Ctrl.cu_alloc s2)).
        change (Inf.Ctrl.cu_alloc s2) with (Inf.Ctrl.cu_alloc (iter Inf.step n2 s1)).
        pose proof (alloc2_exit_alloc_eq_traj s1 ast0' n2 Hctl_s1 Hproto_eq Hstay2 Hctl2) as Hexit.
        rewrite Hexit.
        exact (Inf.in_flight_free_idle_alloc_traj ast0' (Inf.Ctrl.cu_alloc s1) n2 Hpf_s1).
      - change (Inf.Ctrl.PF.Rp.in_flight (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s2) None))
          with (Alloc.in_flight_free (Alloc.step (Inf.Ctrl.cu_alloc s2) None None)).
        change (Inf.Ctrl.cu_alloc s2) with (Inf.Ctrl.cu_alloc (iter Inf.step n2 s1)).
        pose proof (alloc2_exit_alloc_eq_traj s1 ast0' n2 Hctl_s1 Hproto_eq Hstay2 Hctl2) as Hexit.
        rewrite Hexit.
        assert (Hqf : Alloc.in_flight_free (snd (Inf.alloc_traj ast0' (Inf.Ctrl.cu_alloc s1) n2)) = false).
        { exact (Inf.in_flight_free_idle_alloc_traj ast0' (Inf.Ctrl.cu_alloc s1) n2 Hpf_s1). }
        exact (Alloc.idle_free_preserves_quiescence (snd (Inf.alloc_traj ast0' (Inf.Ctrl.cu_alloc s1) n2)) None Hqf).
      - (* cu_proto s2 = PLNone (the CtlAlloc -> CtlReduce transition). *)
        exact (alloc2_exit_proto_none s1 n2 Hctl_s1 Hstay2 Hctl_s2).
      - change (Inf.Ctrl.PA.Rp.in_flight (Inf.Ctrl.cu_alloc s2)) with (Alloc.in_flight_alloc (Inf.Ctrl.cu_alloc s2)).
        change (Inf.Ctrl.cu_alloc s2) with (Inf.Ctrl.cu_alloc (iter Inf.step n2 s1)).
        pose proof (alloc2_exit_alloc_eq_traj s1 ast0' n2 Hctl_s1 Hproto_eq Hstay2 Hctl2) as Hexit.
        rewrite Hexit.
        apply (alloc_traj_ready_quiescent ast0' (Inf.Ctrl.cu_alloc s1) n2).
        + assert (Hn2_ne_1 : n2 <> 1).
          { intro Hn1. subst n2.
            pose proof (alloc2_ready_at_transition s1 ast0' 1 Hctl_s1 Hproto_eq Hstay2 Hctl2 Hnnz2) as Hauxn1.
            pose proof (alloc2_not_ready_at_1 ast0' (Inf.Ctrl.cu_alloc s1) 1 Haux Hphase Hpa_s1) as Hnr1.
            rewrite Hnr1 in Hauxn1.
            discriminate Hauxn1. }
          lia.
        + exact Hpf_s1.
        + change (Alloc.in_flight_alloc (Inf.Ctrl.cu_alloc s1) = false) with
            (Inf.Ctrl.PA.Rp.in_flight (Inf.Ctrl.cu_alloc s1) = false).
          exact Hpa_s1.
        + pose proof (alloc2_ready_at_transition s1 ast0' n2 Hctl_s1 Hproto_eq Hstay2 Hctl2 Hnnz2) as Hauxn.
          exact Hauxn.
        + exact Hfirst_ready2.
    }
    (* R.reduce_suffix_tight: CtlReduce -> completed reduction (tight bound). *)
    pose proof (R.reduce_suffix_tight s2 Hwc_s2 Hctl_s2) as Hsuf.
    destruct Hsuf as [n3 Hrest_suf].
    destruct Hrest_suf as [Hn3 Hcomp].
    (* Endpoint allocator facts (full-expression form for lia). *)
    assert (Halloc_s1 : Inf.Ctrl.cu_alloc s1 = fst (Alloc.alloc (Inf.Ctrl.cu_alloc s) 1)).
    { pose proof (Inf.alloc1_endpoint_alloc_state s n ast0' Hwc_orig Hctl Hproto_init Hsz Hrange Hstay Hctl1 Hproto_eq Haux Hphase Haux_pre) as Hcrux1.
      change (Inf.Ctrl.cu_alloc (iter Inf.step n s)) with (Inf.Ctrl.cu_alloc s1) in Hcrux1.
      exact Hcrux1. }
    assert (Halloc_s2_raw : Inf.Ctrl.cu_alloc s2 = fst (Alloc.alloc (Inf.Ctrl.cu_alloc s1) 1)).
    { pose proof (alloc2_endpoint_alloc_state s1 n2 ast0' 1 Hwc_s1 Hctl_s1 Hproto_eq Haux Hphase Hstay2 Hctl2) as Hcrux2.
      change (Inf.Ctrl.cu_alloc (iter Inf.step n2 s1)) with (Inf.Ctrl.cu_alloc s2) in Hcrux2.
      exact Hcrux2. }
    assert (Halloc_s2 : Inf.Ctrl.cu_alloc s2 = fst (Alloc.alloc (fst (Alloc.alloc (Inf.Ctrl.cu_alloc s) 1)) 1)).
    { rewrite Halloc_s2_raw.
      rewrite Halloc_s1.
      reflexivity. }
    (* Witness: n (alloc1) + n2 (alloc2) + n3 (reduce suffix). *)
    exists (n + n2 + n3).
    split.
    - (* n + n2 + n3 <= CBA1 + CBA2 + CBr + CBa + 2*X + 13 (tight). *)
      rewrite Halloc_s1 in Hn2.
      rewrite Hred_s2_s in Hn3.
      rewrite Hproc_s2_s in Hn3.
      rewrite Halloc_s2 in Hn3.
      assert (Hmono2 : Inf.Ctrl.PA.Rp.cycle_bound (Inf.Ctrl.PA.Rp.step (fst (Alloc.alloc (Inf.Ctrl.cu_alloc s) 1)) None) (Some 1) <= Inf.Ctrl.PA.Rp.cycle_bound (fst (Alloc.alloc (Inf.Ctrl.cu_alloc s) 1)) (Some 1)).
      { exact (Alloc.cycle_bound_step_mono (fst (Alloc.alloc (Inf.Ctrl.cu_alloc s) 1)) None None (Some 1) None). }
      lia.
    - (* Inf.Core.completed_reduction s (iter step (n + n2 + n3) s). *)
      assert (Hiter : iter Inf.step (n + n2 + n3) s = iter Inf.step n3 s2).
      {
        rewrite (iter_add _ Inf.step (n + n2) n3 s).
        rewrite (iter_add _ Inf.step n n2 s).
        change (iter Inf.step n s) with s1.
        change (iter Inf.step n2 s1) with s2.
        reflexivity. }
      cr_split.
      + rewrite Hiter.
        unfold Inf.Core.completed_reduction in Hcomp.
        exact (proj1 Hcomp).
      + intro Heq.
        rewrite Hiter in Heq.
        unfold Inf.Core.completed_reduction in Hcomp.
        assert (Hctl_end : Inf.Ctrl.cu_ctl (iter Inf.step n3 s2) = CtlIdle).
        { exact (proj1 Hcomp). }
        rewrite <- Heq in Hctl_end.
        rewrite Hctl in Hctl_end.
        discriminate Hctl_end.
  Qed.


  Lemma unit_progress_CtlAlloc (s : Inf.t) :
    Inf.Core.well_configured s ->
    Inf.Ctrl.cu_ctl s = CtlAlloc ->
    exists n, n <= Inf.Core.global_cycle_bound s /\
              Inf.Core.completed_reduction s (iter Inf.step n s).
  Proof.
    intros Hwc Hctl.
    (* Keep a copy of Hwc for alloc1_progress. *)
    assert (Hwc_orig : Inf.Core.well_configured s).
    { exact Hwc. }
    (* Extract the conjuncts from Inf.Core.well_configured (CtlAlloc case: 12 conjuncts). *)
    unfold Inf.Core.well_configured in Hwc.
    rewrite Hctl in Hwc.
    cbn in Hwc.
    destruct Hwc as [Hpa [Hpa2 [Hpf [Hbusy [Hproc [Ha1ok [Ha2ok [Hdone [Hpf2 [Hpf2_2 Hproto_disj]]]]]]]]]].
    destruct Hproto_disj as [Hleft | Hright].
    - (* First entry: fresh protocol, alloc_size = 1. *)
      destruct Hleft as [Hproto Hsz].
      set (a1 := 1).
      (* alloc1_progress: CtlAlloc -> CtlAlloc (with bound + stay + endpoint). *)
      pose proof (Inf.alloc1_progress s Hwc_orig Hctl Hproto Hsz) as Hp.
      destruct Hp as [n Hrest_p].
      destruct Hrest_p as [Hn Hrest_p2].
      destruct Hrest_p2 as [Hctl1 Hrest_p3].
      destruct Hrest_p3 as [Hstay Hendpoint].
      (* s1 = iter step n s is the CtlAlloc entry. *)
      set (s1 := iter Inf.step n s).
      assert (Hctl_s1 : Inf.Ctrl.cu_ctl s1 = CtlAlloc).
      { exact Hctl1. }
      (* Endpoint: cu_proto s1 = PLAlloc ast0' /\ pa_aux ast0' = Allocating (1, 1 :: nil) /\
         fst (fst ast0') = CheckReady. *)
      destruct Hendpoint as [Hwaiting Hexists_ast0].
      destruct Hexists_ast0 as [ast0' Hproto1].
      destruct Hproto1 as [Hproto_eq Hrest_e].
      destruct Hrest_e as [Haux Hphase].
      (* No-full-cycle fact: within n steps the controller is in CtlAlloc (k < n) or
         CtlAlloc (k = n), never CtlReduce. Immediate from Hstay + Hctl1. *)
      assert (Hnofull : forall k, k <= n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) <> CtlReduce).
      { intros k Hk.
        assert (Hcase : k < n \/ k = n). { lia. }
        destruct Hcase as [Hkl|Hke].
        - intro Heq. apply Hstay in Hkl. rewrite Hkl in Heq. discriminate Heq.
        - subst k. intro Heq. rewrite Hctl1 in Heq. discriminate Heq. }
      (* Range fact: within n steps the controller is in CtlAlloc or CtlAlloc. *)
      pose proof (H.ctl_alloc12_range s n Hctl Hnofull) as Hrange.
      (* Aux stays at initial state for all k < n (progress = 0 means no AOk). *)
      assert (Haux_pre : forall k, k < n ->
        Inf.pa_aux (fst (Inf.alloc_traj (Inf.Ctrl.init_alloc_proto s) (Inf.Ctrl.cu_alloc s) k))
        = Allocating (0, 1 :: 1 :: nil)).
      {
        intros k Hk.
        assert (Haux0 : Inf.pa_aux (Inf.Ctrl.init_alloc_proto s) = Allocating (0, 1 :: 1 :: nil)).
        { unfold Inf.pa_aux, Inf.Ctrl.init_alloc_proto. cbn. rewrite Hsz. reflexivity. }
        assert (Hkle : k <= n). { lia. }
        pose proof (Inf.pa_aux_len_progress (Inf.Ctrl.init_alloc_proto s) (Inf.Ctrl.cu_alloc s) n Haux0 k Hkle) as Hlen.
        pose proof (Inf.pa_aux_always_one (Inf.Ctrl.init_alloc_proto s) (Inf.Ctrl.cu_alloc s) n Haux0 k Hkle) as Hone.
        unfold Inf.pa_aux_sizes_one in Hone.
        specialize (Hwaiting k Hk) as Hw.
        unfold Inf.pa_is_waiting2 in Hw.
        destruct (Inf.pa_aux (fst (Inf.alloc_traj (Inf.Ctrl.init_alloc_proto s) (Inf.Ctrl.cu_alloc s) k))) as [Halloc | Hdone_case].
        - destruct Halloc as [n_sz szs].
          assert (Hn_sz : n_sz = 0).
          { simpl in Hw.
            destruct n_sz; simpl in Hw; [reflexivity | discriminate Hw]. }
          subst n_sz.
          assert (Hszs : szs = 1 :: 1 :: nil).
          { rewrite Nat.add_0_r in Hlen.
            destruct szs as [| x szs1].
            simpl in Hlen. inversion Hlen.
            destruct szs1 as [| y szs2].
            simpl in Hlen. inversion Hlen.
            destruct szs2 as [| z szs3].
            + simpl in Hlen.
              assert (Hx : x = 1). { apply Hone. left. reflexivity. }
              assert (Hy : y = 1). { apply Hone. right. left. reflexivity. }
              subst x y.
              reflexivity.
            + simpl in Hlen. inversion Hlen. }
          subst szs.
          reflexivity.
        - rewrite Hlen.
          exfalso.
          rewrite Hlen in Hw.
          simpl in Hw.
          lia.
      }
      (* Carry-through: Inf.Core.well_configured s1 (at the CtlAlloc entry, 10 conjuncts). *)
      assert (Hwc_s1 : Inf.Core.well_configured s1).
      {
        unfold Inf.Core.well_configured.
        rewrite Hctl_s1.
        simpl.
        (* Preservation of red/proc/stor along the CtlAlloc trajectory
           (the controller is CtlAlloc at the start and for every k < n). *)
        pose proof (alloc1_red_proc_stor_invariant_lt s n Hctl Hstay) as Hrp_s1.
        destruct Hrp_s1 as [Hred_s1 [Hproc_s1 _]].
        repeat split.
        - (* PA.Rp.in_flight (cu_alloc s1) = false. *)
          change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
          exact (Inf.alloc2_entry_pa_quiescent s n ast0' Hwc_orig Hctl Hproto Hsz Hrange Hstay Hctl1 Hproto_eq Haux Hphase Haux_pre).
        - (* PA.Rp.in_flight (PA.Rp.step (cu_alloc s1) None) = false. *)
          change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
          assert (Hpa_q : Inf.Ctrl.PA.Rp.in_flight (Inf.Ctrl.cu_alloc (iter Inf.step n s)) = false).
          { exact (Inf.alloc2_entry_pa_quiescent s n ast0' Hwc_orig Hctl Hproto Hsz Hrange Hstay Hctl1 Hproto_eq Haux Hphase Haux_pre). }
          change (Inf.Ctrl.PA.Rp.in_flight (Inf.Ctrl.PA.Rp.step (Inf.Ctrl.cu_alloc (iter Inf.step n s)) None))
            with (Alloc.in_flight_alloc (Alloc.step (Inf.Ctrl.cu_alloc (iter Inf.step n s)) None None)).
          exact (Alloc.idle_alloc_preserves_quiescence (Inf.Ctrl.cu_alloc (iter Inf.step n s)) None Hpa_q).
        - (* Alloc.in_flight_free (cu_alloc s1) = false. *)
          change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
          exact (Inf.alloc2_entry_pf_quiescent s n ast0' Hwc_orig Hctl Hproto Hsz Hrange Hstay Hctl1 Hproto_eq Haux Hphase Haux_pre).
        - (* Reducer.busy (cu_red s1) = true. *)
          change (Inf.Ctrl.cu_red s1) with (Inf.Ctrl.cu_red (iter Inf.step n s)).
          rewrite Hred_s1.
          exact Hbusy.
        - (* Processor.done (cu_proc s1) = false. *)
          change (Inf.Ctrl.cu_proc s1) with (Inf.Ctrl.cu_proc (iter Inf.step n s)).
          rewrite Hproc_s1.
          exact Hproc.
        - (* a1ok: snd (Alloc.alloc (cu_alloc s1) 1) <> AOom. *)
          change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
          exact (Inf.alloc2_entry_oom_guard s n ast0' Hwc_orig Hctl Hproto Hsz Hrange Hstay Hctl1 Hproto_eq Haux Hphase Haux_pre).
        - (* (cu_proto s1 = PLAlloc (init_alloc_proto s1) -> a2ok): vacuous. *)
          intro Hproto_init.
          exfalso.
          change (Inf.Ctrl.cu_proto s1) with (Inf.Ctrl.cu_proto (iter Inf.step n s)) in Hproto_init.
          rewrite Hproto_eq in Hproto_init.
          change (Inf.Ctrl.init_alloc_proto s1) with (Inf.Ctrl.init_alloc_proto (iter Inf.step n s)) in Hproto_init.
          injection Hproto_init as Hast_eq.
          subst ast0'.
          unfold Inf.pa_aux, Inf.Ctrl.init_alloc_proto in Haux.
          cbn in Haux.
          discriminate Haux.
        - (* Reducer.done (cu_red s1) = false. *)
          change (Inf.Ctrl.cu_red s1) with (Inf.Ctrl.cu_red (iter Inf.step n s)).
          rewrite Hred_s1.
          exact Hdone.
        - (* PF.Rp.in_flight (cu_alloc s1) = false. *)
          change (Inf.Ctrl.PF.Rp.in_flight (Inf.Ctrl.cu_alloc s1)) with (Alloc.in_flight_free (Inf.Ctrl.cu_alloc s1)).
          change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
          exact (Inf.alloc2_entry_pf_quiescent s n ast0' Hwc_orig Hctl Hproto Hsz Hrange Hstay Hctl1 Hproto_eq Haux Hphase Haux_pre).
        - (* PF.Rp.in_flight (PF.Rp.step (cu_alloc s1) None) = false. *)
          change (Inf.Ctrl.PF.Rp.in_flight (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s1) None))
            with (Alloc.in_flight_free (Alloc.step (Inf.Ctrl.cu_alloc s1) None None)).
          change (Inf.Ctrl.cu_alloc s1) with (Inf.Ctrl.cu_alloc (iter Inf.step n s)).
          assert (Hpf_q : Alloc.in_flight_free (Inf.Ctrl.cu_alloc (iter Inf.step n s)) = false).
          { exact (Inf.alloc2_entry_pf_quiescent s n ast0' Hwc_orig Hctl Hproto Hsz Hrange Hstay Hctl1 Hproto_eq Haux Hphase Haux_pre). }
          exact (Alloc.idle_free_preserves_quiescence (Inf.Ctrl.cu_alloc (iter Inf.step n s)) None Hpf_q).
        - (* Disjunction: s1 is in the advanced state (right branch). *)
          right.
          exists ast0'.
          repeat split.
          + exact Hproto_eq.
          + change (snd (fst ast0')) with (Inf.pa_aux ast0').
            exact Haux.
          + exact Hphase.
      }
      (* Suffix: from the CtlAlloc entry s1, complete the reduction.
         Chain: CtlAlloc phase (alloc2_progress) -> CtlReduce entry s2 ->
         reduce suffix (R.reduce_suffix_tight). *)
      pose proof (Inf.alloc2_progress s1 ast0' a1 Hwc_s1 Hctl_s1 Hproto_eq Haux Hphase) as Hp2.
      destruct Hp2 as [n2 Hrest2].
      destruct Hrest2 as [Hn2 Hrest2b].
      destruct Hrest2b as [Hctl2 Hrest2c].
      destruct Hrest2c as [Hstay2 Hfirst_ready2].
      set (s2 := iter Inf.step n2 s1).
      (* Carry-through: cu_red/cu_proc/cu_stor preserved during CtlAlloc (s1 -> s2). *)
      pose proof (alloc2_red_proc_stor_invariant_lt s1 n2 Hctl_s1 Hstay2) as Hrp2.
      destruct Hrp2 as [Hred_s2 [Hproc_s2 Hstor_s2]].
      (* Carry-through: cu_red/cu_proc/cu_stor preserved during CtlAlloc (s -> s1). *)
      pose proof (alloc1_red_proc_stor_invariant_lt s n Hctl Hstay) as Hrp1.
      destruct Hrp1 as [Hred_s1 [Hproc_s1 Hstor_s1]].
      (* Chained storage equality: cu_stor s2 = cu_stor s. *)
      assert (Hstor_s2_s : Inf.Ctrl.cu_stor s2 = Inf.Ctrl.cu_stor s).
      { change (Inf.Ctrl.cu_stor s2) with (Inf.Ctrl.cu_stor (iter Inf.step n2 s1)).
        rewrite Hstor_s2.
        change (Inf.Ctrl.cu_stor s1) with (Inf.Ctrl.cu_stor (iter Inf.step n s)).
        rewrite Hstor_s1.
        reflexivity. }
      (* Chained red/proc equalities: cu_red s2 = cu_red s, cu_proc s2 = cu_proc s. *)
      assert (Hred_s2_s : Inf.Ctrl.cu_red s2 = Inf.Ctrl.cu_red s).
      { change (Inf.Ctrl.cu_red s2) with (Inf.Ctrl.cu_red (iter Inf.step n2 s1)).
        rewrite Hred_s2.
        change (Inf.Ctrl.cu_red s1) with (Inf.Ctrl.cu_red (iter Inf.step n s)).
        rewrite Hred_s1.
        reflexivity. }
      assert (Hproc_s2_s : Inf.Ctrl.cu_proc s2 = Inf.Ctrl.cu_proc s).
      { change (Inf.Ctrl.cu_proc s2) with (Inf.Ctrl.cu_proc (iter Inf.step n2 s1)).
        rewrite Hproc_s2.
        change (Inf.Ctrl.cu_proc s1) with (Inf.Ctrl.cu_proc (iter Inf.step n s)).
        rewrite Hproc_s1.
        reflexivity. }
      (* Extract the quiescence facts from Inf.Core.well_configured s1 (CtlAlloc entry). *)
      assert (Hwc_s1_copy : Inf.Core.well_configured s1). { exact Hwc_s1. }
      unfold Inf.Core.well_configured in Hwc_s1_copy.
      rewrite Hctl_s1 in Hwc_s1_copy.
      cbn in Hwc_s1_copy.
      destruct Hwc_s1_copy as [Hpa_s1 [Hpa2_s1 [Hpf_s1 [Hbusy_s1 [Hproc_s1b [Ha1ok_s1 [Ha2ok_imp_s1 [Hdone_s1 [Hpf2_s1 [Hpf2_2_s1 Hproto_disj_s1]]]]]]]]]].
      (* n2 > 0 (the machine transitions to CtlReduce at step n2). *)
      assert (Hnnz2 : n2 <> 0).
      { intro Hnz. subst n2. cbn in Hctl2. rewrite Hctl_s1 in Hctl2. discriminate Hctl2. }
      (* s2 is the CtlReduce entry. *)
      assert (Hctl_s2 : Inf.Ctrl.cu_ctl s2 = CtlReduce). { exact Hctl2. }
      (* Carry-through: Inf.Core.well_configured s2 (at the CtlReduce entry, 7 conjuncts). *)
      assert (Hwc_s2 : Inf.Core.well_configured s2).
      {
        unfold Inf.Core.well_configured.
        rewrite Hctl_s2.
        simpl.
        repeat split.
        - change (Inf.Ctrl.cu_red s2) with (Inf.Ctrl.cu_red (iter Inf.step n2 s1)).
          rewrite Hred_s2.
          change (Inf.Ctrl.cu_red s1) with (Inf.Ctrl.cu_red (iter Inf.step n s)).
          rewrite Hred_s1. exact Hbusy.
        - change (Inf.Ctrl.cu_red s2) with (Inf.Ctrl.cu_red (iter Inf.step n2 s1)).
          rewrite Hred_s2.
          change (Inf.Ctrl.cu_red s1) with (Inf.Ctrl.cu_red (iter Inf.step n s)).
          rewrite Hred_s1. exact Hdone.
        - change (Inf.Ctrl.cu_proc s2) with (Inf.Ctrl.cu_proc (iter Inf.step n2 s1)).
          rewrite Hproc_s2.
          change (Inf.Ctrl.cu_proc s1) with (Inf.Ctrl.cu_proc (iter Inf.step n s)).
          rewrite Hproc_s1. exact Hproc.
        - change (Inf.Ctrl.PF.Rp.in_flight (Inf.Ctrl.cu_alloc s2)) with (Alloc.in_flight_free (Inf.Ctrl.cu_alloc s2)).
          change (Inf.Ctrl.cu_alloc s2) with (Inf.Ctrl.cu_alloc (iter Inf.step n2 s1)).
          pose proof (alloc2_exit_alloc_eq_traj s1 ast0' n2 Hctl_s1 Hproto_eq Hstay2 Hctl2) as Hexit.
          rewrite Hexit.
          exact (Inf.in_flight_free_idle_alloc_traj ast0' (Inf.Ctrl.cu_alloc s1) n2 Hpf_s1).
        - change (Inf.Ctrl.PF.Rp.in_flight (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s2) None))
            with (Alloc.in_flight_free (Alloc.step (Inf.Ctrl.cu_alloc s2) None None)).
          change (Inf.Ctrl.cu_alloc s2) with (Inf.Ctrl.cu_alloc (iter Inf.step n2 s1)).
          pose proof (alloc2_exit_alloc_eq_traj s1 ast0' n2 Hctl_s1 Hproto_eq Hstay2 Hctl2) as Hexit.
          rewrite Hexit.
          assert (Hqf : Alloc.in_flight_free (snd (Inf.alloc_traj ast0' (Inf.Ctrl.cu_alloc s1) n2)) = false).
          { exact (Inf.in_flight_free_idle_alloc_traj ast0' (Inf.Ctrl.cu_alloc s1) n2 Hpf_s1). }
          exact (Alloc.idle_free_preserves_quiescence (snd (Inf.alloc_traj ast0' (Inf.Ctrl.cu_alloc s1) n2)) None Hqf).
        - (* cu_proto s2 = PLNone (the CtlAlloc -> CtlReduce transition). *)
          exact (alloc2_exit_proto_none s1 n2 Hctl_s1 Hstay2 Hctl_s2).
        - change (Inf.Ctrl.PA.Rp.in_flight (Inf.Ctrl.cu_alloc s2)) with (Alloc.in_flight_alloc (Inf.Ctrl.cu_alloc s2)).
          change (Inf.Ctrl.cu_alloc s2) with (Inf.Ctrl.cu_alloc (iter Inf.step n2 s1)).
          pose proof (alloc2_exit_alloc_eq_traj s1 ast0' n2 Hctl_s1 Hproto_eq Hstay2 Hctl2) as Hexit.
          rewrite Hexit.
          apply (alloc_traj_ready_quiescent ast0' (Inf.Ctrl.cu_alloc s1) n2).
          + assert (Hn2_ne_1 : n2 <> 1).
            { intro Hn1. subst n2.
              pose proof (alloc2_ready_at_transition s1 ast0' 1 Hctl_s1 Hproto_eq Hstay2 Hctl2 Hnnz2) as Hauxn1.
              pose proof (alloc2_not_ready_at_1 ast0' (Inf.Ctrl.cu_alloc s1) a1 Haux Hphase Hpa_s1) as Hnr1.
              rewrite Hnr1 in Hauxn1.
              discriminate Hauxn1. }
            lia.
          + exact Hpf_s1.
          + change (Alloc.in_flight_alloc (Inf.Ctrl.cu_alloc s1) = false) with
              (Inf.Ctrl.PA.Rp.in_flight (Inf.Ctrl.cu_alloc s1) = false).
            exact Hpa_s1.
          + pose proof (alloc2_ready_at_transition s1 ast0' n2 Hctl_s1 Hproto_eq Hstay2 Hctl2 Hnnz2) as Hauxn.
            exact Hauxn.
          + exact Hfirst_ready2.
      }
      (* R.reduce_suffix_tight: CtlReduce -> completed reduction (tight bound). *)
      pose proof (R.reduce_suffix_tight s2 Hwc_s2 Hctl_s2) as Hsuf.
      destruct Hsuf as [n3 Hrest_suf].
      destruct Hrest_suf as [Hn3 Hcomp].
      (* Endpoint allocator facts (full-expression form for lia). *)
      assert (Halloc_s1 : Inf.Ctrl.cu_alloc s1 = fst (Alloc.alloc (Inf.Ctrl.cu_alloc s) 1)).
      { pose proof (Inf.alloc1_endpoint_alloc_state s n ast0' Hwc_orig Hctl Hproto Hsz Hrange Hstay Hctl1 Hproto_eq Haux Hphase Haux_pre) as Hcrux1.
        change (Inf.Ctrl.cu_alloc (iter Inf.step n s)) with (Inf.Ctrl.cu_alloc s1) in Hcrux1.
        exact Hcrux1. }
      assert (Halloc_s2_raw : Inf.Ctrl.cu_alloc s2 = fst (Alloc.alloc (Inf.Ctrl.cu_alloc s1) 1)).
      { pose proof (alloc2_endpoint_alloc_state s1 n2 ast0' a1 Hwc_s1 Hctl_s1 Hproto_eq Haux Hphase Hstay2 Hctl2) as Hcrux2.
        change (Inf.Ctrl.cu_alloc (iter Inf.step n2 s1)) with (Inf.Ctrl.cu_alloc s2) in Hcrux2.
        exact Hcrux2. }
      assert (Halloc_s2 : Inf.Ctrl.cu_alloc s2 = fst (Alloc.alloc (fst (Alloc.alloc (Inf.Ctrl.cu_alloc s) 1)) 1)).
      { rewrite Halloc_s2_raw.
        rewrite Halloc_s1.
        reflexivity. }
      (* Witness: n (alloc1) + n2 (alloc2) + n3 (reduce suffix). *)
      exists (n + n2 + n3).
      split.
      + (* n + n2 + n3 <= Inf.Core.global_cycle_bound s. *)
        unfold Inf.Core.global_cycle_bound, Inf.Core.global_cycle_bound.
        cbn.
        rewrite Halloc_s1 in Hn2.
        rewrite Hred_s2_s in Hn3.
        rewrite Hproc_s2_s in Hn3.
        rewrite Halloc_s2 in Hn3.
        assert (Hmono2 : Inf.Ctrl.PA.Rp.cycle_bound (Inf.Ctrl.PA.Rp.step (fst (Alloc.alloc (Inf.Ctrl.cu_alloc s) 1)) None) (Some 1) <= Inf.Ctrl.PA.Rp.cycle_bound (fst (Alloc.alloc (Inf.Ctrl.cu_alloc s) 1)) (Some 1)).
        { exact (Alloc.cycle_bound_step_mono (fst (Alloc.alloc (Inf.Ctrl.cu_alloc s) 1)) None None (Some 1) None). }
        lia.
      + (* Inf.Core.completed_reduction s (iter step (n + n2 + n3) s). *)
        assert (Hiter : iter Inf.step (n + n2 + n3) s = iter Inf.step n3 s2).
        {
          rewrite (iter_add _ Inf.step (n + n2) n3 s).
          rewrite (iter_add _ Inf.step n n2 s).
          change (iter Inf.step n s) with s1.
          change (iter Inf.step n2 s1) with s2.
          reflexivity. }
        cr_split; [
          rewrite Hiter;
          unfold Inf.Core.completed_reduction in Hcomp;
          exact (proj1 Hcomp)
        |
          intro Heq;
          rewrite Hiter in Heq;
          unfold Inf.Core.completed_reduction in Hcomp;
          assert (Hctl_end : Inf.Ctrl.cu_ctl (iter Inf.step n3 s2) = CtlIdle) by (exact (proj1 Hcomp));
          rewrite <- Heq in Hctl_end;
          rewrite Hctl in Hctl_end;
          discriminate Hctl_end
        ].
    - (* Second entry: one agent allocated. Delegate to the suffix lemma. *)
      exact (unit_progress_CtlAlloc_suffix s Hwc_orig Hctl Hright).
  Qed.

End MakeAlloc.
