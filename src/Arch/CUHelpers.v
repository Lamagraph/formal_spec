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
Require Import MemContents.
Require Import Core.
Require Import Infra.


Open Scope nat_scope.
Open Scope bool_scope.

Module MakeHelpers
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



   Tactic Notation "wc_reestablish" ident(s1) constr(Hctl) :=
     unfold Inf.Core.well_configured;
     first [ rewrite Hctl | unfold s1; rewrite Hctl ];
     simpl;
     repeat split.

  Definition phase_next (p : ctl_phase) : ctl_phase :=
    match p with
    | CtlIdle => CtlGet
    | CtlGet => CtlPrepare
    | CtlPrepare => CtlAlloc
    | CtlAlloc => CtlReduce
    | CtlReduce => CtlApply
    | CtlApply => CtlFree1
    | CtlFree1 => CtlFree2
    | CtlFree2 => CtlSave
    | CtlSave => CtlIdle
    end.

  Lemma ctl_forward (s : Inf.t) :
    Inf.Ctrl.cu_ctl (Inf.step s) = Inf.Ctrl.cu_ctl s \/
    Inf.Ctrl.cu_ctl (Inf.step s) = phase_next (Inf.Ctrl.cu_ctl s).
  Proof.
    rewrite (Inf.step_ctl s).
    unfold Inf.Ctrl.ctl_next_phase.
    destruct (Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive s)) eqn:Hctl.
    - destruct (Inf.Ctrl.ctl_has_reducible_pair (Inf.Ctrl.cu_drive s)) eqn:Hh.
      + right. cbn.
        assert (Hs : Inf.Ctrl.cu_ctl s = CtlIdle).
        { rewrite <- (Inf.cu_drive_preserves_ctl s). exact Hctl. }
        rewrite Hs. cbn. reflexivity.
      + left. cbn.
        assert (Hs : Inf.Ctrl.cu_ctl s = CtlIdle).
        { rewrite <- (Inf.cu_drive_preserves_ctl s). exact Hctl. }
        rewrite Hs. cbn. reflexivity.
    - destruct (Inf.Ctrl.ctl_get_done (Inf.Ctrl.cu_drive s)) eqn:Hh.
      + right. cbn.
        assert (Hs : Inf.Ctrl.cu_ctl s = CtlGet).
        { rewrite <- (Inf.cu_drive_preserves_ctl s). exact Hctl. }
        rewrite Hs. cbn. reflexivity.
      + left. cbn.
        assert (Hs : Inf.Ctrl.cu_ctl s = CtlGet).
        { rewrite <- (Inf.cu_drive_preserves_ctl s). exact Hctl. }
        rewrite Hs. cbn. reflexivity.
    - destruct (Inf.Ctrl.ctl_prepare_done (Inf.Ctrl.cu_drive s)) eqn:Hh.
      + right. cbn.
        assert (Hs : Inf.Ctrl.cu_ctl s = CtlPrepare).
        { rewrite <- (Inf.cu_drive_preserves_ctl s). exact Hctl. }
        rewrite Hs. cbn. reflexivity.
      + left. cbn.
        assert (Hs : Inf.Ctrl.cu_ctl s = CtlPrepare).
        { rewrite <- (Inf.cu_drive_preserves_ctl s). exact Hctl. }
        rewrite Hs. cbn. reflexivity.
    - destruct (Inf.Ctrl.ctl_alloc_done (Inf.Ctrl.cu_drive s)) eqn:Hh.
      + right. cbn.
        assert (Hs : Inf.Ctrl.cu_ctl s = CtlAlloc).
        { rewrite <- (Inf.cu_drive_preserves_ctl s). exact Hctl. }
        rewrite Hs. cbn. reflexivity.
      + left. cbn.
        assert (Hs : Inf.Ctrl.cu_ctl s = CtlAlloc).
        { rewrite <- (Inf.cu_drive_preserves_ctl s). exact Hctl. }
        rewrite Hs. cbn. reflexivity.
    - destruct (Inf.Ctrl.ctl_reduce_done (Inf.Ctrl.cu_drive s)) eqn:Hh.
      + right. cbn.
        assert (Hs : Inf.Ctrl.cu_ctl s = CtlReduce).
        { rewrite <- (Inf.cu_drive_preserves_ctl s). exact Hctl. }
        rewrite Hs. cbn. reflexivity.
      + left. cbn.
        assert (Hs : Inf.Ctrl.cu_ctl s = CtlReduce).
        { rewrite <- (Inf.cu_drive_preserves_ctl s). exact Hctl. }
        rewrite Hs. cbn. reflexivity.
    - destruct (Inf.Ctrl.ctl_apply_done (Inf.Ctrl.cu_drive s)) eqn:Hh.
      + right. cbn.
        assert (Hs : Inf.Ctrl.cu_ctl s = CtlApply).
        { rewrite <- (Inf.cu_drive_preserves_ctl s). exact Hctl. }
        rewrite Hs. cbn. reflexivity.
      + left. cbn.
        assert (Hs : Inf.Ctrl.cu_ctl s = CtlApply).
        { rewrite <- (Inf.cu_drive_preserves_ctl s). exact Hctl. }
        rewrite Hs. cbn. reflexivity.
    - destruct (Inf.Ctrl.ctl_free1_done (Inf.Ctrl.cu_drive s)) eqn:Hh.
      + right. cbn.
        assert (Hs : Inf.Ctrl.cu_ctl s = CtlFree1).
        { rewrite <- (Inf.cu_drive_preserves_ctl s). exact Hctl. }
        rewrite Hs. cbn. reflexivity.
      + left. cbn.
        assert (Hs : Inf.Ctrl.cu_ctl s = CtlFree1).
        { rewrite <- (Inf.cu_drive_preserves_ctl s). exact Hctl. }
        rewrite Hs. cbn. reflexivity.
    - destruct (Inf.Ctrl.ctl_free2_done (Inf.Ctrl.cu_drive s)) eqn:Hh.
      + right. cbn.
        assert (Hs : Inf.Ctrl.cu_ctl s = CtlFree2).
        { rewrite <- (Inf.cu_drive_preserves_ctl s). exact Hctl. }
        rewrite Hs. cbn. reflexivity.
      + left. cbn.
        assert (Hs : Inf.Ctrl.cu_ctl s = CtlFree2).
        { rewrite <- (Inf.cu_drive_preserves_ctl s). exact Hctl. }
        rewrite Hs. cbn. reflexivity.
    - right. cbn.
      assert (Hs : Inf.Ctrl.cu_ctl s = CtlSave).
      { rewrite <- (Inf.cu_drive_preserves_ctl s). exact Hctl. }
      rewrite Hs. cbn. reflexivity.
  Qed.

  Lemma ctl_alloc12_range (s : Inf.t) (n : nat) :
    Inf.Ctrl.cu_ctl s = CtlAlloc ->
    (forall k, k <= n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) <> CtlReduce) ->
    forall k, k <= n ->
      Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlAlloc \/
      Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlAlloc.
  Proof.
    induction n as [| n IH].
    - (* n = 0: k = 0, so cu_ctl (iter step 0 s) = cu_ctl s = CtlAlloc. *)
      intros H1 H2 k Hk.
      assert (Heq : k = 0). { lia. }
      subst k.
      cbn.
      left. exact H1.
    - (* n = S n *)
      intros H1 H2 k Hk.
      (* Hk : k <= S n *)
      (* H2 restricted to the window [j <= n]. *)
      assert (H2n : forall j, j <= n -> Inf.Ctrl.cu_ctl (iter Inf.step j s) <> CtlReduce).
      { intros j Hj. apply H2. lia. }
      assert (Hnn : n <= n). { lia. }
      assert (Hcase : k <= n \/ k = S n). { lia. }
      destruct Hcase as [Hkn|Hkeq].
      + (* k <= n: apply IH *)
        exact (IH H1 H2n k Hkn).
      + (* k = S n *)
        subst k.
        rewrite (iter_step _ Inf.step n s).
        (* goal: cu_ctl (step (iter step n s)) = CtlAlloc \/ CtlAlloc *)
        destruct (ctl_forward (iter Inf.step n s)) as [Hstay|Hadv].
        * (* stay: cu_ctl (step (iter step n s)) = cu_ctl (iter step n s) *)
          rewrite Hstay.
          exact (IH H1 H2n n Hnn).
        * (* advance: = phase_next (cu_ctl (iter step n s)) *)
          rewrite Hadv.
          destruct (IH H1 H2n n Hnn) as [Ha|Hb];
            [ (* cu_ctl (iter step n s) = CtlAlloc: next is CtlReduce *)
              exfalso;
              apply (H2 (S n));
              [ lia
              | rewrite (iter_step _ Inf.step n s);
                rewrite Hadv;
                rewrite Ha;
                cbn;
                reflexivity ]
            | (* = CtlAlloc: next is CtlReduce *)
              exfalso;
              apply (H2 (S n));
              [ lia
              | rewrite (iter_step _ Inf.step n s);
                rewrite Hadv;
                rewrite Hb;
                cbn;
                reflexivity ] ].
  Qed.

  Definition phase_rank (p : ctl_phase) : nat :=
    match p with
    | CtlGet => 0
    | CtlPrepare => 1
    | CtlAlloc => 2
    | CtlReduce => 3
    | CtlApply => 4
    | CtlFree1 => 5
    | CtlFree2 => 6
    | CtlSave => 7
    | CtlIdle => 8
    end.

  Lemma rank_step_bound (s : Inf.t) :
    phase_rank (Inf.Ctrl.cu_ctl (Inf.step s)) <= phase_rank (Inf.Ctrl.cu_ctl s) + 1.
  Proof.
    pose proof (ctl_forward s) as Hfwd.
    destruct Hfwd as [Hstay | Hnext].
    - rewrite Hstay. lia.
    - rewrite Hnext.
      destruct (Inf.Ctrl.cu_ctl s) eqn:Hctl.
      + cbn. lia.
      + cbn. lia.
      + cbn. lia.
      + cbn. lia.
      + cbn. lia.
      + cbn. lia.
      + cbn. lia.
      + cbn. lia.
      + cbn. lia.
  Qed.

  Lemma rank_step_mono (s : Inf.t) :
    Inf.Ctrl.cu_ctl s <> CtlIdle ->
    phase_rank (Inf.Ctrl.cu_ctl (Inf.step s)) >= phase_rank (Inf.Ctrl.cu_ctl s).
  Proof.
    intro Hne_idle.
    pose proof (ctl_forward s) as Hfwd.
    destruct Hfwd as [Hstay | Hnext].
    - rewrite Hstay. lia.
    - rewrite Hnext.
      destruct (Inf.Ctrl.cu_ctl s) eqn:Hctl.
      + exfalso. apply Hne_idle. reflexivity.
      + cbn. lia.
      + cbn. lia.
      + cbn. lia.
      + cbn. lia.
      + cbn. lia.
      + cbn. lia.
      + cbn. lia.
      + cbn. lia.
  Qed.

  Lemma mono_le (r : nat -> nat) (j n' : nat) :
    (forall k, k < n' -> r (k + 1) >= r k) ->
    j <= n' -> r j <= r n'.
  Proof.
    intros Hmono.
    induction n' as [| n'' IHn'].
    - intros Hjle.
      assert (Hj0 : j = 0). { lia. }
      rewrite Hj0.
      reflexivity.
    - intros Hjle.
      assert (Hcase : j <= n'' \/ j = S n''). { lia. }
      destruct Hcase as [Hjle' | HjS].
      + assert (Hih : r j <= r n'').
        { apply IHn'.
          - intros k Hk. apply Hmono. lia.
          - exact Hjle'. }
        assert (Hmono_s : r n'' <= r (S n'')).
        { assert (Hlt : n'' < S n''). { lia. }
          pose proof (Hmono n'' Hlt) as Hms.
          assert (Heq : n'' + 1 = S n''). { lia. }
          rewrite Heq in Hms.
          exact Hms. }
        exact (Nat.le_trans _ (r n'') _ Hih Hmono_s).
      + rewrite HjS.
        reflexivity.
  Qed.

  Lemma rank_ivt (r : nat -> nat) (n : nat) :
    r 0 = 0 ->
    r n >= 2 ->
    (forall j, j < n -> r (j + 1) <= r j + 1) ->
    (forall j, j < n -> r (j + 1) >= r j) ->
    exists q, 0 < q /\ q <= n /\ r q = 2 /\ (forall j, j < q -> r j <> 2).
  Proof.
    intros Hr0 Hr2 Hstep Hmono.
    induction n as [| n' IH].
    - rewrite Hr0 in Hr2. lia.
    - assert (Hcase : r n' >= 2 \/ r n' < 2). { lia. }
      destruct Hcase as [Hge | Hlt].
      + (* r n' >= 2: the IH hits 2 in [1, n'], which is within [1, S n']. *)
        assert (lt_n_S : forall j, j < n' -> j < S n'). { intros j Hj. lia. }
        pose proof (IH Hge (fun j Hj => Hstep j (lt_n_S j Hj))
          (fun j Hj => Hmono j (lt_n_S j Hj))) as HIH.
        destruct HIH as [q Hq].
        exists q.
        now (repeat split;
          [exact (proj1 Hq) | lia | exact (proj1 (proj2 (proj2 Hq))) |
           exact (proj2 (proj2 (proj2 Hq)))]).
      + (* r n' < 2 (i.e. r n' <= 1): the last step lands exactly on 2. *)
        assert (Hrn : r (S n') = 2).
        { assert (Hle : r (S n') <= r n' + 1).
          { assert (HltS : n' < S n'). { lia. }
            pose proof (Hstep n' HltS) as Htmp.
            assert (Heq : n' + 1 = S n'). { lia. }
            rewrite Heq in Htmp.
            exact Htmp. }
          assert (Hlt2 : r n' <= 1). { lia. }
          lia. }
        assert (Hmono_j_all : forall j, j < S n' -> r j <> 2).
        { intros j Hj Hcontra.
          assert (Hjle : j <= n'). { lia. }
          assert (Hmono_weak : forall k, k < n' -> r (k + 1) >= r k).
          { intros k Hk. apply Hmono. lia. }
          assert (Hmono_j : r j <= r n').
          { exact (mono_le r j n' Hmono_weak Hjle). }
          lia. }
        exists (S n').
        now (repeat split; [lia | lia | exact Hrn | exact Hmono_j_all]).
  Qed.


  (** [phase_rank_2_is_alloc1]: [CtlAlloc] is the unique phase of rank [2]. *)
  Lemma phase_rank_2_is_alloc1 (p : ctl_phase) :
    phase_rank p = 2 -> p = CtlAlloc.
  Proof.
    intro H.
    destruct p; cbn in H; try discriminate; auto.
  Qed.

  Lemma first_of (P : nat -> Prop) (n : nat) :
    (exists k, k <= n /\ P k) ->
    exists k, k <= n /\ P k /\ (forall j, j < k -> ~ P j).
  Proof.
    intro H.
    induction n as [| n' IH].
    - destruct H as [k Hk].
      destruct k as [| k'].
      + exists 0.
        now (repeat split; [lia | exact (proj2 Hk) | intros j Hj; lia]).
      + exfalso.
        destruct Hk as [Hkle _].
        lia.
    - destruct H as [k Hk].
      destruct k as [| k'].
      + exists 0.
        now (repeat split; [lia | exact (proj2 Hk) | intros j Hj; lia]).
      + destruct Hk as [Hkle Hp].
        assert (Hk'le : k' <= n'). { lia. }
        destruct (classic (exists k, k <= n' /\ P k)) as [Hexists | Hnexists].
        * pose proof (IH Hexists) as HIH.
          destruct HIH as [k Hk].
          exists k.
          now (repeat split; [lia | exact (proj1 (proj2 Hk)) | exact (proj2 (proj2 Hk))]).
        * exists (S n').
          assert (HPsn' : P (S n')).
          {
            assert (Hnot : ~(S k' <= n')).
            {
              intro Hle.
              apply Hnexists.
              exists (S k').
              split; auto.
            }
            assert (Hk'Sn' : S k' = S n'). { lia. }
            rewrite <- Hk'Sn'.
            exact Hp.
          }
          assert (HnoP : forall j, j < S n' -> ~ P j).
          {
            intros j Hj Hcontra.
            assert (Hjle : j <= n'). { lia. }
            apply Hnexists.
            exists j.
            split; auto.
          }
          now (repeat split; [lia | exact HPsn' | exact HnoP]).
  Qed.

  (** [completed_reduction_idle]: the endpoint of a completed reduction is
      in [CtlIdle]. *)
  Lemma completed_reduction_idle (s s' : Inf.t) :
    Inf.Core.completed_reduction s s' -> Inf.Ctrl.cu_ctl s' = CtlIdle.
  Proof.
    intros [n [_ [_ [Hidle _]]]].
    exact Hidle.
  Qed.

  (** [completed_reduction_witness]: a completed reduction is witnessed by a
      positive number of [Inf.step]s reaching [s']. *)
  Lemma completed_reduction_witness (s s' : Inf.t) :
    Inf.Core.completed_reduction s s' ->
    exists n, 0 < n /\ s' = iter Inf.step n s.
  Proof.
    intros [n [Hpos [Heq _]]].
    exists n.
    split; assumption.
  Qed.

  (** [first_idle_completed]: from a non-[CtlIdle] start, if [CtlIdle] is
      reached within [N] steps, then some first return [n <= N] is a
      completed reduction (first return, endpoint [CtlIdle], and
      [s <> iter Inf.step n s] by phase discrimination). *)
  Lemma first_idle_completed (s : Inf.t) (N : nat) :
    Inf.Ctrl.cu_ctl s <> CtlIdle -> 0 < N ->
    Inf.Ctrl.cu_ctl (iter Inf.step N s) = CtlIdle ->
    exists n, n <= N /\ Inf.Core.completed_reduction s (iter Inf.step n s).
  Proof.
    intros Hnonidle HN HIdleN.
    assert (Hex : exists k, k <= N /\ (0 < k /\ Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlIdle)).
    { exists N.
      split; [lia | split; assumption]. }
    destruct (first_of _ N Hex) as [k [Hkle [[Hkpos Hkidle] Hmin]]].
    exists k.
    split; [exact Hkle |].
    unfold Inf.Core.completed_reduction.
    exists k.
    repeat split.
    - exact Hkpos.
    - exact Hkidle.
    - intros Heq. apply Hnonidle. rewrite Heq. exact Hkidle.
    - intros j Hj Hidle_j. apply (Hmin j (proj2 Hj)). split; [lia | exact Hidle_j].
  Qed.

  (** [completed_reduction_cons]: prepending one non-[CtlIdle] step to a
      completed reduction from [Inf.step s] gives a completed reduction
      from [s] (the first return is the suffix's first return shifted by
      one; the [j = 1] case is excluded by the step's non-idleness). *)
  Lemma completed_reduction_cons (s : Inf.t) (k : nat) :
    Inf.Ctrl.cu_ctl (Inf.step s) <> CtlIdle ->
    Inf.Core.completed_reduction (Inf.step s) (iter Inf.step k (Inf.step s)) ->
    s <> iter Inf.step (1 + k) s ->
    Inf.Core.completed_reduction s (iter Inf.step (1 + k) s).
  Proof.
    intros Hstep_nonidle Hcomp Hneq.
    destruct Hcomp as [m [Hmpos [Hmeq [Hmidle [Hmneq Hmfirst]]]]].
    unfold Inf.Core.completed_reduction.
    exists (1 + m).
    assert (Hend : iter Inf.step (1 + k) s = iter Inf.step k (Inf.step s)).
    { rewrite (iter_add _ Inf.step 1 k s). reflexivity. }
    assert (Hendm : iter Inf.step (1 + m) s = iter Inf.step m (Inf.step s)).
    { rewrite (iter_add _ Inf.step 1 m s). reflexivity. }
    repeat split.
    - lia.
    - rewrite Hend.
      change (iter Inf.Core.step (1 + m) s) with (iter Inf.step (1 + m) s).
      rewrite Hendm. exact Hmeq.
    - rewrite Hend. exact Hmidle.
    - exact Hneq.
    - intros j Hj Hidle_j.
      destruct (Nat.eq_dec j 1) as [Hj1 | Hj1].
      + subst j. cbn in Hidle_j. apply Hstep_nonidle. exact Hidle_j.
      + assert (Hjgt : 1 < j) by lia.
        assert (Hjeq : j = 1 + (j - 1)) by lia.
        rewrite Hjeq in Hidle_j.
        change (iter Inf.Core.step (1 + (j - 1)) s) with (iter Inf.step (1 + (j - 1)) s) in Hidle_j.
        rewrite (iter_add _ Inf.step 1 (j - 1) s) in Hidle_j.
        cbn in Hidle_j.
        apply (Hmfirst (j - 1)).
        * lia.
        * exact Hidle_j.
  Qed.


  (** [iter_sticky]: a predicate preserved by [f] is preserved by [iter f n]. *)
  Lemma iter_sticky (f : Inf.t -> Inf.t) (P : Inf.t -> Prop) (a : Inf.t) (n : nat) :
    P a -> (forall x, P x -> P (f x)) -> P (iter f n a).
  Proof.
    intros HP Hstep.
    induction n as [| n' IH].
    - cbn. exact HP.
    - cbn.
      rewrite (iter_comm _ f n' a).
      apply (Hstep (iter f n' a)).
      exact IH.
  Qed.

  Lemma apply_alloc_invariant (s : Inf.t) (n : nat) :
    Inf.Ctrl.cu_ctl s = CtlApply ->
    (forall k, k <= n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlApply) ->
    Inf.Ctrl.cu_alloc (iter Inf.step n s) = Inf.Ctrl.cu_alloc s.
  Proof.
    generalize s as s0.
    induction n as [| n' IH].
    - intros s0 Hctl Hstay. cbn. reflexivity.
    - intros s0 Hctl Hstay.
      (* n = S n'. *)
      simpl.
      (* Goal: cu_alloc (iter step n' (step s0)) = cu_alloc s0 *)
      (* Apply IH to step s0. *)
      assert (Hctl_step : Inf.Ctrl.cu_ctl (Inf.step s0) = CtlApply).
      { cbn in Hstay.
        assert (H1 : 1 <= S n'). { lia. }
        exact (Hstay 1 H1). }
      assert (Hstay_step : forall k, k <= n' ->
        Inf.Ctrl.cu_ctl (iter Inf.step k (Inf.step s0)) = CtlApply).
      { intros k Hk.
        assert (Hk' : k + 1 <= S n'). { lia. }
        pose proof (Hstay (k + 1) Hk') as Hk''.
        assert (Hadd : k + 1 = S k). { lia. }
        rewrite Hadd in Hk''.
        cbn in Hk''.
        exact Hk''. }
      pose proof (IH (Inf.step s0) Hctl_step Hstay_step) as Halloc_step.
      (* Halloc_step : cu_alloc (iter step n' (step s0)) = cu_alloc (step s0). *)
      assert (Halloc_one : Inf.Ctrl.cu_alloc (Inf.step s0) = Inf.Ctrl.cu_alloc s0).
      { exact (Inf.step_preserves_alloc_in_apply s0 Hctl). }
      rewrite Halloc_step.
      rewrite Halloc_one.
      reflexivity.
  Qed.

  Lemma apply_alloc_invariant_lt (s : Inf.t) (n : nat) :
    Inf.Ctrl.cu_ctl s = CtlApply ->
    (forall k, k < n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlApply) ->
    Inf.Ctrl.cu_alloc (iter Inf.step n s) = Inf.Ctrl.cu_alloc s.
  Proof.
    intros Hctl Hstay.
    induction n as [| n' IH].
    - cbn. reflexivity.
    - (* n = S n'. *)
      assert (Hstay' : forall k, k < n' ->
        Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlApply).
      { intros k Hk.
        apply Hstay. lia. }
      pose proof (IH Hstay') as Halloc'.
      (* Halloc' : cu_alloc (iter step n' s) = cu_alloc s. *)
      assert (Hctln' : Inf.Ctrl.cu_ctl (iter Inf.step n' s) = CtlApply).
      { apply Hstay. lia. }
      assert (Hone : Inf.Ctrl.cu_alloc (Inf.step (iter Inf.step n' s)) =
                   Inf.Ctrl.cu_alloc (iter Inf.step n' s)).
      { exact (Inf.step_preserves_alloc_in_apply (iter Inf.step n' s) Hctln'). }
      (* iter step (S n') s = step (iter step n' s) by iter_S + iter_comm. *)
      assert (Hiter_S : iter Inf.step (S n') s = Inf.step (iter Inf.step n' s)).
      { exact (iter_step _ Inf.step n' s). }
      rewrite Hiter_S.
      rewrite Hone.
      exact Halloc'.
  Qed.

  Lemma free1_exit_alloc_eq_traj (s : Inf.t) (frst0 : Inf.Ctrl.PF.state) (n : nat) :
    Inf.Ctrl.cu_ctl s = CtlFree1 ->
    Inf.Ctrl.cu_proto s = Inf.Ctrl.PLFree frst0 ->
    (forall k, k < n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlFree1) ->
    0 < n ->
    Inf.Ctrl.cu_alloc (iter Inf.step n s) = snd (Inf.free_traj frst0 (Inf.Ctrl.cu_alloc s) n).
  Proof.
    intros Hctl Hproto Hstay Hnpos.
    assert (Hstay_le : forall k, k <= n - 1 -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlFree1).
    { intros k Hk.
      assert (Hklt : k < n). { lia. }
      exact (Hstay k Hklt). }
    pose proof (Inf.Core.joint_wiring_free1 s frst0 (n - 1) Hctl Hproto Hstay_le) as Hbridge.
    repeat (rewrite let_pair_eq in Hbridge).
    cbn in Hbridge.
    destruct Hbridge as [Hproto_mid Halloc_mid].
    change (Inf.Core.cu_sig s (n - 1)) with (iter Inf.step (n - 1) s) in Hproto_mid.
    change (Inf.Core.cu_sig s (n - 1)) with (iter Inf.step (n - 1) s) in Halloc_mid.
    assert (Hadd : S (n - 1) = n). { lia. }
    assert (Hsn_step : iter Inf.step n s = Inf.step (iter Inf.step (n - 1) s)).
    { assert (Hlhs : iter Inf.step n s = iter Inf.step (S (n - 1)) s).
      { f_equal. symmetry. exact Hadd. }
      rewrite Hlhs.
      rewrite (iter_step _ Inf.step (n - 1) s).
      reflexivity. }
    rewrite Hsn_step.
    assert (Hctl_sm : Inf.Ctrl.cu_ctl (iter Inf.step (n - 1) s) = CtlFree1).
    { exact (Hstay_le (n - 1) (le_n (n - 1))). }
    (* [cu_alloc (step st)] = [cu_alloc (cu_drive st)]: in every branch of
       [cu_step] the [cu_alloc] field is [cu_alloc (cu_drive st)]. Evaluated
       via [step_free1_eval] (robust: avoids the fragile [step]/[cu_step]
       unfold + let-zeta in this goal). *)
    assert (Halloc_step : Inf.Ctrl.cu_alloc (Inf.step (iter Inf.step (n - 1) s)) =
                         Inf.Ctrl.cu_alloc (Inf.Ctrl.cu_drive (iter Inf.step (n - 1) s))).
    { assert (Hph : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive (iter Inf.step (n - 1) s)) = CtlFree1).
      { unfold Inf.Ctrl.cu_drive.
        rewrite Hctl_sm.
        rewrite Hproto_mid.
        cbn.
        repeat (rewrite let_pair_eq).
        cbn.
        reflexivity. }
      rewrite (Inf.step_free1_eval (iter Inf.step (n - 1) s) Hph).
      destruct (Inf.Ctrl.ctl_free1_done (Inf.Ctrl.cu_drive (iter Inf.step (n - 1) s))).
      - simpl. reflexivity.
      - reflexivity. }
    rewrite Halloc_step.
    unfold Inf.Ctrl.cu_drive.
    rewrite Hctl_sm.
    rewrite Hproto_mid.
    cbn.
    repeat (rewrite let_pair_eq).
    cbn.
    rewrite Halloc_mid.
    (* Bridge via [snd (F (S (n-1)))], where [F k := free_traj frst0 (cu_alloc s) k]:
       LHS = snd (F (S (n-1))) by [free_traj_S] + [PF.Rp.step]; and
       snd (F (S (n-1))) = snd (F n) by [Hadd : S (n-1) = n]. *)
    transitivity (snd (Inf.free_traj frst0 (Inf.Ctrl.cu_alloc s) (S (n - 1)))).
    - (* LHS = snd (F (S (n-1))): expand the RHS via [free_traj_S]. *)
      rewrite (Inf.free_traj_S frst0 (Inf.Ctrl.cu_alloc s) (n - 1)).
      cbn.
      repeat (rewrite let_pair_eq).
      cbn.
      unfold Inf.Ctrl.PF.Rp.step.
      reflexivity.
    - (* snd (F (S (n-1))) = snd (F n): by [Hadd]. *)
      rewrite Hadd.
      reflexivity.
  Qed.

  Lemma free1_stay_until_exit (s : Inf.t) (frst0 : Inf.Ctrl.PF.state) (t : nat * nat) (n : nat) :
    Inf.Ctrl.cu_ctl s = CtlFree1 ->
    Inf.Ctrl.cu_proto s = Inf.Ctrl.PLFree frst0 ->
    fst (fst frst0) = CheckReady ->
    Inf.pf_aux frst0 = FreePending t ->
    Alloc.in_flight_alloc (Inf.Ctrl.cu_alloc s) = false ->
    Alloc.in_flight_free (Inf.Ctrl.cu_alloc s) = false ->
    (forall k, k <= n ->
       Inf.Ctrl.PF.Rq.req (Inf.pf_aux (fst (Inf.free_traj frst0 (Inf.Ctrl.cu_alloc s) k))) = Some t) ->
    0 < n ->
    fst (fst (fst (Inf.free_traj frst0 (Inf.Ctrl.cu_alloc s) n))) = CheckReady ->
    Inf.pf_aux (fst (Inf.free_traj frst0 (Inf.Ctrl.cu_alloc s) n)) = FreePending2 t ->
    (forall k, k < n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlFree1).
  Proof.
    intros Hctl Hproto Hph0 Haux0 Halloc0 Hfree0 Hreq Hpos Hphn Hauxn.
    (* Step 1: the aux is [FreePending] at step [n-1] (the first free ack is
       consumed at the transition [n-1 -> n]). *)
    pose proof (Inf.free_traj_fp2_checkready_first_ack t frst0 (Inf.Ctrl.cu_alloc s) n
               Hph0 Haux0 Halloc0 Hfree0 Hreq Hpos Hphn Hauxn) as Hfp.
    (* Hfp : pf_aux (fst (free_traj frst0 (cu_alloc s) (n - 1))) = FreePending t.
       [FreePending] has progress 0, hence [pf_is_pending2] is [false]. *)
    assert (Hpend_false :
           Inf.pf_is_pending2 (fst (Inf.free_traj frst0 (Inf.Ctrl.cu_alloc s) (n - 1))) = false).
    {
      unfold Inf.pf_is_pending2.
      rewrite Hfp.
      cbn.
      reflexivity.
    }
    (* Step 2: the aux is [FreePending] for every step [j <= n-1] (backward
       propagation along the trajectory). *)
    pose proof (Inf.pf_is_pending2_backward frst0 (Inf.Ctrl.cu_alloc s) (n - 1) Hpend_false)
      as Hback.
    (* Hback : forall j, j <= n - 1 ->
                pf_is_pending2 (fst (free_traj frst0 (cu_alloc s) j)) = false. *)
    (* Step 3: the machine stays in [CtlFree1] while the aux is [FreePending]. *)
    pose proof (Inf.free1_stay_when_pending s frst0 (n - 1) Hctl Hproto Hback) as Hstay.
    (* Hstay : forall j, j <= n - 1 -> cu_ctl (iter step j s) = CtlFree1.
       [j <= n - 1] is [j < n] (with [0 < n]). *)
    intros k Hk.
    apply Hstay.
    lia.
  Qed.

  Lemma pstep_req_held_freepending (frst : Inf.Ctrl.PF.state) (alloc : Alloc.t)
      (FT : nat * nat) :
    Inf.pf_aux frst = FreePending FT ->
      Inf.Ctrl.PF.Rq.req (Inf.pf_aux (fst (Inf.Ctrl.PF.pstep frst alloc))) = Some FT.
  Proof.
    intros Haux.
    destruct frst as [[ph aux] alloc0].
    cbn in Haux.
    subst aux.
    destruct FT as [b0 sz0].
    destruct ph.
    - (* CheckReady: aux_next = Rq.step (FreePending (b0, sz0)) = FreePending (b0, sz0). *)
      cbn.
      repeat (rewrite let_pair_eq).
      cbn.
      reflexivity.
    - (* Request: aux_next = Rq.step (FreePending (b0, sz0)) = FreePending (b0, sz0). *)
      cbn.
      repeat (rewrite let_pair_eq).
      cbn.
      reflexivity.
    - (* Wait: aux_next = Rq.step (FreePending (b0, sz0)) = FreePending (b0, sz0). *)
      cbn.
      repeat (rewrite let_pair_eq).
      cbn.
      reflexivity.
    - (* Done: aux_next = Rq.consume (FreePending (b0, sz0)) s (if ack) or FreePending (b0, sz0). *)
      cbn.
      repeat (rewrite let_pair_eq).
      cbn.
      destruct (Inf.Ctrl.PF.Rp.out alloc (Some (b0, sz0))) as [s |].
      + (* ack: aux_next = FreePending2 (b0, sz0). *)
        cbn.
        reflexivity.
      + (* no ack: aux_next = FreePending (b0, sz0). *)
        cbn.
        reflexivity.
  Qed.

  Lemma req_held_along_free_traj (s1 : Inf.t) (n2 : nat)
      (Hfirst_pend2 : forall k, k < n2 ->
         Inf.pf_is_pending2 (fst (Inf.free_traj (Inf.Ctrl.init_free_proto s1) (Inf.Ctrl.cu_alloc s1) k)) = false) :
    forall k, k <= n2 ->
      Inf.Ctrl.PF.Rq.req (Inf.pf_aux (fst (Inf.free_traj (Inf.Ctrl.init_free_proto s1) (Inf.Ctrl.cu_alloc s1) k)))
      = Some (Inf.Ctrl.free_target s1).
  Proof.
    set (FT := Inf.Ctrl.free_target s1).
    change (forall k, k <= n2 ->
             Inf.Ctrl.PF.Rq.req (Inf.pf_aux (fst (Inf.free_traj (Inf.Ctrl.init_free_proto s1) (Inf.Ctrl.cu_alloc s1) k)))
             = Some FT).
    induction n2 as [| n2' IH].
    - (* n2 = 0: k = 0; aux_0 = FreePending FT. *)
      intros k Hk.
      assert (Hk0 : k = 0). { lia. }
      subst k.
      change (Inf.free_traj (Inf.Ctrl.init_free_proto s1) (Inf.Ctrl.cu_alloc s1) 0)
        with ((Inf.Ctrl.init_free_proto s1), (Inf.Ctrl.cu_alloc s1)).
      change (Inf.Ctrl.init_free_proto s1)
        with (CheckReady, FreePending FT, Inf.Ctrl.cu_alloc s1).
      destruct FT as [b0 sz0].
      cbn.
      reflexivity.
    - (* n2 = S n2': k <= S n2' splits into k <= n2' or k = S n2'. *)
      intros k Hk.
      assert (Hprem : forall j, j < n2' ->
               Inf.pf_is_pending2 (fst (Inf.free_traj (Inf.Ctrl.init_free_proto s1) (Inf.Ctrl.cu_alloc s1) j)) = false).
      { intros j Hj. apply Hfirst_pend2. lia. }
      assert (Hk_split : k <= n2' \/ k = S n2'). { lia. }
      destruct Hk_split as [Hkle | Hkeq].
      + (* k <= n2': by IH. *)
        exact (IH Hprem k Hkle).
      + (* k = S n2': one pstep from n2'. *)
        subst k.
        rewrite (Inf.free_traj_S (Inf.Ctrl.init_free_proto s1) (Inf.Ctrl.cu_alloc s1) n2').
        repeat (rewrite let_pair_eq).
        cbn.
        (* Goal: Rq.req (pf_aux (fst (PF.pstep (fst (free_traj ... n2'))
             (snd (free_traj ... n2'))))) = Some FT. *)
        assert (Haux_n2' : Inf.pf_aux (fst (Inf.free_traj (Inf.Ctrl.init_free_proto s1) (Inf.Ctrl.cu_alloc s1) n2'))
                           = FreePending FT).
        {
          destruct (Inf.free_traj (Inf.Ctrl.init_free_proto s1) (Inf.Ctrl.cu_alloc s1) n2')
            as [[[ph1 aux1] A1pf] A1] eqn:HT1.
          assert (Hreq_n2' : Inf.Ctrl.PF.Rq.req (Inf.pf_aux (fst (Inf.free_traj (Inf.Ctrl.init_free_proto s1) (Inf.Ctrl.cu_alloc s1) n2'))) = Some FT).
          { exact (IH Hprem n2' (le_n n2')). }
          rewrite HT1 in Hreq_n2'.
          cbn in Hreq_n2'.
          assert (Hnot_pend2 : Inf.pf_is_pending2 (fst (Inf.free_traj (Inf.Ctrl.init_free_proto s1) (Inf.Ctrl.cu_alloc s1) n2')) = false).
          { apply Hfirst_pend2. lia. }
          rewrite HT1 in Hnot_pend2.
          cbn in Hnot_pend2.
          cbn.
          (* Goal: aux1 = FreePending FT.
             Hreq_n2' : Rq.req aux1 = Some FT.
             Hnot_pend2 : pf_is_pending2 ((ph1, aux1), A1pf) = false. *)
          destruct aux1 as [b_sz | b_sz2 |].
          + (* FreePending b_sz: show b_sz = FT. *)
            destruct b_sz as [b1 sz1].
            cbn in Hreq_n2'.
            injection Hreq_n2'.
            intros Hpair.
            rewrite Hpair.
            reflexivity.
          + (* FreePending2 b_sz2: contradicts Hnot_pend2. *)
            cbn in Hnot_pend2.
            discriminate Hnot_pend2.
          + (* Freed: contradicts Hreq_n2'. *)
            cbn in Hreq_n2'.
            discriminate Hreq_n2'.
        }
        exact (pstep_req_held_freepending
               (fst (Inf.free_traj (Inf.Ctrl.init_free_proto s1) (Inf.Ctrl.cu_alloc s1) n2'))
               (snd (Inf.free_traj (Inf.Ctrl.init_free_proto s1) (Inf.Ctrl.cu_alloc s1) n2'))
               FT Haux_n2').
  Qed.

  (** ** Free-suffix schemes (98-S4). *)
  (* The [CtlFree1 -> CtlFree2 -> CtlSave -> CtlIdle] tail was re-proved,
     with the same trajectory / quiescence / [well_configured] carry-through,
     inside [unit_progress_CtlFree1], [unit_progress_CtlApply] and
     [unit_progress_CtlReduce] (and inside [reduce_suffix_tight], whose
     proof was otherwise a copy of [unit_progress_CtlReduce]).  The two
     lemmas below factor that tail once, parameterized only by the
     [CtlFree1] / [CtlFree2] entry state and its phase bound:
     [free2_suffix] returns the [CtlFree2] entry's [PF] step-bound plus the
     one [CtlSave] cycle, and [free1_suffix] returns the [CtlFree1] entry's
     [PF] step-bound plus the (unstepped) [PF] bound at the same entry --
     the latter upper-bounds the [free2] entry's step-bound, via
     [free_traj_cb_decreasing] and [cycle_bound_step_mono].  Both return a
     raw [CtlIdle] endpoint (not a [completed_reduction]) so callers that
     reach the free tail from an earlier phase can still take the first
     idle return from their own start state.  Every caller then discharges
     [n <= global_cycle_bound] from the tight bound, using
     [pf_cycle_bound_step_le_chain] / [Alloc.cycle_bound_reachable_le]
     (the free bounds are capped by the two [Alloc.init_cycle_bound]
     summands of [global_cycle_bound]); no phase bound is weakened.  [CtlFree2] and
     [CtlFree1] are direct instances; [CtlApply] and [CtlReduce] reach the
     [CtlFree1] instance after their first leg. *)

  (** [pf_cycle_bound_step_le_chain]: at a [reachable] allocator state, the
      [PF] step-bound is capped by [Alloc.init_cycle_bound] (via
      [Alloc.cycle_bound_step_mono] and [Alloc.cycle_bound_reachable_le]).
      This is the cap form of the former [alloc_chain] chain bound, matching
      the constant [Alloc.init_cycle_bound] summands of
      [Inf.Core.global_cycle_bound]. *)
  Lemma pf_cycle_bound_step_le_chain (a : Alloc.t) :
    Alloc.reachable a ->
    Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.PF.Rp.step a None) (Some (0, 0))
    <= Alloc.init_cycle_bound.
  Proof.
    intro Ha.
    unfold Inf.Ctrl.PF.Rp.cycle_bound, Inf.Ctrl.PF.Rp.step.
    apply Nat.le_trans with (Alloc.cycle_bound a None (Some (0, 0))).
    - exact (Alloc.cycle_bound_step_mono a None None None (Some (0, 0))).
    - exact (Alloc.cycle_bound_reachable_le a Ha None (Some (0, 0))).
  Qed.

  (** The free-suffix tight bounds, discharged against [global_cycle_bound]
      when the suffix entry has the same allocator as the start state
      (the allocator is undriven in [CtlReduce] / [CtlApply], and trivially
      equal at a [CtlFree1] / [CtlFree2] start) and that allocator is
      [reachable] (from [well_configured]'s [parts_reachable]).  Both [PF]
      summands are capped by [Alloc.init_cycle_bound] via
      [pf_cycle_bound_step_le_chain] / [Alloc.cycle_bound_reachable_le],
      matching the two [Alloc.init_cycle_bound] summands of the global bound. *)
  Lemma free2_tight_le_global (s e : Inf.t) :
    Inf.Ctrl.cu_alloc e = Inf.Ctrl.cu_alloc s ->
    Alloc.reachable (Inf.Ctrl.cu_alloc s) ->
    Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc e) None) (Some (0, 0)) + 4
    <= Inf.Core.global_cycle_bound s.
  Proof.
    intros Heq Hreach.
    assert (Hreach_e : Alloc.reachable (Inf.Ctrl.cu_alloc e)).
    { rewrite Heq. exact Hreach. }
    pose proof (pf_cycle_bound_step_le_chain (Inf.Ctrl.cu_alloc e) Hreach_e) as Hstep.
    unfold Inf.Core.global_cycle_bound.
    lia.
  Qed.

  Lemma free1_tight_le_global (s e : Inf.t) :
    Inf.Ctrl.cu_alloc e = Inf.Ctrl.cu_alloc s ->
    Alloc.reachable (Inf.Ctrl.cu_alloc s) ->
    Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc e) None) (Some (0, 0))
    + Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc e) (Some (0, 0)) + 7
    <= Inf.Core.global_cycle_bound s.
  Proof.
    intros Heq Hreach.
    assert (Hreach_e : Alloc.reachable (Inf.Ctrl.cu_alloc e)).
    { rewrite Heq. exact Hreach. }
    pose proof (pf_cycle_bound_step_le_chain (Inf.Ctrl.cu_alloc e) Hreach_e) as Hstep.
    assert (Hunstep : Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc e) (Some (0, 0))
                      <= Alloc.init_cycle_bound).
    { unfold Inf.Ctrl.PF.Rp.cycle_bound.
      exact (Alloc.cycle_bound_reachable_le (Inf.Ctrl.cu_alloc e) Hreach_e
               None (Some (0, 0))). }
    unfold Inf.Core.global_cycle_bound.
    lia.
  Qed.

  (** The [CtlApply] first leg ([Processor.cycle_bound] at the start) plus a
      [free1_suffix] tight bound at an entry with the same allocator, against
      [global_cycle_bound]: the processor bound is capped by
      [Processor.init_cycle_bound] (the seeded processor at a [CtlApply]
      entry) and the two free bounds by the two [Alloc.init_cycle_bound]
      summands (via [Alloc.reachable], from [parts_reachable]). *)
  Lemma proc_plus_free1_tight_le_global (s e : Inf.t) :
    Inf.Ctrl.cu_alloc e = Inf.Ctrl.cu_alloc s ->
    Alloc.reachable (Inf.Ctrl.cu_alloc s) ->
    Processor.cycle_bound (Inf.Ctrl.cu_proc s) true <= Processor.init_cycle_bound ->
    Processor.cycle_bound (Inf.Ctrl.cu_proc s) true
    + (Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc e) None) (Some (0, 0))
       + Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc e) (Some (0, 0)) + 7)
    <= Inf.Core.global_cycle_bound s.
  Proof.
    intros Heq Hreach Hproc.
    assert (Hreach_e : Alloc.reachable (Inf.Ctrl.cu_alloc e)).
    { rewrite Heq. exact Hreach. }
    pose proof (pf_cycle_bound_step_le_chain (Inf.Ctrl.cu_alloc e) Hreach_e) as Hstep.
    assert (Hunstep : Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc e) (Some (0, 0))
                      <= Alloc.init_cycle_bound).
    { unfold Inf.Ctrl.PF.Rp.cycle_bound.
      exact (Alloc.cycle_bound_reachable_le (Inf.Ctrl.cu_alloc e) Hreach_e
               None (Some (0, 0))). }
    unfold Inf.Core.global_cycle_bound.
    lia.
  Qed.

  Lemma free2_suffix (s : Inf.t) :
    Inf.Core.well_configured s ->
    Inf.Ctrl.cu_ctl s = CtlFree2 ->
    exists n,
      0 < n
      /\ n <= Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s) None) (Some (0, 0)) + 4
      /\ Inf.Ctrl.cu_ctl (iter Inf.step n s) = CtlIdle.
  Proof.
    intros Hwc Hctl.
    assert (Hwc_orig : Inf.Core.well_configured s). { exact Hwc. }
    unfold Inf.Core.well_configured in Hwc.
    rewrite Hctl in Hwc.
    cbn in Hwc.
    destruct Hwc as [_ [_ Hexist]].
    destruct Hexist as [[frst0 [p [Hproto [Haux Hphase]]]] [_ [_ _]]].
    pose proof (Inf.free2_progress s frst0 p Hwc_orig Hctl Hproto Haux Hphase) as Hf2.
    destruct Hf2 as [n1 [Hn1 Hctl1]].
    set (s1 := iter Inf.step n1 s).
    assert (Hctl_s1 : Inf.Ctrl.cu_ctl s1 = CtlSave). { exact Hctl1. }
    assert (Hsave : Inf.Ctrl.cu_ctl (Inf.step s1) = CtlIdle).
    { exact (Inf.save_progress s1 Hctl_s1). }
    exists (n1 + 1).
    repeat split.
    - lia.
    - lia.
    - assert (Hiter : iter Inf.step (n1 + 1) s = Inf.step (iter Inf.step n1 s)).
      { assert (Hadd : n1 + 1 = S n1). { lia. }
        rewrite Hadd.
        rewrite (iter_step _ Inf.step n1 s).
        reflexivity. }
      rewrite Hiter.
      exact Hsave.
  Qed.

  Lemma cu_drive_mem_carry (st : Inf.t) :
    Inf.Ctrl.cu_ctl st <> CtlPrepare -> Inf.Ctrl.cu_ctl st <> CtlApply ->
    Inf.Ctrl.cu_mem (Inf.Ctrl.cu_drive st) = Inf.Ctrl.cu_mem st.
  Proof.
    intros Hp Ha. unfold Inf.Ctrl.cu_drive.
    destruct (Inf.Ctrl.cu_ctl st) eqn:Hc.
    all: try (exfalso; apply Hp; reflexivity).
    all: try (exfalso; apply Ha; reflexivity).
    all: destruct (Inf.Ctrl.cu_proto st) as [| gst | ast | frst | sst]; cbn.
    all: try (destruct (Inf.Ctrl.PG.pstep gst (Inf.Ctrl.cu_stor st)); reflexivity).
    all: try (destruct (Inf.Ctrl.PA.pstep ast (Inf.Ctrl.cu_alloc st)); reflexivity).
    all: try (destruct (Inf.Ctrl.PF.pstep frst (Inf.Ctrl.cu_alloc st)); reflexivity).
    all: try (destruct (Inf.Ctrl.PS.pstep sst (Inf.Ctrl.cu_stor st)); reflexivity).
    all: reflexivity.
  Qed.

  Lemma step_mem_eq_drive (st : Inf.t) :
    Inf.Ctrl.cu_mem (Inf.step st) = Inf.Ctrl.cu_mem (Inf.Ctrl.cu_drive st).
  Proof.
    unfold Inf.step, Inf.Core.step.
    unfold Inf.Ctrl.cu_step.
    cbv zeta.
    destruct (Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive st)) eqn:Hc;
      cbn [Inf.Ctrl.cu_mem]; try reflexivity;
      try (destruct (Inf.Ctrl.ctl_has_reducible_pair (Inf.Ctrl.cu_drive st)); reflexivity);
      try (destruct (Inf.Ctrl.ctl_get_done (Inf.Ctrl.cu_drive st)); reflexivity);
      try (destruct (Inf.Ctrl.ctl_prepare_done (Inf.Ctrl.cu_drive st)); reflexivity);
      try (destruct (Inf.Ctrl.ctl_alloc_done (Inf.Ctrl.cu_drive st)); reflexivity);
      try (destruct (Inf.Ctrl.ctl_reduce_done (Inf.Ctrl.cu_drive st)); reflexivity);
      try (destruct (Inf.Ctrl.ctl_apply_done (Inf.Ctrl.cu_drive st)); reflexivity);
      try (destruct (Inf.Ctrl.ctl_free1_done (Inf.Ctrl.cu_drive st)); reflexivity);
      try (destruct (Inf.Ctrl.ctl_free2_done (Inf.Ctrl.cu_drive st)); reflexivity);
      reflexivity.
  Qed.

  Lemma iter_mem_carry (s : Inf.t) (n : nat) :
    (forall k, k < n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) <> CtlPrepare /\
                        Inf.Ctrl.cu_ctl (iter Inf.step k s) <> CtlApply) ->
    Inf.Ctrl.cu_mem (iter Inf.step n s) = Inf.Ctrl.cu_mem s.
  Proof.
    intros Hstay. induction n as [| n IH].
    - cbn. reflexivity.
    - assert (Hstay' : forall k, k < n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) <> CtlPrepare /\
                                 Inf.Ctrl.cu_ctl (iter Inf.step k s) <> CtlApply).
      { intros k Hk. apply Hstay. lia. }
      rewrite (iter_step _ Inf.step n s).
      rewrite step_mem_eq_drive.
      assert (Hn : Inf.Ctrl.cu_ctl (iter Inf.step n s) <> CtlPrepare /\
                   Inf.Ctrl.cu_ctl (iter Inf.step n s) <> CtlApply).
      { apply Hstay. lia. }
      rewrite (cu_drive_mem_carry (iter Inf.step n s) (proj1 Hn) (proj2 Hn)).
      exact (IH Hstay').
  Qed.

  Lemma step_apply_eval (st : Inf.t) :
    Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive st) = CtlApply ->
    Inf.step st =
      if Inf.Ctrl.ctl_apply_done (Inf.Ctrl.cu_drive st)
      then Inf.Ctrl.mkCuState CtlFree1 (Inf.Ctrl.PLFree (Inf.Ctrl.init_free_proto (Inf.Ctrl.cu_drive st)))
           (Inf.Ctrl.cu_alloc (Inf.Ctrl.cu_drive st)) (Inf.Ctrl.cu_stor (Inf.Ctrl.cu_drive st))
           (Inf.Ctrl.cu_load (Inf.Ctrl.cu_drive st)) (Inf.Ctrl.cu_red (Inf.Ctrl.cu_drive st))
           (Inf.Ctrl.cu_proc (Inf.Ctrl.cu_drive st)) (Inf.Ctrl.cu_rhs (Inf.Ctrl.cu_drive st))
           (Inf.Ctrl.cu_mem (Inf.Ctrl.cu_drive st))
      else Inf.Ctrl.cu_drive st.
  Proof.
    intro Hph.
    unfold Inf.step, Inf.Core.step.
    unfold Inf.Ctrl.cu_step.
    cbv zeta.
    rewrite Hph.
    cbn.
    reflexivity.
  Qed.

  Lemma apply_proto_stay (s : Inf.t) (k : nat) :
    Inf.Ctrl.cu_ctl s = CtlApply ->
    Inf.Ctrl.cu_proto s = Inf.Ctrl.PLNone ->
    (forall j, j <= k -> Inf.Ctrl.cu_ctl (iter Inf.step j s) = CtlApply) ->
    Inf.Ctrl.cu_proto (iter Inf.step k s) = Inf.Ctrl.PLNone.
  Proof.
    intros Hctl Hproto Hstay.
    induction k as [| k IH].
    - cbn. exact Hproto.
    - assert (Hproto_k : Inf.Ctrl.cu_proto (iter Inf.step k s) = Inf.Ctrl.PLNone).
      { apply IH. intros j Hj. apply Hstay. lia. }
      assert (Hctl_k : Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlApply).
      { apply Hstay. lia. }
      assert (Hctl_S : Inf.Ctrl.cu_ctl (iter Inf.step (S k) s) = CtlApply).
      { apply Hstay. lia. }
      rewrite (iter_step _ Inf.step k s) in Hctl_S |- *.
      assert (Hph : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive (iter Inf.step k s)) = CtlApply).
      { rewrite (Inf.cu_drive_preserves_ctl (iter Inf.step k s)). exact Hctl_k. }
      rewrite (step_apply_eval (iter Inf.step k s) Hph) in Hctl_S |- *.
      destruct (Inf.Ctrl.ctl_apply_done (Inf.Ctrl.cu_drive (iter Inf.step k s))) eqn:Ed.
      + exfalso. cbn in Hctl_S. discriminate Hctl_S.
      + unfold Inf.Ctrl.cu_drive. rewrite Hctl_k, Hproto_k. cbn. reflexivity.
  Qed.

  Lemma apply_iter_pair (s : Inf.t) (n : nat) :
    Inf.Ctrl.cu_ctl s = CtlApply ->
    Inf.Ctrl.cu_proto s = Inf.Ctrl.PLNone ->
    (forall k, k < n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlApply) ->
    (Inf.Ctrl.cu_proc (iter Inf.step n s), Inf.Ctrl.cu_mem (iter Inf.step n s))
      = Processor.joint_traj n (Inf.Ctrl.cu_proc s) (Inf.Ctrl.cu_mem s).
  Proof.
    intros Hctl Hproto Hstay.
    induction n as [| n IH].
    - cbn. reflexivity.
    - assert (Hpair_n : (Inf.Ctrl.cu_proc (iter Inf.step n s), Inf.Ctrl.cu_mem (iter Inf.step n s))
          = Processor.joint_traj n (Inf.Ctrl.cu_proc s) (Inf.Ctrl.cu_mem s)).
      { apply IH. intros k Hk. apply Hstay. lia. }
      assert (Hctl_n : Inf.Ctrl.cu_ctl (iter Inf.step n s) = CtlApply).
      { apply Hstay. lia. }
      assert (Hproto_n : Inf.Ctrl.cu_proto (iter Inf.step n s) = Inf.Ctrl.PLNone).
      { apply (apply_proto_stay s n Hctl Hproto).
        intros j Hj. apply Hstay. lia. }
      rewrite (iter_step _ Inf.step n s).
      assert (Hph : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive (iter Inf.step n s)) = CtlApply).
      { rewrite (Inf.cu_drive_preserves_ctl (iter Inf.step n s)). exact Hctl_n. }
      rewrite (step_apply_eval (iter Inf.step n s) Hph).
      rewrite Processor.joint_traj_S.
      destruct (Inf.Ctrl.ctl_apply_done (Inf.Ctrl.cu_drive (iter Inf.step n s))) eqn:Ed;
        cbn [Inf.Ctrl.cu_proc Inf.Ctrl.cu_mem].
      + assert (Hdrive : (Inf.Ctrl.cu_proc (Inf.Ctrl.cu_drive (iter Inf.step n s)),
                          Inf.Ctrl.cu_mem (Inf.Ctrl.cu_drive (iter Inf.step n s)))
          = Processor.joint_step (Inf.Ctrl.cu_proc (iter Inf.step n s),
                                 Inf.Ctrl.cu_mem (iter Inf.step n s))).
        { unfold Inf.Ctrl.cu_drive. rewrite Hctl_n, Hproto_n. cbn. reflexivity. }
        rewrite Hdrive. rewrite Hpair_n. reflexivity.
      + assert (Hdrive : (Inf.Ctrl.cu_proc (Inf.Ctrl.cu_drive (iter Inf.step n s)),
                          Inf.Ctrl.cu_mem (Inf.Ctrl.cu_drive (iter Inf.step n s)))
          = Processor.joint_step (Inf.Ctrl.cu_proc (iter Inf.step n s),
                                 Inf.Ctrl.cu_mem (iter Inf.step n s))).
        { unfold Inf.Ctrl.cu_drive. rewrite Hctl_n, Hproto_n. cbn. reflexivity. }
        rewrite Hdrive. rewrite Hpair_n. reflexivity.
  Qed.

  Lemma apply_exit_mem_quiescent (s : Inf.t) (d : ApplyDesc ctx.A ctx.P)
      (st0 : Stor.t) (n : nat) :
    Inf.Ctrl.cu_ctl s = CtlApply ->
    Inf.Ctrl.cu_proto s = Inf.Ctrl.PLNone ->
    Inf.Ctrl.cu_proc s = Processor.init d st0 ->
    MemClk.in_flight_write (Inf.Ctrl.cu_mem s) = false ->
    MemClk.in_flight_read (Inf.Ctrl.cu_mem s) = false ->
    (forall k, k < n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlApply) ->
    Inf.Ctrl.cu_ctl (iter Inf.step n s) = CtlFree1 ->
    MemClk.in_flight_write (Inf.Ctrl.cu_mem (iter Inf.step n s)) = false /\
    MemClk.in_flight_read (Inf.Ctrl.cu_mem (iter Inf.step n s)) = false.
  Proof.
    intros Hctl Hproto Hproc_init Hwr Hrd Hstay Hend.
    assert (Hn0 : n <> 0).
    { intro Hn0. subst n. cbn in Hend. rewrite Hctl in Hend. discriminate Hend. }
    assert (Hpair : (Inf.Ctrl.cu_proc (iter Inf.step n s), Inf.Ctrl.cu_mem (iter Inf.step n s))
        = Processor.joint_traj n (Inf.Ctrl.cu_proc s) (Inf.Ctrl.cu_mem s)).
    { apply (apply_iter_pair s n Hctl Hproto Hstay). }
    rewrite Hproc_init in Hpair.
    (* Done at the exit: the last step fired [ctl_apply_done]. *)
    assert (Hn_pos : 0 < n). { lia. }
    assert (Hlast : Inf.Ctrl.cu_ctl (iter Inf.step (n - 1) s) = CtlApply).
    { apply Hstay. lia. }
    assert (Hproto_last : Inf.Ctrl.cu_proto (iter Inf.step (n - 1) s) = Inf.Ctrl.PLNone).
    { apply (apply_proto_stay s (n - 1) Hctl Hproto).
      intros j Hj. apply Hstay. lia. }
    assert (Hph : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive (iter Inf.step (n - 1) s)) = CtlApply).
    { rewrite (Inf.cu_drive_preserves_ctl (iter Inf.step (n - 1) s)). exact Hlast. }
    assert (Hstep_n : iter Inf.step n s = Inf.step (iter Inf.step (n - 1) s)).
    { assert (Hadd : n = S (n - 1)). { lia. }
      rewrite Hadd at 1. rewrite (iter_step _ Inf.step (n - 1) s). reflexivity. }
    rewrite Hstep_n in Hend.
    rewrite (step_apply_eval (iter Inf.step (n - 1) s) Hph) in Hend.
    destruct (Inf.Ctrl.ctl_apply_done (Inf.Ctrl.cu_drive (iter Inf.step (n - 1) s))) eqn:Ed.
    - assert (Hdone : Processor.done (Inf.Ctrl.cu_proc (Inf.Ctrl.cu_drive (iter Inf.step (n - 1) s))) = true).
      { exact Ed. }
      assert (Hpair_last : (Inf.Ctrl.cu_proc (iter Inf.step (n - 1) s),
                            Inf.Ctrl.cu_mem (iter Inf.step (n - 1) s))
          = Processor.joint_traj (n - 1) (Inf.Ctrl.cu_proc s) (Inf.Ctrl.cu_mem s)).
      { apply (apply_iter_pair s (n - 1) Hctl Hproto).
        intros k Hk. apply Hstay. lia. }
      rewrite Hproc_init in Hpair_last.
      assert (Hdrive_pair : (Inf.Ctrl.cu_proc (Inf.Ctrl.cu_drive (iter Inf.step (n - 1) s)),
                             Inf.Ctrl.cu_mem (Inf.Ctrl.cu_drive (iter Inf.step (n - 1) s)))
          = Processor.joint_step (Inf.Ctrl.cu_proc (iter Inf.step (n - 1) s),
                                 Inf.Ctrl.cu_mem (iter Inf.step (n - 1) s))).
      { unfold Inf.Ctrl.cu_drive. rewrite Hlast, Hproto_last. cbn. reflexivity. }
      assert (Hdone_traj : Processor.done (fst (Processor.joint_traj n (Processor.init d st0)
                                             (Inf.Ctrl.cu_mem s))) = true).
      { assert (Hfst : Inf.Ctrl.cu_proc (Inf.Ctrl.cu_drive (iter Inf.step (n - 1) s))
                = fst (Processor.joint_traj n (Processor.init d st0) (Inf.Ctrl.cu_mem s))).
        { assert (Hn_eq : n = S (n - 1)). { lia. }
          rewrite Hn_eq at 2. rewrite Processor.joint_traj_S.
          rewrite <- Hpair_last.
          exact (f_equal fst Hdrive_pair). }
        rewrite <- Hfst. exact Hdone. }
      split.
      + assert (Hreq : Processor.wr_req (fst (Processor.joint_traj n (Processor.init d st0)
                                          (Inf.Ctrl.cu_mem s))) = None).
        { apply (Processor.wr_req_none_when_done (fst (Processor.joint_traj n
            (Processor.init d st0) (Inf.Ctrl.cu_mem s))) Hdone_traj). }
        pose proof (Processor.joint_wr_req_none_write_quiescent d st0 (Inf.Ctrl.cu_mem s) n Hwr Hreq)
          as Hqw.
        assert (Hmem_traj : Inf.Ctrl.cu_mem (iter Inf.step n s)
          = snd (Processor.joint_traj n (Processor.init d st0) (Inf.Ctrl.cu_mem s))).
        { exact (f_equal snd Hpair). }
        rewrite Hmem_traj. exact Hqw.
      + pose proof (Processor.joint_read_quiescent d st0 (Inf.Ctrl.cu_mem s) n Hrd) as Hqr.
        assert (Hmem_traj : Inf.Ctrl.cu_mem (iter Inf.step n s)
          = snd (Processor.joint_traj n (Processor.init d st0) (Inf.Ctrl.cu_mem s))).
        { exact (f_equal snd Hpair). }
        rewrite Hmem_traj. exact Hqr.
    - exfalso. rewrite Hph in Hend. discriminate Hend.
  Qed.

  Lemma free1_drive_mem (s : Inf.t) :
    Inf.Ctrl.cu_ctl s = CtlFree1 ->
    Inf.Ctrl.cu_mem (Inf.Ctrl.cu_drive s) = Inf.Ctrl.cu_mem s.
  Proof.
    intros Hctl. unfold Inf.Ctrl.cu_drive.
    destruct (Inf.Ctrl.cu_proto s) as [| gst | ast | frst | sst]; rewrite Hctl; cbn.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - destruct (Inf.Ctrl.PF.pstep frst (Inf.Ctrl.cu_alloc s)); reflexivity.
    - reflexivity.
  Qed.

  Lemma free1_step_mem (s : Inf.t) :
    Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive s) = CtlFree1 ->
    Inf.Ctrl.cu_mem (Inf.step s) = Inf.Ctrl.cu_mem s.
  Proof.
    intro Hph.
    assert (Hctl : Inf.Ctrl.cu_ctl s = CtlFree1).
    { rewrite <- (Inf.cu_drive_preserves_ctl s). exact Hph. }
    rewrite (Inf.step_free1_eval s Hph).
    destruct (Inf.Ctrl.ctl_free1_done (Inf.Ctrl.cu_drive s)); cbn;
      rewrite (free1_drive_mem s Hctl); reflexivity.
  Qed.

  Lemma free1_iter_mem (s : Inf.t) (n : nat) :
    Inf.Ctrl.cu_ctl s = CtlFree1 ->
    (forall k, k < n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlFree1) ->
    Inf.Ctrl.cu_mem (iter Inf.step n s) = Inf.Ctrl.cu_mem s.
  Proof.
    intros Hctl Hstay.
    induction n as [| n' IH].
    - cbn. reflexivity.
    - rewrite (iter_step _ Inf.step n' s).
      rewrite (free1_step_mem (iter Inf.step n' s)).
      + apply IH. intros k Hk. apply Hstay. lia.
      + rewrite (Inf.cu_drive_preserves_ctl (iter Inf.step n' s)).
        apply Hstay. lia.
  Qed.

  (** [parts_reachable_iter]: [parts_reachable] (the [well_configured]
      reachability conjunct) is preserved by [Inf.step] iteration.  The
      single-step fact is the [MakeCore]-internal [parts_reachable_step],
      which is not exported through [CoreSig]; this local copy proves it
      from [cu_step] / [cu_drive] directly, as in [MakeCore]. *)
  Lemma parts_reachable_iter (s : Inf.t) (n : nat) :
    Inf.Core.parts_reachable s ->
    Inf.Core.parts_reachable (iter Inf.step n s).
  Proof.
    intros H. induction n as [| n IH].
    - cbn. exact H.
    - rewrite (iter_step _ Inf.step n s).
      assert (Hpr_step : forall st : Inf.t,
                 Inf.Core.parts_reachable st ->
                 Inf.Core.parts_reachable (Inf.step st)).
      { intros st Hst.
        assert (Halloc : Inf.Ctrl.cu_alloc (Inf.step st)
                         = Inf.Ctrl.cu_alloc (Inf.Ctrl.cu_drive st)).
        { unfold Inf.step, Inf.Core.step, Inf.Ctrl.cu_step.
          destruct (Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive st)) eqn:Hph;
            repeat (match goal with
                    | |- context [if ?c then _ else _] => destruct c
                    end);
            simpl; reflexivity. }
        assert (Hstor : Inf.Ctrl.cu_stor (Inf.step st)
                        = Inf.Ctrl.cu_stor (Inf.Ctrl.cu_drive st)).
        { unfold Inf.step, Inf.Core.step, Inf.Ctrl.cu_step.
          destruct (Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive st)) eqn:Hph;
            repeat (match goal with
                    | |- context [if ?c then _ else _] => destruct c
                    end);
            simpl; reflexivity. }
        assert (Hrhs : Inf.Ctrl.cu_rhs (Inf.step st)
                       = Inf.Ctrl.cu_rhs (Inf.Ctrl.cu_drive st)).
        { unfold Inf.step, Inf.Core.step, Inf.Ctrl.cu_step.
          destruct (Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive st)) eqn:Hph;
            repeat (match goal with
                    | |- context [if ?c then _ else _] => destruct c
                    end);
            simpl; reflexivity. }
        unfold Inf.Core.parts_reachable in Hst |- *.
        destruct Hst as [Ha [Hs Hr]].
        rewrite Halloc, Hstor, Hrhs.
        destruct (Inf.Ctrl.cu_ctl st) eqn:Hph;
          destruct (Inf.Ctrl.cu_proto st) eqn:Hpr;
          unfold Inf.Ctrl.cu_drive; rewrite Hph, Hpr; simpl;
          repeat (rewrite let_pair_eq); simpl;
          repeat split; try assumption;
          try (apply Alloc.reachable_step; assumption);
          try (apply Stor.reachable_step; assumption);
          try (apply Rhs.reachable_step; assumption). }
      exact (Hpr_step _ IH).
  Qed.

  Lemma free1_suffix (s : Inf.t) :
    Inf.Core.well_configured s ->
    Inf.Ctrl.cu_ctl s = CtlFree1 ->
    exists n,
      0 < n
      /\ n <= Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s) None) (Some (0, 0))
           + Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s) (Some (0, 0)) + 7
      /\ Inf.Ctrl.cu_ctl (iter Inf.step n s) = CtlIdle.
  Proof.
    intros Hwc Hctl.
    assert (Hwc_orig : Inf.Core.well_configured s). { exact Hwc. }
    unfold Inf.Core.well_configured in Hwc.
    rewrite Hctl in Hwc.
    cbn in Hwc.
    assert (Hpa_q : Inf.Ctrl.PA.Rp.in_flight (Inf.Ctrl.cu_alloc s) = false).
    { exact (proj1 Hwc). }
    assert (Hpf_q : Inf.Ctrl.PF.Rp.in_flight (Inf.Ctrl.cu_alloc s) = false).
    { exact (proj1 (proj2 Hwc)). }
    assert (Hpf_q2 : Inf.Ctrl.PF.Rp.in_flight (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s) None) = false).
    { exact (proj1 (proj2 (proj2 Hwc))). }
    assert (Hproto : Inf.Ctrl.cu_proto s = Inf.Ctrl.PLFree (Inf.Ctrl.init_free_proto s)).
    { exact (proj1 (proj2 (proj2 (proj2 Hwc)))). }
    pose proof (Inf.free1_progress s Hwc_orig Hctl Hproto) as Hf1.
    destruct Hf1 as [n1 Hrest1].
    destruct Hrest1 as [Hn1 Hrest2].
    destruct Hrest2 as [Hctl1 Hrest3].
    destruct Hrest3 as [Hn1pos Hs1_proto].
    destruct Hs1_proto as [frst0' Hrest4].
    destruct Hrest4 as [t Hrest5].
    destruct Hrest5 as [Hproto1 Hrest6].
    destruct Hrest6 as [Haux1 Hrest7].
    destruct Hrest7 as [Hphase1 Hrest8].
    destruct Hrest8 as [Hfrst0_eq Hfirst_pend2].
    set (s1 := iter Inf.step n1 s).
    assert (Hctl_s1 : Inf.Ctrl.cu_ctl s1 = CtlFree2). { exact Hctl1. }
    assert (Hstay_s : forall k, k < n1 -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlFree1).
    {
      assert (Haux_false : forall j, j <= n1 - 1 ->
                 Inf.pf_is_pending2 (fst (Inf.free_traj (Inf.Ctrl.init_free_proto s) (Inf.Ctrl.cu_alloc s) j)) = false).
      { intros j Hjle. assert (Hjlt : j < n1). { lia. }
        exact (Hfirst_pend2 j Hjlt). }
      pose proof (Inf.free1_stay_when_pending s (Inf.Ctrl.init_free_proto s) (n1 - 1)
                 Hctl Hproto Haux_false) as Hstay_le.
      intros k Hk. assert (Hkle : k <= n1 - 1). { lia. }
      exact (Hstay_le k Hkle).
    }
    assert (Halloc_s1_traj :
      Inf.Ctrl.cu_alloc s1 = snd (Inf.free_traj (Inf.Ctrl.init_free_proto s) (Inf.Ctrl.cu_alloc s) n1)).
    { exact (free1_exit_alloc_eq_traj s (Inf.Ctrl.init_free_proto s) n1 Hctl Hproto Hstay_s Hn1pos). }
    pose proof (req_held_along_free_traj s n1 Hfirst_pend2) as Hreq_held.
    assert (Hinflight_s1 : Alloc.in_flight_free (Inf.Ctrl.cu_alloc s1) = false).
    {
      rewrite Halloc_s1_traj.
      set (frst0_s := Inf.Ctrl.init_free_proto s).
      set (A0_s := Inf.Ctrl.cu_alloc s).
      change (Alloc.in_flight_free (snd (Inf.free_traj (Inf.Ctrl.init_free_proto s) (Inf.Ctrl.cu_alloc s) n1)))
        with (Alloc.in_flight_free (snd (Inf.free_traj frst0_s A0_s n1))).
      assert (Hph0 : fst (fst frst0_s) = CheckReady).
      { change (frst0_s) with (Inf.Ctrl.init_free_proto s). cbn. reflexivity. }
      assert (Hph_n1 : fst (fst (fst (Inf.free_traj frst0_s A0_s n1))) = CheckReady).
      { change (fst (fst (fst (Inf.free_traj frst0_s A0_s n1))))
          with (fst (fst (fst (Inf.free_traj (Inf.Ctrl.init_free_proto s) (Inf.Ctrl.cu_alloc s) n1)))).
        rewrite <- Hfrst0_eq. exact Hphase1. }
      pose proof (Inf.free_traj_phase_inflight (Inf.Ctrl.free_target s) frst0_s A0_s n1
                 Hph0 Hpa_q Hpf_q Hreq_held) as Hip.
      destruct Hip as [_ Hfree_end].
      rewrite Hph_n1 in Hfree_end. cbn in Hfree_end. exact Hfree_end.
    }
    assert (Hwr : MemClk.in_flight_write (Inf.Ctrl.cu_mem s) = false).
    { exact (proj1 (proj2 (proj2 (proj2 (proj2 Hwc))))). }
    assert (Hrd : MemClk.in_flight_read (Inf.Ctrl.cu_mem s) = false).
    { exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Hwc)))))). }
    assert (Hparts_s : Inf.Core.parts_reachable s).
    { exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hwc)))))). }
    assert (Hparts_s1 : Inf.Core.parts_reachable s1).
    { exact (parts_reachable_iter s n1 Hparts_s). }
    destruct Hparts_s1 as [Ha_s1 [Hs_s1 Hr_s1]].
    assert (Hmem_s1 : Inf.Ctrl.cu_mem s1 = Inf.Ctrl.cu_mem s).
    { exact (free1_iter_mem s n1 Hctl Hstay_s). }
    assert (Hwc_s1 : Inf.Core.well_configured s1).
    {
      unfold Inf.Core.well_configured.
      rewrite Hctl_s1. simpl. repeat split.
      - change (Inf.Ctrl.PF.Rp.in_flight (Inf.Ctrl.cu_alloc s1)) with (Alloc.in_flight_free (Inf.Ctrl.cu_alloc s1)).
        exact Hinflight_s1.
      - change (Inf.Ctrl.PF.Rp.in_flight (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s1) None))
          with (Alloc.in_flight_free (Alloc.step (Inf.Ctrl.cu_alloc s1) None None)).
        exact (Alloc.idle_free_preserves_quiescence (Inf.Ctrl.cu_alloc s1) None Hinflight_s1).
      - exists frst0'. exists t.
        change (Inf.Ctrl.cu_proto s1) with (Inf.Ctrl.cu_proto (iter Inf.step n1 s)).
        assert (Hc1 : Inf.Ctrl.cu_proto (iter Inf.step n1 s) = Inf.Ctrl.PLFree frst0'). { exact Hproto1. }
        assert (Hc2 : Inf.pf_aux frst0' = FreePending2 t). { exact Haux1. }
        assert (Hc3 : fst (fst frst0') = CheckReady). { exact Hphase1. }
        exact (conj Hc1 (conj Hc2 Hc3)).
      - rewrite Hmem_s1. exact Hwr.
      - rewrite Hmem_s1. exact Hrd.
      - exact Ha_s1.
      - exact Hs_s1.
      - exact Hr_s1.
    }
    pose proof (free2_suffix s1 Hwc_s1 Hctl_s1) as [n2 [Hn2pos [Hn2 Hctl2]]].
    (* The free2 entry's step-bound is dominated by the free1 entry's bound. *)
    assert (Hle2 : Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.PF.Rp.step (Inf.Ctrl.cu_alloc s1) None) (Some (0, 0))
                   <= Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s) (Some (0, 0))).
    { apply Nat.le_trans with (Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s1) (Some (0, 0))).
      - exact (Alloc.cycle_bound_step_mono (Inf.Ctrl.cu_alloc s1) None None None (Some (0, 0))).
      - rewrite Halloc_s1_traj.
        exact (Inf.free_traj_cb_decreasing (Inf.Ctrl.init_free_proto s) (Inf.Ctrl.cu_alloc s) n1 (Some (0, 0))). }
    exists (n1 + n2).
    repeat split.
    - lia.
    - lia.
    - assert (Hiter : iter Inf.step (n1 + n2) s = iter Inf.step n2 s1).
      { rewrite (iter_add _ Inf.step n1 n2 s). reflexivity. }
      rewrite Hiter. exact Hctl2.
  Qed.

End MakeHelpers.
