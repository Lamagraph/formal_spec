(**
 * CUGet — the [CtlGet] phase functor ([MakeGet]).
 *
 * Entry: [Inf.Core.well_configured], [Inf.Core.has_reducible_pair],
 * [Inf.Ctrl.cu_ctl s = CtlGet], total [Rhs.rhs_map], and preparable
 * stored pairs. Exit: a [completed_reduction] with
 * [n + 1 <= Inf.Core.global_cycle_bound s]. Discharges [unit_progress_CtlGet],
 * reusing [Inf.get_progress], local [get_*] exit/loader lemmas,
 * [CUHelpers] ([H]), and [CUPrepare]'s [unit_progress_CtlPrepare_tight] ([P]).
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Lists.List.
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
Require Import ComputeUnit.
Require Import LamaGraph.INet.Net.
Require Import LamaGraph.INet.Agent.
Require Import ComputeUnitProto.
Require Import MemContents.
Require Import ChannelSig.
Require Import Core.
Require Import Infra.
Require Import CUHelpers.
Require Import CUPrepare.

Open Scope nat_scope.
Open Scope bool_scope.

Module MakeGet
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
   Module P := CUPrepare.MakePrepare clk ctx alloc_cfg Alloc ap_alloc_cfg ApAlloc ap_mem_cfg ApMem Stor mem_cfg MemClk Dec Loader reducer_cfg Reducer Processor Rhs agent_size agent_tag align Inf.


   Tactic Notation "wc_reestablish" ident(s1) constr(Hctl) :=
     unfold Inf.Core.well_configured;
     first [ rewrite Hctl | unfold s1; rewrite Hctl ];
     simpl;
     repeat split.

  Lemma get_drive_mem (s : Inf.t) :
    Inf.Ctrl.cu_ctl s = CtlGet ->
    Inf.Ctrl.cu_mem (Inf.Ctrl.cu_drive s) = Inf.Ctrl.cu_mem s.
  Proof.
    intros Hctl. unfold Inf.Ctrl.cu_drive. destruct (Inf.Ctrl.cu_proto s) as [| gst | | |]; rewrite Hctl; cbn.
    - reflexivity.
    - destruct (Inf.Ctrl.PG.pstep gst (Inf.Ctrl.cu_stor s)); reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
  Qed.

  Lemma get_step_mem (s : Inf.t) :
    Inf.Ctrl.cu_ctl s = CtlGet ->
    Inf.Ctrl.cu_mem (Inf.step s) = Inf.Ctrl.cu_mem s.
  Proof.
    intros Hctl.
    assert (Hctl_drive : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive s) = CtlGet).
    { rewrite (Inf.cu_drive_preserves_ctl s). exact Hctl. }
    pose proof (Inf.step_get_eval s Hctl_drive) as Hsge.
    rewrite Hsge.
    destruct (Inf.Ctrl.ctl_get_done (Inf.Ctrl.cu_drive s)); cbn;
      rewrite (get_drive_mem s Hctl); reflexivity.
  Qed.

  Lemma get_preserves_parts (s : Inf.t) (n : nat) :
    Inf.Ctrl.cu_ctl s = CtlGet ->
    (forall k, k <= n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlGet) ->
    Inf.Ctrl.cu_load (iter Inf.step n s) = Inf.Ctrl.cu_load s /\
    Inf.Ctrl.cu_alloc (iter Inf.step n s) = Inf.Ctrl.cu_alloc s /\
    Inf.Ctrl.cu_red (iter Inf.step n s) = Inf.Ctrl.cu_red s /\
    Inf.Ctrl.cu_proc (iter Inf.step n s) = Inf.Ctrl.cu_proc s /\
    Inf.Ctrl.cu_rhs (iter Inf.step n s) = Inf.Ctrl.cu_rhs s /\
    Inf.Ctrl.cu_mem (iter Inf.step n s) = Inf.Ctrl.cu_mem s.
  Proof.
    intros Hctl Hstay.
    induction n as [| n' IH].
    - cbn. repeat split; reflexivity.
    - assert (Hstay' : forall k, k <= n' -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlGet).
      { intros k Hk. apply Hstay. lia. }
      pose proof (IH Hstay') as Hrp'.
      repeat (rewrite let_pair_eq in Hrp').
      cbn in Hrp'.
      destruct Hrp' as [Hload' [Halloc' [Hred' [Hproc' [Hrhs' Hmem']]]]].
      assert (Hctln' : Inf.Ctrl.cu_ctl (iter Inf.step n' s) = CtlGet).
      { apply Hstay. lia. }
      assert (Hctl_next : Inf.Ctrl.cu_ctl (iter Inf.step (S n') s) = CtlGet).
      { apply Hstay. lia. }
      set (s' := iter Inf.step n' s).
      assert (Hiter : iter Inf.step (S n') s = Inf.step s').
      { rewrite (iter_step _ Inf.step n' s).
        change (iter Inf.step n' s) with s'.
        reflexivity. }
      rewrite Hiter.
      assert (Hdone_false : Inf.Ctrl.ctl_get_done (Inf.Ctrl.cu_drive s') = false).
      { destruct (Inf.Ctrl.ctl_get_done (Inf.Ctrl.cu_drive s')) eqn:Hd; [| reflexivity].
        exfalso.
        rewrite Hiter in Hctl_next.
        assert (Hctl_drive : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive s') = CtlGet).
        { rewrite (Inf.cu_drive_preserves_ctl s'). exact Hctln'. }
        pose proof (Inf.step_get_eval s' Hctl_drive) as Hsge.
        rewrite Hsge, Hd in Hctl_next.
        cbn in Hctl_next. discriminate Hctl_next. }
      pose proof (Inf.step_preserves_load_alloc_red_proc_mem_in_get_stay s' Hctln' Hdone_false) as Hone.
      repeat (rewrite let_pair_eq in Hone).
      cbn in Hone.
      destruct Hone as [Hload1 [Halloc1 [Hred1 Hproc1]]].
      pose proof (Inf.step_preserves_rhs_in_get s' Hctln') as Hrhs1.
      pose proof (get_step_mem s' Hctln') as Hmem1.
      repeat split.
      + rewrite Hload1. exact Hload'.
      + rewrite Halloc1. exact Halloc'.
      + rewrite Hred1. exact Hred'.
      + rewrite Hproc1. exact Hproc'.
      + rewrite Hrhs1. exact Hrhs'.
      + rewrite Hmem1. exact Hmem'.
  Qed.

  (** [get_drive_stor_step]: a [CtlGet] drive either leaves the storage
      unchanged (non-[PLGet] protocol state) or advances it by one
      [Stor.step _ ri None] with [ri] in {[None], [Some tt]} (the get
      requester's [req]). The [ri] is taken as [snd (PG.pstep ...)] so no
      case analysis on the responder's [out] is needed. *)
  Lemma get_drive_stor_step (st : Inf.t) :
    Inf.Ctrl.cu_ctl st = CtlGet ->
    (exists ri, Inf.Ctrl.cu_stor (Inf.Ctrl.cu_drive st) =
                  Stor.step (Inf.Ctrl.cu_stor st) ri None /\
                (ri = None \/ ri = Some tt)) \/
    Inf.Ctrl.cu_stor (Inf.Ctrl.cu_drive st) = Inf.Ctrl.cu_stor st.
  Proof.
    intros Hc.
    unfold Inf.Ctrl.cu_drive. rewrite Hc.
    destruct (Inf.Ctrl.cu_proto st) as [| gst | | |] eqn:Hp.
    - right. reflexivity.
    - left.
      exists (snd (Inf.Ctrl.PG.pstep gst (Inf.Ctrl.cu_stor st))).
      destruct (Inf.Ctrl.PG.pstep gst (Inf.Ctrl.cu_stor st)) as [gst' resp_in] eqn:E.
      split.
      + cbn. reflexivity.
      + destruct resp_in as [u |].
        * right. destruct u. reflexivity.
        * left. reflexivity.
    - right. reflexivity.
    - right. reflexivity.
    - right. reflexivity.
  Qed.

  (** [get_stored_sub_iter]: along a [CtlGet] stay, the live storage only
      loses pairs: any pair stored at [iter step n s] was already stored
      at [s]. Each drive step applies [Stor.step _ resp_in None] with
      [resp_in] in {[Some tt], [None]} (the get requester's [req]), so the
      [step_get_stored_sub] / [step_none_stored_sub] laws apply. *)
  Lemma get_stored_sub_iter (s : Inf.t) (n : nat) :
    Inf.Ctrl.cu_ctl s = CtlGet ->
    (forall k, k < n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlGet) ->
    forall q, In q (Stor.stored (Inf.Ctrl.cu_stor (iter Inf.step n s))) ->
              In q (Stor.stored (Inf.Ctrl.cu_stor s)).
  Proof.
    intros Hctl Hstay.
    induction n as [| n IH]; intros q Hq.
    - cbn in Hq. exact Hq.
    - assert (Hstay' : forall k, k < n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlGet).
      { intros k Hk. apply Hstay. lia. }
      assert (Hctl_n : Inf.Ctrl.cu_ctl (iter Inf.step n s) = CtlGet).
      { apply Hstay. lia. }
      assert (Hiter : iter Inf.step (S n) s = Inf.step (iter Inf.step n s)).
      { exact (iter_step _ Inf.step n s). }
      rewrite Hiter in Hq.
      assert (Hdrive_ctl : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive (iter Inf.step n s)) = CtlGet).
      { rewrite (Inf.cu_drive_preserves_ctl (iter Inf.step n s)). exact Hctl_n. }
      pose proof (Inf.step_get_eval (iter Inf.step n s) Hdrive_ctl) as Hsae.
      destruct (Inf.Ctrl.ctl_get_done (Inf.Ctrl.cu_drive (iter Inf.step n s))) eqn:Hd.
      + rewrite Hsae in Hq. cbn in Hq.
        apply (IH Hstay').
        destruct (get_drive_stor_step (iter Inf.step n s) Hctl_n) as [[ri [Hstor_eq [Hri | Hri]]] | Heq].
        * rewrite Hstor_eq, Hri in Hq. exact (Stor.step_none_stored_sub _ q Hq).
        * rewrite Hstor_eq, Hri in Hq. exact (Stor.step_get_stored_sub _ q Hq).
        * rewrite Heq in Hq. exact Hq.
      + rewrite Hsae in Hq. cbn in Hq.
        apply (IH Hstay').
        destruct (get_drive_stor_step (iter Inf.step n s) Hctl_n) as [[ri [Hstor_eq [Hri | Hri]]] | Heq].
        * rewrite Hstor_eq, Hri in Hq. exact (Stor.step_none_stored_sub _ q Hq).
        * rewrite Hstor_eq, Hri in Hq. exact (Stor.step_get_stored_sub _ q Hq).
        * rewrite Heq in Hq. exact Hq.
  Qed.

  Lemma get_exit_seed_load (s : Inf.t) (n : nat) :
    Inf.Ctrl.cu_ctl s = CtlGet ->
    (forall k, k < n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlGet) ->
    Inf.Ctrl.cu_ctl (iter Inf.step n s) = CtlPrepare ->
    Inf.Ctrl.cu_load (iter Inf.step n s) =
      Inf.Ctrl.seed_load (Inf.Ctrl.cu_drive (iter Inf.step (n - 1) s)).
  Proof.
    intros Hctl Hstay Hfinal.
    destruct n as [| n'].
    - cbn in Hfinal. rewrite Hctl in Hfinal. discriminate Hfinal.
    - assert (Hctl_pred : Inf.Ctrl.cu_ctl (iter Inf.step n' s) = CtlGet).
      { apply Hstay. lia. }
      assert (Hiter : iter Inf.step (S n') s = Inf.step (iter Inf.step n' s)).
      { exact (iter_step _ Inf.step n' s). }
      assert (Hdone_true : Inf.Ctrl.ctl_get_done (Inf.Ctrl.cu_drive (iter Inf.step n' s)) = true).
      { destruct (Inf.Ctrl.ctl_get_done (Inf.Ctrl.cu_drive (iter Inf.step n' s))) eqn:Hd; [reflexivity|].
        exfalso.
        rewrite Hiter in Hfinal.
        assert (Hctl_drive : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive (iter Inf.step n' s)) = CtlGet).
        { rewrite (Inf.cu_drive_preserves_ctl (iter Inf.step n' s)). exact Hctl_pred. }
        pose proof (Inf.step_get_eval (iter Inf.step n' s) Hctl_drive) as Hsge.
        rewrite Hsge, Hd in Hfinal.
        rewrite Hctl_drive in Hfinal. discriminate Hfinal. }
      replace (S n' - 1) with n' by lia.
      rewrite Hiter.
      assert (Hctl_drive : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive (iter Inf.step n' s)) = CtlGet).
      { rewrite (Inf.cu_drive_preserves_ctl (iter Inf.step n' s)). exact Hctl_pred. }
      pose proof (Inf.step_get_eval (iter Inf.step n' s) Hctl_drive) as Hsge.
      rewrite Hsge, Hdone_true.
      cbn.
      reflexivity.
  Qed.

  (** [drive_loaded_cases]: one [cu_drive] step from a [PLGet] state whose
      result is [Loaded p] either carried an already-[Loaded p] aux state
      through, or loaded [(a1, a2)] at the current storage via a [GPair]
      response. *)
  Lemma drive_loaded_cases (st : Inf.t) (gst0 gst : Inf.Ctrl.PG.state)
      (p : nat * nat) :
    Inf.Ctrl.cu_ctl st = CtlGet ->
    Inf.Ctrl.cu_proto st = Inf.Ctrl.PLGet gst0 ->
    Inf.Ctrl.cu_proto (Inf.Ctrl.cu_drive st) = Inf.Ctrl.PLGet gst ->
    snd (fst gst) = Loaded p ->
    snd (fst gst0) = Loaded p \/ In p (Stor.stored (Inf.Ctrl.cu_stor st)).
  Proof.
    intros Hc Hp0 Hproto_d Hloaded.
    unfold Inf.Ctrl.cu_drive in Hproto_d. rewrite Hc, Hp0 in Hproto_d.
    destruct gst0 as [[ph rq] stor0].
    cbn [Inf.Ctrl.PG.pstep] in Hproto_d.
    destruct ph as [| | |]; destruct rq as [| lp].
    all: cbn in Hproto_d.
    all: destruct (Inf.Ctrl.PG.Rp.out (Inf.Ctrl.cu_stor st) (Some tt)) eqn:HoutS.
    all: destruct (Inf.Ctrl.PG.Rp.out (Inf.Ctrl.cu_stor st) None) eqn:HoutN.
    all: try rewrite HoutS in Hproto_d. all: try rewrite HoutN in Hproto_d.
    all: cbn in Hproto_d.
    all: injection Hproto_d as Hgst. all: subst gst.
    all: cbn in Hloaded.
    all: try unfold Inf.Ctrl.PG.Rq.step in Hloaded.
    all: cbn in Hloaded.
    all: try discriminate Hloaded.
    all: try (left; cbn; injection Hloaded as <-; reflexivity).
    all: destruct g as [a1 a2 |]; [| discriminate Hloaded].
    all: right.
    all: injection Hloaded as Hp_eq; subst p.
    all: change (Inf.Ctrl.PG.Rp.out (Inf.Ctrl.cu_stor st) (Some tt))
          with (Stor.get_out (Inf.Ctrl.cu_stor st) (Some tt) None) in HoutS.
    all: exact (Inf.IB.get_out_gpair_stored _ a1 a2 HoutS).
  Qed.

  (** [get_proto_loaded_in_stored]: a pair loaded in the get protocol at
      [iter step n s] was already stored at the [CtlGet] entry [s]. *)
  Lemma get_proto_loaded_in_stored (s : Inf.t) (n : nat) :
    Inf.Ctrl.cu_ctl s = CtlGet ->
    (forall k, k < n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlGet) ->
    Inf.Ctrl.cu_proto s = Inf.Ctrl.PLGet (Inf.Ctrl.init_get_proto s) ->
    forall (gst : Inf.Ctrl.PG.state) (p : nat * nat),
      Inf.Ctrl.cu_proto (iter Inf.step n s) = Inf.Ctrl.PLGet gst ->
      snd (fst gst) = Loaded p ->
      In p (Stor.stored (Inf.Ctrl.cu_stor s)).
  Proof.
    intros Hctl Hstay Hproto.
    induction n as [| n IH]; intros gst p Hproto_n Hloaded.
    - cbn in Hproto_n. rewrite Hproto in Hproto_n. unfold Inf.Ctrl.init_get_proto in Hproto_n.
      injection Hproto_n as Hgst. subst gst. cbn in Hloaded. discriminate Hloaded.
    - assert (Hstay' : forall k, k < n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlGet).
      { intros k Hk. apply Hstay. lia. }
      assert (Hctl_n : Inf.Ctrl.cu_ctl (iter Inf.step n s) = CtlGet).
      { apply Hstay. lia. }
      assert (Hiter : iter Inf.step (S n) s = Inf.step (iter Inf.step n s)).
      { exact (iter_step _ Inf.step n s). }
      rewrite Hiter in Hproto_n.
      assert (Hdrive_ctl : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive (iter Inf.step n s)) = CtlGet).
      { rewrite (Inf.cu_drive_preserves_ctl (iter Inf.step n s)). exact Hctl_n. }
      pose proof (Inf.step_get_eval (iter Inf.step n s) Hdrive_ctl) as Hsae.
      destruct (Inf.Ctrl.ctl_get_done (Inf.Ctrl.cu_drive (iter Inf.step n s))) eqn:Hd.
      + rewrite Hsae in Hproto_n. cbn in Hproto_n. discriminate Hproto_n.
      + rewrite Hsae in Hproto_n.
        destruct (Inf.Ctrl.cu_proto (iter Inf.step n s)) as [| gst0 | | |] eqn:Hp0.
        * assert (Hdrive_eq : Inf.Ctrl.cu_drive (iter Inf.step n s) = iter Inf.step n s).
          { unfold Inf.Ctrl.cu_drive. rewrite Hctl_n, Hp0. reflexivity. }
          rewrite Hdrive_eq in Hproto_n. rewrite Hp0 in Hproto_n. discriminate Hproto_n.
        * destruct (drive_loaded_cases (iter Inf.step n s) gst0 gst p Hctl_n Hp0 Hproto_n Hloaded)
            as [Hcarried | Hin].
          -- exact (IH Hstay' gst0 p eq_refl Hcarried).
          -- exact (get_stored_sub_iter s n Hctl Hstay' p Hin).
        * assert (Hdrive_eq : Inf.Ctrl.cu_drive (iter Inf.step n s) = iter Inf.step n s).
          { unfold Inf.Ctrl.cu_drive. rewrite Hctl_n, Hp0. reflexivity. }
          rewrite Hdrive_eq in Hproto_n. rewrite Hp0 in Hproto_n. discriminate Hproto_n.
        * assert (Hdrive_eq : Inf.Ctrl.cu_drive (iter Inf.step n s) = iter Inf.step n s).
          { unfold Inf.Ctrl.cu_drive. rewrite Hctl_n, Hp0. reflexivity. }
          rewrite Hdrive_eq in Hproto_n. rewrite Hp0 in Hproto_n. discriminate Hproto_n.
        * assert (Hdrive_eq : Inf.Ctrl.cu_drive (iter Inf.step n s) = iter Inf.step n s).
          { unfold Inf.Ctrl.cu_drive. rewrite Hctl_n, Hp0. reflexivity. }
          rewrite Hdrive_eq in Hproto_n. rewrite Hp0 in Hproto_n. discriminate Hproto_n.
  Qed.

  (** [get_drive_loaded_in_stored]: a pair loaded in the drive of
      [iter step n s] was already stored at the [CtlGet] entry [s]. *)
  Lemma get_drive_loaded_in_stored (s : Inf.t) (n : nat) :
    Inf.Ctrl.cu_ctl s = CtlGet ->
    (forall k, k < n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlGet) ->
    Inf.Ctrl.cu_ctl (iter Inf.step n s) = CtlGet ->
    Inf.Ctrl.cu_proto s = Inf.Ctrl.PLGet (Inf.Ctrl.init_get_proto s) ->
    forall (gst : Inf.Ctrl.PG.state) (p : nat * nat),
      Inf.Ctrl.cu_proto (Inf.Ctrl.cu_drive (iter Inf.step n s)) =
        Inf.Ctrl.PLGet gst ->
      snd (fst gst) = Loaded p ->
      In p (Stor.stored (Inf.Ctrl.cu_stor s)).
  Proof.
    intros Hctl Hstay Hctl_n Hproto gst p Hproto_d Hloaded.
    destruct (Inf.Ctrl.cu_proto (iter Inf.step n s)) as [| gst0 | | |] eqn:Hp0.
    - assert (Hdrive_eq : Inf.Ctrl.cu_drive (iter Inf.step n s) = iter Inf.step n s).
      { unfold Inf.Ctrl.cu_drive. rewrite Hctl_n, Hp0. reflexivity. }
      rewrite Hdrive_eq in Hproto_d.
      exact (get_proto_loaded_in_stored s n Hctl Hstay Hproto gst p Hproto_d Hloaded).
    - destruct (drive_loaded_cases (iter Inf.step n s) gst0 gst p Hctl_n Hp0 Hproto_d Hloaded)
        as [Hcarried | Hin].
      + exact (get_proto_loaded_in_stored s n Hctl Hstay Hproto gst0 p Hp0 Hcarried).
      + exact (get_stored_sub_iter s n Hctl Hstay p Hin).
    - assert (Hdrive_eq : Inf.Ctrl.cu_drive (iter Inf.step n s) = iter Inf.step n s).
      { unfold Inf.Ctrl.cu_drive. rewrite Hctl_n, Hp0. reflexivity. }
      rewrite Hdrive_eq in Hproto_d.
      exact (get_proto_loaded_in_stored s n Hctl Hstay Hproto gst p Hproto_d Hloaded).
    - assert (Hdrive_eq : Inf.Ctrl.cu_drive (iter Inf.step n s) = iter Inf.step n s).
      { unfold Inf.Ctrl.cu_drive. rewrite Hctl_n, Hp0. reflexivity. }
      rewrite Hdrive_eq in Hproto_d.
      exact (get_proto_loaded_in_stored s n Hctl Hstay Hproto gst p Hproto_d Hloaded).
    - assert (Hdrive_eq : Inf.Ctrl.cu_drive (iter Inf.step n s) = iter Inf.step n s).
      { unfold Inf.Ctrl.cu_drive. rewrite Hctl_n, Hp0. reflexivity. }
      rewrite Hdrive_eq in Hproto_d.
      exact (get_proto_loaded_in_stored s n Hctl Hstay Hproto gst p Hproto_d Hloaded).
  Qed.


  Lemma get_exit_loader_init (s : Inf.t) (n : nat) :
    Inf.Ctrl.cu_ctl s = CtlGet ->
    (forall k, k < n -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlGet) ->
    Inf.Ctrl.cu_ctl (iter Inf.step n s) = CtlPrepare ->
    Inf.Ctrl.cu_proto s = Inf.Ctrl.PLGet (Inf.Ctrl.init_get_proto s) ->
    exists (phase : ChannelPhase) (stor : Stor.t) (p : nat * nat),
      Inf.Ctrl.cu_load (iter Inf.step n s) =
        Loader.init p /\
      In p (Stor.stored (Inf.Ctrl.cu_stor s)).
  Proof.
    intros Hctl Hstay Hfinal Hproto_entry.
    destruct n as [| n'].
    - cbn in Hfinal. rewrite Hctl in Hfinal. discriminate Hfinal.
    - assert (Hctl_pred : Inf.Ctrl.cu_ctl (iter Inf.step n' s) = CtlGet).
      { apply Hstay. lia. }
      assert (Hiter : iter Inf.step (S n') s = Inf.step (iter Inf.step n' s)).
      { exact (iter_step _ Inf.step n' s). }
      assert (Hctl_drive : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive (iter Inf.step n' s)) = CtlGet).
      { rewrite (Inf.cu_drive_preserves_ctl (iter Inf.step n' s)). exact Hctl_pred. }
      assert (Hdone_true : Inf.Ctrl.ctl_get_done (Inf.Ctrl.cu_drive (iter Inf.step n' s)) = true).
      { destruct (Inf.Ctrl.ctl_get_done (Inf.Ctrl.cu_drive (iter Inf.step n' s))) eqn:Hd; [reflexivity|].
        exfalso.
        rewrite Hiter in Hfinal.
        pose proof (Inf.step_get_eval (iter Inf.step n' s) Hctl_drive) as Hsge.
        rewrite Hsge, Hd in Hfinal.
        rewrite Hctl_drive in Hfinal. discriminate Hfinal. }
      destruct (Inf.Ctrl.ctl_get_done_loaded (Inf.Ctrl.cu_drive (iter Inf.step n' s)) Hdone_true)
        as [phase [stor [p Hproto]]].
      assert (Hstay' : forall k, k < n' -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlGet).
      { intros k Hk. apply Hstay. lia. }
      assert (Hin : In p (Stor.stored (Inf.Ctrl.cu_stor s))).
      { apply (get_drive_loaded_in_stored s n' Hctl Hstay' Hctl_pred Hproto_entry
                 (phase, Loaded p, stor) p Hproto). cbn. reflexivity. }
      replace (S n' - 1) with n' by lia.
      rewrite Hiter.
      pose proof (Inf.step_get_eval (iter Inf.step n' s) Hctl_drive) as Hsge.
      rewrite Hsge, Hdone_true.
      cbn.
      rewrite (Inf.Ctrl.seed_load_loaded (Inf.Ctrl.cu_drive (iter Inf.step n' s)) phase stor p Hproto).
      exists phase, stor, p. split; [reflexivity | exact Hin].
  Qed.

  Lemma unit_progress_CtlGet (s : Inf.t) :
    Inf.Core.well_configured s ->
    Inf.Core.has_reducible_pair s ->
    Inf.Ctrl.cu_ctl s = CtlGet ->
    (forall lhs, exists info, Rhs.rhs_map lhs = Some info) ->
    (forall p, In p (Stor.stored (Inf.Ctrl.cu_stor s)) ->
       exists pa1 pa2, Loader.prepare
         (fun a => MemClk.mem (Inf.Ctrl.cu_mem s) a) p
         = Some (pa1, pa2)) ->
    exists n, n + 1 <= Inf.Core.global_cycle_bound s /\
              Inf.Core.completed_reduction s (iter Inf.step n s).
  Proof.
    intros Hwc Hred Hctl Hrhs_total Hprep_stored.
    assert (Hwc_orig : Inf.Core.well_configured s). { exact Hwc. }
    unfold Inf.Core.well_configured in Hwc.
    rewrite Hctl in Hwc.
    cbn in Hwc.
    destruct Hwc as [Hpg1 [Hpg2 [Hps [Hloadout [Hbusy [Hproc [Hsz1 [Hsz2 [Hpa [Hpa2 [Hpf [Hdone [Hpf2 [Hpf2_2 [Hproto [Hwr [Hrd Hparts]]]]]]]]]]]]]]]]].
    pose proof (Inf.get_progress s Hwc_orig Hctl Hproto Hred) as Hp.
    destruct Hp as [n Hrest].
    destruct Hrest as [Hn Hrest2].
    destruct Hrest2 as [Hstay Hctl1].
    set (s1 := iter Inf.step n s).
    assert (Hctl_s1 : Inf.Ctrl.cu_ctl s1 = CtlPrepare). { exact Hctl1. }
    assert (Hnpos : 0 < n).
    { destruct n as [| n'].
      - cbn in Hctl_s1. rewrite Hctl in Hctl_s1. discriminate Hctl_s1.
      - lia. }
    assert (Hstay_le : forall k, k <= n - 1 -> Inf.Ctrl.cu_ctl (iter Inf.step k s) = CtlGet).
    { intros k Hk. apply Hstay. lia. }
    pose proof (get_preserves_parts s (n - 1) Hctl Hstay_le) as Hrp_pred.
    repeat (rewrite let_pair_eq in Hrp_pred).
    cbn in Hrp_pred.
    destruct Hrp_pred as [_ [Halloc_pred [Hred_pred [Hproc_pred Hrhs_pred]]]].
    assert (Hctl_pred : Inf.Ctrl.cu_ctl (iter Inf.step (n - 1) s) = CtlGet).
    { apply Hstay. lia. }
    assert (Hiter_pred : s1 = Inf.step (iter Inf.step (n - 1) s)).
    { change (s1) with (iter Inf.step n s).
      assert (Hm1 : n = S (n - 1)). { lia. }
      rewrite Hm1 at 1.
      rewrite (iter_step _ Inf.step (n - 1) s).
      reflexivity. }
    pose proof (Inf.step_preserves_load_alloc_red_proc_mem_in_get (iter Inf.step (n - 1) s) Hctl_pred) as Hone_pred.
    destruct Hone_pred as [Halloc_one [Hred_one Hproc_one]].
    pose proof (Inf.step_preserves_rhs_in_get (iter Inf.step (n - 1) s) Hctl_pred) as Hrhs_one.
    assert (Halloc_s1 : Inf.Ctrl.cu_alloc s1 = Inf.Ctrl.cu_alloc s).
    { rewrite Hiter_pred, Halloc_one. exact Halloc_pred. }
    assert (Hred_s1 : Inf.Ctrl.cu_red s1 = Inf.Ctrl.cu_red s).
    { rewrite Hiter_pred, Hred_one. exact Hred_pred. }
    assert (Hproc_s1 : Inf.Ctrl.cu_proc s1 = Inf.Ctrl.cu_proc s).
    { rewrite Hiter_pred, Hproc_one. exact Hproc_pred. }
    assert (Hrhs_s1 : Inf.Ctrl.cu_rhs s1 = Inf.Ctrl.cu_rhs s).
    { rewrite Hiter_pred, Hrhs_one. exact (proj1 Hrhs_pred). }
    assert (Hmem_s1 : Inf.Ctrl.cu_mem s1 = Inf.Ctrl.cu_mem s).
    { rewrite Hiter_pred. rewrite (get_step_mem _ Hctl_pred). exact (proj2 Hrhs_pred). }
    assert (Hproto_s1 : Inf.Ctrl.cu_proto s1 = Inf.Ctrl.PLNone).
    {
      rewrite Hiter_pred in Hctl_s1.
      assert (Hctl_drive_pred : Inf.Ctrl.cu_ctl (Inf.Ctrl.cu_drive (iter Inf.step (n - 1) s)) = CtlGet).
      { rewrite (Inf.cu_drive_preserves_ctl (iter Inf.step (n - 1) s)). exact Hctl_pred. }
      pose proof (Inf.step_get_eval (iter Inf.step (n - 1) s) Hctl_drive_pred) as Hsge.
      rewrite Hiter_pred.
      rewrite Hsge.
      destruct (Inf.Ctrl.ctl_get_done (Inf.Ctrl.cu_drive (iter Inf.step (n - 1) s))) eqn:Hgetdone.
      - repeat (rewrite let_pair_eq).
        cbn.
        reflexivity.
      - rewrite Hsge in Hctl_s1.
        cbn in Hctl_s1.
        rewrite Hctl_drive_pred in Hctl_s1.
        discriminate Hctl_s1.
    }
    destruct (get_exit_loader_init s n Hctl Hstay Hctl1 Hproto)
      as [phase [stor [p [Hload_init0 Hin_stored]]]].
    assert (Hload_init : Inf.Ctrl.cu_load s1 = Loader.init p).
    { exact Hload_init0. }
    assert (Hloadout_s1 : Loader.out (Inf.Ctrl.cu_load s1) = None).
    { rewrite Hload_init. apply Loader.init_out_none. }
    assert (Hparts_s1 : Inf.Core.parts_reachable s1).
    { exact (H.parts_reachable_iter s n Hparts). }
    destruct Hparts_s1 as [Hreach_alloc [Hreach_stor Hreach_rhs]].
    assert (Hwc_s1 : Inf.Core.well_configured s1).
    { wc_reestablish s1 Hctl_s1.
      all: try (wc_close s1 Hloadout_s1 Hproto_s1 Hred_s1 Hproc_s1 Halloc_s1 Hrhs_s1).
      exists p. exact Hload_init.
      - rewrite Hmem_s1. exact Hwr.
      - rewrite Hmem_s1. exact Hrd. }
    (* Prepare-success existential for the fetched pair at [s1]: the
       fetched pair was stored at [s], and [cu_proc] is preserved through
       [CtlGet], so [Hprep_stored] applies at [s1]'s writer state. *)
    assert (Hprep_exist_s1 : exists pa1 pa2,
      Loader.prepare
        (fun a => MemClk.mem (Inf.Ctrl.cu_mem s1) a) p
        = Some (pa1, pa2)).
    { destruct (Hprep_stored p Hin_stored) as [pa1 [pa2 Hprep_p]].
      exists pa1, pa2.
      rewrite Hmem_s1. exact Hprep_p. }
    destruct Hprep_exist_s1 as [pa1 [pa2 Hprep_s1]].
    pose proof (P.unit_progress_CtlPrepare_tight s1 p Hwc_s1 Hctl_s1 Hrhs_total
                  (ex_intro _ pa1 (ex_intro _ pa2
                     (conj Hload_init Hprep_s1)))) as Hpipe.
    destruct Hpipe as [n2 Hrest_pipe].
    destruct Hrest_pipe as [Hn2 Hcomp].
    rewrite Halloc_s1, Hrhs_s1, Hload_init in Hn2.
    pose proof (Loader.cycle_bound_init p None) as Hcb_init.
    assert (Hrl : Loader.read_bound (Inf.Ctrl.cu_mem s1) p <= MemClk.read_cap).
    { unfold Loader.read_bound.
      pose proof (MemClk.cycle_bound_read_le (Inf.Ctrl.cu_mem s1) (fst p)) as H1.
      pose proof (MemClk.cycle_bound_read_le (Inf.Ctrl.cu_mem s1) (snd p)) as H2.
      lia. }
    assert (Hprod : S (2 * Loader.cycle_bound (Loader.init p) None)
                    * S (Loader.read_bound (Inf.Ctrl.cu_mem s1) p)
                    <= S (2 * Loader.init_cycle_bound) * S (MemClk.read_cap)).
    { apply Nat.mul_le_mono; lia. }
    assert (Hiter : iter Inf.step (n + n2) s = iter Inf.step n2 s1).
    {
      rewrite (iter_add _ Inf.step n n2 s).
      change (iter Inf.step n s) with s1.
      reflexivity. }
    assert (Hnonidle : Inf.Ctrl.cu_ctl s <> CtlIdle).
    { intro Heq. rewrite Hctl in Heq. discriminate Heq. }
    assert (HIdle : Inf.Ctrl.cu_ctl (iter Inf.step (n + n2) s) = CtlIdle).
    { rewrite Hiter.
      exact (H.completed_reduction_idle s1 (iter Inf.step n2 s1) Hcomp). }
    destruct (H.first_idle_completed s (n + n2) Hnonidle ltac:(lia) HIdle) as [m [Hmle Hmcomp]].
    exists m. split.
    - assert (Hpg_cap : Inf.Ctrl.PG.Rp.cycle_bound
          (Inf.Ctrl.PG.Rp.step (Inf.Ctrl.cu_stor s) None) (Some tt)
          <= Stor.init_cycle_bound).
      { unfold Inf.Ctrl.PG.Rp.cycle_bound, Inf.Ctrl.PG.Rp.step.
        apply Nat.le_trans with (Stor.cycle_bound (Inf.Ctrl.cu_stor s) (Some tt) None).
        - exact (Stor.cycle_bound_step_mono _ None None (Some tt) None).
        - exact (Stor.cycle_bound_reachable_le _ (proj1 (proj2 Hparts)) (Some tt) None). }
      assert (Hrhs_cap : Rhs.cycle_bound (Inf.Ctrl.cu_rhs s) None <= Rhs.init_cycle_bound).
      { exact (Rhs.cycle_bound_reachable_le _ (proj2 (proj2 Hparts))). }
      assert (Hpf_cap : Inf.Ctrl.PF.Rp.cycle_bound (Inf.Ctrl.cu_alloc s) (Some (0, 0))
                        <= Alloc.init_cycle_bound).
      { unfold Inf.Ctrl.PF.Rp.cycle_bound.
        exact (Alloc.cycle_bound_reachable_le (Inf.Ctrl.cu_alloc s) (proj1 Hparts) None (Some (0, 0))). }
      assert (Hworst_cap : Inf.alloc_worst_bound (Inf.Ctrl.cu_alloc s)
                        <= Rhs.max_agents * (Alloc.init_cycle_bound + 4)).
      { unfold Inf.alloc_worst_bound, Inf.IC.Core.alloc_worst_bound, Inf.IC.Core.Ctrl.PA.Rp.cycle_bound.
        pose proof (Alloc.cycle_bound_reachable_le (Inf.Ctrl.cu_alloc s) (proj1 Hparts) (Some 0) None) as Hcap.
        apply Nat.mul_le_mono; lia. }
      unfold Inf.Core.global_cycle_bound.
      lia.
    - exact Hmcomp.
  Qed.

End MakeGet.
