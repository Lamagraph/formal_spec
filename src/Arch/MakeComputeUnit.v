(**
 * MakeComputeUnit — the composition functor.
 *
 * This module defines the **role adapters** — [ResponderSig] adapters (one per
 * 2-port part × driven port: the driven port is exposed, the other port is
 * held idle) and [RequesterSig] adapters (one per requesting part) — and the
 * **protocol instantiations** ([ProtoGet] / [ProtoAlloc] / [ProtoSave] /
 * [ProtoFree]) that wire them into the [Protocol] machinery.
 *
 * **The [resp_valid] choice (D1).** Each [ResponderSig] adapter's
 * [resp_valid] / [correct] take a **snapshot** argument [s0] — the part's
 * state at the **start of the transaction**. On the held-request trajectory
 * from [s0], the response is the pure core's result applied to [s0]. This is
 * provable from [corr_*] + [stable_*] (D1) and is useful in the guardrail
 * proof: [pcorrect] applied to this adapter gives [resp = snd (pure_core s0
 * r)] — exactly the relation the guardrail proof needs. The snapshot is
 * carried in the **joint state** of the protocol (the per-transaction values
 * live there, not in the adapter), so the adapter itself is a plain functor
 * over the part.
 *
 * **The [RequesterSig] adapters.** The auxiliary state [t] tracks the
 * requester's protocol phase (which request is outstanding, what has been
 * received); it does **not** wrap the part's machine state — the part state is
 * carried externally (by the controller / composite machine). [step] is the
 * identity on [t]; [consume] transitions the auxiliary state on the response
 * and exposes the result through a **window** (an extra [Definition] outside
 * the [RequesterSig] interface). The per-transaction inputs the [req] needs
 * (the requested size [n] for the alloc requester, the boundary pair for the
 * save requester, the [(base, size)] for the free requester) are carried in
 * the auxiliary state (D1 / D2: they are not part states, so carrying them in
 * the aux state does not violate D2).
 *
 * **The protocols.** All four ([ProtoGet] / [ProtoAlloc] / [ProtoSave] /
 * [ProtoFree]) are **generalized** (D1): the per-transaction values (the
 * part-state snapshots at transaction start) live in the joint state, and
 * [pstep] takes the **live** responder state as a separate argument (D2);
 * each [pprogress] / [pcorrect] is re-derived for the generalized functor.
 *
 * **Layering.** [MakeComputeUnit] sits in the [Arch] layer, above the part
 * Sigs it is parameterized by. It [Require Import]s the part Sigs +
 * [Protocol] + [Util] + Rocq Stdlib. Arch→Arch, a valid downward dependency.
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
Require Import ReductionResultProcessor.
Require Import Mem.
Require Import Protocol.
Require Import ComputeUnit.
Require Import LamaGraph.INet.Net.
Require Import LamaGraph.INet.Agent.

Open Scope nat_scope.
Open Scope bool_scope.

(**************************************************************************)
(** ** Channel parameter modules *)

(** [p_alloc] is the protocol channel for the alloc port: request [nat]
    (a requested size), response [AllocRes]. Defined **without** the
    [Protocol.ProtocolParams] annotation so that [p_alloc.R] / [p_alloc.S]
    **reduce** to their concrete types ([nat] / [AllocRes]): the role adapters
    use the concrete types (e.g. [option nat] for the request), and the
    structural check at the [MakeProtocol] call site bridges them to
    [option p_alloc.R] only when the latter is reducible. (With the annotation,
    [p_alloc.R] would be the opaque [Parameter] of [ProtocolParams], and
    [option nat] would not be convertible to [option p_alloc.R].) *)
Module p_alloc.
  Definition R := nat.
  Definition S := AllocRes.
End p_alloc.

(** [p_free] is the protocol channel for the free port: request [nat * nat]
    (a [(base, size)]), response [unit] (an ack). Defined **without** the
    [Protocol.ProtocolParams] annotation so that [p_free.R] / [p_free.S]
    **reduce** to their concrete types — see [p_alloc] for the rationale. *)
Module p_free.
  Definition R := prod nat nat.
  Definition S := unit.
End p_free.

(** [p_get] is the protocol channel for the get port: request [unit],
    response [GetRes]. Defined **without** the [Protocol.ProtocolParams]
    annotation so that [p_get.R] / [p_get.S] **reduce** to their concrete types
    ([unit] / [GetRes]) — see [p_alloc] for the rationale. *)
Module p_get.
  Definition R := unit.
  Definition S := GetRes.
End p_get.

(** [p_save] is the protocol channel for the save port: request [nat * nat]
    (a pair to save), response [SaveRes]. Defined **without** the
    [Protocol.ProtocolParams] annotation so that [p_save.R] / [p_save.S]
    **reduce** to their concrete types ([nat * nat] / [SaveRes]) — see [p_alloc]
    for the rationale. *)
Module p_save.
  Definition R := prod nat nat.
  Definition S := SaveRes.
End p_save.

(** [p_read] is the protocol channel for the read port: request [nat]
    (a requested address), response [cfg.D] (the returned word). Defined
    **without** the [Protocol.ProtocolParams] annotation so that [p_read.R] /
    [p_read.S] **reduce** to their concrete types — see [p_alloc] for the
    rationale. *)
Module p_read (cfg : MemCfg).
  Definition R := nat.
  Definition S := cfg.D.
End p_read.

(** [p_write] is the protocol channel for the write port: request
    [nat * cfg.D] (a [(address, word)]), response [unit] (an ack). Defined
    **without** the [Protocol.ProtocolParams] annotation so that [p_write.R] /
    [p_write.S] **reduce** to their concrete types — see [p_alloc] for the
    rationale. *)
Module p_write (cfg : MemCfg).
  Definition R := prod nat cfg.D.
  Definition S := unit.
End p_write.

(**************************************************************************)
(** ** Per-transaction values (D1 / D2) *)

(** The per-transaction values (the part-state snapshots at transaction start,
    and the non-part-state inputs the requester's [req] needs) are **not**
    packaged in modules: they are carried in the **joint state** of the
    [Proto*] functors (the part-state snapshots) and in the **requester's
    auxiliary state** (the [req] inputs). This is the D1 / D2 resolution:
    Rocq module functors cannot take term parameters, so the per-transaction
    values (which change every transaction and are only available at runtime)
    are carried in the state, not in packaging modules. The [Proto*] functors
    are therefore **generalized** (D1): the per-transaction values live in the
    joint state, and [pstep] takes the **live** responder state as a separate
    argument (D2). See the [ProtoGet] / [ProtoAlloc] / [ProtoSave] /
    [ProtoFree] modules for the concrete joint-state shapes. *)

(**************************************************************************)
(** ** The ResponderSig adapters *)

(** [MakeAllocResponder Alloc] adapts the allocator's **alloc port** to
    [ResponderSig p_alloc]: the alloc port is driven, the free port is held
    idle. [resp_valid] / [correct] take a snapshot argument [s0] (the
    allocator state at the start of the transaction) (D1). *)
Module MakeAllocResponder (clk : ClockCfg) (cfg : RegionCfg) (Alloc : AllocatorSig clk cfg).

  Definition t := Alloc.t.
  Definition step (s : t) (r : option nat) : t := Alloc.step s r None.
  Definition out (s : t) (r : option nat) : option AllocRes := Alloc.alloc_out s r None.
  Definition in_flight (s : t) : bool := Alloc.in_flight_alloc s.
  Definition cycle_bound (s : t) (r : option nat) : nat := Alloc.cycle_bound s r None.

  (** [resp_valid s (Some n) resp] holds iff, on the held-request trajectory
      from [s0], the response [resp] to the request [Some n] equals the pure
      core's result [snd (Alloc.alloc s0 n)]. Off the trajectory, the
      predicate is vacuously true. *)
  Definition resp_valid (s0 : t) (s : t) (r : option nat) (resp : AllocRes) : Prop :=
    match r with
    | Some n => (exists m, s = iter (fun s' => step s' (Some n)) m s0) ->
                resp = snd (Alloc.alloc s0 n)
    | None => True
    end.

  Lemma progress (s : t) (r : option nat) :
      r <> None -> exists n, n <= cycle_bound s r /\
        out (iter (fun s' => step s' r) n s) r <> None.
  Proof.
    intro H.
    destruct r as [n |].
    - (* r = Some n: transfer Alloc.progress_alloc (free port idle). *)
      exact (Alloc.progress_alloc s (Some n) None H).
    - (* r = None: the premise is False. *)
      exact (False_rect _ (H (eq_refl None))).
  Qed.

  (** [alloc_out_correct_on_traj]: on the held-request trajectory from [s0],
      the alloc response, once it appears, equals the pure core's result.
      Proved by combining [corr_alloc] (which pins the response at the
      handling cycle) with [stable_alloc] (which extends it to every later
      cycle) (D1). *)
  Lemma alloc_out_correct_on_traj (s0 : t) (n : nat) (m : nat) (resp : AllocRes) :
    out (iter (fun s' => step s' (Some n)) m s0) (Some n) = Some resp ->
    resp = snd (Alloc.alloc s0 n).
  Proof.
    intro Hout.
    pose proof (Alloc.corr_alloc s0 n) as Hcorr.
    destruct Hcorr as [k [Hkb [r [Hout_k [Hr _]]]]].
    destruct (Nat.leb m k) eqn:Hmk.
    - apply (proj1 (Nat.leb_le m k)) in Hmk.
      pose proof (Alloc.stable_alloc s0 (Some n) None m k Hmk) as Hstable.
      unfold out, step in Hout.
      change (Alloc.alloc_out (iter (fun s' => Alloc.step s' (Some n) None) m s0) (Some n) None = Some resp) in Hout.
      set (SC := Alloc.alloc_out (iter (fun s' => Alloc.step s' (Some n) None) m s0) (Some n) None) in *.
      rewrite Hout in Hstable.
      simpl in Hstable.
      rewrite Hstable in Hout_k.
      injection Hout_k as Hresp_r.
      exact (eq_trans Hresp_r Hr).
    - apply (proj1 (Nat.leb_nle m k)) in Hmk.
      assert (Hkm : k <= m). { lia. }
      pose proof (Alloc.stable_alloc s0 (Some n) None k m Hkm) as Hstable.
      unfold out, step in Hout_k.
      change (Alloc.alloc_out (iter (fun s' => Alloc.step s' (Some n) None) k s0) (Some n) None = Some r) in Hout_k.
      set (SC := Alloc.alloc_out (iter (fun s' => Alloc.step s' (Some n) None) k s0) (Some n) None) in *.
      rewrite Hout_k in Hstable.
      simpl in Hstable.
      unfold out, step in Hout.
      change (Alloc.alloc_out (iter (fun s' => Alloc.step s' (Some n) None) m s0) (Some n) None = Some resp) in Hout.
      rewrite Hstable in Hout.
      injection Hout as Hr_resp.
      exact (eq_trans (eq_sym Hr_resp) Hr).
  Qed.

  Lemma correct (s0 : t) (s : t) (r : option nat) (resp : AllocRes) :
      out s r = Some resp -> resp_valid s0 s r resp.
  Proof.
    intro Hout.
    destruct r as [n |].
    - intros Htraj.
      destruct Htraj as [m Hs].
      subst s.
      exact (alloc_out_correct_on_traj s0 n m resp Hout).
    - exact I.
  Qed.

End MakeAllocResponder.

(**************************************************************************)

(** [MakeFreeResponder Alloc] adapts the allocator's **free port** to
    [ResponderSig p_free]: the free port is driven, the alloc port is held
    idle. The free response is an **ack** (no data), so [resp_valid] is
    trivially [True] and [correct] is immediate. [resp_valid] / [correct] take
    a snapshot argument [s0] for uniformity with the other adapters (unused
    here). *)
Module MakeFreeResponder (clk : ClockCfg) (cfg : RegionCfg) (Alloc : AllocatorSig clk cfg).

  Definition t := Alloc.t.
  Definition step (s : t) (r : option (nat * nat)) : t := Alloc.step s None r.
  Definition out (s : t) (r : option (nat * nat)) : option unit :=
    if Alloc.free_out s None r then Some tt else None.
  Definition in_flight (s : t) : bool := Alloc.in_flight_free s.
  Definition cycle_bound (s : t) (r : option (nat * nat)) : nat := Alloc.cycle_bound s None r.

  Definition resp_valid (s0 : t) (s : t) (r : option (nat * nat)) (resp : unit) : Prop := True.

  Lemma progress (s : t) (r : option (nat * nat)) :
      r <> None -> exists n, n <= cycle_bound s r /\
        out (iter (fun s' => step s' r) n s) r <> None.
  Proof.
    intro H.
    destruct r as [[b sz] |].
    - (* r = Some (b, sz): transfer Alloc.progress_free. *)
      assert (Hprem : Some (b, sz) <> None). { intros H'. discriminate H'. }
      pose proof (Alloc.progress_free s None (Some (b, sz)) Hprem) as Hp.
      destruct Hp as [n [Hn Hfo]].
      exists n.
      split.
      + exact Hn.
      + (* out ... = Some tt (the ack), hence <> None. *)
        unfold out, step.
        change ((if Alloc.free_out (iter (fun s' : Alloc.t => Alloc.step s' None (Some (b, sz))) n s) None (Some (b, sz)) then Some tt else None) <> None).
        rewrite Hfo.
        simpl.
        discriminate.
    - (* r = None: the premise is False. *)
      exact (False_rect _ (H (eq_refl None))).
  Qed.

  Lemma correct (s0 : t) (s : t) (r : option (nat * nat)) (resp : unit) :
      out s r = Some resp -> resp_valid s0 s r resp.
  Proof.
    intros.
    exact I.
  Qed.

End MakeFreeResponder.

(**************************************************************************)

(** [MakeGetResponder Stor] adapts the storage's **get port** to
    [ResponderSig p_get]: the get port is driven, the save port is held idle.
    The response is the pair from the pure core [get_pair s0] (or [GEmpty] if
    the storage is empty at [s0]), so [resp_valid] is keyed on the snapshot
    argument [s0] (the storage state at the start of the transaction) via the
    trajectory implication (D1). *)
Module MakeGetResponder (clk : ClockCfg)
    (ap_alloc_cfg : RegionCfg) (ap_alloc : AllocatorSig clk ap_alloc_cfg)
    (ap_mem_cfg : MemCfg) (ap_mem : MemSig clk ap_mem_cfg)
    (Stor : ActivePairsStorageSig clk ap_alloc_cfg ap_alloc ap_mem_cfg ap_mem).

  Definition t := Stor.t.
  Definition step (s : t) (r : option unit) : t := Stor.step s r None.
  Definition out (s : t) (r : option unit) : option GetRes := Stor.get_out s r None.
  Definition in_flight (s : t) : bool := Stor.in_flight_get s.
  Definition cycle_bound (s : t) (r : option unit) : nat := Stor.cycle_bound s r None.

  (** [get_res_of s] is the [GetRes] corresponding to the pure core
      [get_pair s]: [GPair a1 a2] if a pair is returned, [GEmpty] otherwise. *)
  Definition get_res_of (s : t) : GetRes :=
    match Stor.get_pair s with
    | (_, Some (a1, a2)) => GPair a1 a2
    | (_, None) => GEmpty
    end.

  Definition resp_valid (s0 : t) (s : t) (r : option unit) (resp : GetRes) : Prop :=
    match r with
    | Some tt => (exists m, s = iter (fun s' => step s' (Some tt)) m s0) ->
                 resp = get_res_of s0
    | None => True
    end.

  Lemma progress (s : t) (r : option unit) :
      r <> None -> exists n, n <= cycle_bound s r /\
        out (iter (fun s' => step s' r) n s) r <> None.
  Proof.
    intro H.
    destruct r as [u |].
    - (* r = Some u (u : unit): transfer Stor.progress_get. The goal and the
         lemma both use the same request (Some u), so no unit-canonicalization
         is needed here. *)
      exact (Stor.progress_get s (Some u) None H).
    - (* r = None: the premise is False. *)
      exact (False_rect _ (H (eq_refl None))).
  Qed.

  (** [corr_get_res s]: there is a cycle [k] within the bound at which the get
      response equals [Some (get_res_of s)] (the pure core's result). Extracted
      from [Stor.corr_get] by case-splitting on [get_pair s]. *)
  Lemma corr_get_res (s : t) :
    exists k, k <= cycle_bound s (Some tt) /\
      out (iter (fun s' => step s' (Some tt)) k s) (Some tt) = Some (get_res_of s).
  Proof.
    pose proof (Stor.corr_get s) as Hcorr.
    destruct Hcorr as [k [Hkb Hmatch]].
    exists k.
    split.
    - exact Hkb.
    - (* Hmatch is a match on [get_pair s]; [get_res_of s] is the same match.
         Case-split on [get_pair s] (keeping the equation Hgp) to align the two
         matches: expose get_res_of's match, name its scrutinee, substitute Hgp,
         and reduce. *)
      destruct (Stor.get_pair s) as [s' res] eqn:Hgp.
      destruct res as [[a1 a2] |].
      + (* get_pair s = (s', Some (a1, a2)): both matches pick GPair. *)
        unfold get_res_of.
        set (GP := Stor.get_pair s) in *.
        rewrite Hgp in *.
        simpl.
        destruct Hmatch as [Hout_k _].
        unfold out, step.
        change (Stor.get_out (iter (fun s' : Stor.t => Stor.step s' (Some tt) None) k s) (Some tt) None = Some (GPair a1 a2)).
        exact Hout_k.
      + (* get_pair s = (s', None): both matches pick GEmpty. *)
        unfold get_res_of.
        set (GP := Stor.get_pair s) in *.
        rewrite Hgp in *.
        simpl.
        destruct Hmatch as [Hout_k _].
        unfold out, step.
        change (Stor.get_out (iter (fun s' : Stor.t => Stor.step s' (Some tt) None) k s) (Some tt) None = Some GEmpty).
        exact Hout_k.
  Qed.

  (** [get_out_correct_on_traj]: on the held-request trajectory from the
      snapshot [s0], the get response, once it appears, equals
      [get_res_of s0]. Proved from [corr_get_res] + [Stor.stable_get] (D1). *)
  Lemma get_out_correct_on_traj (s0 : t) (m : nat) (resp : GetRes) :
    out (iter (fun s' => step s' (Some tt)) m s0) (Some tt) = Some resp ->
    resp = get_res_of s0.
  Proof.
    intro Hout.
    pose proof (corr_get_res s0) as Hcorr.
    destruct Hcorr as [k [Hkb Hout_k]].
    destruct (Nat.leb m k) eqn:Hmk.
    - apply (proj1 (Nat.leb_le m k)) in Hmk.
      pose proof (Stor.stable_get s0 (Some tt) None m k Hmk) as Hstable.
      unfold out, step in Hout.
      change (Stor.get_out (iter (fun s' => Stor.step s' (Some tt) None) m s0) (Some tt) None = Some resp) in Hout.
      set (SC := Stor.get_out (iter (fun s' => Stor.step s' (Some tt) None) m s0) (Some tt) None) in *.
      rewrite Hout in Hstable.
      simpl in Hstable.
      change (Stor.get_out (iter (fun s' => Stor.step s' (Some tt) None) k s0) (Some tt) None = Some resp) in Hstable.
      unfold out, step in Hout_k.
      change (Stor.get_out (iter (fun s' => Stor.step s' (Some tt) None) k s0) (Some tt) None = Some (get_res_of s0)) in Hout_k.
      rewrite Hstable in Hout_k.
      injection Hout_k as Hresp.
      exact Hresp.
    - apply (proj1 (Nat.leb_nle m k)) in Hmk.
      assert (Hkm : k <= m). { lia. }
      pose proof (Stor.stable_get s0 (Some tt) None k m Hkm) as Hstable.
      unfold out, step in Hout_k.
      change (Stor.get_out (iter (fun s' => Stor.step s' (Some tt) None) k s0) (Some tt) None = Some (get_res_of s0)) in Hout_k.
      set (SC := Stor.get_out (iter (fun s' => Stor.step s' (Some tt) None) k s0) (Some tt) None) in *.
      rewrite Hout_k in Hstable.
      simpl in Hstable.
      change (Stor.get_out (iter (fun s' => Stor.step s' (Some tt) None) m s0) (Some tt) None = Some (get_res_of s0)) in Hstable.
      unfold out, step in Hout.
      change (Stor.get_out (iter (fun s' => Stor.step s' (Some tt) None) m s0) (Some tt) None = Some resp) in Hout.
      rewrite Hstable in Hout.
      injection Hout as Hresp.
      exact (eq_sym Hresp).
  Qed.

  Lemma correct (s0 : t) (s : t) (r : option unit) (resp : GetRes) :
      out s r = Some resp -> resp_valid s0 s r resp.
  Proof.
    intro Hout.
    destruct r as [u |].
    - destruct u.
      intros Htraj.
      destruct Htraj as [m Hs].
      subst s.
      exact (get_out_correct_on_traj s0 m resp Hout).
    - exact I.
  Qed.

End MakeGetResponder.

(**************************************************************************)

(** [MakeSaveResponder Stor] adapts the storage's **save port** to
    [ResponderSig p_save]: the save port is driven, the get port is held idle.
    The response is the [SaveRes] from the pure core [save_pair s0 a1 a2], so
    [resp_valid] is keyed on the snapshot argument [s0] (the storage state at
    the start of the transaction) via the trajectory implication (D1). *)
Module MakeSaveResponder (clk : ClockCfg)
    (ap_alloc_cfg : RegionCfg) (ap_alloc : AllocatorSig clk ap_alloc_cfg)
    (ap_mem_cfg : MemCfg) (ap_mem : MemSig clk ap_mem_cfg)
    (Stor : ActivePairsStorageSig clk ap_alloc_cfg ap_alloc ap_mem_cfg ap_mem).

  Definition t := Stor.t.
  Definition step (s : t) (r : option (nat * nat)) : t := Stor.step s None r.
  Definition out (s : t) (r : option (nat * nat)) : option SaveRes := Stor.save_out s None r.
  Definition in_flight (s : t) : bool := Stor.in_flight_save s.
  Definition cycle_bound (s : t) (r : option (nat * nat)) : nat := Stor.cycle_bound s None r.

  (** [save_res_of s a1 a2] is the [SaveRes] of the pure core
      [save_pair s a1 a2]. *)
  Definition save_res_of (s : t) (a1 a2 : nat) : SaveRes :=
    snd (Stor.save_pair s a1 a2).

  Definition resp_valid (s0 : t) (s : t) (r : option (nat * nat)) (resp : SaveRes) : Prop :=
    match r with
    | Some (a1, a2) => (exists m, s = iter (fun s' => step s' (Some (a1, a2))) m s0) ->
                       resp = save_res_of s0 a1 a2
    | None => True
    end.

  Lemma progress (s : t) (r : option (nat * nat)) :
      r <> None -> exists n, n <= cycle_bound s r /\
        out (iter (fun s' => step s' r) n s) r <> None.
  Proof.
    intro H.
    destruct r as [[a1 a2] |].
    - (* r = Some (a1, a2): transfer Stor.progress_save. *)
      exact (Stor.progress_save s None (Some (a1, a2)) H).
    - (* r = None: the premise is False. *)
      exact (False_rect _ (H (eq_refl None))).
  Qed.

  (** [corr_save_res s a1 a2]: there is a cycle [k] within the bound at which
      the save response equals [Some (save_res_of s a1 a2)] (the pure core's
      result). Extracted from [Stor.corr_save] by case-splitting on
      [save_pair s a1 a2]. *)
  Lemma corr_save_res (s : t) (a1 a2 : nat) :
    exists k, k <= cycle_bound s (Some (a1, a2)) /\
      out (iter (fun s' => step s' (Some (a1, a2))) k s) (Some (a1, a2))
        = Some (save_res_of s a1 a2).
  Proof.
    pose proof (Stor.corr_save s a1 a2) as Hcorr.
    destruct Hcorr as [k [Hkb Hmatch]].
    exists k.
    split.
    - exact Hkb.
    - (* Hmatch is a match on [save_pair s a1 a2]; [save_res_of s a1 a2] is its
         second projection. Case-split on [save_pair s a1 a2] (keeping Hgp) to
         align the two. *)
      destruct (Stor.save_pair s a1 a2) as [s' res] eqn:Hgp.
      destruct res.
      + (* save_pair s a1 a2 = (s', SaveOk). *)
        unfold save_res_of.
        set (GP := Stor.save_pair s a1 a2) in *.
        rewrite Hgp in *.
        simpl.
        destruct Hmatch as [Hout_k _].
        unfold out, step.
        change (Stor.save_out (iter (fun s' : Stor.t => Stor.step s' None (Some (a1, a2))) k s) None (Some (a1, a2)) = Some SaveOk).
        exact Hout_k.
      + (* save_pair s a1 a2 = (s', SaveOom). *)
        unfold save_res_of.
        set (GP := Stor.save_pair s a1 a2) in *.
        rewrite Hgp in *.
        simpl.
        destruct Hmatch as [Hout_k _].
        unfold out, step.
        change (Stor.save_out (iter (fun s' : Stor.t => Stor.step s' None (Some (a1, a2))) k s) None (Some (a1, a2)) = Some SaveOom).
        exact Hout_k.
  Qed.

  (** [save_out_correct_on_traj]: on the held-request trajectory from the
      snapshot [s0], the save response, once it appears, equals
      [save_res_of s0 a1 a2]. Proved from [corr_save_res] +
      [Stor.stable_save] (D1). *)
  Lemma save_out_correct_on_traj (s0 : t) (m : nat) (a1 a2 : nat) (resp : SaveRes) :
    out (iter (fun s' => step s' (Some (a1, a2))) m s0) (Some (a1, a2)) = Some resp ->
    resp = save_res_of s0 a1 a2.
  Proof.
    intro Hout.
    pose proof (corr_save_res s0 a1 a2) as Hcorr.
    destruct Hcorr as [k [Hkb Hout_k]].
    destruct (Nat.leb m k) eqn:Hmk.
    - apply (proj1 (Nat.leb_le m k)) in Hmk.
      pose proof (Stor.stable_save s0 None (Some (a1, a2)) m k Hmk) as Hstable.
      unfold out, step in Hout.
      change (Stor.save_out (iter (fun s' => Stor.step s' None (Some (a1, a2))) m s0) None (Some (a1, a2)) = Some resp) in Hout.
      set (SC := Stor.save_out (iter (fun s' => Stor.step s' None (Some (a1, a2))) m s0) None (Some (a1, a2))) in *.
      rewrite Hout in Hstable.
      simpl in Hstable.
      change (Stor.save_out (iter (fun s' => Stor.step s' None (Some (a1, a2))) k s0) None (Some (a1, a2)) = Some resp) in Hstable.
      unfold out, step in Hout_k.
      change (Stor.save_out (iter (fun s' => Stor.step s' None (Some (a1, a2))) k s0) None (Some (a1, a2)) = Some (save_res_of s0 a1 a2)) in Hout_k.
      rewrite Hstable in Hout_k.
      injection Hout_k as Hresp.
      exact Hresp.
    - apply (proj1 (Nat.leb_nle m k)) in Hmk.
      assert (Hkm : k <= m). { lia. }
      pose proof (Stor.stable_save s0 None (Some (a1, a2)) k m Hkm) as Hstable.
      unfold out, step in Hout_k.
      change (Stor.save_out (iter (fun s' => Stor.step s' None (Some (a1, a2))) k s0) None (Some (a1, a2)) = Some (save_res_of s0 a1 a2)) in Hout_k.
      set (SC := Stor.save_out (iter (fun s' => Stor.step s' None (Some (a1, a2))) k s0) None (Some (a1, a2))) in *.
      rewrite Hout_k in Hstable.
      simpl in Hstable.
      change (Stor.save_out (iter (fun s' => Stor.step s' None (Some (a1, a2))) m s0) None (Some (a1, a2)) = Some (save_res_of s0 a1 a2)) in Hstable.
      unfold out, step in Hout.
      change (Stor.save_out (iter (fun s' => Stor.step s' None (Some (a1, a2))) m s0) None (Some (a1, a2)) = Some resp) in Hout.
      rewrite Hstable in Hout.
      injection Hout as Hresp.
      exact (eq_sym Hresp).
  Qed.

  Lemma correct (s0 : t) (s : t) (r : option (nat * nat)) (resp : SaveRes) :
      out s r = Some resp -> resp_valid s0 s r resp.
  Proof.
    intro Hout.
    destruct r as [[a1 a2] |].
    - intros Htraj.
      destruct Htraj as [m Hs].
      subst s.
      exact (save_out_correct_on_traj s0 m a1 a2 resp Hout).
    - exact I.
  Qed.

End MakeSaveResponder.

(**************************************************************************)

(** [MakeReadResponder Mem] adapts the memory's **read port** to
    [ResponderSig (p_read cfg)]: the read port is driven, the write port is
    held idle. Unlike the other adapters, [resp_valid] is keyed on the
    **current** state [s]: [Mem.read_out_correct] pins a completed read's word
    to [mem s a] at its **completion** cycle [s], so [resp_valid s (Some a) d
    := d = Mem.mem s a] and [correct] is a direct application of
    [Mem.read_out_correct]. [MemSig] has no [cycle_bound] window, so the
    adapter supplies the configured read latency [cfg.read_lat] as a constant
    bound. *)
Module MakeReadResponder (clk : ClockCfg) (cfg : MemCfg) (Mem : MemSig clk cfg).

  Definition t := Mem.t.
  Definition step (s : t) (r : option nat) : t := Mem.step s r None.
  Definition out (s : t) (r : option nat) : option cfg.D := Mem.read_out s r None.
  Definition in_flight (s : t) : bool := Mem.in_flight_read s.
  Definition cycle_bound (s : t) (r : option nat) : nat := cfg.read_lat.

  Definition resp_valid (s : t) (r : option nat) (resp : cfg.D) : Prop :=
    match r with
    | Some a => resp = Mem.mem s a
    | None => True
    end.

  Lemma progress (s : t) (r : option nat) :
      r <> None -> exists n, n <= cycle_bound s r /\
        out (iter (fun s' => step s' r) n s) r <> None.
  Proof.
    intro H.
    destruct r as [a |].
    - (* r = Some a: transfer Mem.progress_read with the write port idle. *)
      pose proof (Mem.progress_read s a None) as Hp.
      destruct Hp as [n [Hn Hro]].
      exists n.
      split.
      + (* n <= cycle_bound s (Some a) = cfg.read_lat. *)
        unfold cycle_bound.
        exact Hn.
      + (* out ... <> None: the read returns a word. *)
        unfold out, step.
        change (Mem.read_out (iter (fun s' : Mem.t => Mem.step s' (Some a) None) n s) (Some a) None <> None).
        exact Hro.
    - (* r = None: the premise is False. *)
      exact (False_rect _ (H (eq_refl None))).
  Qed.

  Lemma correct (s : t) (r : option nat) (resp : cfg.D) :
      out s r = Some resp -> resp_valid s r resp.
  Proof.
    intro Hout.
    destruct r as [a |].
    - (* r = Some a: resp_valid s (Some a) resp = resp = Mem.mem s a, by
         Mem.read_out_correct (the word is the completion-cycle contents). *)
      unfold out in Hout.
      exact (Mem.read_out_correct s a None resp Hout).
    - (* r = None: resp_valid s None resp = True. *)
      exact I.
  Qed.

End MakeReadResponder.

(**************************************************************************)

(** [MakeWriteResponder Mem] adapts the memory's **write port** to
    [ResponderSig (p_write cfg)]: the write port is driven, the read port is
    held idle. The write response is an **ack** (no data), so [resp_valid] is
    trivially [True] and [correct] is immediate. [MemSig] has no [cycle_bound]
    window, so the adapter supplies the configured write latency
    [cfg.write_lat] as a constant bound. *)
Module MakeWriteResponder (clk : ClockCfg) (cfg : MemCfg) (Mem : MemSig clk cfg).

  Definition t := Mem.t.
  Definition step (s : t) (r : option (nat * cfg.D)) : t := Mem.step s None r.
  Definition out (s : t) (r : option (nat * cfg.D)) : option unit :=
    if Mem.write_out s None r then Some tt else None.
  Definition in_flight (s : t) : bool := Mem.in_flight_write s.
  Definition cycle_bound (s : t) (r : option (nat * cfg.D)) : nat := cfg.write_lat.

  Definition resp_valid (s : t) (r : option (nat * cfg.D)) (resp : unit) : Prop := True.

  Lemma progress (s : t) (r : option (nat * cfg.D)) :
      r <> None -> exists n, n <= cycle_bound s r /\
        out (iter (fun s' => step s' r) n s) r <> None.
  Proof.
    intro H.
    destruct r as [[a d] |].
    - (* r = Some (a, d): transfer Mem.progress_write with the read port idle. *)
      pose proof (Mem.progress_write s a d None) as Hp.
      destruct Hp as [n [Hn Hwo]].
      exists n.
      split.
      + (* n <= cycle_bound s (Some (a, d)) = cfg.write_lat. *)
        unfold cycle_bound.
        exact Hn.
      + (* out ... = Some tt (the ack), hence <> None. *)
        unfold out, step.
        change ((if Mem.write_out (iter (fun s' : Mem.t => Mem.step s' None (Some (a, d))) n s) None (Some (a, d)) then Some tt else None) <> None).
        rewrite Hwo.
        simpl.
        discriminate.
    - (* r = None: the premise is False. *)
      exact (False_rect _ (H (eq_refl None))).
  Qed.

  Lemma correct (s : t) (r : option (nat * cfg.D)) (resp : unit) :
      out s r = Some resp -> resp_valid s r resp.
  Proof.
    intros.
    exact I.
  Qed.

End MakeWriteResponder.

(**************************************************************************)
(** ** The RequesterSig adapters *)

(** The [RequesterSig] adapters are the **requester** half of the peer-to-peer
    protocol — one per part that *drives* a protocol channel. Unlike the
    [ResponderSig] adapters (which adapt a 2-port part's driven port), a
    requester is a **Moore machine** (DECIDE-L5): its [step] takes no per-cycle
    input (the incoming datum is baked in at [init]), it exposes a [req] window
    (the request to present when ready), and it folds the response in via
    [consume]. Each adapter carries a small **auxiliary state** that tracks the
    protocol phase (e.g. "before the get" / "after the get"), and proves the
    [req_stable] law (the request is held while present).

    **The auxiliary state is local to the adapter.** For all three adapters,
    the auxiliary state tracks only the protocol phase; the part's own machine
    state is **carried externally** (by the controller / composite machine),
    not wrapped here. Consequently [step] is the identity on the auxiliary
    state, and [consume] transitions the auxiliary state on the response,
    exposing the result through a **window** (an extra [Definition] outside the
    [RequesterSig] interface). *)

(**************************************************************************)
(** ** The requester auxiliary states (top-level) *)

(** The four requester auxiliary-state inductives are defined at the **top
    level** (not inside the [Make*Requester] modules) so that their
    **constructors** are accessible to the composite machine ([MakeController],
    S4). The [Make*Requester] modules are filtered by [RequesterSig], whose
    [t] is an opaque [Parameter]; an inductive defined *inside* such a module
    is not exported through the filtered path, so its constructors cannot be
    named from outside. Defining the inductives here and aliasing each module's
    [t] to the corresponding top-level inductive keeps the modules filtered by
    [RequesterSig] while making the constructors available to [cu_step] (which
    builds the initial auxiliary state of each protocol). The inductives are
    parameterless (they carry only [nat] payloads), so lifting them out of the
    functor modules is sound. *)

(** The **loader** requester's auxiliary state: [NotLoaded] (before the get
    protocol) or [Loaded (a1, a2)] (after, carrying the loaded pair). *)
Inductive loader_rq_aux := NotLoaded | Loaded of nat * nat.

(** The **reducer** requester's auxiliary state: [Waiting1 n] (before Alloc1,
    carrying the requested size [n]), [Waiting2 (a1, n)] (between Alloc1 and
    Alloc2, carrying the first base [a1] and the size [n]), [Ready (a1, n)]
    (after both, carrying the first base [a1] and the size [n]). *)
Inductive reducer_rq_aux :=
  Waiting1 of nat | Waiting2 of nat * nat | Ready of nat * nat.

(** The **processor** requester's auxiliary state: [NotSaved (a1, a2)] (before
    the save protocol, carrying the boundary pair) or [Saved] (after). *)
Inductive processor_rq_aux := NotSaved of nat * nat | Saved.

(** The **free** requester's auxiliary state: [FreePending (base, size)]
    (before Free1), [FreePending2 (base, size)] (after the first ack, before
    Free2), [Freed] (after the second ack). *)
Inductive free_rq_aux :=
  FreePending of nat * nat | FreePending2 of nat * nat | Freed.

(**************************************************************************)

(** [MakeLoaderRequester] adapts the **loader** to [RequesterSig p_get]: the
    loader is the requester of the **get** protocol. The get protocol: the
    loader requests a pair from the storage (request [unit]); the storage
    responds with a pair ([GPair a1 a2]) or [GEmpty]. The auxiliary state is
    [NotLoaded] (before the get protocol) or [Loaded (a1, a2)] (after, carrying
    the loaded pair); the loader's machine state is carried externally (by the
    controller / composite machine), not here. The loaded pair is exposed
    through the [loaded_pair] window. *)
Module MakeLoaderRequester (clk : ClockCfg) (loader_cfg : LoaderParams).

  (** The auxiliary state: [NotLoaded] (before the get protocol) or [Loaded]
      (after, carrying the loaded pair). The loader's machine state is carried
      externally (by the controller / composite machine), not here. [t] is the
      top-level [loader_rq_aux] inductive (defined outside the module so its
      constructors are accessible to the composite machine, S4). *)
  Definition t := loader_rq_aux.

  Definition step (s : t) : t := s.

  Definition req (s : t) : option unit :=
    match s with
    | NotLoaded => Some tt
    | Loaded _ => None
    end.

  Definition consume (s : t) (resp : GetRes) : t :=
    match s, resp with
    | NotLoaded, GPair a1 a2 => Loaded (a1, a2)
    | NotLoaded, GEmpty => NotLoaded
    | Loaded p, _ => Loaded p
    end.

  Definition progress (s : t) : nat :=
    match s with
    | NotLoaded => 0
    | Loaded _ => 1
    end.

  Lemma req_stable (s : t) : req s <> None -> req (step s) = req s.
  Proof.
    destruct s; simpl; intros H; try discriminate; reflexivity.
  Qed.

  (** Window: the loaded pair, exposed for the composite machine. *)
  Definition loaded_pair (s : t) : option (nat * nat) :=
    match s with
    | NotLoaded => None
    | Loaded p => Some p
    end.

End MakeLoaderRequester.

(**************************************************************************)

(** [MakeReducerRequester] adapts the **reducer** to
    [RequesterSig p_alloc]: the reducer is the requester of the **alloc**
    protocol. The reducer needs **two** allocations (Alloc1 and Alloc2): the
    auxiliary state tracks which allocation is in progress — [Waiting1 n]
    (before Alloc1, carrying the requested size [n]), [Waiting2 (a1, n)]
    (between Alloc1 and Alloc2, carrying the first base [a1] and the size [n]),
    [Ready (a1, n)] (after both, carrying the first base [a1] and the size
    [n]). The reducer's machine state is carried externally (by the controller
    / composite machine), not here. The requested size [n] is carried in the
    auxiliary state (D1 / D2: the per-transaction input the [req] needs is in
    the aux state, not a packaging module). The request is the requested size
    [n] (held across both allocations). On the first [AOk a1], the state moves
    to [Waiting2 (a1, n)]; on the second [AOk], the state moves to
    [Ready (a1, n)] (the first base [a1]; the second address is not used by the
    reducer — it is carried by the controller for the processor). [AOom] leaves
    the state unchanged (retry). The allocated base is exposed through the
    [allocated_base] window. *)
Module MakeReducerRequester (clk : ClockCfg).

  (** The auxiliary state: [Waiting1 n] (before Alloc1, carrying the size
      [n]), [Waiting2 (a1, n)] (between Alloc1 and Alloc2, carrying the first
      base [a1] and the size [n]), [Ready (a1, n)] (after both, carrying the
      first base [a1] and the size [n]). The reducer's machine state is carried
      externally (by the controller / composite machine), not here. [t] is the
      top-level [reducer_rq_aux] inductive (defined outside the module so its
      constructors are accessible to the composite machine, S4). *)
  Definition t := reducer_rq_aux.

  Definition step (s : t) : t := s.

  Definition req (s : t) : option nat :=
    match s with
    | Waiting1 n => Some n
    | Waiting2 (_, n) => Some n
    | Ready _ => None
    end.

  Definition consume (s : t) (resp : AllocRes) : t :=
    match s, resp with
    | Waiting1 n, Allocator.AOk a1 => Waiting2 (a1, n)
    | Waiting1 n, Allocator.AOom => Waiting1 n
    | Waiting2 (a1, n), Allocator.AOk _ => Ready (a1, n)
    | Waiting2 (a1, n), Allocator.AOom => Waiting2 (a1, n)
    | Ready (a1, n), _ => Ready (a1, n)
    end.

  Definition progress (s : t) : nat :=
    match s with
    | Waiting1 _ => 0
    | Waiting2 _ => 1
    | Ready _ => 2
    end.

  Lemma req_stable (s : t) : req s <> None -> req (step s) = req s.
  Proof.
    destruct s; simpl; intros H; try discriminate; reflexivity.
  Qed.

  (** Window: the allocated base, exposed for the composite machine. *)
  Definition allocated_base (s : t) : option nat :=
    match s with
    | Waiting1 _ => None
    | Waiting2 _ => None
    | Ready (a1, _) => Some a1
    end.

End MakeReducerRequester.

(**************************************************************************)

(** [MakeProcessorRequester] adapts the **processor** to
    [RequesterSig p_save]: the processor is the requester of the **save**
    protocol. The processor saves the boundary pair [(a1, a2)] to the storage
    (request [(a1, a2)]); the storage responds with an ack ([SaveRes]). The
    auxiliary state is [NotSaved (a1, a2)] (before the save protocol, carrying
    the boundary pair) or [Saved] (after). **The processor's state is carried
    externally** (by the controller / composite machine), not by the adapter:
    the processor is already running (its state is opaque), so the adapter only
    tracks whether the save is done. The boundary pair [(a1, a2)] is carried in
    the auxiliary state (D1 / D2: the per-transaction input the [req] needs is
    in the aux state, not a packaging module). *)
Module MakeProcessorRequester (clk : ClockCfg).

  (** The auxiliary state: [NotSaved (a1, a2)] (before the save protocol,
      carrying the boundary pair) or [Saved] (after). The processor's state is
      carried externally, not here. [t] is the top-level [processor_rq_aux]
      inductive (defined outside the module so its constructors are accessible
      to the composite machine, S4). *)
  Definition t := processor_rq_aux.

  Definition step (s : t) : t := s.

  Definition req (s : t) : option (nat * nat) :=
    match s with
    | NotSaved (a1, a2) => Some (a1, a2)
    | Saved => None
    end.

  Definition consume (s : t) (resp : SaveRes) : t :=
    match s with
    | NotSaved _ => Saved
    | Saved => Saved
    end.

  Definition progress (s : t) : nat :=
    match s with
    | NotSaved _ => 0
    | Saved => 1
    end.

  Lemma req_stable (s : t) : req s <> None -> req (step s) = req s.
  Proof.
    destruct s; simpl; intros H; try discriminate; reflexivity.
  Qed.

End MakeProcessorRequester.

(**************************************************************************)

(** [MakeFreeRequester] is the **free** requester: a small auxiliary-state
    machine (NOT a part) that presents [Some (base, size)] on the free port
    **twice** (once for Free1, once for Free2). The auxiliary state counts the
    two frees: [FreePending (base, size)] (before Free1), [FreePending2
    (base, size)] (after the first ack, before Free2), [Freed] (after the
    second ack). The [req] returns [Some (base, size)] while pending and
    [None] when freed. The [base] / [size] are carried in the auxiliary state
    (D1 / D2: the per-transaction inputs the [req] needs are in the aux state,
    not a packaging module). *)
Module MakeFreeRequester (clk : ClockCfg).

  (** The auxiliary state: [FreePending (base, size)] (before Free1),
      [FreePending2 (base, size)] (after the first ack, before Free2), [Freed]
      (after the second ack). [t] is the top-level [free_rq_aux] inductive
      (defined outside the module so its constructors are accessible to the
      composite machine, S4). *)
  Definition t := free_rq_aux.

  Definition step (s : t) : t := s.

  Definition req (s : t) : option (nat * nat) :=
    match s with
    | FreePending (b, sz) => Some (b, sz)
    | FreePending2 (b, sz) => Some (b, sz)
    | Freed => None
    end.

  Definition consume (s : t) (resp : unit) : t :=
    match s with
    | FreePending (b, sz) => FreePending2 (b, sz)
    | FreePending2 (b, sz) => Freed
    | Freed => Freed
    end.

  Definition progress (s : t) : nat :=
    match s with
    | FreePending _ => 0
    | FreePending2 _ => 1
    | Freed => 2
    end.

  Lemma req_stable (s : t) : req s <> None -> req (step s) = req s.
  Proof.
    destruct s; simpl; intros H; try discriminate; reflexivity.
  Qed.

End MakeFreeRequester.

(**************************************************************************)
(** ** The protocol instantiations *)

(** The [Proto*] modules are the **concrete protocol instantiations**. All four
    ([ProtoGet] / [ProtoAlloc] / [ProtoSave] / [ProtoFree]) are **generalized**
    (D1): the per-transaction values (the part-state snapshots at transaction
    start, and the non-part-state inputs the requester's [req] needs) live in
    the **joint state** (the part-state snapshots) and in the **requester's
    auxiliary state** (the [req] inputs), and [pstep] takes the **live**
    responder state as a separate argument (D2); each [pprogress] / [pcorrect]
    is re-derived for the generalized functor. Each [Proto*] module is a
    functor over its parts; the composite machine (a later subtask)
    instantiates them. *)

(**************************************************************************)

(** [ProtoGet] is the **get** protocol, **generalized** (D1): the loader
    (requester) drives the storage's get port (responder). The loader requests
    a pair; the storage responds with a pair or [GEmpty]; the loader consumes
    the pair.
    * The **joint state** [state] is [phase * Rq.t * Stor.t * Rd.t]: the
      protocol [phase], the requester's auxiliary state, and the **snapshots**
      of the storage / reader states at the **start of the transaction**
      (frozen; the live storage state is threaded separately).
    * [pstep] takes the joint state **and** the live storage state:
      [pstep : state * Stor.t -> state * option p_get.R]. The phases are
      [CheckReady] (advance to [Request] when the requester has a pending
      request and the responder is not in flight), [Request] / [Wait] (send /
      hold the request; advance to [Done] when the response appears), and
      [Done] (consume the response, returning to [CheckReady]).
    * The coupled trajectory [PQ] threads the live storage state alongside the
      joint state: [PQ : Rq.t * Stor.t * Rd.t * Stor.t * nat -> state *
      Stor.t].
    * [pprogress] / [pcorrect] are **re-derived** for the generalized functor
      (they do not come from [MakeProtocol]).
    Defined as a module **body** (not a [:=] alias) with nested [Rq] / [Rp]
    modules: Rocq does not permit a **parenthesized** functor application in a
    module alias ([:=] body), so the requester / responder functor applications
    are bound to nested modules. *)
Module ProtoGet (clk : ClockCfg)
    (ap_alloc_cfg : RegionCfg) (ap_alloc : AllocatorSig clk ap_alloc_cfg)
    (ap_mem_cfg : MemCfg) (ap_mem : MemSig clk ap_mem_cfg)
    (Stor : ActivePairsStorageSig clk ap_alloc_cfg ap_alloc ap_mem_cfg ap_mem)
    (loader_cfg : LoaderParams) (Rd : MemoryReaderSig loader_cfg).
  Module Rq := MakeLoaderRequester clk loader_cfg.
  Module Rp := MakeGetResponder clk ap_alloc_cfg ap_alloc ap_mem_cfg ap_mem Stor.

  Inductive phase := CheckReady | Request | Wait | Done.
  Definition state : Type := phase * Rq.t * Stor.t * Rd.t.

  Definition pstep (st : state) (live_stor : Stor.t) : state * option p_get.R :=
    match st with
    | (CheckReady, rq, stor0, rd0) =>
        let rq' := Rq.step rq in
        let ready := (match Rq.req rq with
                       | None => false
                       | Some _ => true end)
                      && negb (Rp.in_flight live_stor) in
        let phase' := if ready then Request else CheckReady in
        ((phase', rq', stor0, rd0), None)
    | (Request, rq, stor0, rd0) =>
        let rq' := Rq.step rq in
        let resp_in := Rq.req rq in
        let out := Rp.out live_stor resp_in in
        let phase' := (match out with
                        | None => Wait
                        | Some _ => Done end) in
        ((phase', rq', stor0, rd0), resp_in)
    | (Wait, rq, stor0, rd0) =>
        let rq' := Rq.step rq in
        let resp_in := Rq.req rq in
        let out := Rp.out live_stor resp_in in
        let phase' := (match out with
                        | None => Wait
                        | Some _ => Done end) in
        ((phase', rq', stor0, rd0), resp_in)
    | (Done, rq, stor0, rd0) =>
        let resp_in := Rq.req rq in
        match Rp.out live_stor resp_in with
        | Some s =>
            let rq' := Rq.consume rq s in
            ((CheckReady, rq', stor0, rd0), None)
        | None =>
            ((CheckReady, rq, stor0, rd0), None)
        end
    end.

  Fixpoint PQ (rq : Rq.t) (stor0 : Stor.t) (rd0 : Rd.t) (live_stor : Stor.t)
      (c : nat) : state * Stor.t :=
    match c with
    | 0 => ((Request, rq, stor0, rd0), live_stor)
    | S c' =>
        let (st_prev, resp_prev) := PQ rq stor0 rd0 live_stor c' in
        let (st, resp_in) := pstep st_prev resp_prev in
        (st, Rp.step resp_prev resp_in)
    end.

  Lemma pcorrect (rq : Rq.t) (stor0 : Stor.t) (rd0 : Rd.t) (live_stor : Stor.t)
      (r : p_get.R) (s : p_get.S) (n : nat)
      (Hreq : Rq.req rq = Some r)
      (Hout : Rp.out (iter (fun s' : Stor.t => Rp.step s' (Some r)) n live_stor) (Some r) = Some s) :
      Rp.resp_valid stor0 (iter (fun s' : Stor.t => Rp.step s' (Some r)) n live_stor) (Some r) s.
  Proof.
    set (f := fun s' : Stor.t => Rp.step s' (Some r)).
    change (Rp.out (iter f n live_stor) (Some r) = Some s) in Hout.
    exact (Rp.correct stor0 (iter f n live_stor) (Some r) s Hout).
  Qed.

  (** [is_done_at rq stor0 rd0 live_stor c]: the [PQ] trajectory at cycle [c]
      is in the [Done] phase. *)
  Definition is_done_at (rq : Rq.t) (stor0 : Stor.t) (rd0 : Rd.t)
      (live_stor : Stor.t) (c : nat) : Prop :=
    match fst (PQ rq stor0 rd0 live_stor c) with
    | (Done, _, _, _) => True
    | _ => False end.

  (** [is_handshake_at rq stor0 rd0 live_stor c]: the [PQ] trajectory at cycle
      [c] is in the [Request] or [Wait] phase (the handshake). *)
  Definition is_handshake_at (rq : Rq.t) (stor0 : Stor.t) (rd0 : Rd.t)
      (live_stor : Stor.t) (c : nat) : Prop :=
    match fst (fst (fst (fst (PQ rq stor0 rd0 live_stor c)))) with
    | Request => True
    | Wait => True
    | _ => False end.

  Lemma pprogress (rq : Rq.t) (stor0 : Stor.t) (rd0 : Rd.t) (live_stor : Stor.t)
      (r : p_get.R)
      (Hreq : Rq.req rq = Some r)
      (Hidle : Rp.in_flight live_stor = false) :
      exists c, c <= Rp.cycle_bound live_stor (Some r) + 1
        /\ is_done_at rq stor0 rd0 live_stor c
        /\ c > 0
        /\ snd (PQ rq stor0 rd0 live_stor (c - 1))
           = iter (fun s' : Stor.t => Rp.step s' (Some r)) (c - 1) live_stor
        /\ is_handshake_at rq stor0 rd0 live_stor (c - 1).
  Proof.
    set (f := fun s' : Stor.t => Rp.step s' (Some r)).
    set (is_done := fun c : nat =>
      match fst (PQ rq stor0 rd0 live_stor c) with
      | (Done, _, _, _) => True
      | _ => False end).
    set (in_hw := fun c : nat =>
      exists reqc : Rq.t,
        (fst (PQ rq stor0 rd0 live_stor c) = (Request, reqc, stor0, rd0) \/
         fst (PQ rq stor0 rd0 live_stor c) = (Wait, reqc, stor0, rd0)) /\
        Rq.req reqc = Some r /\
        snd (PQ rq stor0 rd0 live_stor c) = iter f c live_stor).
    (* Helper: iter commutes with one step. *)
    assert (iter_comm : forall (A : Type) (g : A -> A) (k : nat) (a : A),
             iter g k (g a) = g (iter g k a)).
    { intros A g k a.
      revert a. induction k; intros a; cbn; auto. }
    (* PREFIX: if no earlier cycle is Done, then at cycle c the protocol is
       either Done or in the handshake (Request/Wait with the held request). *)
    assert (PREFIX : forall c, (forall c', c' < c -> ~ is_done c') ->
             is_done c \/ in_hw c).
    { intros c Hprem. induction c as [|k IH].
      - (* c = 0: the protocol starts in Request. *)
        right.
        exists rq.
        split.
        { left. simpl. reflexivity. }
        { split.
          { assumption. }
          { simpl. reflexivity. } }
      - (* c = S k *)
        assert (Hnotdone : ~ is_done k).
        { intro Hd.
          pose proof (Hprem k) as Hk.
          refine (Hk _ Hd).
          lia. }
        assert (HIH : is_done k \/ in_hw k).
        { apply IH. intros c' Hc'.
          intro Hd.
          pose proof (Hprem c') as Hk.
          refine (Hk _ Hd).
          lia. }
        destruct HIH as [Hdone | Hinhw].
        + exfalso. apply Hnotdone. assumption.
        + destruct Hinhw as [reqc Hrest1].
          destruct Hrest1 as [Hpk Hrest2].
          destruct Hrest2 as [Hreqc Hrespc].
           destruct (Rp.out (iter f k live_stor) (Some r)) eqn:Hout.
           { (* Some s: the response appeared at cycle k; at S k the phase is Done. *)
             left.
             unfold is_done.
             destruct (PQ rq stor0 rd0 live_stor k) as [st_k resp_k] eqn:Hdestr.
             simpl in Hpk, Hrespc.
             change (fst (PQ rq stor0 rd0 live_stor (S k))) with
                    (fst (let (st_prev, resp_prev) := PQ rq stor0 rd0 live_stor k in
                          let (st, resp_in) := pstep st_prev resp_prev in
                          (st, Rp.step resp_prev resp_in))).
             rewrite Hdestr. simpl.
             destruct Hpk as [Hpkreq | Hpkwait].
             { rewrite Hpkreq. simpl.
               rewrite Hrespc. simpl.
               rewrite Hreqc. simpl.
               rewrite Hout. simpl.
               exact I. }
             { rewrite Hpkwait. simpl.
               rewrite Hrespc. simpl.
               rewrite Hreqc. simpl.
               rewrite Hout. simpl.
               exact I. } }
           { (* None: the response did not appear at k; the protocol stays in
                the handshake (phase Wait, held request, responder advanced by
                one step). *)
             right.
             exists (Rq.step reqc).
             split.
             { (* the phase is Wait *)
               right.
               destruct (PQ rq stor0 rd0 live_stor k) as [st_k resp_k] eqn:Hdestr.
               simpl in Hpk, Hrespc.
               change (fst (PQ rq stor0 rd0 live_stor (S k))) with
                      (fst (let (st_prev, resp_prev) := PQ rq stor0 rd0 live_stor k in
                            let (st, resp_in) := pstep st_prev resp_prev in
                            (st, Rp.step resp_prev resp_in))).
               rewrite Hdestr. simpl.
               destruct Hpk as [Hpkreq | Hpkwait].
               { rewrite Hpkreq. simpl.
                 rewrite Hrespc. simpl.
                 rewrite Hreqc. simpl.
                 rewrite Hout. simpl.
                 reflexivity. }
               { rewrite Hpkwait. simpl.
                 rewrite Hrespc. simpl.
                 rewrite Hreqc. simpl.
                 rewrite Hout. simpl.
                 reflexivity. } }
             { split.
               { (* the held request is stable *)
                 rewrite <- Hreqc.
                 apply (Rq.req_stable reqc).
                 intro Hn.
                 rewrite Hreqc in Hn.
                 discriminate Hn. }
               { (* the responder state advanced by one step *)
                 destruct (PQ rq stor0 rd0 live_stor k) as [st_k resp_k] eqn:Hdestr.
                 simpl in Hpk, Hrespc.
                 change (snd (PQ rq stor0 rd0 live_stor (S k))) with
                        (snd (let (st_prev, resp_prev) := PQ rq stor0 rd0 live_stor k in
                              let (st, resp_in) := pstep st_prev resp_prev in
                              (st, Rp.step resp_prev resp_in))).
                 rewrite Hdestr. simpl.
                 destruct Hpk as [Hpkreq | Hpkwait].
                 { rewrite Hpkreq. simpl.
                   rewrite Hrespc. simpl.
                   rewrite Hreqc. simpl.
                   rewrite (iter_comm _ f k live_stor). reflexivity. }
                 { rewrite Hpkwait. simpl.
                   rewrite Hrespc. simpl.
                   rewrite Hreqc. simpl.
                   rewrite (iter_comm _ f k live_stor). reflexivity. } } } } }
(* MIN: if there is a Done below n, there is a FIRST Done below n
       (no earlier cycle is Done). Well-ordering of nat, by induction on n. *)
    assert (MIN : forall n, (exists c, c < n /\ is_done c) ->
             exists c, c < n /\ is_done c /\ forall c', c' < c -> ~ is_done c').
    { intros n Hn.
      revert Hn.
      induction n as [|n IHn].
      - (* n = 0: no c < 0. *)
        intros Hn0.
        destruct Hn0 as [c Hc].
        destruct Hc as [Hclt _].
        exfalso.
        lia.
      - (* n = S n *)
        intros Hn.
        destruct (classic (is_done n)) as [Hdn | Hndn].
        + (* is_done n *)
          destruct (classic (exists c, c < n /\ is_done c)) as [Hearlier | Hno_earlier].
          { (* An earlier Done below n: use the IH to find the first. *)
            apply IHn in Hearlier.
            destruct Hearlier as [c Hc].
            destruct Hc as [Hclt [Hcdone Hcfirst]].
            exists c.
            split. { lia. }
            split. { exact Hcdone. }
            { exact Hcfirst. } }
          { (* No earlier Done below n: n is the first. *)
            exists n.
            split. { lia. }
            split. { exact Hdn. }
            { intros c' Hclt.
              intro Hd.
              apply Hno_earlier.
              exists c'.
              split; assumption. } }
        + (* ~ is_done n: the first Done is below n. *)
          assert (Hn' : exists c, c < n /\ is_done c).
          { destruct Hn as [c Hc].
            destruct Hc as [Hclt Hcdone].
            assert (Hcn : c <> n).
            { intro Hceq. subst c. exfalso. apply Hndn. exact Hcdone. }
            assert (Hclt' : c < n).
            { lia. }
            exists c.
            split. { exact Hclt'. }
            { exact Hcdone. } }
          apply IHn in Hn'.
          destruct Hn' as [c Hc].
          destruct Hc as [Hclt [Hcdone Hcfirst]].
          exists c.
          split. { lia. }
          split. { exact Hcdone. }
          { exact Hcfirst. } }
    (* Get n0 from Rp.progress. *)
    set (B := Rp.cycle_bound live_stor (Some r)).
    assert (Hprog : exists n0, n0 <= B /\ Rp.out (iter f n0 live_stor) (Some r) <> None).
    { apply Rp.progress. discriminate. }
    destruct Hprog as [n0 Hn0].
    destruct Hn0 as [Hn0b Hn0out].
    (* Case split: exists c, c < n0 /\ is_done c ? *)
    destruct (classic (exists c, c < n0 /\ is_done c)) as [Hearly | Hnoearly].
    - (* Hearly: an earlier Done exists. Take the FIRST one (MIN). *)
      apply MIN in Hearly.
      destruct Hearly as [c Hc].
      destruct Hc as [Hclt [Hcdone Hcfirst]].
      (* c > 0: is_done c, and is_done 0 is False (PQ 0 is Request). *)
      assert (Hcpos : c > 0).
      { destruct c as [|c].
        - exfalso.
          unfold is_done in Hcdone.
          simpl in Hcdone.
          exact Hcdone.
        - lia. }
      (* Connection at c - 1: in_hw (c - 1) from PREFIX + ~ is_done (c - 1). *)
      assert (Hconn : in_hw (c - 1)).
      { assert (HP : is_done (c - 1) \/ in_hw (c - 1)).
        { apply PREFIX.
          intros c' Hlt.
          intro Hd.
          apply (Hcfirst c').
          lia.
          exact Hd. }
        destruct HP as [Hd | Hinhw].
        - exfalso.
          apply (Hcfirst (c - 1)).
          lia.
          exact Hd.
        - exact Hinhw. }
      destruct Hconn as [reqc Hrest1].
      destruct Hrest1 as [Hpk Hrest2].
      destruct Hrest2 as [Hreqc Hrespc].
      exists c.
      split.
      { lia. }
      split.
      { exact Hcdone. }
      split.
      { exact Hcpos. }
      split.
      { exact Hrespc. }
      { destruct Hpk as [Hpkreq | Hpkwait].
        { unfold is_handshake_at. rewrite Hpkreq. simpl. exact I. }
        { unfold is_handshake_at. rewrite Hpkwait. simpl. exact I. } }
    - (* Hnoearly: no earlier Done. *)
      assert (Hnoearly' : forall c, c < n0 -> ~ is_done c).
      { intros c Hc.
        intro Hd.
        apply Hnoearly.
        exists c.
        split; assumption. }
      assert (HPREFIX : is_done n0 \/ in_hw n0).
      { apply PREFIX. assumption. }
      destruct HPREFIX as [Hdone | Hinhw].
      + (* is_done n0: n0 is the first Done (no earlier Done). *)
        (* n0 > 0: is_done n0, and is_done 0 is False. *)
        assert (Hn0pos : n0 > 0).
        { destruct n0 as [|n0].
          - exfalso.
            unfold is_done in Hdone.
            simpl in Hdone.
            exact Hdone.
          - lia. }
        (* Connection at n0 - 1: in_hw (n0 - 1) from PREFIX + ~ is_done (n0 - 1). *)
        assert (Hconn : in_hw (n0 - 1)).
        { assert (HP : is_done (n0 - 1) \/ in_hw (n0 - 1)).
          { apply PREFIX.
            intros c' Hlt.
            intro Hd.
            apply (Hnoearly' c').
            lia.
            exact Hd. }
          destruct HP as [Hd | Hinhw].
          - exfalso.
            apply (Hnoearly' (n0 - 1)).
            lia.
            exact Hd.
          - exact Hinhw. }
        destruct Hconn as [reqc Hrest1].
        destruct Hrest1 as [Hpk Hrest2].
        destruct Hrest2 as [Hreqc Hrespc].
        exists n0.
        split.
        { lia. }
        split.
        { exact Hdone. }
        split.
        { exact Hn0pos. }
        split.
        { exact Hrespc. }
        { destruct Hpk as [Hpkreq | Hpkwait].
          { unfold is_handshake_at. rewrite Hpkreq. simpl. exact I. }
          { unfold is_handshake_at. rewrite Hpkwait. simpl. exact I. } }
      + (* in_hw n0: the response appeared at n0, so at S n0 the phase is Done. *)
        destruct Hinhw as [reqn0 Hrest1].
        destruct Hrest1 as [Hpn0 Hrest2].
        destruct Hrest2 as [Hreqn0 Hrespn0].
        exists (S n0).
        (* S n0 - 1 = n0; restore n0 in the c - 1 conjuncts. *)
        assert (Hsub : S n0 - 1 = n0).
        { cbn. rewrite Nat.sub_0_r. reflexivity. }
        rewrite Hsub.
        split.
        { lia. }
        split.
        { unfold is_done_at.
           destruct (PQ rq stor0 rd0 live_stor n0) as [st_n0 resp_n0] eqn:Hdestr.
           simpl in Hpn0, Hrespn0.
           change (fst (PQ rq stor0 rd0 live_stor (S n0))) with
                  (fst (let (st_prev, resp_prev) := PQ rq stor0 rd0 live_stor n0 in
                        let (st, resp_in) := pstep st_prev resp_prev in
                        (st, Rp.step resp_prev resp_in))).
           rewrite Hdestr. simpl.
           destruct Hpn0 as [Hpn0req | Hpn0wait].
           { rewrite Hpn0req. simpl.
             rewrite Hrespn0. simpl.
             rewrite Hreqn0. simpl.
             destruct (Rp.out (iter f n0 live_stor) (Some r)) eqn:Hout.
             { simpl. exact I. }
             { exfalso. apply Hn0out. reflexivity. } }
           { rewrite Hpn0wait. simpl.
             rewrite Hrespn0. simpl.
             rewrite Hreqn0. simpl.
             destruct (Rp.out (iter f n0 live_stor) (Some r)) eqn:Hout.
             { simpl. exact I. }
             { exfalso. apply Hn0out. reflexivity. } } }
        split.
        { lia. }
        split.
        { (* the connection is Hrespn0 (after the sub_0_r rewrite). *)
          exact Hrespn0. }
        { destruct Hpn0 as [Hpn0req | Hpn0wait].
          { unfold is_handshake_at. rewrite Hpn0req. simpl. exact I. }
          { unfold is_handshake_at. rewrite Hpn0wait. simpl. exact I. } }
  Qed.

End ProtoGet.

(**************************************************************************)

(** [ProtoAlloc] is the **alloc** protocol, **generalized** (D1): the reducer
    (requester) drives the allocator's alloc port (responder). The reducer
    requests a block of size [n] (twice — Alloc1 and Alloc2); the allocator
    responds with [AOk base] or [AOom]; the first base is exposed through the
    requester's [allocated_base] window (the reducer's machine state is carried
    externally).
    * The **joint state** [state] is [phase * Rq.t * Alloc.t]: the protocol
      [phase], the requester's auxiliary state (carrying the requested size
      [n]), and the **snapshot** of the allocator state at the **start of the
      transaction** (frozen; the live allocator state is threaded separately).
    * [pstep] takes the joint state **and** the live allocator state:
      [pstep : state * Alloc.t -> state * option p_alloc.R]. The phases are
      [CheckReady] (advance to [Request] when the requester has a pending
      request and the responder is not in flight), [Request] / [Wait] (send /
      hold the request; advance to [Done] when the response appears), and
      [Done] (consume the response, returning to [CheckReady]).
    * The coupled trajectory [PQ] threads the live allocator state alongside
      the joint state: [PQ : Rq.t * Alloc.t * Alloc.t * nat -> state *
      Alloc.t].
    * [pprogress] / [pcorrect] are **re-derived** for the generalized functor
      (they do not come from [MakeProtocol]).
    Defined as a module **body** (not a [:=] alias) with nested [Rq] / [Rp]
    modules: Rocq does not permit a **parenthesized** functor application in a
    module alias ([:=] body), so the requester / responder functor applications
    are bound to nested modules. *)
Module ProtoAlloc (clk : ClockCfg) (alloc_cfg : RegionCfg)
    (Alloc : AllocatorSig clk alloc_cfg).
  Module Rq := MakeReducerRequester clk.
  Module Rp := MakeAllocResponder clk alloc_cfg Alloc.

  Inductive phase := CheckReady | Request | Wait | Done.
  Definition state : Type := phase * Rq.t * Alloc.t.

  Definition pstep (st : state) (live_alloc : Alloc.t) : state * option p_alloc.R :=
    match st with
    | (CheckReady, rq, alloc0) =>
        let rq' := Rq.step rq in
        let ready := (match Rq.req rq with
                       | None => false
                       | Some _ => true end)
                      && negb (Rp.in_flight live_alloc) in
        let phase' := if ready then Request else CheckReady in
        ((phase', rq', alloc0), None)
    | (Request, rq, alloc0) =>
        let rq' := Rq.step rq in
        let resp_in := Rq.req rq in
        let out := Rp.out live_alloc resp_in in
        let phase' := (match out with
                        | None => Wait
                        | Some _ => Done end) in
        ((phase', rq', alloc0), resp_in)
    | (Wait, rq, alloc0) =>
        let rq' := Rq.step rq in
        let resp_in := Rq.req rq in
        let out := Rp.out live_alloc resp_in in
        let phase' := (match out with
                        | None => Wait
                        | Some _ => Done end) in
        ((phase', rq', alloc0), resp_in)
    | (Done, rq, alloc0) =>
        let resp_in := Rq.req rq in
        match Rp.out live_alloc resp_in with
        | Some s =>
            let rq' := Rq.consume rq s in
            ((CheckReady, rq', alloc0), None)
        | None =>
            ((CheckReady, rq, alloc0), None)
        end
    end.

  Fixpoint PQ (rq : Rq.t) (alloc0 : Alloc.t) (live_alloc : Alloc.t)
      (c : nat) : state * Alloc.t :=
    match c with
    | 0 => ((Request, rq, alloc0), live_alloc)
    | S c' =>
        let (st_prev, resp_prev) := PQ rq alloc0 live_alloc c' in
        let (st, resp_in) := pstep st_prev resp_prev in
        (st, Rp.step resp_prev resp_in)
    end.


   (** [is_done_at rq alloc0 live_alloc c]: the [PQ] trajectory at cycle [c]
       is in the [Done] phase. *)
   Definition is_done_at (rq : Rq.t) (alloc0 : Alloc.t) (live_alloc : Alloc.t)
       (c : nat) : Prop :=
     match fst (PQ rq alloc0 live_alloc c) with
     | (Done, _, _) => True
     | _ => False end.

   (** [is_handshake_at rq alloc0 live_alloc c]: the [PQ] trajectory at cycle
       [c] is in the [Request] or [Wait] phase (the handshake). *)
   Definition is_handshake_at (rq : Rq.t) (alloc0 : Alloc.t) (live_alloc : Alloc.t)
       (c : nat) : Prop :=
     match fst (fst (fst (PQ rq alloc0 live_alloc c))) with
     | Request => True
     | Wait => True
     | _ => False end.
  Lemma pcorrect (rq : Rq.t) (alloc0 : Alloc.t) (live_alloc : Alloc.t)
      (r : p_alloc.R) (s : p_alloc.S) (n : nat)
      (Hreq : Rq.req rq = Some r)
      (Hout : Rp.out (iter (fun s' : Alloc.t => Rp.step s' (Some r)) n live_alloc) (Some r) = Some s) :
      Rp.resp_valid alloc0 (iter (fun s' : Alloc.t => Rp.step s' (Some r)) n live_alloc) (Some r) s.
  Proof.
    set (f := fun s' : Alloc.t => Rp.step s' (Some r)).
    change (Rp.out (iter f n live_alloc) (Some r) = Some s) in Hout.
    exact (Rp.correct alloc0 (iter f n live_alloc) (Some r) s Hout).
  Qed.

   Lemma pprogress (rq : Rq.t) (alloc0 : Alloc.t) (live_alloc : Alloc.t)
       (r : p_alloc.R)
       (Hreq : Rq.req rq = Some r)
       (Hidle : Rp.in_flight live_alloc = false) :
       exists c, c <= Rp.cycle_bound live_alloc (Some r) + 1
         /\ is_done_at rq alloc0 live_alloc c
         /\ c > 0
         /\ snd (PQ rq alloc0 live_alloc (c - 1))
            = iter (fun s' : Alloc.t => Rp.step s' (Some r)) (c - 1) live_alloc
         /\ is_handshake_at rq alloc0 live_alloc (c - 1)
         /\ forall c', c' < c -> ~ is_done_at rq alloc0 live_alloc c'.
   Proof.
     set (f := fun s' : Alloc.t => Rp.step s' (Some r)).
     set (is_done := fun c : nat =>
       match fst (PQ rq alloc0 live_alloc c) with
       | (Done, _, _) => True
       | _ => False end).
     set (in_hw := fun c : nat =>
       exists reqc : Rq.t,
         (fst (PQ rq alloc0 live_alloc c) = (Request, reqc, alloc0) \/
          fst (PQ rq alloc0 live_alloc c) = (Wait, reqc, alloc0)) /\
         Rq.req reqc = Some r /\
         snd (PQ rq alloc0 live_alloc c) = iter f c live_alloc).
     (* Helper: iter commutes with one step. *)
     assert (iter_comm : forall (A : Type) (g : A -> A) (k : nat) (a : A),
              iter g k (g a) = g (iter g k a)).
     { intros A g k a.
       revert a. induction k; intros a; cbn; auto. }
     (* PREFIX: if no earlier cycle is Done, then at cycle c the protocol is
        either Done or in the handshake (Request/Wait with the held request). *)
     assert (PREFIX : forall c, (forall c', c' < c -> ~ is_done c') ->
              is_done c \/ in_hw c).
     { intros c Hprem. induction c as [|k IH].
       - (* c = 0: the protocol starts in Request. *)
         right.
         exists rq.
         split.
         { left. simpl. reflexivity. }
         { split.
           { assumption. }
           { simpl. reflexivity. } }
       - (* c = S k *)
         assert (Hnotdone : ~ is_done k).
         { intro Hd.
           pose proof (Hprem k) as Hk.
           refine (Hk _ Hd).
           lia. }
         assert (HIH : is_done k \/ in_hw k).
         { apply IH. intros c' Hc'.
           intro Hd.
           pose proof (Hprem c') as Hk.
           refine (Hk _ Hd).
           lia. }
         destruct HIH as [Hdone | Hinhw].
         + exfalso. apply Hnotdone. assumption.
         + destruct Hinhw as [reqc Hrest1].
           destruct Hrest1 as [Hpk Hrest2].
           destruct Hrest2 as [Hreqc Hrespc].
            destruct (Rp.out (iter f k live_alloc) (Some r)) eqn:Hout.
            { (* Some s: the response appeared at cycle k; at S k the phase is Done. *)
              left.
              unfold is_done.
              destruct (PQ rq alloc0 live_alloc k) as [st_k resp_k] eqn:Hdestr.
              simpl in Hpk, Hrespc.
              change (fst (PQ rq alloc0 live_alloc (S k))) with
                     (fst (let (st_prev, resp_prev) := PQ rq alloc0 live_alloc k in
                           let (st, resp_in) := pstep st_prev resp_prev in
                           (st, Rp.step resp_prev resp_in))).
              rewrite Hdestr. simpl.
              destruct Hpk as [Hpkreq | Hpkwait].
              { rewrite Hpkreq. simpl.
                rewrite Hrespc. simpl.
                rewrite Hreqc. simpl.
                rewrite Hout. simpl.
                exact I. }
              { rewrite Hpkwait. simpl.
                rewrite Hrespc. simpl.
                rewrite Hreqc. simpl.
                rewrite Hout. simpl.
                exact I. } }
            { (* None: the response did not appear at k; the protocol stays in
                 the handshake (phase Wait, held request, responder advanced by
                 one step). *)
              right.
              exists (Rq.step reqc).
              split.
              { (* the phase is Wait *)
                right.
                destruct (PQ rq alloc0 live_alloc k) as [st_k resp_k] eqn:Hdestr.
                simpl in Hpk, Hrespc.
                change (fst (PQ rq alloc0 live_alloc (S k))) with
                       (fst (let (st_prev, resp_prev) := PQ rq alloc0 live_alloc k in
                             let (st, resp_in) := pstep st_prev resp_prev in
                             (st, Rp.step resp_prev resp_in))).
                rewrite Hdestr. simpl.
                destruct Hpk as [Hpkreq | Hpkwait].
                { rewrite Hpkreq. simpl.
                  rewrite Hrespc. simpl.
                  rewrite Hreqc. simpl.
                  rewrite Hout. simpl.
                  reflexivity. }
                { rewrite Hpkwait. simpl.
                  rewrite Hrespc. simpl.
                  rewrite Hreqc. simpl.
                  rewrite Hout. simpl.
                  reflexivity. } }
              { split.
                { (* the held request is stable *)
                  rewrite <- Hreqc.
                  apply (Rq.req_stable reqc).
                  intro Hn.
                  rewrite Hreqc in Hn.
                  discriminate Hn. }
                { (* the responder state advanced by one step *)
                  destruct (PQ rq alloc0 live_alloc k) as [st_k resp_k] eqn:Hdestr.
                  simpl in Hpk, Hrespc.
                  change (snd (PQ rq alloc0 live_alloc (S k))) with
                         (snd (let (st_prev, resp_prev) := PQ rq alloc0 live_alloc k in
                               let (st, resp_in) := pstep st_prev resp_prev in
                               (st, Rp.step resp_prev resp_in))).
                  rewrite Hdestr. simpl.
                  destruct Hpk as [Hpkreq | Hpkwait].
                  { rewrite Hpkreq. simpl.
                    rewrite Hrespc. simpl.
                    rewrite Hreqc. simpl.
                    rewrite (iter_comm _ f k live_alloc). reflexivity. }
                  { rewrite Hpkwait. simpl.
                    rewrite Hrespc. simpl.
                    rewrite Hreqc. simpl.
                    rewrite (iter_comm _ f k live_alloc). reflexivity. } } } } }
     (* MIN: if there is a Done below n, there is a FIRST Done below n
        (no earlier cycle is Done). Well-ordering of nat, by induction on n. *)
     assert (MIN : forall n, (exists c, c < n /\ is_done c) ->
              exists c, c < n /\ is_done c /\ forall c', c' < c -> ~ is_done c').
     { intros n Hn.
       revert Hn.
       induction n as [|n IHn].
       - (* n = 0: no c < 0. *)
         intros Hn0.
         destruct Hn0 as [c Hc].
         destruct Hc as [Hclt _].
         exfalso.
         lia.
       - (* n = S n *)
         intros Hn.
         destruct (classic (is_done n)) as [Hdn | Hndn].
         + (* is_done n *)
           destruct (classic (exists c, c < n /\ is_done c)) as [Hearlier | Hno_earlier].
           { (* An earlier Done below n: use the IH to find the first. *)
             apply IHn in Hearlier.
             destruct Hearlier as [c Hc].
             destruct Hc as [Hclt [Hcdone Hcfirst]].
             exists c.
             split. { lia. }
             split. { exact Hcdone. }
             { exact Hcfirst. } }
           { (* No earlier Done below n: n is the first. *)
             exists n.
             split. { lia. }
             split. { exact Hdn. }
             { intros c' Hclt.
               intro Hd.
               apply Hno_earlier.
               exists c'.
               split; assumption. } }
         + (* ~ is_done n: the first Done is below n. *)
           assert (Hn' : exists c, c < n /\ is_done c).
           { destruct Hn as [c Hc].
             destruct Hc as [Hclt Hcdone].
             assert (Hcn : c <> n).
             { intro Hceq. subst c. exfalso. apply Hndn. exact Hcdone. }
             assert (Hclt' : c < n).
             { lia. }
             exists c.
             split. { exact Hclt'. }
             { exact Hcdone. } }
           apply IHn in Hn'.
           destruct Hn' as [c Hc].
           destruct Hc as [Hclt [Hcdone Hcfirst]].
           exists c.
           split. { lia. }
           split. { exact Hcdone. }
           { exact Hcfirst. } }
     (* Get n0 from Rp.progress. *)
     set (B := Rp.cycle_bound live_alloc (Some r)).
     assert (Hprog : exists n0, n0 <= B /\ Rp.out (iter f n0 live_alloc) (Some r) <> None).
     { apply Rp.progress. discriminate. }
     destruct Hprog as [n0 Hn0].
     destruct Hn0 as [Hn0b Hn0out].
     (* Case split: exists c, c < n0 /\ is_done c ? *)
     destruct (classic (exists c, c < n0 /\ is_done c)) as [Hearly | Hnoearly].
     - (* Hearly: an earlier Done exists. Take the FIRST one (MIN). *)
       apply MIN in Hearly.
       destruct Hearly as [c Hc].
       destruct Hc as [Hclt [Hcdone Hcfirst]].
       (* c > 0: is_done c, and is_done 0 is False (PQ 0 is Request). *)
       assert (Hcpos : c > 0).
       { destruct c as [|c].
         - exfalso.
           unfold is_done in Hcdone.
           simpl in Hcdone.
           exact Hcdone.
         - lia. }
       (* Connection at c - 1: in_hw (c - 1) from PREFIX + ~ is_done (c - 1). *)
       assert (Hconn : in_hw (c - 1)).
       { assert (HP : is_done (c - 1) \/ in_hw (c - 1)).
         { apply PREFIX.
           intros c' Hlt.
           intro Hd.
           apply (Hcfirst c').
           lia.
           exact Hd. }
         destruct HP as [Hd | Hinhw].
         - exfalso.
           apply (Hcfirst (c - 1)).
           lia.
           exact Hd.
         - exact Hinhw. }
       destruct Hconn as [reqc Hrest1].
       destruct Hrest1 as [Hpk Hrest2].
       destruct Hrest2 as [Hreqc Hrespc].
       exists c.
       split.
       { lia. }
       split.
       { exact Hcdone. }
       split.
       { exact Hcpos. }
       split.
       { exact Hrespc. }
       split.
       { destruct Hpk as [Hpkreq | Hpkwait].
         { unfold is_handshake_at. rewrite Hpkreq. simpl. exact I. }
         { unfold is_handshake_at. rewrite Hpkwait. simpl. exact I. } }
       { exact Hcfirst. }
     - (* Hnoearly: no earlier Done. *)
       assert (Hnoearly' : forall c, c < n0 -> ~ is_done c).
       { intros c Hc.
         intro Hd.
         apply Hnoearly.
         exists c.
         split; assumption. }
       assert (HPREFIX : is_done n0 \/ in_hw n0).
       { apply PREFIX. assumption. }
       destruct HPREFIX as [Hdone | Hinhw].
       + (* is_done n0: n0 is the first Done (no earlier Done). *)
         (* n0 > 0: is_done n0, and is_done 0 is False. *)
         assert (Hn0pos : n0 > 0).
         { destruct n0 as [|n0].
           - exfalso.
             unfold is_done in Hdone.
             simpl in Hdone.
             exact Hdone.
           - lia. }
         (* Connection at n0 - 1: in_hw (n0 - 1) from PREFIX + ~ is_done (n0 - 1). *)
         assert (Hconn : in_hw (n0 - 1)).
         { assert (HP : is_done (n0 - 1) \/ in_hw (n0 - 1)).
           { apply PREFIX.
             intros c' Hlt.
             intro Hd.
             apply (Hnoearly' c').
             lia.
             exact Hd. }
           destruct HP as [Hd | Hinhw].
           - exfalso.
             apply (Hnoearly' (n0 - 1)).
             lia.
             exact Hd.
           - exact Hinhw. }
         destruct Hconn as [reqc Hrest1].
         destruct Hrest1 as [Hpk Hrest2].
         destruct Hrest2 as [Hreqc Hrespc].
         exists n0.
         split.
         { lia. }
         split.
         { exact Hdone. }
         split.
         { exact Hn0pos. }
         split.
         { exact Hrespc. }
         split.
         { destruct Hpk as [Hpkreq | Hpkwait].
           { unfold is_handshake_at. rewrite Hpkreq. simpl. exact I. }
           { unfold is_handshake_at. rewrite Hpkwait. simpl. exact I. } }
         { exact Hnoearly'. }
       + (* in_hw n0: the response appeared at n0, so at S n0 the phase is Done. *)
         destruct Hinhw as [reqn0 Hrest1].
         destruct Hrest1 as [Hpn0 Hrest2].
         destruct Hrest2 as [Hreqn0 Hrespn0].
         exists (S n0).
         (* S n0 - 1 = n0; restore n0 in the c - 1 conjuncts. *)
         assert (Hsub : S n0 - 1 = n0).
         { cbn. rewrite Nat.sub_0_r. reflexivity. }
         rewrite Hsub.
         split.
         { lia. }
         split.
         { unfold is_done_at.
            destruct (PQ rq alloc0 live_alloc n0) as [st_n0 resp_n0] eqn:Hdestr.
            simpl in Hpn0, Hrespn0.
            change (fst (PQ rq alloc0 live_alloc (S n0))) with
                   (fst (let (st_prev, resp_prev) := PQ rq alloc0 live_alloc n0 in
                         let (st, resp_in) := pstep st_prev resp_prev in
                         (st, Rp.step resp_prev resp_in))).
            rewrite Hdestr. simpl.
            destruct Hpn0 as [Hpn0req | Hpn0wait].
            { rewrite Hpn0req. simpl.
              rewrite Hrespn0. simpl.
              rewrite Hreqn0. simpl.
              destruct (Rp.out (iter f n0 live_alloc) (Some r)) eqn:Hout.
              { simpl. exact I. }
              { exfalso. apply Hn0out. reflexivity. } }
            { rewrite Hpn0wait. simpl.
              rewrite Hrespn0. simpl.
              rewrite Hreqn0. simpl.
              destruct (Rp.out (iter f n0 live_alloc) (Some r)) eqn:Hout.
              { simpl. exact I. }
              { exfalso. apply Hn0out. reflexivity. } } }
         split.
         { lia. }
         split.
         { exact Hrespn0. }
         split.
         { destruct Hpn0 as [Hpn0req | Hpn0wait].
           { unfold is_handshake_at. rewrite Hpn0req. simpl. exact I. }
           { unfold is_handshake_at. rewrite Hpn0wait. simpl. exact I. } }
         { (* Minimality of S n0: no Done below S n0. *)
           intros c' Hlt.
           intro Hd.
           destruct (Nat.eq_dec c' n0) as [Hceq | Hcneq].
           + (* c' = n0: the phase at n0 is Request/Wait (Hpn0), not Done. *)
             subst c'.
             unfold is_done_at in Hd.
             destruct Hpn0 as [Hpn0req | Hpn0wait].
             - rewrite Hpn0req in Hd. cbn in Hd. exact Hd.
             - rewrite Hpn0wait in Hd. cbn in Hd. exact Hd.
           + (* c' < n0: use Hnoearly'. *)
             assert (Hc'lt : c' < n0). { lia. }
             apply (Hnoearly' c' Hc'lt).
             exact Hd. }
   Qed.

End ProtoAlloc.

(**************************************************************************)

(** [ProtoSave] is the **save** protocol, **generalized** (D1): the processor
    (requester) drives the storage's save port (responder). The processor saves
    the boundary pair [(a1, a2)]; the storage responds with an ack ([SaveRes]).
    The processor's state is carried externally (by the composite machine).
    * The **joint state** [state] is [phase * Rq.t * Stor.t]: the protocol
      [phase], the requester's auxiliary state (carrying the boundary pair
      [(a1, a2)]), and the **snapshot** of the storage state at the **start of
      the transaction** (frozen; the live storage state is threaded
      separately).
    * [pstep] takes the joint state **and** the live storage state:
      [pstep : state * Stor.t -> state * option p_save.R]. The phases are
      [CheckReady] (advance to [Request] when the requester has a pending
      request and the responder is not in flight), [Request] / [Wait] (send /
      hold the request; advance to [Done] when the response appears), and
      [Done] (consume the response, returning to [CheckReady]).
    * The coupled trajectory [PQ] threads the live storage state alongside the
      joint state: [PQ : Rq.t * Stor.t * Stor.t * nat -> state * Stor.t].
    * [pprogress] / [pcorrect] are **re-derived** for the generalized functor
      (they do not come from [MakeProtocol]).
    Defined as a module **body** (not a [:=] alias) with nested [Rq] / [Rp]
    modules: Rocq does not permit a **parenthesized** functor application in a
    module alias ([:=] body), so the requester / responder functor applications
    are bound to nested modules. *)
Module ProtoSave (clk : ClockCfg)
    (ap_alloc_cfg : RegionCfg) (ap_alloc : AllocatorSig clk ap_alloc_cfg)
    (ap_mem_cfg : MemCfg) (ap_mem : MemSig clk ap_mem_cfg)
    (Stor : ActivePairsStorageSig clk ap_alloc_cfg ap_alloc ap_mem_cfg ap_mem).
  Module Rq := MakeProcessorRequester clk.
  Module Rp := MakeSaveResponder clk ap_alloc_cfg ap_alloc ap_mem_cfg ap_mem Stor.

  Inductive phase := CheckReady | Request | Wait | Done.
  Definition state : Type := phase * Rq.t * Stor.t.

  Definition pstep (st : state) (live_stor : Stor.t) : state * option p_save.R :=
    match st with
    | (CheckReady, rq, stor0) =>
        let rq' := Rq.step rq in
        let ready := (match Rq.req rq with
                       | None => false
                       | Some _ => true end)
                      && negb (Rp.in_flight live_stor) in
        let phase' := if ready then Request else CheckReady in
        ((phase', rq', stor0), None)
    | (Request, rq, stor0) =>
        let rq' := Rq.step rq in
        let resp_in := Rq.req rq in
        let out := Rp.out live_stor resp_in in
        let phase' := (match out with
                        | None => Wait
                        | Some _ => Done end) in
        ((phase', rq', stor0), resp_in)
    | (Wait, rq, stor0) =>
        let rq' := Rq.step rq in
        let resp_in := Rq.req rq in
        let out := Rp.out live_stor resp_in in
        let phase' := (match out with
                        | None => Wait
                        | Some _ => Done end) in
        ((phase', rq', stor0), resp_in)
    | (Done, rq, stor0) =>
        let resp_in := Rq.req rq in
        match Rp.out live_stor resp_in with
        | Some s =>
            let rq' := Rq.consume rq s in
            ((CheckReady, rq', stor0), None)
        | None =>
            ((CheckReady, rq, stor0), None)
        end
    end.

  Fixpoint PQ (rq : Rq.t) (stor0 : Stor.t) (live_stor : Stor.t)
      (c : nat) : state * Stor.t :=
    match c with
    | 0 => ((Request, rq, stor0), live_stor)
    | S c' =>
        let (st_prev, resp_prev) := PQ rq stor0 live_stor c' in
        let (st, resp_in) := pstep st_prev resp_prev in
        (st, Rp.step resp_prev resp_in)
    end.

  Lemma pcorrect (rq : Rq.t) (stor0 : Stor.t) (live_stor : Stor.t)
      (r : p_save.R) (s : p_save.S) (n : nat)
      (Hreq : Rq.req rq = Some r)
      (Hout : Rp.out (iter (fun s' : Stor.t => Rp.step s' (Some r)) n live_stor) (Some r) = Some s) :
      Rp.resp_valid stor0 (iter (fun s' : Stor.t => Rp.step s' (Some r)) n live_stor) (Some r) s.
  Proof.
    set (f := fun s' : Stor.t => Rp.step s' (Some r)).
    change (Rp.out (iter f n live_stor) (Some r) = Some s) in Hout.
    exact (Rp.correct stor0 (iter f n live_stor) (Some r) s Hout).
  Qed.

  Lemma pprogress (rq : Rq.t) (stor0 : Stor.t) (live_stor : Stor.t)
      (r : p_save.R)
      (Hreq : Rq.req rq = Some r)
      (Hidle : Rp.in_flight live_stor = false) :
      exists c, c <= Rp.cycle_bound live_stor (Some r) + 1 /\
        match fst (PQ rq stor0 live_stor c) with
        | (Done, _, _) => True
        | _ => False end.
  Proof.
    set (f := fun s' : Stor.t => Rp.step s' (Some r)).
    set (is_done := fun c : nat =>
      match fst (PQ rq stor0 live_stor c) with
      | (Done, _, _) => True
      | _ => False end).
    set (in_hw := fun c : nat =>
      exists reqc : Rq.t,
        (fst (PQ rq stor0 live_stor c) = (Request, reqc, stor0) \/
         fst (PQ rq stor0 live_stor c) = (Wait, reqc, stor0)) /\
        Rq.req reqc = Some r /\
        snd (PQ rq stor0 live_stor c) = iter f c live_stor).
    (* Helper: iter commutes with one step. *)
    assert (iter_comm : forall (A : Type) (g : A -> A) (k : nat) (a : A),
             iter g k (g a) = g (iter g k a)).
    { intros A g k a.
      revert a. induction k; intros a; cbn; auto. }
    (* PREFIX: if no earlier cycle is Done, then at cycle c the protocol is
       either Done or in the handshake (Request/Wait with the held request). *)
    assert (PREFIX : forall c, (forall c', c' < c -> ~ is_done c') ->
             is_done c \/ in_hw c).
    { intros c Hprem. induction c as [|k IH].
      - (* c = 0: the protocol starts in Request. *)
        right.
        exists rq.
        split.
        { left. simpl. reflexivity. }
        { split.
          { assumption. }
          { simpl. reflexivity. } }
      - (* c = S k *)
        assert (Hnotdone : ~ is_done k).
        { intro Hd.
          pose proof (Hprem k) as Hk.
          refine (Hk _ Hd).
          lia. }
        assert (HIH : is_done k \/ in_hw k).
        { apply IH. intros c' Hc'.
          intro Hd.
          pose proof (Hprem c') as Hk.
          refine (Hk _ Hd).
          lia. }
        destruct HIH as [Hdone | Hinhw].
        + exfalso. apply Hnotdone. assumption.
        + destruct Hinhw as [reqc Hrest1].
          destruct Hrest1 as [Hpk Hrest2].
          destruct Hrest2 as [Hreqc Hrespc].
           destruct (Rp.out (iter f k live_stor) (Some r)) eqn:Hout.
           { (* Some s: the response appeared at cycle k; at S k the phase is Done. *)
             left.
             unfold is_done.
             destruct (PQ rq stor0 live_stor k) as [st_k resp_k] eqn:Hdestr.
             simpl in Hpk, Hrespc.
             change (fst (PQ rq stor0 live_stor (S k))) with
                    (fst (let (st_prev, resp_prev) := PQ rq stor0 live_stor k in
                          let (st, resp_in) := pstep st_prev resp_prev in
                          (st, Rp.step resp_prev resp_in))).
             rewrite Hdestr. simpl.
             destruct Hpk as [Hpkreq | Hpkwait].
             { rewrite Hpkreq. simpl.
               rewrite Hrespc. simpl.
               rewrite Hreqc. simpl.
               rewrite Hout. simpl.
               exact I. }
             { rewrite Hpkwait. simpl.
               rewrite Hrespc. simpl.
               rewrite Hreqc. simpl.
               rewrite Hout. simpl.
               exact I. } }
           { (* None: the response did not appear at k; the protocol stays in
                the handshake (phase Wait, held request, responder advanced by
                one step). *)
             right.
             exists (Rq.step reqc).
             split.
             { (* the phase is Wait *)
               right.
               destruct (PQ rq stor0 live_stor k) as [st_k resp_k] eqn:Hdestr.
               simpl in Hpk, Hrespc.
               change (fst (PQ rq stor0 live_stor (S k))) with
                      (fst (let (st_prev, resp_prev) := PQ rq stor0 live_stor k in
                            let (st, resp_in) := pstep st_prev resp_prev in
                            (st, Rp.step resp_prev resp_in))).
               rewrite Hdestr. simpl.
               destruct Hpk as [Hpkreq | Hpkwait].
               { rewrite Hpkreq. simpl.
                 rewrite Hrespc. simpl.
                 rewrite Hreqc. simpl.
                 rewrite Hout. simpl.
                 reflexivity. }
               { rewrite Hpkwait. simpl.
                 rewrite Hrespc. simpl.
                 rewrite Hreqc. simpl.
                 rewrite Hout. simpl.
                 reflexivity. } }
             { split.
               { (* the held request is stable *)
                 rewrite <- Hreqc.
                 apply (Rq.req_stable reqc).
                 intro Hn.
                 rewrite Hreqc in Hn.
                 discriminate Hn. }
               { (* the responder state advanced by one step *)
                 destruct (PQ rq stor0 live_stor k) as [st_k resp_k] eqn:Hdestr.
                 simpl in Hpk, Hrespc.
                 change (snd (PQ rq stor0 live_stor (S k))) with
                        (snd (let (st_prev, resp_prev) := PQ rq stor0 live_stor k in
                              let (st, resp_in) := pstep st_prev resp_prev in
                              (st, Rp.step resp_prev resp_in))).
                 rewrite Hdestr. simpl.
                 destruct Hpk as [Hpkreq | Hpkwait].
                 { rewrite Hpkreq. simpl.
                   rewrite Hrespc. simpl.
                   rewrite Hreqc. simpl.
                   rewrite (iter_comm _ f k live_stor). reflexivity. }
                 { rewrite Hpkwait. simpl.
                   rewrite Hrespc. simpl.
                   rewrite Hreqc. simpl.
                   rewrite (iter_comm _ f k live_stor). reflexivity. } } } } }
    (* Get n0 from Rp.progress. *)
    set (B := Rp.cycle_bound live_stor (Some r)).
    assert (Hprog : exists n0, n0 <= B /\ Rp.out (iter f n0 live_stor) (Some r) <> None).
    { apply Rp.progress. discriminate. }
    destruct Hprog as [n0 Hn0].
    destruct Hn0 as [Hn0b Hn0out].
    (* Case split: exists c, c < n0 /\ is_done c ? *)
    destruct (classic (exists c, c < n0 /\ is_done c)) as [Hearly | Hnoearly].
    - (* Hearly: an earlier Done exists. *)
      destruct Hearly as [c Hc].
      destruct Hc as [Hclt Hcdone].
      exists c.
      split.
      { lia. }
      { exact Hcdone. }
    - (* Hnoearly: no earlier Done. *)
      assert (Hnoearly' : forall c, c < n0 -> ~ is_done c).
      { intros c Hc.
        intro Hd.
        apply Hnoearly.
        exists c.
        split; assumption. }
      assert (HPREFIX : is_done n0 \/ in_hw n0).
      { apply PREFIX. assumption. }
      destruct HPREFIX as [Hdone | Hinhw].
      + (* is_done n0 *)
        exists n0.
        split.
        { lia. }
        { exact Hdone. }
      + (* in_hw n0: the response appeared at n0, so at S n0 the phase is Done. *)
        destruct Hinhw as [reqn0 Hrest1].
        destruct Hrest1 as [Hpn0 Hrest2].
        destruct Hrest2 as [Hreqn0 Hrespn0].
        exists (S n0).
        split.
        { lia. }
        { unfold is_done.
           destruct (PQ rq stor0 live_stor n0) as [st_n0 resp_n0] eqn:Hdestr.
           simpl in Hpn0, Hrespn0.
           change (fst (PQ rq stor0 live_stor (S n0))) with
                  (fst (let (st_prev, resp_prev) := PQ rq stor0 live_stor n0 in
                        let (st, resp_in) := pstep st_prev resp_prev in
                        (st, Rp.step resp_prev resp_in))).
           rewrite Hdestr. simpl.
           destruct Hpn0 as [Hpn0req | Hpn0wait].
           { rewrite Hpn0req. simpl.
             rewrite Hrespn0. simpl.
             rewrite Hreqn0. simpl.
             destruct (Rp.out (iter f n0 live_stor) (Some r)) eqn:Hout.
             { simpl. exact I. }
             { exfalso. apply Hn0out. reflexivity. } }
           { rewrite Hpn0wait. simpl.
             rewrite Hrespn0. simpl.
             rewrite Hreqn0. simpl.
             destruct (Rp.out (iter f n0 live_stor) (Some r)) eqn:Hout.
             { simpl. exact I. }
             { exfalso. apply Hn0out. reflexivity. } } }
  Qed.

End ProtoSave.

(**************************************************************************)

(** [ProtoFree] is the **free** protocol, **generalized** (D1): the free
    requester (a small auxiliary-state machine, NOT a part) drives the
    allocator's free port (responder). The requester presents [Some (base,
    size)] on the free port **twice** (once for Free1, once for Free2); the
    allocator responds with an ack ([unit]) each time.
    * The **joint state** [state] is [phase * Rq.t * Alloc.t]: the protocol
      [phase], the requester's auxiliary state (carrying [(base, size)] and
      counting the two frees), and the **snapshot** of the allocator state at
      the **start of the transaction** (frozen; the live allocator state is
      threaded separately).
    * [pstep] takes the joint state **and** the live allocator state:
      [pstep : state * Alloc.t -> state * option p_free.R]. The phases are
      [CheckReady] (advance to [Request] when the requester has a pending
      request and the responder is not in flight), [Request] / [Wait] (send /
      hold the request; advance to [Done] when the response appears), and
      [Done] (consume the response, returning to [CheckReady]).
    * The coupled trajectory [PQ] threads the live allocator state alongside
      the joint state: [PQ : Rq.t * Alloc.t * Alloc.t * nat -> state *
      Alloc.t].
    * [pprogress] / [pcorrect] are **re-derived** for the generalized functor
      (they do not come from [MakeProtocol]).
    Defined as a module **body** (not a [:=] alias) with nested [Rq] / [Rp]
    modules: Rocq does not permit a **parenthesized** functor application in a
    module alias ([:=] body), so the requester / responder functor applications
    are bound to nested modules. *)
Module ProtoFree (clk : ClockCfg) (alloc_cfg : RegionCfg)
    (Alloc : AllocatorSig clk alloc_cfg).
  Module Rq := MakeFreeRequester clk.
  Module Rp := MakeFreeResponder clk alloc_cfg Alloc.

  Inductive phase := CheckReady | Request | Wait | Done.
  Definition state : Type := phase * Rq.t * Alloc.t.

  Definition pstep (st : state) (live_alloc : Alloc.t) : state * option p_free.R :=
    match st with
    | (CheckReady, rq, alloc0) =>
        let rq' := Rq.step rq in
        let ready := (match Rq.req rq with
                       | None => false
                       | Some _ => true end)
                      && negb (Rp.in_flight live_alloc) in
        let phase' := if ready then Request else CheckReady in
        ((phase', rq', alloc0), None)
    | (Request, rq, alloc0) =>
        let rq' := Rq.step rq in
        let resp_in := Rq.req rq in
        let out := Rp.out live_alloc resp_in in
        let phase' := (match out with
                        | None => Wait
                        | Some _ => Done end) in
        ((phase', rq', alloc0), resp_in)
    | (Wait, rq, alloc0) =>
        let rq' := Rq.step rq in
        let resp_in := Rq.req rq in
        let out := Rp.out live_alloc resp_in in
        let phase' := (match out with
                        | None => Wait
                        | Some _ => Done end) in
        ((phase', rq', alloc0), resp_in)
    | (Done, rq, alloc0) =>
        let resp_in := Rq.req rq in
        match Rp.out live_alloc resp_in with
        | Some s =>
            let rq' := Rq.consume rq s in
            ((CheckReady, rq', alloc0), None)
        | None =>
            ((CheckReady, rq, alloc0), None)
        end
    end.

  Fixpoint PQ (rq : Rq.t) (alloc0 : Alloc.t) (live_alloc : Alloc.t)
      (c : nat) : state * Alloc.t :=
    match c with
    | 0 => ((Request, rq, alloc0), live_alloc)
    | S c' =>
        let (st_prev, resp_prev) := PQ rq alloc0 live_alloc c' in
        let (st, resp_in) := pstep st_prev resp_prev in
        (st, Rp.step resp_prev resp_in)
    end.


   (** [is_done_at rq alloc0 live_alloc c]: the [PQ] trajectory at cycle [c]
       is in the [Done] phase. *)
   Definition is_done_at (rq : Rq.t) (alloc0 : Alloc.t) (live_alloc : Alloc.t)
       (c : nat) : Prop :=
     match fst (PQ rq alloc0 live_alloc c) with
     | (Done, _, _) => True
     | _ => False end.

   (** [is_handshake_at rq alloc0 live_alloc c]: the [PQ] trajectory at cycle
       [c] is in the [Request] or [Wait] phase (the handshake). *)
   Definition is_handshake_at (rq : Rq.t) (alloc0 : Alloc.t) (live_alloc : Alloc.t)
       (c : nat) : Prop :=
     match fst (fst (fst (PQ rq alloc0 live_alloc c))) with
     | Request => True
     | Wait => True
     | _ => False end.
  Lemma pcorrect (rq : Rq.t) (alloc0 : Alloc.t) (live_alloc : Alloc.t)
      (r : p_free.R) (s : p_free.S) (n : nat)
      (Hreq : Rq.req rq = Some r)
      (Hout : Rp.out (iter (fun s' : Alloc.t => Rp.step s' (Some r)) n live_alloc) (Some r) = Some s) :
      Rp.resp_valid alloc0 (iter (fun s' : Alloc.t => Rp.step s' (Some r)) n live_alloc) (Some r) s.
  Proof.
    set (f := fun s' : Alloc.t => Rp.step s' (Some r)).
    change (Rp.out (iter f n live_alloc) (Some r) = Some s) in Hout.
    exact (Rp.correct alloc0 (iter f n live_alloc) (Some r) s Hout).
  Qed.

   Lemma pprogress (rq : Rq.t) (alloc0 : Alloc.t) (live_alloc : Alloc.t)
       (r : p_free.R)
       (Hreq : Rq.req rq = Some r)
       (Hidle : Rp.in_flight live_alloc = false) :
       exists c, c <= Rp.cycle_bound live_alloc (Some r) + 1
         /\ is_done_at rq alloc0 live_alloc c
         /\ c > 0
         /\ snd (PQ rq alloc0 live_alloc (c - 1))
            = iter (fun s' : Alloc.t => Rp.step s' (Some r)) (c - 1) live_alloc
         /\ is_handshake_at rq alloc0 live_alloc (c - 1)
         /\ forall c', c' < c -> ~ is_done_at rq alloc0 live_alloc c'.
   Proof.
     set (f := fun s' : Alloc.t => Rp.step s' (Some r)).
     set (is_done := fun c : nat =>
       match fst (PQ rq alloc0 live_alloc c) with
       | (Done, _, _) => True
       | _ => False end).
     set (in_hw := fun c : nat =>
       exists reqc : Rq.t,
         (fst (PQ rq alloc0 live_alloc c) = (Request, reqc, alloc0) \/
          fst (PQ rq alloc0 live_alloc c) = (Wait, reqc, alloc0)) /\
         Rq.req reqc = Some r /\
         snd (PQ rq alloc0 live_alloc c) = iter f c live_alloc).
     (* Helper: iter commutes with one step. *)
     assert (iter_comm : forall (A : Type) (g : A -> A) (k : nat) (a : A),
              iter g k (g a) = g (iter g k a)).
     { intros A g k a.
       revert a. induction k; intros a; cbn; auto. }
     (* PREFIX: if no earlier cycle is Done, then at cycle c the protocol is
        either Done or in the handshake (Request/Wait with the held request). *)
     assert (PREFIX : forall c, (forall c', c' < c -> ~ is_done c') ->
              is_done c \/ in_hw c).
     { intros c Hprem. induction c as [|k IH].
       - (* c = 0: the protocol starts in Request. *)
         right.
         exists rq.
         split.
         { left. simpl. reflexivity. }
         { split.
           { assumption. }
           { simpl. reflexivity. } }
       - (* c = S k *)
         assert (Hnotdone : ~ is_done k).
         { intro Hd.
           pose proof (Hprem k) as Hk.
           refine (Hk _ Hd).
           lia. }
         assert (HIH : is_done k \/ in_hw k).
         { apply IH. intros c' Hc'.
           intro Hd.
           pose proof (Hprem c') as Hk.
           refine (Hk _ Hd).
           lia. }
         destruct HIH as [Hdone | Hinhw].
         + exfalso. apply Hnotdone. assumption.
         + destruct Hinhw as [reqc Hrest1].
           destruct Hrest1 as [Hpk Hrest2].
           destruct Hrest2 as [Hreqc Hrespc].
            destruct (Rp.out (iter f k live_alloc) (Some r)) eqn:Hout.
            { (* Some s: the response appeared at cycle k; at S k the phase is Done. *)
              left.
              unfold is_done.
              destruct (PQ rq alloc0 live_alloc k) as [st_k resp_k] eqn:Hdestr.
              simpl in Hpk, Hrespc.
              change (fst (PQ rq alloc0 live_alloc (S k))) with
                     (fst (let (st_prev, resp_prev) := PQ rq alloc0 live_alloc k in
                           let (st, resp_in) := pstep st_prev resp_prev in
                           (st, Rp.step resp_prev resp_in))).
              rewrite Hdestr. simpl.
              destruct Hpk as [Hpkreq | Hpkwait].
              { rewrite Hpkreq. simpl.
                rewrite Hrespc. simpl.
                rewrite Hreqc. simpl.
                rewrite Hout. simpl.
                exact I. }
              { rewrite Hpkwait. simpl.
                rewrite Hrespc. simpl.
                rewrite Hreqc. simpl.
                rewrite Hout. simpl.
                exact I. } }
            { (* None: the response did not appear at k; the protocol stays in
                 the handshake (phase Wait, held request, responder advanced by
                 one step). *)
              right.
              exists (Rq.step reqc).
              split.
              { (* the phase is Wait *)
                right.
                destruct (PQ rq alloc0 live_alloc k) as [st_k resp_k] eqn:Hdestr.
                simpl in Hpk, Hrespc.
                change (fst (PQ rq alloc0 live_alloc (S k))) with
                       (fst (let (st_prev, resp_prev) := PQ rq alloc0 live_alloc k in
                             let (st, resp_in) := pstep st_prev resp_prev in
                             (st, Rp.step resp_prev resp_in))).
                rewrite Hdestr. simpl.
                destruct Hpk as [Hpkreq | Hpkwait].
                { rewrite Hpkreq. simpl.
                  rewrite Hrespc. simpl.
                  rewrite Hreqc. simpl.
                  rewrite Hout. simpl.
                  reflexivity. }
                { rewrite Hpkwait. simpl.
                  rewrite Hrespc. simpl.
                  rewrite Hreqc. simpl.
                  rewrite Hout. simpl.
                  reflexivity. } }
              { split.
                { (* the held request is stable *)
                  rewrite <- Hreqc.
                  apply (Rq.req_stable reqc).
                  intro Hn.
                  rewrite Hreqc in Hn.
                  discriminate Hn. }
                { (* the responder state advanced by one step *)
                  destruct (PQ rq alloc0 live_alloc k) as [st_k resp_k] eqn:Hdestr.
                  simpl in Hpk, Hrespc.
                  change (snd (PQ rq alloc0 live_alloc (S k))) with
                         (snd (let (st_prev, resp_prev) := PQ rq alloc0 live_alloc k in
                               let (st, resp_in) := pstep st_prev resp_prev in
                               (st, Rp.step resp_prev resp_in))).
                  rewrite Hdestr. simpl.
                  destruct Hpk as [Hpkreq | Hpkwait].
                  { rewrite Hpkreq. simpl.
                    rewrite Hrespc. simpl.
                    rewrite Hreqc. simpl.
                    rewrite (iter_comm _ f k live_alloc). reflexivity. }
                  { rewrite Hpkwait. simpl.
                    rewrite Hrespc. simpl.
                    rewrite Hreqc. simpl.
                    rewrite (iter_comm _ f k live_alloc). reflexivity. } } } } }
     (* MIN: if there is a Done below n, there is a FIRST Done below n
        (no earlier cycle is Done). Well-ordering of nat, by induction on n. *)
     assert (MIN : forall n, (exists c, c < n /\ is_done c) ->
              exists c, c < n /\ is_done c /\ forall c', c' < c -> ~ is_done c').
     { intros n Hn.
       revert Hn.
       induction n as [|n IHn].
       - (* n = 0: no c < 0. *)
         intros Hn0.
         destruct Hn0 as [c Hc].
         destruct Hc as [Hclt _].
         exfalso.
         lia.
       - (* n = S n *)
         intros Hn.
         destruct (classic (is_done n)) as [Hdn | Hndn].
         + (* is_done n *)
           destruct (classic (exists c, c < n /\ is_done c)) as [Hearlier | Hno_earlier].
           { (* An earlier Done below n: use the IH to find the first. *)
             apply IHn in Hearlier.
             destruct Hearlier as [c Hc].
             destruct Hc as [Hclt [Hcdone Hcfirst]].
             exists c.
             split. { lia. }
             split. { exact Hcdone. }
             { exact Hcfirst. } }
           { (* No earlier Done below n: n is the first. *)
             exists n.
             split. { lia. }
             split. { exact Hdn. }
             { intros c' Hclt.
               intro Hd.
               apply Hno_earlier.
               exists c'.
               split; assumption. } }
         + (* ~ is_done n: the first Done is below n. *)
           assert (Hn' : exists c, c < n /\ is_done c).
           { destruct Hn as [c Hc].
             destruct Hc as [Hclt Hcdone].
             assert (Hcn : c <> n).
             { intro Hceq. subst c. exfalso. apply Hndn. exact Hcdone. }
             assert (Hclt' : c < n).
             { lia. }
             exists c.
             split. { exact Hclt'. }
             { exact Hcdone. } }
           apply IHn in Hn'.
           destruct Hn' as [c Hc].
           destruct Hc as [Hclt [Hcdone Hcfirst]].
           exists c.
           split. { lia. }
           split. { exact Hcdone. }
           { exact Hcfirst. } }
     (* Get n0 from Rp.progress. *)
     set (B := Rp.cycle_bound live_alloc (Some r)).
     assert (Hprog : exists n0, n0 <= B /\ Rp.out (iter f n0 live_alloc) (Some r) <> None).
     { apply Rp.progress. discriminate. }
     destruct Hprog as [n0 Hn0].
     destruct Hn0 as [Hn0b Hn0out].
     (* Case split: exists c, c < n0 /\ is_done c ? *)
     destruct (classic (exists c, c < n0 /\ is_done c)) as [Hearly | Hnoearly].
     - (* Hearly: an earlier Done exists. Take the FIRST one (MIN). *)
       apply MIN in Hearly.
       destruct Hearly as [c Hc].
       destruct Hc as [Hclt [Hcdone Hcfirst]].
       (* c > 0: is_done c, and is_done 0 is False (PQ 0 is Request). *)
       assert (Hcpos : c > 0).
       { destruct c as [|c].
         - exfalso.
           unfold is_done in Hcdone.
           simpl in Hcdone.
           exact Hcdone.
         - lia. }
       (* Connection at c - 1: in_hw (c - 1) from PREFIX + ~ is_done (c - 1). *)
       assert (Hconn : in_hw (c - 1)).
       { assert (HP : is_done (c - 1) \/ in_hw (c - 1)).
         { apply PREFIX.
           intros c' Hlt.
           intro Hd.
           apply (Hcfirst c').
           lia.
           exact Hd. }
         destruct HP as [Hd | Hinhw].
         - exfalso.
           apply (Hcfirst (c - 1)).
           lia.
           exact Hd.
         - exact Hinhw. }
       destruct Hconn as [reqc Hrest1].
       destruct Hrest1 as [Hpk Hrest2].
       destruct Hrest2 as [Hreqc Hrespc].
       exists c.
       split.
       { lia. }
       split.
       { exact Hcdone. }
       split.
       { exact Hcpos. }
       split.
       { exact Hrespc. }
       split.
       { destruct Hpk as [Hpkreq | Hpkwait].
         { unfold is_handshake_at. rewrite Hpkreq. simpl. exact I. }
         { unfold is_handshake_at. rewrite Hpkwait. simpl. exact I. } }
       { exact Hcfirst. }
     - (* Hnoearly: no earlier Done. *)
       assert (Hnoearly' : forall c, c < n0 -> ~ is_done c).
       { intros c Hc.
         intro Hd.
         apply Hnoearly.
         exists c.
         split; assumption. }
       assert (HPREFIX : is_done n0 \/ in_hw n0).
       { apply PREFIX. assumption. }
       destruct HPREFIX as [Hdone | Hinhw].
       + (* is_done n0: n0 is the first Done (no earlier Done). *)
         (* n0 > 0: is_done n0, and is_done 0 is False. *)
         assert (Hn0pos : n0 > 0).
         { destruct n0 as [|n0].
           - exfalso.
             unfold is_done in Hdone.
             simpl in Hdone.
             exact Hdone.
           - lia. }
         (* Connection at n0 - 1: in_hw (n0 - 1) from PREFIX + ~ is_done (n0 - 1). *)
         assert (Hconn : in_hw (n0 - 1)).
         { assert (HP : is_done (n0 - 1) \/ in_hw (n0 - 1)).
           { apply PREFIX.
             intros c' Hlt.
             intro Hd.
             apply (Hnoearly' c').
             lia.
             exact Hd. }
           destruct HP as [Hd | Hinhw].
           - exfalso.
             apply (Hnoearly' (n0 - 1)).
             lia.
             exact Hd.
           - exact Hinhw. }
         destruct Hconn as [reqc Hrest1].
         destruct Hrest1 as [Hpk Hrest2].
         destruct Hrest2 as [Hreqc Hrespc].
         exists n0.
         split.
         { lia. }
         split.
         { exact Hdone. }
         split.
         { exact Hn0pos. }
         split.
         { exact Hrespc. }
         split.
         { destruct Hpk as [Hpkreq | Hpkwait].
           { unfold is_handshake_at. rewrite Hpkreq. simpl. exact I. }
           { unfold is_handshake_at. rewrite Hpkwait. simpl. exact I. } }
         { exact Hnoearly'. }
       + (* in_hw n0: the response appeared at n0, so at S n0 the phase is Done. *)
         destruct Hinhw as [reqn0 Hrest1].
         destruct Hrest1 as [Hpn0 Hrest2].
         destruct Hrest2 as [Hreqn0 Hrespn0].
         exists (S n0).
         (* S n0 - 1 = n0; restore n0 in the c - 1 conjuncts. *)
         assert (Hsub : S n0 - 1 = n0).
         { cbn. rewrite Nat.sub_0_r. reflexivity. }
         rewrite Hsub.
         split.
         { lia. }
         split.
         { unfold is_done_at.
            destruct (PQ rq alloc0 live_alloc n0) as [st_n0 resp_n0] eqn:Hdestr.
            simpl in Hpn0, Hrespn0.
            change (fst (PQ rq alloc0 live_alloc (S n0))) with
                   (fst (let (st_prev, resp_prev) := PQ rq alloc0 live_alloc n0 in
                         let (st, resp_in) := pstep st_prev resp_prev in
                         (st, Rp.step resp_prev resp_in))).
            rewrite Hdestr. simpl.
            destruct Hpn0 as [Hpn0req | Hpn0wait].
            { rewrite Hpn0req. simpl.
              rewrite Hrespn0. simpl.
              rewrite Hreqn0. simpl.
              destruct (Rp.out (iter f n0 live_alloc) (Some r)) eqn:Hout.
              { simpl. exact I. }
              { exfalso. apply Hn0out. reflexivity. } }
            { rewrite Hpn0wait. simpl.
              rewrite Hrespn0. simpl.
              rewrite Hreqn0. simpl.
              destruct (Rp.out (iter f n0 live_alloc) (Some r)) eqn:Hout.
              { simpl. exact I. }
              { exfalso. apply Hn0out. reflexivity. } } }
         split.
         { lia. }
         split.
         { exact Hrespn0. }
         split.
         { destruct Hpn0 as [Hpn0req | Hpn0wait].
           { unfold is_handshake_at. rewrite Hpn0req. simpl. exact I. }
           { unfold is_handshake_at. rewrite Hpn0wait. simpl. exact I. } }
         { (* Minimality of S n0: no Done below S n0. *)
           intros c' Hlt.
           intro Hd.
           destruct (Nat.eq_dec c' n0) as [Hceq | Hcneq].
           + (* c' = n0: the phase at n0 is Request/Wait (Hpn0), not Done. *)
             subst c'.
             unfold is_done_at in Hd.
             destruct Hpn0 as [Hpn0req | Hpn0wait].
             - rewrite Hpn0req in Hd. cbn in Hd. exact Hd.
             - rewrite Hpn0wait in Hd. cbn in Hd. exact Hd.
           + (* c' < n0: use Hnoearly'. *)
             assert (Hc'lt : c' < n0). { lia. }
             apply (Hnoearly' c' Hc'lt).
             exact Hd. }
   Qed.

End ProtoFree.

(**************************************************************************)
(** ** The controller FSM (S5) *)

(** The **controller** is a fixed combinator (DECIDE-16) that sequences the
    transactions of one reduction: [get → prepare → alloc×2 → reduce → apply →
    free×2 → save]. The controller ticks the **active part** every cycle until
    its transaction completes (P5: no intra-transaction interleaving), so the
    part's [cycle_bound] is the global bound for that transaction. This section
    establishes the **structure** of the controller: the phase inductive
    ([ctl_phase]), the composite state ([cu_state]), the next-phase function
    ([ctl_next_phase]), and the per-cycle step ([cu_step]). The exact
    completion predicates and the step's part-driving are **placeholders**
    refined in the follow-up task (the composite machine). *)

(**************************************************************************)

(** [ctl_phase] is the controller's finite-state machine phase. The
    transaction sequence (DECIDE-16) is:
    [CtlIdle → CtlGet → CtlPrepare → CtlAlloc1 → CtlAlloc2 → CtlReduce →
     CtlApply → CtlFree1 → CtlFree2 → CtlSave → CtlIdle]. *)
Inductive ctl_phase :=
  | CtlIdle | CtlGet | CtlPrepare | CtlAlloc1 | CtlAlloc2
  | CtlReduce | CtlApply | CtlFree1 | CtlFree2 | CtlSave.

(**************************************************************************)

(** [MakeController] packages the controller FSM over the six parts + the two
    active-pairs components (the active-pairs allocator + memory). The parts'
    state types are **opaque** (from the part Sigs), so the composite
    state [cu_state] is defined in a module that carries the parts as
    parameters. The FSM components ([cu_state], [cu_init], the completion
    predicates, [ctl_next_phase], [cu_step]) and the phase-transition
    invariants live here. *)
Module MakeController (clk : ClockCfg)
    (alloc_cfg : RegionCfg) (Alloc : AllocatorSig clk alloc_cfg)
    (ap_alloc_cfg : RegionCfg) (ApAlloc : AllocatorSig clk ap_alloc_cfg)
    (ap_mem_cfg : MemCfg) (ApMem : MemSig clk ap_mem_cfg)
    (Stor : ActivePairsStorageSig clk ap_alloc_cfg ApAlloc ap_mem_cfg ApMem)
    (loader_cfg : LoaderParams) (Rd : MemoryReaderSig loader_cfg)
    (Loader : LoaderSig clk loader_cfg Rd)
    (reducer_cfg : ReducerParams) (Reducer : ReducerSig clk reducer_cfg)
    (proc_cfg : ProcessorParams) (Wr : MemoryWriterSig proc_cfg)
    (Processor : ReductionResultProcessorSig clk proc_cfg Wr
                 ap_alloc_cfg ApAlloc ap_mem_cfg ApMem Stor)
    (mem_cfg : MemCfg) (Mem : MemSig clk mem_cfg).

  (**************************************************************************)
  (** ** The protocol instantiations (D1 / D2) *)

  (** The four [Proto*] functors are instantiated over the controller's parts:
      [PG] (get), [PA] (alloc), [PS] (save), [PF] (free). Each carries the
      protocol's **joint state** (the protocol phase + the requester's auxiliary
      state + the per-transaction snapshot) and its [pstep] (which takes the
      joint state **and** the live responder state, per D2). The composite
      machine (S4) drives the active part via these [pstep]s. *)
  Module PG := ProtoGet clk ap_alloc_cfg ApAlloc ap_mem_cfg ApMem Stor loader_cfg Rd.
  Module PA := ProtoAlloc clk alloc_cfg Alloc.
  Module PS := ProtoSave clk ap_alloc_cfg ApAlloc ap_mem_cfg ApMem Stor.
  Module PF := ProtoFree clk alloc_cfg Alloc.

  (**************************************************************************)
  (** ** The protocol-local state *)

  (** [proto_local] is the **protocol-local state** of the **active** protocol:
      a sum over the four protocols' joint states (plus [PLNone] when no
      protocol is active — the direct-drive phases [CtlIdle] / [CtlPrepare] /
      [CtlReduce] / [CtlApply]). The **consistency invariant**
      ([proto_consistent]) ties [cu_ctl] to [cu_proto]: the active protocol's
      joint state is present exactly when the controller is in that protocol's
      phase. The **live** part states ([cu_alloc], [cu_stor], ...) are carried
      **once each** in [cu_state] (D2); the joint state carries only the
      protocol phase + the requester's auxiliary state + the per-transaction
      snapshot (a frozen copy, not the live part state). *)
  Inductive proto_local :=
    | PLNone
    | PLGet   of PG.state
    | PLAlloc of PA.state
    | PLFree  of PF.state
    | PLSave  of PS.state.

  (**************************************************************************)

  (** [cu_state] is the **composite state** of the computation unit: the
      controller phase + the **protocol-local state** of the active protocol +
      the part states. The parts' states are opaque (from the part Sigs); the
      composition carries them as a product. The storage state [cu_stor] is the
      reworked [Stor.t] (= [ApAlloc.t * ApMem.t]) — the **combined state** of
      the two active-pairs components (the active-pairs allocator + memory); the
      storage has no state of its own, so the two component states are **folded
      into** [cu_stor] (not carried separately). The protocol-local state
      [cu_proto] carries the active protocol's joint state (D1 / D2); the live
      part states are carried **once each** (not duplicated across protocols). *)
  Record cu_state := mkCuState {
    cu_ctl   : ctl_phase;
    cu_proto : proto_local;
    cu_alloc : Alloc.t;
    cu_stor  : Stor.t;
    cu_load  : Loader.state;
    cu_red   : Reducer.state;
    cu_proc  : Processor.state;
    cu_mem   : Mem.t
  }.

  (** [cu_init] is the **initial composite state**: the controller in
      [CtlIdle], the allocator / storage / memory in their [init] states (the
      storage's [init] is the combined [init] of the two active-pairs
      components — the active-pairs allocator + memory), and
      the loader / reducer / processor initialized with **placeholder**
      per-transaction values. The loader, reducer, and processor are
      **per-transaction** components: their [init] requires per-transaction
      values (the address pair + reader state, the prepared agents + base, the
      delta + writer state) that are not available at machine startup, so they
      are **threaded as parameters** (the real initialization is worked out in
      S6). *)
  Definition cu_init (rs0 : Rd.t) (wr0 : Wr.t)
      (pa1 pa2 : PreparedAgent reducer_cfg.A reducer_cfg.P) : cu_state :=
    mkCuState
      CtlIdle
      PLNone
      Alloc.init
      Stor.init
      (Loader.init (0, 0) rs0)
      (Reducer.init pa1 pa2 0)
      (Processor.init (mkApplyDesc nil nil) wr0 Stor.init)
      Mem.init.

  (** [proto_consistent st] is the **consistency invariant** tying the
      controller phase [cu_ctl st] to the protocol-local state [cu_proto st]:
      the active protocol's joint state is present exactly when the controller
      is in that protocol's phase.
        * [cu_ctl = CtlGet] → [cu_proto = PLGet _]
        * [cu_ctl] in {CtlIdle, CtlPrepare, CtlReduce, CtlApply} → [cu_proto = PLNone]
        * [cu_ctl] in {CtlAlloc1, CtlAlloc2} → [cu_proto = PLAlloc _]
        * [cu_ctl] in {CtlFree1, CtlFree2} → [cu_proto = PLFree _]
        * [cu_ctl = CtlSave] → [cu_proto = PLSave _]
      This is the load-bearing property S4 / S5 rely on: S4 proves it is
      **preserved** by [cu_step] (the real drive). It is stated here as a
      [Prop] (not proved in S3). *)
  Definition proto_consistent (st : cu_state) : Prop :=
    match cu_ctl st, cu_proto st with
    | CtlIdle,    PLNone    => True
    | CtlPrepare, PLNone    => True
    | CtlReduce,  PLNone    => True
    | CtlApply,   PLNone    => True
    | CtlGet,     PLGet _   => True
    | CtlAlloc1,  PLAlloc _ => True
    | CtlAlloc2,  PLAlloc _ => True
    | CtlFree1,   PLFree _  => True
    | CtlFree2,   PLFree _  => True
    | CtlSave,    PLSave _  => True
    | _,          _         => False
    end.

  (** [ctl_has_reducible_pair st] is [true] when the storage contains a
      reducible pair (the [CtlIdle → CtlGet] transition condition). Every
      stored pair is an active pair the controller will attempt to reduce, so
      the predicate is "the storage is non-empty" — defined in terms of the
      storage's [stored] window. *)
  Definition ctl_has_reducible_pair (st : cu_state) : bool :=
    match Stor.stored (cu_stor st) with
    | nil => false
    | _ => true
    end.

  (**************************************************************************)
  (** ** The requester auxiliary-state projections *)

  (** The completion predicates read the **requester's auxiliary state** (the
      2nd component of the active protocol's joint state) out of [cu_proto].
      These projections extract that auxiliary state as an [option] — [Some]
      when the corresponding protocol is active, [None] otherwise. The
      auxiliary state is the 2nd component of the joint state: for the 4-tuple
      [PG.state] it is [snd (fst (fst _))], for the 3-tuples [PA.state] /
      [PF.state] it is [snd (fst _)]. The completion predicates then test the
      extracted auxiliary state via the requester's [progress] accessor: the
      aux state is opaque behind [RequesterSig], so [progress] is the window
      that reveals transaction completion. *)

  (** [get_aux st] is the get protocol's requester auxiliary state (the loader's
      [NotLoaded] / [Loaded] state), if the get protocol is active
      ([cu_proto = PLGet _]); [None] otherwise. *)
  Definition get_aux (st : cu_state) : option (PG.Rq.t) :=
    match cu_proto st with
    | PLGet gst => Some (snd (fst (fst gst)))
    | _ => None
    end.

  (** [alloc_aux st] is the alloc protocol's requester auxiliary state (the
      reducer's [Waiting1] / [Waiting2] / [Ready] state), if the alloc protocol
      is active ([cu_proto = PLAlloc _]); [None] otherwise. *)
  Definition alloc_aux (st : cu_state) : option (PA.Rq.t) :=
    match cu_proto st with
    | PLAlloc ast => Some (snd (fst ast))
    | _ => None
    end.

  (** [free_aux st] is the free protocol's requester auxiliary state (the free
      requester's [FreePending] / [FreePending2] / [Freed] state), if the free
      protocol is active ([cu_proto = PLFree _]); [None] otherwise. *)
  Definition free_aux (st : cu_state) : option (PF.Rq.t) :=
    match cu_proto st with
    | PLFree frst => Some (snd (fst frst))
    | _ => None
    end.

  (**************************************************************************)

  (** [ctl_get_done st] is [true] when the [get] protocol has completed (the
      loader has the pair): the get protocol's requester auxiliary state is
      [Loaded] (the [CtlGet → CtlPrepare] transition condition). *)
  Definition ctl_get_done (st : cu_state) : bool :=
    match get_aux st with
    | Some a => 1 <=? PG.Rq.progress a
    | None => false
    end.

  (** [ctl_prepare_done st] is [true] when the loader's [out] window is
      populated (the pair is prepared — the [CtlPrepare → CtlAlloc1] transition
      condition). *)
  Definition ctl_prepare_done (st : cu_state) : bool :=
    match Loader.out (cu_load st) with
    | None => false
    | Some _ => true
    end.

  (** [ctl_alloc1_done st] is [true] when the first [alloc] protocol has
      completed: the alloc protocol's requester auxiliary state has moved past
      [Waiting1] (i.e. [Waiting2 _] or [Ready _]) (the [CtlAlloc1 → CtlAlloc2]
      transition condition). *)
  Definition ctl_alloc1_done (st : cu_state) : bool :=
    match alloc_aux st with
    | Some a => 1 <=? PA.Rq.progress a
    | None => false
    end.

  (** [ctl_alloc2_done st] is [true] when the second [alloc] protocol has
      completed: the alloc protocol's requester auxiliary state is [Ready _]
      (the [CtlAlloc2 → CtlReduce] transition condition). *)
  Definition ctl_alloc2_done (st : cu_state) : bool :=
    match alloc_aux st with
    | Some a => 2 <=? PA.Rq.progress a
    | None => false
    end.

  (** [ctl_reduce_done st] is [true] when the reducer's [done] window is
      [true] (the [CtlReduce → CtlApply] transition condition). *)
  Definition ctl_reduce_done (st : cu_state) : bool :=
    Reducer.done (cu_red st).

  (** [ctl_apply_done st] is [true] when the processor's [done] window is
      [true] (the [CtlApply → CtlFree1] transition condition). *)
  Definition ctl_apply_done (st : cu_state) : bool :=
    Processor.done (cu_proc st).

  (** [ctl_free1_done st] is [true] when the first [free] protocol has
      completed: the free protocol's requester auxiliary state has moved past
      [FreePending] (i.e. [FreePending2 _] or [Freed]) (the [CtlFree1 →
      CtlFree2] transition condition). *)
  Definition ctl_free1_done (st : cu_state) : bool :=
    match free_aux st with
    | Some a => 1 <=? PF.Rq.progress a
    | None => false
    end.

  (** [ctl_free2_done st] is [true] when the second [free] protocol has
      completed: the free protocol's requester auxiliary state is [Freed] (the
      [CtlFree2 → CtlSave] transition condition). *)
  Definition ctl_free2_done (st : cu_state) : bool :=
    match free_aux st with
    | Some a => 2 <=? PF.Rq.progress a
    | None => false
    end.

  (** [ctl_next_phase st] is the controller's next phase, given the current
      composite state [st]. The transition is determined by the current phase
      and the completion condition. *)
  Definition ctl_next_phase (st : cu_state) : ctl_phase :=
    match cu_ctl st with
    | CtlIdle    => if ctl_has_reducible_pair st then CtlGet else CtlIdle
    | CtlGet     => if ctl_get_done st then CtlPrepare else CtlGet
    | CtlPrepare => if ctl_prepare_done st then CtlAlloc1 else CtlPrepare
    | CtlAlloc1  => if ctl_alloc1_done st then CtlAlloc2 else CtlAlloc1
    | CtlAlloc2  => if ctl_alloc2_done st then CtlReduce else CtlAlloc2
    | CtlReduce  => if ctl_reduce_done st then CtlApply else CtlReduce
    | CtlApply   => if ctl_apply_done st then CtlFree1 else CtlApply
    | CtlFree1   => if ctl_free1_done st then CtlFree2 else CtlFree1
    | CtlFree2   => if ctl_free2_done st then CtlSave else CtlFree2
    | CtlSave    => CtlIdle
    end.

  (**************************************************************************)
  (** ** Per-transaction input derivations (S4) *)

  (** The per-transaction inputs (the non-part-state values the protocol's
      auxiliary state carries) are derived at runtime from the **previous
      phase's result** (not from a fixed packaging module — D1 / D2). The
      derivations are simple (they read the relevant part's output window and
      fall back to a default when the window is empty); the exact derivations
      are a design choice (the task allows freedom in the derivations, as long
      as they come from the previous phase's result). The part-state snapshots
      (the frozen copies in the joint state) are the live part states at
      transaction start ([cu_stor] / [cu_alloc]). *)

  (** [alloc_size st] is the requested size [n] for the alloc protocol,
      derived from the loader's [out] window (the previous phase's result,
      [CtlPrepare]). If the loader has produced a handled response ([Some _],
      either [PPair] or [PFail]), the size is [1] (a placeholder for the number
      of agents to allocate); otherwise, the size is [0]. *)
  Definition alloc_size (st : cu_state) : nat :=
    match Loader.out (cu_load st) with
    | Some _ => 1
    | None => 0
    end.

  (** [free_target st] is the [(base, size)] for the free protocol, derived
      from the reducer's [result] window (the previous phase's result,
      [CtlApply]). If the reducer has produced a result with at least one
      node, the base is the first node's address and the size is [1] (a
      placeholder); otherwise, the target is [(0, 0)]. *)
  Definition free_target (st : cu_state) : nat * nat :=
    match Reducer.result (cu_red st) with
    | Some rr => match rr_nodes rr with
                 | (base, _) :: _ => (base, 1)
                 | nil => (0, 0)
                 end
    | None => (0, 0)
    end.

  (** [save_pair st] is the boundary pair [(a1, a2)] for the save protocol,
      derived from the reducer's [result] window (the previous phase's result,
      [CtlFree2]). If the reducer has produced a result with at least one
      node, [a1] is the first node's address and [a2] is [0] (a placeholder);
      otherwise, the pair is [(0, 0)]. *)
  Definition save_pair (st : cu_state) : nat * nat :=
    match Reducer.result (cu_red st) with
    | Some rr => match rr_nodes rr with
                 | (a1, _) :: _ => (a1, 0)
                 | nil => (0, 0)
                 end
    | None => (0, 0)
    end.

  (**************************************************************************)
  (** ** Protocol joint-state initialization (S4) *)

  (** When the controller enters a protocol phase, the protocol's joint state
      is initialized: the protocol phase is [CheckReady], the requester's
      auxiliary state carries the per-transaction input (derived from the
      previous phase's result), and the snapshot is the live part state at
      transaction start (frozen). The initial joint states are defined here.
      The constructors ([NotLoaded] / [Waiting1] / [FreePending] / [NotSaved])
      are the top-level auxiliary-state constructors (hoisted out of the
      [Make*Requester] modules so they are accessible here). *)

  (** [init_get_proto st] is the initial joint state of the get protocol
      (entered from [CtlIdle]): phase [CheckReady], aux state [NotLoaded],
      snapshot = (the storage state, the reader state from the loader). *)
  Definition init_get_proto (st : cu_state) : PG.state :=
    (PG.CheckReady, NotLoaded, cu_stor st, Loader.rd_state (cu_load st)).

  (** [init_alloc_proto st] is the initial joint state of the alloc protocol
      (entered from [CtlPrepare]): phase [CheckReady], aux state
      [Waiting1 (alloc_size st)], snapshot = the allocator state. *)
  Definition init_alloc_proto (st : cu_state) : PA.state :=
    (PA.CheckReady, Waiting1 (alloc_size st), cu_alloc st).

  (** [init_free_proto st] is the initial joint state of the free protocol
      (entered from [CtlApply]): phase [CheckReady], aux state
      [FreePending (free_target st)], snapshot = the allocator state. *)
  Definition init_free_proto (st : cu_state) : PF.state :=
    (PF.CheckReady, FreePending (free_target st), cu_alloc st).

  (** [init_save_proto st] is the initial joint state of the save protocol
      (entered from [CtlFree2]): phase [CheckReady], aux state
      [NotSaved (save_pair st)], snapshot = the storage state. *)
  Definition init_save_proto (st : cu_state) : PS.state :=
    (PS.CheckReady, NotSaved (save_pair st), cu_stor st).

  (**************************************************************************)
  (** ** The drive step (S4) *)

  (** [cu_drive st] drives the **active** part for one cycle: for a protocol
      phase ([CtlGet] / [CtlAlloc1] / [CtlAlloc2] / [CtlFree1] / [CtlFree2] /
      [CtlSave]) it applies the protocol's [pstep] (computing the next joint
      state + the responder-port input) and steps the responder part with that
      input (the other responder port is held idle); for a direct-drive phase
      ([CtlPrepare] / [CtlReduce] / [CtlApply]) it steps the part's own
      [step]. The controller phase [cu_ctl] is **unchanged** (the phase advance
      is done by [cu_step], not [cu_drive]). The protocol-local state
      [cu_proto] is updated to the next joint state (for a protocol phase) or
      kept unchanged (for a direct-drive phase). The live part states are
      updated (the driven part is stepped; the other parts are carried
      unchanged). Invalid [cu_ctl] / [cu_proto] combinations (excluded by
      [proto_consistent]) leave the state unchanged. *)
  Definition cu_drive (st : cu_state) : cu_state :=
    match cu_ctl st, cu_proto st with
    | CtlIdle, PLNone => st
    | CtlGet, (PLGet gst) =>
        let (gst', resp_in) := PG.pstep gst (cu_stor st) in
        let stor' := Stor.step (cu_stor st) resp_in None in
        mkCuState CtlGet (PLGet gst') (cu_alloc st) stor'
          (cu_load st) (cu_red st) (cu_proc st) (cu_mem st)
    | CtlPrepare, PLNone =>
        mkCuState CtlPrepare PLNone (cu_alloc st) (cu_stor st)
          (Loader.step (cu_load st)) (cu_red st) (cu_proc st) (cu_mem st)
    | CtlAlloc1, (PLAlloc ast) =>
        let (ast', resp_in) := PA.pstep ast (cu_alloc st) in
        let alloc' := Alloc.step (cu_alloc st) resp_in None in
        mkCuState CtlAlloc1 (PLAlloc ast') alloc' (cu_stor st)
          (cu_load st) (cu_red st) (cu_proc st) (cu_mem st)
    | CtlAlloc2, (PLAlloc ast) =>
        let (ast', resp_in) := PA.pstep ast (cu_alloc st) in
        let alloc' := Alloc.step (cu_alloc st) resp_in None in
        mkCuState CtlAlloc2 (PLAlloc ast') alloc' (cu_stor st)
          (cu_load st) (cu_red st) (cu_proc st) (cu_mem st)
    | CtlReduce, PLNone =>
        mkCuState CtlReduce PLNone (cu_alloc st) (cu_stor st) (cu_load st)
          (Reducer.step (cu_red st)) (cu_proc st) (cu_mem st)
    | CtlApply, PLNone =>
        mkCuState CtlApply PLNone (cu_alloc st) (cu_stor st) (cu_load st)
          (cu_red st) (Processor.step (cu_proc st)) (cu_mem st)
    | CtlFree1, (PLFree frst) =>
        let (frst', resp_in) := PF.pstep frst (cu_alloc st) in
        let alloc' := Alloc.step (cu_alloc st) None resp_in in
        mkCuState CtlFree1 (PLFree frst') alloc' (cu_stor st)
          (cu_load st) (cu_red st) (cu_proc st) (cu_mem st)
    | CtlFree2, (PLFree frst) =>
        let (frst', resp_in) := PF.pstep frst (cu_alloc st) in
        let alloc' := Alloc.step (cu_alloc st) None resp_in in
        mkCuState CtlFree2 (PLFree frst') alloc' (cu_stor st)
          (cu_load st) (cu_red st) (cu_proc st) (cu_mem st)
    | CtlSave, (PLSave sst) =>
        let (sst', resp_in) := PS.pstep sst (cu_stor st) in
        let stor' := Stor.step (cu_stor st) None resp_in in
        mkCuState CtlSave (PLSave sst') (cu_alloc st) stor'
          (cu_load st) (cu_red st) (cu_proc st) (cu_mem st)
    | _, _ => st
    end.

  (**************************************************************************)
  (** ** The composite step (S4) *)

  (** [cu_step st] is the composite machine's per-cycle transition: it first
      drives the active part ([cu_drive st]), then advances the controller
      phase based on the **driven** state ([ctl_next_phase (cu_drive st)] —
      the completion predicates read the driven [cu_proto] / part states). If
      the phase advances to a protocol phase, the protocol's joint state is
      initialized (the per-transaction input is derived from the previous
      phase's result); if the phase advances to a direct-drive phase, the
      protocol-local state is reset to [PLNone]; if the phase continues an
      existing protocol ([CtlAlloc1 → CtlAlloc2], [CtlFree1 → CtlFree2]), the
      joint state is carried unchanged. If the phase does not advance (the
      completion condition is not met), the driven state is returned unchanged.
      The dependent part's machine-state initialization (the loader / reducer /
      processor [init] from the transaction result) is deferred to a later
      subtask: the live part states are carried unchanged except for the driven
      (responder) part. *)
  Definition cu_step (st : cu_state) : cu_state :=
    let st' := cu_drive st in
    match cu_ctl st' with
    | CtlIdle =>
        if ctl_has_reducible_pair st'
        then mkCuState CtlGet (PLGet (init_get_proto st'))
               (cu_alloc st') (cu_stor st') (cu_load st') (cu_red st')
               (cu_proc st') (cu_mem st')
        else st'
    | CtlGet =>
        if ctl_get_done st'
        then mkCuState CtlPrepare PLNone
               (cu_alloc st') (cu_stor st') (cu_load st') (cu_red st')
               (cu_proc st') (cu_mem st')
        else st'
    | CtlPrepare =>
        if ctl_prepare_done st'
        then mkCuState CtlAlloc1 (PLAlloc (init_alloc_proto st'))
               (cu_alloc st') (cu_stor st') (cu_load st') (cu_red st')
               (cu_proc st') (cu_mem st')
        else st'
    | CtlAlloc1 =>
        if ctl_alloc1_done st'
        then mkCuState CtlAlloc2 (cu_proto st')
               (cu_alloc st') (cu_stor st') (cu_load st') (cu_red st')
               (cu_proc st') (cu_mem st')
        else st'
    | CtlAlloc2 =>
        if ctl_alloc2_done st'
        then mkCuState CtlReduce PLNone
               (cu_alloc st') (cu_stor st') (cu_load st') (cu_red st')
               (cu_proc st') (cu_mem st')
        else st'
    | CtlReduce =>
        if ctl_reduce_done st'
        then mkCuState CtlApply PLNone
               (cu_alloc st') (cu_stor st') (cu_load st') (cu_red st')
               (cu_proc st') (cu_mem st')
        else st'
    | CtlApply =>
        if ctl_apply_done st'
        then mkCuState CtlFree1 (PLFree (init_free_proto st'))
               (cu_alloc st') (cu_stor st') (cu_load st') (cu_red st')
               (cu_proc st') (cu_mem st')
        else st'
    | CtlFree1 =>
        if ctl_free1_done st'
        then mkCuState CtlFree2 (cu_proto st')
               (cu_alloc st') (cu_stor st') (cu_load st') (cu_red st')
               (cu_proc st') (cu_mem st')
        else st'
    | CtlFree2 =>
        if ctl_free2_done st'
        then mkCuState CtlSave (PLSave (init_save_proto st'))
               (cu_alloc st') (cu_stor st') (cu_load st') (cu_red st')
               (cu_proc st') (cu_mem st')
        else st'
    | CtlSave =>
        mkCuState CtlIdle PLNone
          (cu_alloc st') (cu_stor st') (cu_load st') (cu_red st')
          (cu_proc st') (cu_mem st')
    end.

  (**************************************************************************)
  (** ** The phase-transition invariants *)

  (** [ctl_save_to_idle]: from [CtlSave], the next phase is [CtlIdle] (the
      save transaction completes unconditionally — the [CtlSave → CtlIdle]
      transition). *)
  Lemma ctl_save_to_idle (st : cu_state) :
    cu_ctl st = CtlSave -> ctl_next_phase st = CtlIdle.
  Proof.
    unfold ctl_next_phase.
    intros Hsave.
    rewrite Hsave.
    simpl.
    reflexivity.
  Qed.

  (** [ctl_idle_no_pair]: from [CtlIdle] with no reducible pair, the next
      phase is [CtlIdle] (the controller stays idle until a pair is available). *)
  Lemma ctl_idle_no_pair (st : cu_state) :
    cu_ctl st = CtlIdle -> ctl_has_reducible_pair st = false ->
      ctl_next_phase st = CtlIdle.
  Proof.
    unfold ctl_next_phase.
    intros Hidle Hnopair.
    rewrite Hidle.
    simpl.
    rewrite Hnopair.
    simpl.
    reflexivity.
  Qed.

End MakeController.

 (**************************************************************************)
 (** ** The composite machine (S6) *)

 (** [MakeComputeUnit] is the **composition functor**: it takes the six part
     modules (inhabiting their Sigs) + the two seams + the two active-pairs
     components (the active-pairs allocator + memory) and constructs the
     composite machine. It reuses [MakeController] (S5) for the controller FSM
     and the composite state, and exposes the composite machine's interface:
     the opaque state [t], the initial state [init], the per-cycle transition
     [step], the status window [status], and the auxiliary predicates
     ([has_reducible_pair], [completed_reduction], [global_cycle_bound],
     [rep_inv]).
     **Plain module (not a [ComputeUnitSig] implementation).** The core-three
     unit laws are the guardrail: [inv_preservation] is proved here (S7);
     [unit_progress] and [one_step_soundness] are deferred to the follow-up
     task (they require [step] to actually drive the parts, which is a
     placeholder). A [ComputeUnitSig] implementation packaging all three laws
     is built in the follow-up task. This functor defines only the composite
     machine (the laws' subject matter), so the deferred laws are not declared
     here (avoiding unchecked placeholders).
     **Placeholders.** [init] and [completed_reduction] are placeholders
     deferred to the follow-up task; [global_cycle_bound] is a placeholder
     constant (S8); [rep_inv] is the well-formedness condition (S7). See their
     individual comments. *)
 Module MakeComputeUnit
     (clk : ClockCfg)
     (alloc_cfg : RegionCfg) (Alloc : AllocatorSig clk alloc_cfg)
     (ap_alloc_cfg : RegionCfg) (ApAlloc : AllocatorSig clk ap_alloc_cfg)
     (ap_mem_cfg : MemCfg) (ApMem : MemSig clk ap_mem_cfg)
     (Stor : ActivePairsStorageSig clk ap_alloc_cfg ApAlloc ap_mem_cfg ApMem)
     (loader_cfg : LoaderParams) (Rd : MemoryReaderSig loader_cfg)
     (Loader : LoaderSig clk loader_cfg Rd)
     (reducer_cfg : ReducerParams) (Reducer : ReducerSig clk reducer_cfg)
     (proc_cfg : ProcessorParams) (Wr : MemoryWriterSig proc_cfg)
     (Processor : ReductionResultProcessorSig clk proc_cfg Wr
                  ap_alloc_cfg ApAlloc ap_mem_cfg ApMem Stor)
     (mem_cfg : MemCfg) (Mem : MemSig clk mem_cfg).

   (** [Ctrl] is the controller FSM (S5) over the six parts: it provides the
       composite state [cu_state], the initial-state factory [cu_init], the
       per-cycle step [cu_step], the controller phase projection [cu_ctl], and
       the reducible-pair predicate [ctl_has_reducible_pair]. *)
   Module Ctrl := MakeController clk alloc_cfg Alloc ap_alloc_cfg ApAlloc
     ap_mem_cfg ApMem Stor
     loader_cfg Rd Loader reducer_cfg Reducer proc_cfg Wr Processor
     mem_cfg Mem.

   (** [t] is the **opaque composite state** of the whole unit: the controller
       phase + the six part states (the [MakeController] composite state). *)
   Definition t : Type := Ctrl.cu_state.

   (** [init] is the **initial state** of the unit. **Placeholder:** the
       per-transaction values the concrete initialization needs (the reader
       state [Rd.t], the writer state [Wr.t], the prepared agents) are
       **opaque** (from the seam / part Sigs) and cannot be constructed in the
       functor, so [init] is an abstract declaration. The concrete
       initialization is [Ctrl.cu_init rs0 wr0 pa1 pa2]; it is made concrete in
       the follow-up task (the [ComputeUnitSig] implementation, which threads
       the per-transaction values as packaging modules). *)
   Parameter init : t.

   (** [step s] advances the unit by **one cycle**: the next state after [s].
       It is the scheduler-driven per-cycle transition (the [MakeController]
       step, S5). *)
   Definition step (s : t) : t := Ctrl.cu_step s.

   (** [status s] is the **status window**: derived from the controller phase.
       [CtlIdle] → [CuIdle]; any active phase → [CuReducing]. (The terminal
       statuses [CuSucceeded] / [CuOom] / [CuNoRule] are deferred — the
       concrete status refinement is worked out in the follow-up task.) *)
   Definition status (s : t) : cu_status :=
     match Ctrl.cu_ctl s with
     | CtlIdle => CuIdle
     | _ => CuReducing
     end.

   (** [has_reducible_pair s] holds iff the **storage** in [s] contains a
       reducible pair (the [MakeController] predicate, S5). *)
   Definition has_reducible_pair (s : t) : Prop :=
     Ctrl.ctl_has_reducible_pair s = true.

   (** [completed_reduction s s'] holds iff [s'] is reached from [s] by one
       **completed reduction**: the controller has run the current transaction
       to completion, i.e. [s'] is in [CtlIdle] (the transaction
       [… → CtlSave → CtlIdle] has finished) and the state actually changed
       ([s <> s']). The start state [s] is **not** required to be in
       [CtlIdle]: a transaction may be entered mid-sequence (the
       [well_configured] entry condition is phase-aware), so only the
       **terminal** phase is pinned. This is the relation the [unit_progress]
       and [one_step_soundness] laws state. *)
   Definition completed_reduction (s s' : t) : Prop :=
     Ctrl.cu_ctl s' = CtlIdle /\ s <> s'.

   (** [global_cycle_bound s] is the **global bound** on the number of global
       cycles for one completed reduction from [s]: the **sum** of the
       per-transaction part bounds (get + prepare + alloc1 + alloc2 + reduce +
       apply + free1 + free2) plus a fixed phase-transition overhead. Each
       protocol phase contributes its responder's [cycle_bound] (the +1 for
       the [CheckReady → Request] handshaking is folded into the fixed
       overhead); each direct-drive phase contributes its part's
       [cycle_bound]; the overhead covers the [CtlIdle] dispatch and the
       [CtlSave → CtlIdle] close-out.

       The get / prepare / reduce / apply / save bounds are evaluated at
       [s]'s part states (the entry states for those phases, by the
       carry-through the [unit_progress] proof uses). The alloc and free
       bounds are evaluated at **pure-core proxy states**, because the
       allocator is driven between the two phases of each protocol (so the
       responder's [cycle_bound] at the second phase's entry state is not the
       same as at the first). The proxies are:
       * [A0 = cu_alloc s] — the alloc1 entry state.
       * [A1 = fst (Alloc.alloc A0 1)] — the pure-core result after alloc1.
       * [A2 = fst (Alloc.alloc A1 1)] — the pure-core result after alloc2.
       The alloc2 bound uses [A1] and the free1 / free2 bounds use [A2]; the
       [cycle_bound_step_mono] / [cycle_bound_free_mono] /
       [cycle_bound_free_uniform] laws of [AllocatorSig] ensure each proxy
       upper-bounds the actual phase-entry [cycle_bound]. It replaces the
       placeholder constant; the [unit_progress] law discharges it. *)
   Definition global_cycle_bound (s : t) : nat :=
     let A0 := Ctrl.cu_alloc s in
     let A1 := fst (Alloc.alloc A0 1) in
     let A2 := fst (Alloc.alloc A1 1) in
     19
     + Ctrl.PG.Rp.cycle_bound (Ctrl.PG.Rp.step (Ctrl.cu_stor s) None) (Some tt)
     + Loader.cycle_bound (Ctrl.cu_load s)
     + Ctrl.PA.Rp.cycle_bound (Ctrl.PA.Rp.step A0 None) (Some 1)
     + Ctrl.PA.Rp.cycle_bound A1 (Some 1)
     + Reducer.cycle_bound (Ctrl.cu_red s)
     + Processor.cycle_bound (Ctrl.cu_proc s)
     + Ctrl.PF.Rp.cycle_bound A2 (Some (0, 0))
     + Ctrl.PF.Rp.cycle_bound A2 (Some (0, 0)).

   (** [rep_inv s N] is the **representation invariant** (D3): the composite
       state [s] represents the abstract net [N]. Formally, the net [N] is
       well-formed under the system's arity ([sys_arity (reducer_cfg.S)]).
       The full D3 formalization (the memory contents represent a well-formed
       net under the encoding, the allocator state is consistent with the live
       agents of [N], and the storage holds exactly the active pairs of [N]) is
       refined as the composition matures; for now, the well-formedness
       condition is the load-bearing part (the guardrail proofs in the
       follow-up task rely on it). *)
   Definition rep_inv (s : t) (N : Net reducer_cfg.A) : Prop :=
     well_formed reducer_cfg.A (sys_arity (reducer_cfg.S)) N.

   (**************************************************************************)
   (** ** The well-configured predicate (S5) *)

   (** [well_configured s] is the **phase-aware entry condition** for a
       transaction. For a state [s] in controller phase [P], it asserts the
       part preconditions that the [progress] law of [P] **and of every later
       phase of the transaction** needs, each stated in terms of [s]'s part
       states. The later-phase preconditions are stated in terms of [s]'s part
       states because those parts are not driven between [P] and the later
       phase, so [s]'s part state is the later phase's entry state (the
       carry-through the [unit_progress] proof relies on). Concretely:
       * **quiescence** — the responder of the **current** protocol phase has
         [in_flight = false] at the phase entry and after the [CheckReady]
         [None]-step (so the phase's [pprogress] applies); for [CtlIdle], the
         storage's get port is quiescent (so the get protocol can start).
       * **loader** — [Loader.out = None] (so [Loader.progress] applies at
         [CtlPrepare]); asserted while the loader has not yet been driven.
       * **reducer** — [Reducer.busy = true] and [Reducer.done = false] (so
         [Reducer.progress] applies at [CtlReduce] and the [done] predicate
         starts false, letting the first-true argument bound the
         [CtlReduce -> CtlApply] transition); asserted while the reducer has
         not yet been driven.
       * **processor** — [Processor.done = false] (so [Processor.progress]
         applies at [CtlApply]); asserted while the processor has not yet been
         driven.
       * **allocator (OOM guard)** — the requested allocations succeed in the
         pure core ([snd (Alloc.alloc …) <> AOom]), so the alloc protocols do
         not retry on [AOom]; asserted while the corresponding allocation has
         not yet been performed.
       It is the **entry** condition — it need not be preserved by a single
       [step] (stepping changes the phase and the parts' states); the
       [unit_progress] proof tracks progress with per-phase helpers instead.
       It is a **guardrail**: the composition (#57) discharges [unit_progress]
       from [well_configured] + the part contracts, so it transfers to any
       conforming part. *)
    Definition well_configured (s : t) : Prop :=
      let a1ok :=
            snd (Alloc.alloc (Ctrl.cu_alloc s) 1) <> Allocator.AOom in
      let a2ok :=
            snd (Alloc.alloc (fst (Alloc.alloc (Ctrl.cu_alloc s) 1)) 1)
            <> Allocator.AOom in
      match Ctrl.cu_ctl s with
      | CtlIdle =>
          Ctrl.PG.Rp.in_flight (Ctrl.cu_stor s) = false /\
          Loader.out (Ctrl.cu_load s) = None /\
          Reducer.busy (Ctrl.cu_red s) = true /\
          Processor.done (Ctrl.cu_proc s) = false /\
          a1ok /\ a2ok /\
          Ctrl.PS.Rp.in_flight (Ctrl.cu_stor s) = false /\
          Ctrl.PA.Rp.in_flight (Ctrl.cu_alloc s) = false /\
          Ctrl.PA.Rp.in_flight (Ctrl.PA.Rp.step (Ctrl.cu_alloc s) None) = false /\
          Alloc.in_flight_free (Ctrl.cu_alloc s) = false /\
          Reducer.done (Ctrl.cu_red s) = false /\
          Ctrl.PF.Rp.in_flight (Ctrl.cu_alloc s) = false /\
          Ctrl.PF.Rp.in_flight (Ctrl.PF.Rp.step (Ctrl.cu_alloc s) None) = false /\
          Ctrl.cu_proto s = Ctrl.PLNone
      | CtlGet =>
          Ctrl.PG.Rp.in_flight (Ctrl.cu_stor s) = false /\
          Ctrl.PG.Rp.in_flight (Ctrl.PG.Rp.step (Ctrl.cu_stor s) None) = false /\
          Ctrl.PS.Rp.in_flight (Ctrl.cu_stor s) = false /\
          Loader.out (Ctrl.cu_load s) = None /\
          Reducer.busy (Ctrl.cu_red s) = true /\
          Processor.done (Ctrl.cu_proc s) = false /\
          a1ok /\ a2ok /\
          Ctrl.PA.Rp.in_flight (Ctrl.cu_alloc s) = false /\
          Ctrl.PA.Rp.in_flight (Ctrl.PA.Rp.step (Ctrl.cu_alloc s) None) = false /\
          Alloc.in_flight_free (Ctrl.cu_alloc s) = false /\
          Reducer.done (Ctrl.cu_red s) = false /\
          Ctrl.PF.Rp.in_flight (Ctrl.cu_alloc s) = false /\
          Ctrl.PF.Rp.in_flight (Ctrl.PF.Rp.step (Ctrl.cu_alloc s) None) = false /\
          Ctrl.cu_proto s = Ctrl.PLGet (Ctrl.init_get_proto s)
      | CtlPrepare =>
          Loader.out (Ctrl.cu_load s) = None /\
          Reducer.busy (Ctrl.cu_red s) = true /\
          Processor.done (Ctrl.cu_proc s) = false /\
          a1ok /\ a2ok /\
          Ctrl.PA.Rp.in_flight (Ctrl.cu_alloc s) = false /\
          Ctrl.PA.Rp.in_flight (Ctrl.PA.Rp.step (Ctrl.cu_alloc s) None) = false /\
          Alloc.in_flight_free (Ctrl.cu_alloc s) = false /\
          Reducer.done (Ctrl.cu_red s) = false /\
          Ctrl.PF.Rp.in_flight (Ctrl.cu_alloc s) = false /\
          Ctrl.PF.Rp.in_flight (Ctrl.PF.Rp.step (Ctrl.cu_alloc s) None) = false /\
          Ctrl.cu_proto s = Ctrl.PLNone
      | CtlAlloc1 =>
          Ctrl.PA.Rp.in_flight (Ctrl.cu_alloc s) = false /\
          Ctrl.PA.Rp.in_flight (Ctrl.PA.Rp.step (Ctrl.cu_alloc s) None) = false /\
          Alloc.in_flight_free (Ctrl.cu_alloc s) = false /\
          Ctrl.alloc_size s = 1 /\
          Reducer.busy (Ctrl.cu_red s) = true /\
          Processor.done (Ctrl.cu_proc s) = false /\
          a1ok /\ a2ok /\
          Reducer.done (Ctrl.cu_red s) = false /\
          Ctrl.PF.Rp.in_flight (Ctrl.cu_alloc s) = false /\
          Ctrl.PF.Rp.in_flight (Ctrl.PF.Rp.step (Ctrl.cu_alloc s) None) = false /\
          Ctrl.cu_proto s = Ctrl.PLAlloc (Ctrl.init_alloc_proto s)
      | CtlAlloc2 =>
          Ctrl.PA.Rp.in_flight (Ctrl.cu_alloc s) = false /\
          Ctrl.PA.Rp.in_flight (Ctrl.PA.Rp.step (Ctrl.cu_alloc s) None) = false /\
          Alloc.in_flight_free (Ctrl.cu_alloc s) = false /\
          snd (Alloc.alloc (Ctrl.cu_alloc s) 1) <> Allocator.AOom /\
          Reducer.busy (Ctrl.cu_red s) = true /\
          Processor.done (Ctrl.cu_proc s) = false /\
          Reducer.done (Ctrl.cu_red s) = false /\
          Ctrl.PF.Rp.in_flight (Ctrl.cu_alloc s) = false /\
          Ctrl.PF.Rp.in_flight (Ctrl.PF.Rp.step (Ctrl.cu_alloc s) None) = false /\
          (exists (ast0 : Ctrl.PA.state) (p : nat * nat),
            Ctrl.cu_proto s = Ctrl.PLAlloc ast0 /\
            snd (fst ast0) = Waiting2 p /\
            snd p = 1 /\
            fst (fst ast0) = Ctrl.PA.CheckReady)
      | CtlReduce =>
          Reducer.busy (Ctrl.cu_red s) = true /\
          Reducer.done (Ctrl.cu_red s) = false /\
          Processor.done (Ctrl.cu_proc s) = false /\
          Ctrl.PF.Rp.in_flight (Ctrl.cu_alloc s) = false /\
          Ctrl.PF.Rp.in_flight (Ctrl.PF.Rp.step (Ctrl.cu_alloc s) None) = false /\
          Ctrl.cu_proto s = Ctrl.PLNone /\
          Ctrl.PA.Rp.in_flight (Ctrl.cu_alloc s) = false
      | CtlApply =>
          Ctrl.PA.Rp.in_flight (Ctrl.cu_alloc s) = false /\
          Processor.done (Ctrl.cu_proc s) = false /\
          Ctrl.PF.Rp.in_flight (Ctrl.cu_alloc s) = false /\
          Ctrl.PF.Rp.in_flight (Ctrl.PF.Rp.step (Ctrl.cu_alloc s) None) = false /\
          Ctrl.cu_proto s = Ctrl.PLNone
      | CtlFree1 =>
          Ctrl.PA.Rp.in_flight (Ctrl.cu_alloc s) = false /\
          Ctrl.PF.Rp.in_flight (Ctrl.cu_alloc s) = false /\
          Ctrl.PF.Rp.in_flight (Ctrl.PF.Rp.step (Ctrl.cu_alloc s) None) = false /\
          Ctrl.cu_proto s = Ctrl.PLFree (Ctrl.init_free_proto s)
      | CtlFree2 =>
          Ctrl.PF.Rp.in_flight (Ctrl.cu_alloc s) = false /\
          Ctrl.PF.Rp.in_flight (Ctrl.PF.Rp.step (Ctrl.cu_alloc s) None) = false /\
          (exists (frst0 : Ctrl.PF.state) (p : nat * nat),
            Ctrl.cu_proto s = Ctrl.PLFree frst0 /\
            snd (fst frst0) = FreePending2 p /\
            fst (fst frst0) = Ctrl.PF.CheckReady)
      | CtlSave =>
          Ctrl.PS.Rp.in_flight (Ctrl.cu_stor s) = false /\
          Ctrl.PS.Rp.in_flight (Ctrl.PS.Rp.step (Ctrl.cu_stor s) None) = false
      end.


   (**************************************************************************)
   (** ** Basic properties of the composite machine *)

   (** [step_ctl]: one [step] advances the controller phase to
       [Ctrl.ctl_next_phase] (the per-cycle transition drives the controller
       FSM, S5). A basic sanity check that the composite machine's [step] is
       wired to the controller. *)
   Lemma step_ctl (s : t) :
     Ctrl.cu_ctl (step s) = Ctrl.ctl_next_phase (Ctrl.cu_drive s).
   Proof.
     unfold step, Ctrl.cu_step, Ctrl.ctl_next_phase.
     destruct (Ctrl.cu_ctl (Ctrl.cu_drive s)) eqn:Hph.
     - destruct (Ctrl.ctl_has_reducible_pair (Ctrl.cu_drive s)) eqn:Hh.
       + cbn. reflexivity.
       + exact Hph.
     - destruct (Ctrl.ctl_get_done (Ctrl.cu_drive s)) eqn:Hh.
       + cbn. reflexivity.
       + exact Hph.
     - destruct (Ctrl.ctl_prepare_done (Ctrl.cu_drive s)) eqn:Hh.
       + cbn. reflexivity.
       + exact Hph.
     - destruct (Ctrl.ctl_alloc1_done (Ctrl.cu_drive s)) eqn:Hh.
       + cbn. reflexivity.
       + exact Hph.
     - destruct (Ctrl.ctl_alloc2_done (Ctrl.cu_drive s)) eqn:Hh.
       + cbn. reflexivity.
       + exact Hph.
     - destruct (Ctrl.ctl_reduce_done (Ctrl.cu_drive s)) eqn:Hh.
       + cbn. reflexivity.
       + exact Hph.
     - destruct (Ctrl.ctl_apply_done (Ctrl.cu_drive s)) eqn:Hh.
       + cbn. reflexivity.
       + exact Hph.
     - destruct (Ctrl.ctl_free1_done (Ctrl.cu_drive s)) eqn:Hh.
       + cbn. reflexivity.
       + exact Hph.
     - destruct (Ctrl.ctl_free2_done (Ctrl.cu_drive s)) eqn:Hh.
       + cbn. reflexivity.
       + exact Hph.
     - cbn. reflexivity.
   Qed.

   (** [cu_drive_preserves_consistent]: driving one cycle ([Ctrl.cu_drive])
       preserves the consistency invariant [Ctrl.proto_consistent]. From a
       consistent state [st], the driven state [Ctrl.cu_drive st] is also
       consistent: [cu_drive] keeps the controller phase unchanged and updates
       the protocol-local state to the next joint state (for a protocol phase)
       or keeps it [PLNone] (for a direct-drive phase), so the [cu_ctl] /
       [cu_proto] pairing remains valid.
       **Proof strategy.** Destruct the state record [st] (so [cu_ctl st] /
       [cu_proto st] become plain variables — destructing a record *projection*
       while the goal also depends on a sibling projection degenerates to one
       subgoal; all fields must be named, since an [as] pattern with [_]
       placeholders fails with "variable used in conclusion"), then case-split
       on the phase and protocol fields. The hypothesis [H] (the invariant on
       the original state) discriminates the inconsistent combinations. For
       each consistent combination, unfold [proto_consistent] and [cu_drive],
       reduce, and — for the protocol phases — eliminate the pair-[let] that
       binds the [pstep] result via [let_pair_eq] (its opaque right-hand side
       otherwise blocks [cbn]); the driven state then has the same phase and a
       valid protocol-local state, so [proto_consistent] holds by computation. *)
   Lemma cu_drive_preserves_consistent (st : t) :
     Ctrl.proto_consistent st -> Ctrl.proto_consistent (Ctrl.cu_drive st).
   Proof.
     intro H.
     unfold Ctrl.proto_consistent in H.
     destruct st as [ph pr al sto ld rd pc mm].
     destruct ph, pr.
     all: (simpl in H; discriminate H)
        || (unfold Ctrl.proto_consistent, Ctrl.cu_drive; cbn;
            repeat (rewrite let_pair_eq); cbn; trivial).
   Qed.

   (** [proto_consistent_preserved]: the consistency invariant
       [Ctrl.proto_consistent] is preserved by [step] (the real drive, S4).
       From a consistent state [s], the next state [step s] is also consistent:
       the active protocol's joint state is present exactly when the controller
       is in that protocol's phase. This is the load-bearing property S5 / S6
       rely on.
       **Proof strategy.** Follow the [step_ctl] pattern: case analysis on
       [cu_ctl (cu_drive s)] (the driven phase) and the per-phase completion
       predicate. The "done" branches advance to the next phase with a freshly
       initialized (or reset) protocol-local state, which is consistent by
       construction (computation). The two protocol-continuation branches
       ([CtlAlloc1 → CtlAlloc2], [CtlFree1 → CtlFree2]) carry the driven
       state's joint state unchanged; its shape ([PLAlloc _] / [PLFree _]) is
       forced by the invariant on the driven state ([cu_drive_preserves_consistent]
       + the driven phase), so a case split on the carried
       [cu_proto (cu_drive s)] closes them. The "not done" branches return the
       driven state [cu_drive s] unchanged, which is consistent by
       [cu_drive_preserves_consistent]. The [CtlSave] branch always advances to
       [CtlIdle] / [PLNone], consistent by construction. *)
   Lemma proto_consistent_preserved (s : t) :
     Ctrl.proto_consistent s -> Ctrl.proto_consistent (step s).
   Proof.
     intro H.
     unfold step, Ctrl.cu_step.
     destruct (Ctrl.cu_ctl (Ctrl.cu_drive s)) eqn:Hph.
     - (* CtlIdle *)
       destruct (Ctrl.ctl_has_reducible_pair (Ctrl.cu_drive s)) eqn:Hh.
       + (* has reducible pair: advance to CtlGet / PLGet *)
         unfold Ctrl.proto_consistent. cbn. trivial.
       + (* no reducible pair: stay in CtlIdle / PLNone *)
         apply cu_drive_preserves_consistent; assumption.
     - (* CtlGet *)
       destruct (Ctrl.ctl_get_done (Ctrl.cu_drive s)) eqn:Hh.
       + (* done: advance to CtlPrepare / PLNone *)
         unfold Ctrl.proto_consistent. cbn. trivial.
       + (* not done: stay in CtlGet / PLGet *)
         apply cu_drive_preserves_consistent; assumption.
     - (* CtlPrepare *)
       destruct (Ctrl.ctl_prepare_done (Ctrl.cu_drive s)) eqn:Hh.
       + (* done: advance to CtlAlloc1 / PLAlloc *)
         unfold Ctrl.proto_consistent. cbn. trivial.
       + (* not done: stay in CtlPrepare / PLNone *)
         apply cu_drive_preserves_consistent; assumption.
     - (* CtlAlloc1 *)
       destruct (Ctrl.ctl_alloc1_done (Ctrl.cu_drive s)) eqn:Hh.
       + (* done: advance to CtlAlloc2 / PLAlloc (carried). The carried
            joint state is [PLAlloc _]: the invariant on the driven state
            (phase [CtlAlloc1]) forces it, so the [CtlAlloc2, PLAlloc _]
            pairing is consistent. *)
         apply cu_drive_preserves_consistent in H.
         unfold Ctrl.proto_consistent in H.
         rewrite Hph in H.
         simpl in H.
         destruct (Ctrl.cu_proto (Ctrl.cu_drive s)) eqn:Hpr.
         * simpl in H. exfalso. apply H.
         * simpl in H. exfalso. apply H.
         * unfold Ctrl.proto_consistent. cbn. trivial.
         * simpl in H. exfalso. apply H.
         * simpl in H. exfalso. apply H.
       + (* not done: stay in CtlAlloc1 / PLAlloc *)
         apply cu_drive_preserves_consistent; assumption.
     - (* CtlAlloc2 *)
       destruct (Ctrl.ctl_alloc2_done (Ctrl.cu_drive s)) eqn:Hh.
       + (* done: advance to CtlReduce / PLNone *)
         unfold Ctrl.proto_consistent. cbn. trivial.
       + (* not done: stay in CtlAlloc2 / PLAlloc *)
         apply cu_drive_preserves_consistent; assumption.
     - (* CtlReduce *)
       destruct (Ctrl.ctl_reduce_done (Ctrl.cu_drive s)) eqn:Hh.
       + (* done: advance to CtlApply / PLNone *)
         unfold Ctrl.proto_consistent. cbn. trivial.
       + (* not done: stay in CtlReduce / PLNone *)
         apply cu_drive_preserves_consistent; assumption.
     - (* CtlApply *)
       destruct (Ctrl.ctl_apply_done (Ctrl.cu_drive s)) eqn:Hh.
       + (* done: advance to CtlFree1 / PLFree *)
         unfold Ctrl.proto_consistent. cbn. trivial.
       + (* not done: stay in CtlApply / PLNone *)
         apply cu_drive_preserves_consistent; assumption.
     - (* CtlFree1 *)
       destruct (Ctrl.ctl_free1_done (Ctrl.cu_drive s)) eqn:Hh.
       + (* done: advance to CtlFree2 / PLFree (carried). The carried
            joint state is [PLFree _]: the invariant on the driven state
            (phase [CtlFree1]) forces it, so the [CtlFree2, PLFree _]
            pairing is consistent. *)
         apply cu_drive_preserves_consistent in H.
         unfold Ctrl.proto_consistent in H.
         rewrite Hph in H.
         simpl in H.
         destruct (Ctrl.cu_proto (Ctrl.cu_drive s)) eqn:Hpr.
         * simpl in H. exfalso. apply H.
         * simpl in H. exfalso. apply H.
         * simpl in H. exfalso. apply H.
         * unfold Ctrl.proto_consistent. cbn. trivial.
         * simpl in H. exfalso. apply H.
       + (* not done: stay in CtlFree1 / PLFree *)
         apply cu_drive_preserves_consistent; assumption.
     - (* CtlFree2 *)
       destruct (Ctrl.ctl_free2_done (Ctrl.cu_drive s)) eqn:Hh.
       + (* done: advance to CtlSave / PLSave *)
         unfold Ctrl.proto_consistent. cbn. trivial.
       + (* not done: stay in CtlFree2 / PLFree *)
         apply cu_drive_preserves_consistent; assumption.
     - (* CtlSave: always advance to CtlIdle / PLNone *)
       unfold Ctrl.proto_consistent. cbn. trivial.
   Qed.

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
            (Ctrl.cu_proc (Ctrl.cu_drive st)) (Ctrl.cu_mem (Ctrl.cu_drive st))
       else Ctrl.cu_drive st.
   Proof.
     intro Hph.
     unfold step.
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
      unfold has_reducible_pair in Hred.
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
        /\ Ctrl.cu_ctl (iter step n s) = CtlPrepare.
    Proof.
      intros Hwc Hctl Hproto Hred.
      set (gst := Ctrl.init_get_proto s).
      change (Ctrl.PLGet (Ctrl.init_get_proto s)) with (Ctrl.PLGet gst) in Hproto.
      (* Extract the quiescence facts from well_configured (CtlGet case). *)
      unfold well_configured in Hwc.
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
            split.
            { assert (Hmid : S c' + 2 <= CB + 5). { lia. }
              exact (Nat.le_trans _ _ _ Hm Hmid). }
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
            split.
            { assert (Hmid : S c' + 2 <= CB + 5). { lia. }
              exact (Nat.le_trans _ _ _ Hm Hmid). }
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

   (** [status_idle]: the [status] window reports [CuIdle] exactly when the
       controller is in [CtlIdle] (the [status] window is derived from the
       controller phase). *)
   Lemma status_idle (s : t) :
     status s = CuIdle <-> Ctrl.cu_ctl s = CtlIdle.
   Proof.
     split.
     - (* status s = CuIdle: the match on the phase returned CuIdle, so the
          phase is CtlIdle. Case-split on the phase; the CtlIdle branch leaves
          the goal CtlIdle = CtlIdle (reflexive), the others give
          CuReducing = CuIdle (discriminated). *)
       intro H. unfold status in H.
       destruct (Ctrl.cu_ctl s).
       all: simpl in H.
       all: try discriminate H.
       all: reflexivity.
     - (* the phase is CtlIdle: the match returns CuIdle. *)
       intro H. unfold status. rewrite H. simpl. reflexivity.
   Qed.

   (**************************************************************************)
   (** ** Alloc / Free / Save-phase bridges (S5b) *)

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
       [CtlAlloc1] / [CtlAlloc2]. *)
   Fixpoint alloc_traj (ast0 : Ctrl.PA.state) (alloc0 : Alloc.t) (n : nat)
     : Ctrl.PA.state * Alloc.t :=
     match n with
     | 0 => (ast0, alloc0)
     | S n' =>
         let (ast, alloc) := alloc_traj ast0 alloc0 n' in
         let (ast', resp_in) := Ctrl.PA.pstep ast alloc in
         (ast', Ctrl.PA.Rp.step alloc resp_in)
     end.

   (** [free_traj frst0 alloc0 n] is the **free-protocol trajectory**: the
       joint state + live allocator after [n] iterations of one [PF.pstep] +
       one [PF.Rp.step], starting from the entry joint state [frst0] and entry
       allocator [alloc0]. This is the **generalized** [PF.PQ] trajectory:
       unlike [PF.PQ] (which starts in [PF.Request] at [c = 0]), [free_traj]
       starts in **any** phase (the entry phase of the composite machine's
       free protocol), so it models the composite trajectory from an
       arbitrary entry state. The allocator is threaded by [PF.Rp.step]
       (= [Alloc.step _ None _], the free port driven, the alloc port held
       idle), the same step the composite drive applies to the allocator in
       [CtlFree1] / [CtlFree2]. *)
   Fixpoint free_traj (frst0 : Ctrl.PF.state) (alloc0 : Alloc.t) (n : nat)
     : Ctrl.PF.state * Alloc.t :=
     match n with
     | 0 => (frst0, alloc0)
     | S n' =>
         let (frst, alloc) := free_traj frst0 alloc0 n' in
         let (frst', resp_in) := Ctrl.PF.pstep frst alloc in
         (frst', Ctrl.PF.Rp.step alloc resp_in)
     end.

   (** [pf_aux frst] is the free protocol's requester auxiliary state (the 2nd
       component of the joint state): [FreePending _] before the first ack,
       [FreePending2 _] after the first ack, [Freed] after the second ack.
       [pf_is_pending2 frst] is its boolean form (progress >= 1), i.e. the
       [CtlFree1 -> CtlFree2] completion window. These are the windows the
       Free1-phase progress argument reasons about. *)
   Definition pf_aux (frst : Ctrl.PF.state) : Ctrl.PF.Rq.t := snd (fst frst).
   Definition pf_is_pending2 (frst : Ctrl.PF.state) : bool :=
     1 <=? Ctrl.PF.Rq.progress (pf_aux frst).

   (** [pf_is_pending2_mono]: the aux state, once past [FreePending]
       (progress >= 1), stays past [FreePending] through one protocol step.
       [Rq.step] is the identity; [Rq.consume] advances [FreePending2 -> Freed]
       or holds [Freed]. Hence the aux progress is monotone along the whole
       [free_traj] trajectory. *)
   Lemma pf_is_pending2_mono (frst : Ctrl.PF.state) (live : Alloc.t) :
     pf_is_pending2 frst = true ->
     pf_is_pending2 (fst (Ctrl.PF.pstep frst live)) = true.
   Proof.
     refine (match frst with (ph, rq, alloc0) => _ end).
     intro Hpend.
     change (pf_is_pending2 (ph, rq, alloc0) = true) in Hpend.
     cbn in Hpend.
     destruct rq as [b_sz | b_sz2 | ].
     - (* rq = FreePending _: progress 0, so Hpend : 1 <=? 0 = false. *)
       cbn in Hpend. discriminate Hpend.
     - (* rq = FreePending2 _: progress 1. The aux stays >= 1 after one pstep. *)
       destruct ph as [ | | | ].
       + (* CheckReady: rq' = step (FreePending2 _) = FreePending2 _. *)
         cbn. repeat (rewrite let_pair_eq). cbn. reflexivity.
       + (* Request: rq' = step (FreePending2 _) = FreePending2 _. *)
         cbn. repeat (rewrite let_pair_eq). cbn. reflexivity.
       + (* Wait: rq' = step (FreePending2 _) = FreePending2 _. *)
         cbn. repeat (rewrite let_pair_eq). cbn. reflexivity.
       + (* Done: rq' = consume (FreePending2 _) _ = Freed (progress 2) or
            FreePending2 (progress 1); both >= 1. The request reduces to
            Some (fst b_sz2, snd b_sz2) (req destructs the pair). *)
         cbn. repeat (rewrite let_pair_eq). cbn.
         destruct (Ctrl.PF.Rp.out live (Some (fst b_sz2, snd b_sz2))) as [resp |].
         * (* Some: aux = Freed, progress 2. *)
           cbn. repeat (rewrite let_pair_eq). cbn. reflexivity.
         * (* None: aux = FreePending2, progress 1. *)
           cbn. repeat (rewrite let_pair_eq). cbn. reflexivity.
     - (* rq = Freed: progress 2. Stays Freed. *)
       destruct ph as [ | | | ].
       + cbn. repeat (rewrite let_pair_eq). cbn. reflexivity.
       + cbn. repeat (rewrite let_pair_eq). cbn. reflexivity.
       + cbn. repeat (rewrite let_pair_eq). cbn. reflexivity.
       + cbn. repeat (rewrite let_pair_eq). cbn.
         destruct (Ctrl.PF.Rp.out live None) as [resp |].
         * cbn. repeat (rewrite let_pair_eq). cbn. reflexivity.
         * cbn. repeat (rewrite let_pair_eq). cbn. reflexivity.
   Qed.


   (** [pf_is_freed frst] is [true] when the free protocol's aux state is
       [Freed] (progress >= 2): the completion predicate for the **second**
       free phase ([ctl_free2_done]). Clone of [pf_is_pending2] with threshold 2. *)
   Definition pf_is_freed (frst : Ctrl.PF.state) : bool :=
     2 <=? Ctrl.PF.Rq.progress (pf_aux frst).

   (** [pf_is_freed_mono]: the aux state, once [Freed] (progress >= 2), stays
       [Freed] through one protocol step. Clone of [pf_is_pending2_mono]. *)
   Lemma pf_is_freed_mono (frst : Ctrl.PF.state) (live : Alloc.t) :
     pf_is_freed frst = true ->
     pf_is_freed (fst (Ctrl.PF.pstep frst live)) = true.
   Proof.
     refine (match frst with (ph, rq, alloc0) => _ end).
     intro Hfreed.
     change (pf_is_freed (ph, rq, alloc0) = true) in Hfreed.
     cbn in Hfreed.
     destruct rq as [b_sz | b_sz2 | ].
     - (* rq = FreePending _: progress 0, so Hfreed : 2 <=? 0 = false. *)
       cbn in Hfreed. discriminate Hfreed.
     - (* rq = FreePending2 _: progress 1, so Hfreed : 2 <=? 1 = false. *)
       cbn in Hfreed. discriminate Hfreed.
     - (* rq = Freed: progress 2. Stays Freed through one pstep. *)
       destruct ph as [ | | | ].
       + (* CheckReady: rq' = step Freed = Freed. *)
         cbn. repeat (rewrite let_pair_eq). cbn. reflexivity.
       + (* Request: rq' = step Freed = Freed. *)
         cbn. repeat (rewrite let_pair_eq). cbn. reflexivity.
       + (* Wait: rq' = step Freed = Freed. *)
         cbn. repeat (rewrite let_pair_eq). cbn. reflexivity.
       + (* Done: rq' = consume Freed _ = Freed (or Freed if no ack). *)
         cbn. repeat (rewrite let_pair_eq). cbn.
         destruct (Ctrl.PF.Rp.out live None) as [resp |].
         * cbn. repeat (rewrite let_pair_eq). cbn. reflexivity.
         * cbn. repeat (rewrite let_pair_eq). cbn. reflexivity.
   Qed.

    (** One-level expansions of the [free_traj] / [PF.PQ] fixpoints (keep the
       recursive call intact so the induction hypothesis can [rewrite] it). *)
   Lemma free_traj_S (frst0 : Ctrl.PF.state) (alloc0 : Alloc.t) (n : nat) :
     free_traj frst0 alloc0 (S n) =
       let (frst, alloc) := free_traj frst0 alloc0 n in
       let (frst', resp_in) := Ctrl.PF.pstep frst alloc in
       (frst', Ctrl.PF.Rp.step alloc resp_in).
   Proof. reflexivity. Qed.

   (** [pf_is_pending2_backward]: the [pf_is_pending2] predicate is
       **backward-closed** along the [free_traj] trajectory: if the aux state
       has not yet reached [FreePending2] (progress >= 1) at step [n], then it
       had not reached it at any earlier step [j <= n]. This is the
       contrapositive of [pf_is_pending2_mono] (once pending2, stays pending2)
       applied step-by-step via [free_traj_S]. Together with
       [free1_stay_when_pending] it yields the machine-level stay property for
       the [CtlFree1] phase (see [free1_stay_until_exit]). *)
   Lemma pf_is_pending2_backward (frst0 : Ctrl.PF.state) (A0 : Alloc.t) (n : nat) :
     pf_is_pending2 (fst (free_traj frst0 A0 n)) = false ->
     forall j, j <= n -> pf_is_pending2 (fst (free_traj frst0 A0 j)) = false.
   Proof.
     induction n as [| n IH].
     - (* n = 0: j <= 0 forces j = 0. *)
       intros Hn j Hj.
       assert (Hj0 : j = 0). { lia. }
       subst j.
       exact Hn.
     - (* n = S n: j <= S n splits into j <= n or j = S n. *)
       intros Hn j Hj.
       (* Backward step: [pf_is_pending2] at step [n] is [false] (contrapositive
          of [pf_is_pending2_mono] via [free_traj_S]). Note: [destruct] on the
          stuck bool reverses the goal order (true-branch first). *)
       assert (Hn_pred : pf_is_pending2 (fst (free_traj frst0 A0 n)) = false).
       {
         destruct (pf_is_pending2 (fst (free_traj frst0 A0 n))) eqn:Hb.
         - (* true branch: goal is [true = false]. [mono] advances it to step
              [S n], contradicting [Hn]. *)
           pose proof (pf_is_pending2_mono (fst (free_traj frst0 A0 n))
                      (snd (free_traj frst0 A0 n)) Hb) as Hmono.
           assert (Htraj : fst (free_traj frst0 A0 (S n)) =
                        fst (Ctrl.PF.pstep (fst (free_traj frst0 A0 n))
                                          (snd (free_traj frst0 A0 n)))).
           { rewrite (free_traj_S frst0 A0 n).
             repeat (rewrite let_pair_eq).
             cbn.
             reflexivity. }
           rewrite <- Htraj in Hmono.
           rewrite Hmono in Hn.
           exact Hn.
         - (* false branch: goal is [false = false]. *)
           reflexivity.
       }
       assert (Hj' : j <= n \/ j = S n). { lia. }
       destruct Hj' as [Hjle | HjS].
       + (* j <= n: use the IH. *)
         exact (IH Hn_pred j Hjle).
       + (* j = S n: exactly Hn. *)
         subst j.
         exact Hn.
   Qed.


   (** [free_traj_step_inflight]: the free in-flight window invariant is
        **preserved by one step** of the [free_traj] recurrence. If the current
        joint state [frst] + allocator [alloc] satisfy the invariant
        ([in_flight_alloc = false] and [in_flight_free = true] exactly in the
        [Wait] phase), and the free request [t] is held ([Rq.req = Some t]),
        then the next state ([pstep frst alloc] + [Rp.step alloc resp_in])
        also satisfies it. The alloc port is idle throughout ([Rp.step] steps
        the allocator with [None] on the alloc port), so [in_flight_alloc]
        stays [false] (by [idle_alloc_preserves_quiescence]). The
        [in_flight_free] window follows the phase: it opens on the [Request]
        step (by [in_flight_free_consistent]), stays open through [Wait]
        (by [in_flight_free_held]), clears on [Wait -> Done] (by
        [in_flight_free_consistent]), and stays closed through [Done]
        (by [idle_free_preserves_quiescence]). The [Request -> Done]
        immediate-handling case is excluded by [quiescent_no_free_response]. *)
   Lemma free_traj_step_inflight (t : nat * nat) (frst : Ctrl.PF.state)
       (alloc : Alloc.t)
       (Halloc_q : Alloc.in_flight_alloc alloc = false)
       (Hfree_inv : (match fst (fst frst) with
                     | Ctrl.PF.Wait => Alloc.in_flight_free alloc = true
                     | _ => Alloc.in_flight_free alloc = false end))
       (Hreq : Ctrl.PF.Rq.req (pf_aux frst) = Some t) :
     Alloc.in_flight_alloc
       (Ctrl.PF.Rp.step alloc (snd (Ctrl.PF.pstep frst alloc))) = false /\
     (match fst (fst (fst (Ctrl.PF.pstep frst alloc))) with
      | Ctrl.PF.Wait =>
          Alloc.in_flight_free
            (Ctrl.PF.Rp.step alloc (snd (Ctrl.PF.pstep frst alloc))) = true
      | _ =>
          Alloc.in_flight_free
            (Ctrl.PF.Rp.step alloc (snd (Ctrl.PF.pstep frst alloc))) = false end).
   Proof.
     destruct frst as [[ph rq] alloc0].
     unfold pf_aux in Hreq.
     cbn in Hreq.
     destruct ph as [ | | | ].
     + (* CheckReady: presents None, next phase Request. *)
       cbn in Hfree_inv.
       assert (Hstep :
         Ctrl.PF.pstep (Ctrl.PF.CheckReady, rq, alloc0) alloc
         = ((Ctrl.PF.Request, rq, alloc0), None)).
       { unfold Ctrl.PF.pstep.
         cbn.
         rewrite Hreq.
         cbn.
         change (Ctrl.PF.Rp.in_flight alloc) with (Alloc.in_flight_free alloc).
         rewrite Hfree_inv.
         cbn.
         reflexivity. }
       rewrite Hstep.
       cbn.
       split.
       * unfold Ctrl.PF.Rp.step.
         cbn.
         exact (Alloc.idle_alloc_preserves_quiescence alloc None Halloc_q).
       * unfold Ctrl.PF.Rp.step.
         cbn.
         exact (Alloc.idle_free_preserves_quiescence alloc None Hfree_inv).
     + (* Request: presents Some t, next phase Wait. *)
       cbn in Hfree_inv.
       assert (Hout : Alloc.free_out alloc None (Some t) = false).
       { exact (Alloc.quiescent_no_free_response alloc t Halloc_q Hfree_inv). }
       assert (Hstep :
         Ctrl.PF.pstep (Ctrl.PF.Request, rq, alloc0) alloc
         = ((Ctrl.PF.Wait, rq, alloc0), Some t)).
       { unfold Ctrl.PF.pstep.
         cbn.
         rewrite Hreq.
         cbn.
         change (Ctrl.PF.Rq.step rq) with rq.
         unfold Ctrl.PF.Rp.out.
         cbn.
         rewrite Hout.
         cbn.
         reflexivity. }
       rewrite Hstep.
       cbn.
       split.
       * unfold Ctrl.PF.Rp.step.
         cbn.
         exact (Alloc.idle_alloc_preserves_quiescence alloc (Some t) Halloc_q).
       * unfold Ctrl.PF.Rp.step.
         cbn.
         pose proof (Alloc.in_flight_free_consistent) as Hcons.
         destruct Hcons as [_ Hforall].
         pose proof (Hforall alloc None (Some t)) as Hbc.
         destruct Hbc as [HB _].
         assert (Hfr : (Some t : option (nat * nat)) <> None).
         { intro H. discriminate H. }
         exact (HB Hfree_inv Hfr).
     + (* Wait: presents Some t, next phase Wait or Done. *)
       cbn in Hfree_inv.
       destruct (Alloc.free_out alloc None (Some t)) eqn:Hout.
       - (* out = true: next phase Done, in_flight_free clears. *)
         assert (Hstep :
           Ctrl.PF.pstep (Ctrl.PF.Wait, rq, alloc0) alloc
           = ((Ctrl.PF.Done, rq, alloc0), Some t)).
         { unfold Ctrl.PF.pstep.
           cbn.
           rewrite Hreq.
           cbn.
           change (Ctrl.PF.Rq.step rq) with rq.
           unfold Ctrl.PF.Rp.out.
           cbn.
           rewrite Hout.
           cbn.
           reflexivity. }
         rewrite Hstep.
         cbn.
         split.
         * unfold Ctrl.PF.Rp.step.
           cbn.
           exact (Alloc.idle_alloc_preserves_quiescence alloc (Some t) Halloc_q).
         * unfold Ctrl.PF.Rp.step.
           cbn.
           pose proof (Alloc.in_flight_free_consistent) as Hcons.
           destruct Hcons as [_ Hforall].
           pose proof (Hforall alloc None (Some t)) as Hbc.
           destruct Hbc as [_ HC].
           exact (HC Hfree_inv Hout).
     - (* out = false: next phase Wait, in_flight_free stays true. *)
         assert (Hstep :
           Ctrl.PF.pstep (Ctrl.PF.Wait, rq, alloc0) alloc
           = ((Ctrl.PF.Wait, rq, alloc0), Some t)).
         { unfold Ctrl.PF.pstep.
           cbn.
           rewrite Hreq.
           cbn.
           change (Ctrl.PF.Rq.step rq) with rq.
           unfold Ctrl.PF.Rp.out.
           cbn.
           rewrite Hout.
           cbn.
           reflexivity. }
         rewrite Hstep.
         cbn.
         split.
         * unfold Ctrl.PF.Rp.step.
           cbn.
           exact (Alloc.idle_alloc_preserves_quiescence alloc (Some t) Halloc_q).
         * unfold Ctrl.PF.Rp.step.
           cbn.
           exact (Alloc.in_flight_free_held alloc t Hfree_inv Hout).
       + (* Done: presents None, next phase CheckReady. *)
       cbn in Hfree_inv.
       destruct (Alloc.free_out alloc None (Some t)) eqn:Hout.
       - (* out = true: consume, next state (CheckReady, consume rq tt, alloc0). *)
         assert (Hstep :
           Ctrl.PF.pstep (Ctrl.PF.Done, rq, alloc0) alloc
           = ((Ctrl.PF.CheckReady, Ctrl.PF.Rq.consume rq tt, alloc0), None)).
         { unfold Ctrl.PF.pstep.
           cbn.
           rewrite Hreq.
           cbn.
           change (Ctrl.PF.Rq.step rq) with rq.
           unfold Ctrl.PF.Rp.out.
           cbn.
           rewrite Hout.
           cbn.
           reflexivity. }
         rewrite Hstep.
         cbn.
         split.
         * unfold Ctrl.PF.Rp.step.
           cbn.
           exact (Alloc.idle_alloc_preserves_quiescence alloc None Halloc_q).
         * unfold Ctrl.PF.Rp.step.
           cbn.
           exact (Alloc.idle_free_preserves_quiescence alloc None Hfree_inv).
       - (* out = false: no consume, next state (CheckReady, rq, alloc0). *)
         assert (Hstep :
           Ctrl.PF.pstep (Ctrl.PF.Done, rq, alloc0) alloc
           = ((Ctrl.PF.CheckReady, rq, alloc0), None)).
         { unfold Ctrl.PF.pstep.
           cbn.
           rewrite Hreq.
           cbn.
           change (Ctrl.PF.Rq.step rq) with rq.
           unfold Ctrl.PF.Rp.out.
           cbn.
           rewrite Hout.
           cbn.
           reflexivity. }
         rewrite Hstep.
         cbn.
         split.
         * unfold Ctrl.PF.Rp.step.
           cbn.
           exact (Alloc.idle_alloc_preserves_quiescence alloc None Halloc_q).
         * unfold Ctrl.PF.Rp.step.
           cbn.
           exact (Alloc.idle_free_preserves_quiescence alloc None Hfree_inv).
   Qed.

    (** [free_traj_phase_inflight]: the free in-flight window along a
        [free_traj] trajectory from a **quiescent** [CheckReady] entry is
        determined by the phase: [in_flight_free = true] exactly in the [Wait]
        phase, [false] otherwise. The alloc port is idle throughout, so
        [in_flight_alloc] stays [false]. The premise [Hreq_held] ensures the
        free request [t] is held at every step up to [n]. Iterates
        [free_traj_step_inflight] from the quiescent entry. *)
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
     induction n as [| n' IH].
     - (* n = 0: the entry state. *)
       cbn.
       split.
       + exact Hq0.
       + rewrite Hph0.
         cbn.
         exact Hq0f.
     - (* n = S n': apply the step lemma to the IH state. *)
       assert (Hreq_held' : forall k, k <= n' ->
                          Ctrl.PF.Rq.req (pf_aux (fst (free_traj frst0 A0 k))) = Some t).
       { intros k Hk. apply Hreq_held. lia. }
       pose proof (IH Hreq_held') as HIH.
       destruct HIH as [Halloc_q Hfree_inv].
       assert (Hle : n' <= S n'). { lia. }
       assert (Hreq : Ctrl.PF.Rq.req (pf_aux (fst (free_traj frst0 A0 n'))) = Some t).
       { exact (Hreq_held n' Hle). }
       pose proof (free_traj_step_inflight t (fst (free_traj frst0 A0 n'))
                (snd (free_traj frst0 A0 n')) Halloc_q Hfree_inv Hreq) as Hstep.
       simpl in Hstep.
       rewrite (free_traj_S frst0 A0 n').
       repeat cbn.
       repeat (rewrite let_pair_eq).
       simpl.
       exact Hstep.
   Qed.

   (** [pstep_into_checkready]: the only way one [pstep] lands in [CheckReady]
       with the free request held ([Rq.req = Some t]) and the free port idle
       ([in_flight_free = false]) is from [Done]. A [CheckReady] input with the
       request held and the free port idle has [ready = true] and advances to
       [Request]; [Request]/[Wait] advance to [Wait]/[Done]. Used by
       [free_traj_fp2_checkready_first_ack] to pin the predecessor phase of a
       [CheckReady] re-entry. *)
   Lemma pstep_into_checkready (st : Ctrl.PF.state) (live : Alloc.t) (t : nat * nat) :
     Ctrl.PF.Rq.req (pf_aux st) = Some t ->
     Alloc.in_flight_free live = false ->
     fst (fst (fst (Ctrl.PF.pstep st live))) = Ctrl.PF.CheckReady ->
     fst (fst st) = Ctrl.PF.Done.
   Proof.
     intros H H0 H1.
     destruct st as [[ph aux] alloc].
     destruct ph.
     - (* CheckReady: ready = true (request held, free port idle) -> Request. *)
       cbn in H1.
       cbn in H.
       rewrite H in H1.
       cbn in H1.
       destruct (Ctrl.PF.Rp.in_flight live) eqn:Hinf.
       + (* in_flight = true: contradicts the idle-port premise. *)
         change (Ctrl.PF.Rp.in_flight live) with (Alloc.in_flight_free live) in Hinf.
         rewrite Hinf in H0.
         cbn in H0.
         discriminate H0.
       + (* in_flight = false: ready = true, so Request = CheckReady. *)
         cbn in H1.
         discriminate H1.
     - (* Request: lands in Wait/Done, never CheckReady. *)
       cbn in H1.
       destruct (Ctrl.PF.Rp.out live (Ctrl.PF.Rq.req aux)) eqn:Hout.
       + cbn in H1. discriminate H1.
       + cbn in H1. discriminate H1.
     - (* Wait: lands in Wait/Done, never CheckReady. *)
       cbn in H1.
       destruct (Ctrl.PF.Rp.out live (Ctrl.PF.Rq.req aux)) eqn:Hout.
       + cbn in H1. discriminate H1.
       + cbn in H1. discriminate H1.
     - (* Done: lands in CheckReady. *)
       reflexivity.
   Qed.

   (** [pstep_into_done]: the only way one [pstep] lands in [Done] is from
       [Request] or [Wait], and then the free ack is present on the live port
       ([free_out = true] for the held request [Some t]). Used by
       [free_traj_fp2_checkready_first_ack] to recover the free ack at step
       [n - 2] from the fact that step [n - 1] is in [Done]. *)
   Lemma pstep_into_done (st : Ctrl.PF.state) (live : Alloc.t) (t : nat * nat) :
     Ctrl.PF.Rq.req (pf_aux st) = Some t ->
     fst (fst (fst (Ctrl.PF.pstep st live))) = Ctrl.PF.Done ->
     (fst (fst st) = Ctrl.PF.Request \/ fst (fst st) = Ctrl.PF.Wait)
      /\ Alloc.free_out live None (Some t) = true.
   Proof.
     intros H H1.
     destruct st as [[ph aux] alloc].
     destruct ph.
     - (* CheckReady: lands in Request/CheckReady, never Done. *)
       cbn in H1.
       cbn in H.
       rewrite H in H1.
       cbn in H1.
       destruct (Ctrl.PF.Rp.in_flight live) eqn:Hinf.
       + cbn in H1. discriminate H1.
       + cbn in H1. discriminate H1.
     - (* Request: lands in Done iff the free ack is present. *)
       cbn in H1.
       destruct (Ctrl.PF.Rp.out live (Ctrl.PF.Rq.req aux)) as [s |] eqn:Hout.
       + (* Some s: phase = Done; extract free_out = true. *)
         cbn in H1.
         split.
         * left. reflexivity.
         * cbn in H.
           rewrite H in Hout.
           unfold Ctrl.PF.Rp.out in Hout.
           cbn in Hout.
           destruct (Alloc.free_out live None (Some t)) eqn:Hfo.
           ** cbn in Hout. reflexivity.
           ** cbn in Hout. discriminate Hout.
       + (* None: phase = Wait. *)
         cbn in H1. discriminate H1.
     - (* Wait: symmetric to Request. *)
       cbn in H1.
       destruct (Ctrl.PF.Rp.out live (Ctrl.PF.Rq.req aux)) as [s |] eqn:Hout.
       + (* Some s: phase = Done; extract free_out = true. *)
         cbn in H1.
         split.
         * right. reflexivity.
         * cbn in H.
           rewrite H in Hout.
           unfold Ctrl.PF.Rp.out in Hout.
           cbn in Hout.
           destruct (Alloc.free_out live None (Some t)) eqn:Hfo.
           ** cbn in Hout. reflexivity.
           ** cbn in Hout. discriminate Hout.
       + (* None: phase = Wait. *)
         cbn in H1. discriminate H1.
     - (* Done: lands in CheckReady, never Done. *)
       cbn in H1.
       destruct (Ctrl.PF.Rp.out live (Ctrl.PF.Rq.req aux)) as [s |] eqn:Hout.
       + cbn in H1. discriminate H1.
       + cbn in H1. discriminate H1.
   Qed.

   (** [pstep_resp_in_req]: in the [Request]/[Wait] phases, the response input
       of [pstep] (the second component of the result) is exactly the held
       request [Rq.req]. Used by [free_traj_fp2_checkready_first_ack] to show
       the allocator step between steps [n - 2] and [n - 1] is a free step
       [Alloc.step _ None (Some t)]. *)
   Lemma pstep_resp_in_req (st : Ctrl.PF.state) (live : Alloc.t) :
     fst (fst st) = Ctrl.PF.Request \/ fst (fst st) = Ctrl.PF.Wait ->
     snd (Ctrl.PF.pstep st live) = Ctrl.PF.Rq.req (pf_aux st).
   Proof.
     destruct st as [[ph aux] alloc].
     destruct ph.
     - (* CheckReady: premise impossible. *)
       intros H. destruct H as [H | H]. discriminate H. discriminate H.
     - (* Request: resp_in = Rq.req. *)
       intros _. cbn. reflexivity.
     - (* Wait: resp_in = Rq.req. *)
       intros _. cbn. reflexivity.
     - (* Done: premise impossible. *)
       intros H. destruct H as [H | H]. discriminate H. discriminate H.
   Qed.

   (** [free_traj_fp2_checkready_first_ack]: the **first-ack** characterization
       for the [free_traj] trajectory. If the trajectory enters in [CheckReady]
       with the aux state [FreePending t] (the free request [t] held throughout,
       the allocator quiescent), and at step [n] (> 0) the trajectory is back in
       [CheckReady] with the aux state [FreePending2 t] (the first ack consumed),
       then at step [n - 1] the aux state was [FreePending t] (the first ack had
       **not** yet been consumed). Equivalently: the [FreePending -> FreePending2]
       transition (the first ack) happens exactly on the step [n - 1 -> n].

       **Why.** The aux state changes only via [Rq.consume], which fires only in
       the [Done] phase (and only when the free ack is present). [CheckReady] is
       reached only from [Done] (a [CheckReady] entry always advances to
       [Request], since the free port is idle there and the request is held), so
       [phase (n - 1) = Done]. Entering [Done] requires the free ack at step
       [n - 2] ([free_out = true]), and the ack is **stable** under a held free
       request ([Alloc.stable_free]), so the ack is still present at step
       [n - 1] ([free_out A_(n-1) = true]). Hence the [Done] step [n - 1 -> n]
       consumes, and [aux_n = FreePending2 t] forces [aux_(n-1) = FreePending t]
       (a [FreePending2] would consume to [Freed], and [Freed] cannot hold the
       request). *)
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
     intros Hph0 Haux0 Halloc0 Hfree0 Hreq Hpos Hphn Hauxn.
     destruct n as [| n1].
     - (* n = 0: contradicts 0 < n. *)
       exfalso. lia.
     - (* n = S n1. *)
       destruct n1 as [| n2].
       + (* n = 1: ph_1 = Request (CheckReady entry with ready), contradicts Hphn. *)
         destruct frst0 as [[ph0 aux0] alloc0].
         cbn in Hph0.
         cbn in Haux0.
         subst ph0 aux0.
         cbn in Hphn.
         repeat (rewrite let_pair_eq in Hphn).
         cbn in Hphn.
         change (Ctrl.PF.Rp.in_flight A0) with (Alloc.in_flight_free A0) in Hphn.
         rewrite Hfree0 in Hphn.
         cbn in Hphn.
         discriminate Hphn.
        + (* n = S (S n2): main case. *)
          (* Phase/inflight invariant at step S n2. *)
          assert (Hreq_held : forall k, k <= S n2 ->
                     Ctrl.PF.Rq.req (pf_aux (fst (free_traj frst0 A0 k))) = Some t).
          { intros k Hk. apply Hreq. lia. }
          pose proof (free_traj_phase_inflight t frst0 A0 (S n2) Hph0 Halloc0
                     Hfree0 Hreq_held) as Hip.
          destruct Hip as [Halloc1 Hfree1].
          (* Decompose the trajectory at step S n2. *)
          destruct (free_traj frst0 A0 (S n2)) as [[[ph1 aux1] A1pf] A1] eqn:HT1.
          (* The free request is held at step S n2. *)
          assert (Hreq1 : Ctrl.PF.Rq.req (pf_aux (fst (free_traj frst0 A0 (S n2))))
                     = Some t).
          { apply Hreq. lia. }
          rewrite HT1 in Hreq1.
          cbn in Hreq1.
          (* Bridge the endpoint facts through one free_traj_S step, then HT1. *)
          rewrite (free_traj_S frst0 A0 (S n2)) in Hphn.
          repeat (rewrite let_pair_eq in Hphn).
          rewrite HT1 in Hphn.
          cbn in Hphn.
          rewrite (free_traj_S frst0 A0 (S n2)) in Hauxn.
          repeat (rewrite let_pair_eq in Hauxn).
          rewrite HT1 in Hauxn.
          cbn in Hauxn.
          cbn in Hfree1.
          (* Now: Hphn : fst (fst (fst (pstep ((ph1, aux1), A1pf) A1))) = CheckReady;
             Hauxn : snd (fst (fst (pstep ((ph1, aux1), A1pf) A1))) = FreePending2 t;
             Hreq1 : Rq.req aux1 = Some t;
             Hfree1 : match ph1 with Wait => in_flight_free A1 = true
                      | _ => in_flight_free A1 = false end. *)
          destruct ph1.
          ** (* ph1 = CheckReady: with the request held and the free port idle,
                a CheckReady step advances to Request, never back to CheckReady. *)
            cbn in Hfree1.
            pose proof (pstep_into_checkready ((Ctrl.PF.CheckReady, aux1), A1pf) A1 t
                       Hreq1 Hfree1 Hphn) as Hc.
            discriminate Hc.
          ** (* ph1 = Request: a Request step lands in Wait/Done, never CheckReady. *)
            cbn in Hfree1.
            pose proof (pstep_into_checkready ((Ctrl.PF.Request, aux1), A1pf) A1 t
                       Hreq1 Hfree1 Hphn) as Hc.
            discriminate Hc.
          ** (* ph1 = Wait: a Wait step lands in Wait/Done, never CheckReady. *)
            unfold Ctrl.PF.pstep in Hphn.
            cbn in Hphn.
            change (match (Ctrl.PF.Rp.out A1 (Ctrl.PF.Rq.req aux1)) with
                    None => Ctrl.PF.Wait | Some _ => Ctrl.PF.Done end
                   = Ctrl.PF.CheckReady) in Hphn.
            destruct (Ctrl.PF.Rp.out A1 (Ctrl.PF.Rq.req aux1)) eqn:Hout;
              cbn in Hphn; discriminate Hphn.
          ** (* ph1 = Done: the step S n2 -> n is the consuming Done step. *)
            (* fst (free_traj frst0 A0 (S n2)) = ((Done, aux1), A1pf). *)
            assert (HT1f : fst (free_traj frst0 A0 (S n2)) =
                        ((Ctrl.PF.Done, aux1), A1pf)).
            { rewrite HT1.
              cbn.
              reflexivity. }
            (* The step n2 -> S n2 lands in Done (the phase of step S n2). *)
            assert (Hst1 : fst (free_traj frst0 A0 (S n2)) =
                        fst (Ctrl.PF.pstep (fst (free_traj frst0 A0 n2))
                                          (snd (free_traj frst0 A0 n2)))).
            { rewrite (free_traj_S frst0 A0 n2).
              repeat (rewrite let_pair_eq).
              cbn.
              reflexivity. }
            assert (Hres2 :
                   fst (fst (fst (Ctrl.PF.pstep (fst (free_traj frst0 A0 n2))
                                                 (snd (free_traj frst0 A0 n2))))) =
                   Ctrl.PF.Done).
            { rewrite Hst1 in HT1f.
              rewrite HT1f.
              cbn.
              reflexivity. }
            (* Entering Done requires the free ack at step n2, and the phase of
                 step n2 is Request or Wait. *)
            assert (Hph2free :
                   (fst (fst (fst (free_traj frst0 A0 n2))) = Ctrl.PF.Request \/
                    fst (fst (fst (free_traj frst0 A0 n2))) = Ctrl.PF.Wait) /\
                   Alloc.free_out (snd (free_traj frst0 A0 n2)) None (Some t) = true).
            { apply (pstep_into_done (fst (free_traj frst0 A0 n2))
                                     (snd (free_traj frst0 A0 n2)) t).
              - apply Hreq. lia.
              - exact Hres2. }
            destruct Hph2free as [Hph2 Hfree2].
            (* The allocator step n2 -> S n2 is a free step with request Some t. *)
            assert (Hst1s : snd (free_traj frst0 A0 (S n2)) =
                           Ctrl.PF.Rp.step (snd (free_traj frst0 A0 n2))
                             (snd (Ctrl.PF.pstep (fst (free_traj frst0 A0 n2))
                                                  (snd (free_traj frst0 A0 n2))))).
            { rewrite (free_traj_S frst0 A0 n2).
              repeat (rewrite let_pair_eq).
              cbn.
              reflexivity. }
            assert (Hresp : snd (Ctrl.PF.pstep (fst (free_traj frst0 A0 n2))
                                               (snd (free_traj frst0 A0 n2))) =
                            Ctrl.PF.Rq.req (pf_aux (fst (free_traj frst0 A0 n2)))).
            { apply (pstep_resp_in_req (fst (free_traj frst0 A0 n2))
                                       (snd (free_traj frst0 A0 n2))).
              exact Hph2. }
            rewrite Hresp in Hst1s.
            assert (Hreq2 : Ctrl.PF.Rq.req (pf_aux (fst (free_traj frst0 A0 n2)))
                       = Some t).
            { apply Hreq. lia. }
            rewrite Hreq2 in Hst1s.
            change (Ctrl.PF.Rp.step (snd (free_traj frst0 A0 n2)) (Some t)) with
                   (Alloc.step (snd (free_traj frst0 A0 n2)) None (Some t)) in Hst1s.
            rewrite HT1 in Hst1s.
            cbn in Hst1s.
            (* Hst1s : A1 = Alloc.step (snd (free_traj frst0 A0 n2)) None (Some t). *)
            (* The ack is stable under the free step: present at n2, hence at S n2. *)
            assert (Hfo1 : Alloc.free_out A1 None (Some t) = true).
            { rewrite Hst1s.
              pose proof (Alloc.stable_free (snd (free_traj frst0 A0 n2))
                         None (Some t) 0 1 (Nat.le_0_l 1)) as Hsf.
              simpl in Hsf.
              rewrite Hfree2 in Hsf.
              cbn in Hsf.
              exact Hsf. }
            (* The Done step S n2 -> n consumes: aux_e = Rq.consume aux1 tt. *)
            unfold Ctrl.PF.pstep in Hauxn.
            cbn in Hauxn.
            rewrite Hreq1 in Hauxn.
            unfold Ctrl.PF.Rp.out in Hauxn.
            rewrite Hfo1 in Hauxn.
            cbn in Hauxn.
            (* Hauxn : Rq.consume aux1 tt = FreePending2 t. *)
            (* The goal is pf_aux (fst (free_traj frst0 A0 (S n2))) = FreePending t;
                 by HT1 (ph1 = Done) this is aux1 = FreePending t. *)
            change (pf_aux (fst (free_traj frst0 A0 (S n2))) = FreePending t).
            rewrite HT1.
            cbn.
            destruct aux1 as [t' | t' | ];
              [ (* aux1 = FreePending t': consumes to FreePending2 t'. *)
                cbn in Hauxn;
                rewrite let_pair_eq in Hauxn;
                injection Hauxn as Ht;
                destruct t' as [b sz];
                cbn in Ht;
                rewrite Ht;
                reflexivity
              | (* aux1 = FreePending2 t': consumes to Freed. *)
                cbn in Hauxn;
                rewrite let_pair_eq in Hauxn;
                cbn in Hauxn;
                discriminate Hauxn
              | (* aux1 = Freed: consumes to Freed. *)
                cbn in Hauxn; discriminate Hauxn ].
    Qed.

    (** [free_traj_cb_decreasing]: the free [cycle_bound] along a [free_traj]
        trajectory is monotonically non-increasing. Each step of [free_traj]
        applies [Alloc.step _ None (Some t)] (a free step), and
        [cycle_bound_free_mono] says freeing does not increase the free
        [cycle_bound]. By transitivity, the [cycle_bound] at step [n] is
        <= the [cycle_bound] at the entry [A0]. *)
   Lemma free_traj_cb_decreasing (frst0 : Ctrl.PF.state) (A0 : Alloc.t)
       (n : nat) (r : option (nat * nat)) :
     Ctrl.PF.Rp.cycle_bound (snd (free_traj frst0 A0 n)) r
     <= Ctrl.PF.Rp.cycle_bound A0 r.
   Proof.
     induction n as [| n' IH].
     - cbn. lia.
     - rewrite (free_traj_S frst0 A0 n').
       repeat (rewrite let_pair_eq).
       cbn.
       apply Nat.le_trans with
         (Ctrl.PF.Rp.cycle_bound (snd (free_traj frst0 A0 n')) r).
       + unfold Ctrl.PF.Rp.cycle_bound.
         cbn.
         set (resp_in := snd (Ctrl.PF.pstep (fst (free_traj frst0 A0 n'))
                                   (snd (free_traj frst0 A0 n')))).
         change (Ctrl.PF.Rp.step (snd (free_traj frst0 A0 n')) resp_in)
           with (Alloc.step (snd (free_traj frst0 A0 n')) None resp_in).
         exact (Alloc.cycle_bound_step_mono
           (snd (free_traj frst0 A0 n')) None resp_in None r).
       + exact IH.
   Qed.
   Lemma PF_PQ_S (rq : Ctrl.PF.Rq.t) (alloc0 : Alloc.t) (live : Alloc.t)
       (c : nat) :
     Ctrl.PF.PQ rq alloc0 live (S c) =
       let (st_prev, resp_prev) := Ctrl.PF.PQ rq alloc0 live c in
       let (st, resp_in) := Ctrl.PF.pstep st_prev resp_prev in
       (st, Ctrl.PF.Rp.step resp_prev resp_in).
   Proof. reflexivity. Qed.

   (** [free_traj_from_checkready]: [free_traj] from the [CheckReady] entry
       phase (with a pending request and an idle allocator) is [PF.PQ] (which
       starts in [Request]) shifted by one step, at the post-[CheckReady] live
       allocator. This aligns the composite machine's [free_traj] trajectory
       with [PF.PQ] so that [PF.pprogress] (stated for [PQ]) applies. *)
   Lemma free_traj_from_checkready (t : nat * nat) (alloc0 : Alloc.t)
       (live : Alloc.t) (c : nat)
       (Hreq : Ctrl.PF.Rq.req (FreePending t) = Some t)
       (Hidle : Ctrl.PF.Rp.in_flight live = false) :
     free_traj (Ctrl.PF.CheckReady, FreePending t, alloc0) live (S c)
       = Ctrl.PF.PQ (FreePending t) alloc0 (Ctrl.PF.Rp.step live None) c.
   Proof.
     induction c as [| c' IH].
     - (* c = 0: free_traj ... 1 = (Request, FreePending t, alloc0, Rp.step live None)
          = PQ ... 0. The CheckReady->Request transition fires (ready = true). *)
       cbn.
       repeat (rewrite let_pair_eq).
       rewrite Hidle.
       cbn.
       repeat (rewrite let_pair_eq).
       cbn.
       reflexivity.
     - (* c = S c': expand both sides one level, rewrite the recursive call with IH. *)
       rewrite (free_traj_S (Ctrl.PF.CheckReady, FreePending t, alloc0) live (S c')).
       rewrite (PF_PQ_S (FreePending t) alloc0 (Ctrl.PF.Rp.step live None) c').
       rewrite IH.
       cbn.
       repeat (rewrite let_pair_eq).
       cbn.
       reflexivity.
   Qed.

   (** [free_traj_from_checkready2]: the [free_traj] / [PF.PQ] alignment for a
       joint state whose aux is [FreePending2 t] (the **second** free phase's
       entry aux). Clone of [free_traj_from_checkready] with [FreePending2 t];
       the [CheckReady -> Request] transition fires whenever [req rq <> None],
       which holds for [FreePending2 t]. *)
   Lemma free_traj_from_checkready2 (t : nat * nat) (alloc0 : Alloc.t)
       (live : Alloc.t) (c : nat)
       (Hreq : Ctrl.PF.Rq.req (FreePending2 t) = Some t)
       (Hidle : Ctrl.PF.Rp.in_flight live = false) :
     free_traj (Ctrl.PF.CheckReady, FreePending2 t, alloc0) live (S c)
       = Ctrl.PF.PQ (FreePending2 t) alloc0 (Ctrl.PF.Rp.step live None) c.
   Proof.
     induction c as [| c' IH].
     - (* c = 0: free_traj ... 1 = (Request, FreePending2 t, alloc0, Rp.step live None)
          = PQ ... 0. The CheckReady->Request transition fires (ready = true). *)
       cbn.
       repeat (rewrite let_pair_eq).
       rewrite Hidle.
       cbn.
       repeat (rewrite let_pair_eq).
       cbn.
       reflexivity.
     - (* c = S c': expand both sides one level, rewrite the recursive call with IH. *)
       rewrite (free_traj_S (Ctrl.PF.CheckReady, FreePending2 t, alloc0) live (S c')).
       rewrite (PF_PQ_S (FreePending2 t) alloc0 (Ctrl.PF.Rp.step live None) c').
       rewrite IH.
       cbn.
       repeat (rewrite let_pair_eq).
       cbn.
       reflexivity.
   Qed.

   (** [pf_pq_no_done_before_impl_initial_aux]: in the Free protocol trajectory
       [PQ], if **no** earlier cycle is [Done], then the aux at cycle [c] is the
       **initial** aux [rq]. **Why.** The aux changes only on a [Done ->
       CheckReady] [pstep] (via [Rq.consume]); the [Request]/[Wait]/[CheckReady]
       [pstep]s leave the aux unchanged ([Rq.step] is the identity). Hence, before
       the first [Done], the aux is constant. (Unlike the Get protocol, where
       [req (Loaded _) = None] traps the phase in [CheckReady] after the first
       [Done], the Free protocol has [req (FreePending2 _) = Some _], so the phase
       can return to [Request]/[Wait] with a non-initial aux **after** the first
       [Done] — the "no earlier Done" precondition is essential.) Used by
       [free1_progress] / [free2_progress] to pin the held aux at the
       [pprogress] witness's predecessor (which is before the first [Done]). *)
   Lemma pf_pq_no_done_before_impl_initial_aux
       (rq : Ctrl.PF.Rq.t) (alloc0 : Alloc.t) (live : Alloc.t) (c : nat) :
     (forall c', c' < c -> ~ Ctrl.PF.is_done_at rq alloc0 live c') ->
     snd (fst (fst (Ctrl.PF.PQ rq alloc0 live c))) = rq.
   Proof.
     induction c as [| c' IH].
     - (* c = 0: PQ ... 0 = ((Request, rq, alloc0), live). aux = rq. *)
       intros Hprem.
       cbn. reflexivity.
     - (* c = S c'. *)
       intros Hprem.
       (* The aux at PQ c' is rq (no Done before c'). Asserted BEFORE destructing
          PQ c', so the IH's conclusion (which mentions PQ ... c') is intact. *)
       assert (Hprem' : forall c'', c'' < c' -> ~ Ctrl.PF.is_done_at rq alloc0 live c'').
       { intros c'' Hlt. apply Hprem. lia. }
       assert (Haux_c' : snd (fst (fst (Ctrl.PF.PQ rq alloc0 live c'))) = rq).
       { apply IH. exact Hprem'. }
       (* Destruct PQ c' to get the phase/aux. The destructs substitute into
          Haux_c', reducing it to rq_c = rq. *)
       destruct (Ctrl.PF.PQ rq alloc0 live c') as [st_c' live_c'] eqn:Hdestr.
       destruct st_c' as [ph_rq alloc_c].
       destruct ph_rq as [ph rq_c].
       cbn in Haux_c'.
       (* Now Haux_c' : rq_c = rq. The aux at PQ (S c') is the aux of one pstep
          from the state at PQ c'. Expand the S-case of PQ, substitute
          PQ c' = (st_c', live_c'). *)
       change (snd (fst (fst (Ctrl.PF.PQ rq alloc0 live (S c'))))) with
              (snd (fst (fst (let (st_prev, resp_prev) := Ctrl.PF.PQ rq alloc0 live c' in
                              let (st, resp_in) := Ctrl.PF.pstep st_prev resp_prev in
                              (st, Ctrl.PF.Rp.step resp_prev resp_in))))).
       rewrite Hdestr.
       cbn.
       repeat (rewrite let_pair_eq).
       cbn.
       (* Destruct the phase at PQ c'. In every non-Done phase the pstep leaves
          the aux unchanged (rq' = step rq_c = rq_c); the Done phase contradicts
          Hprem (c' < S c'). *)
       destruct ph as [ | | | ].
       + (* CheckReady: rq' = step rq_c = rq_c. *)
         cbn. repeat (rewrite let_pair_eq). cbn.
         rewrite Haux_c'.
         reflexivity.
       + (* Request: rq' = step rq_c = rq_c. *)
         cbn. repeat (rewrite let_pair_eq). cbn.
         rewrite Haux_c'.
         reflexivity.
       + (* Wait: rq' = step rq_c = rq_c. *)
         cbn. repeat (rewrite let_pair_eq). cbn.
         rewrite Haux_c'.
         reflexivity.
       + (* Done: contradicts Hprem (c' < S c', ~ is_done_at c'). *)
         assert (Hdone : Ctrl.PF.is_done_at rq alloc0 live c').
         { unfold Ctrl.PF.is_done_at.
           rewrite Hdestr.
           cbn.
           exact I. }
         exfalso.
         assert (Hlt : c' < S c'). { lia. }
         apply (Hprem c' Hlt).
         exact Hdone.
   Qed.

    (** [pa_aux ast] is the alloc protocol's requester auxiliary state (the 2nd
        component of the joint state): [Waiting1 n] before the first alloc
        ack, [Waiting2 (a1, n)] after the first ack, [Ready (a1, n)] after the
        second ack. [pa_is_waiting2 ast] is its boolean form (progress >= 1),
        i.e. the [CtlAlloc1 -> CtlAlloc2] completion window, and
        [pa_is_ready ast] is (progress >= 2), i.e. the [CtlAlloc2 ->
        CtlReduce] completion window. These are the windows the
        Alloc1/Alloc2-phase progress arguments reason about. *)
    Definition pa_aux (ast : Ctrl.PA.state) : Ctrl.PA.Rq.t := snd (fst ast).
    Definition pa_is_waiting2 (ast : Ctrl.PA.state) : bool :=
      1 <=? Ctrl.PA.Rq.progress (pa_aux ast).
    Definition pa_is_ready (ast : Ctrl.PA.state) : bool :=
      2 <=? Ctrl.PA.Rq.progress (pa_aux ast).

    (** [pa_is_waiting2_mono]: the aux state, once past [Waiting1]
        (progress >= 1), stays past [Waiting1] through one protocol step.
        [Rq.step] is the identity; [Rq.consume] advances [Waiting2 -> Ready]
        on [AOk] (holding [Waiting2] on [AOom]) and holds [Ready]. Hence the
        aux progress is monotone along the whole [alloc_traj] trajectory. *)
    Lemma pa_is_waiting2_mono (ast : Ctrl.PA.state) (live : Alloc.t) :
      pa_is_waiting2 ast = true ->
      pa_is_waiting2 (fst (Ctrl.PA.pstep ast live)) = true.
    Proof.
      refine (match ast with (ph, rq, alloc0) => _ end).
      intro Hwait.
      change (pa_is_waiting2 (ph, rq, alloc0) = true) in Hwait.
      cbn in Hwait.
      destruct rq as [n | a1n | a1n2].
      - (* rq = Waiting1 _: progress 0, so Hwait : 1 <=? 0 = false. *)
        cbn in Hwait. discriminate Hwait.
      - (* rq = Waiting2 _: progress 1. The aux stays >= 1 after one pstep. *)
        destruct ph as [ | | | ].
        + (* CheckReady: rq' = step (Waiting2 _) = Waiting2 _. *)
          cbn. repeat (rewrite let_pair_eq). cbn. reflexivity.
        + (* Request: rq' = step (Waiting2 _) = Waiting2 _. *)
          cbn. repeat (rewrite let_pair_eq). cbn. reflexivity.
        + (* Wait: rq' = step (Waiting2 _) = Waiting2 _. *)
          cbn. repeat (rewrite let_pair_eq). cbn. reflexivity.
        + (* Done: rq' = consume (Waiting2 _) _ = Ready (progress 2) on [AOk],
             Waiting2 (progress 1) on [AOom] or with no ack; all >= 1. The
             request reduces to [Some (snd a1n)] (req projects the size). *)
          cbn. repeat (rewrite let_pair_eq). cbn.
          destruct (Ctrl.PA.Rp.out live (Some (snd a1n))) as [resp |].
          * (* Some resp: aux = Ready (AOk) or Waiting2 (AOom); both >= 1. *)
            cbn. repeat (rewrite let_pair_eq). cbn.
            destruct resp as [a1' |]; cbn; repeat (rewrite let_pair_eq); cbn; reflexivity.
          * (* None: aux = Waiting2 (no ack), progress 1. *)
            cbn. repeat (rewrite let_pair_eq). cbn. reflexivity.
      - (* rq = Ready _: progress 2. Stays Ready. *)
        destruct ph as [ | | | ].
        + cbn. repeat (rewrite let_pair_eq). cbn. reflexivity.
        + cbn. repeat (rewrite let_pair_eq). cbn. reflexivity.
        + cbn. repeat (rewrite let_pair_eq). cbn. reflexivity.
        + cbn. repeat (rewrite let_pair_eq). cbn.
          destruct (Ctrl.PA.Rp.out live None) as [resp |].
          * cbn. repeat (rewrite let_pair_eq). cbn. reflexivity.
          * cbn. repeat (rewrite let_pair_eq). cbn. reflexivity.
    Qed.

    (** [pa_is_ready_mono]: the aux state, once [Ready] (progress >= 2), stays
        [Ready] through one protocol step. Clone of [pf_is_freed_mono]. *)
    Lemma pa_is_ready_mono (ast : Ctrl.PA.state) (live : Alloc.t) :
      pa_is_ready ast = true ->
      pa_is_ready (fst (Ctrl.PA.pstep ast live)) = true.
    Proof.
      refine (match ast with (ph, rq, alloc0) => _ end).
      intro Hready.
      change (pa_is_ready (ph, rq, alloc0) = true) in Hready.
      cbn in Hready.
      destruct rq as [n | a1n | a1n2].
      - (* rq = Waiting1 _: progress 0, so Hready : 2 <=? 0 = false. *)
        cbn in Hready. discriminate Hready.
      - (* rq = Waiting2 _: progress 1, so Hready : 2 <=? 1 = false. *)
        cbn in Hready. discriminate Hready.
      - (* rq = Ready _: progress 2. Stays Ready through one pstep. *)
        destruct ph as [ | | | ].
        + (* CheckReady: rq' = step Ready _ = Ready _. *)
          cbn. repeat (rewrite let_pair_eq). cbn. reflexivity.
        + (* Request: rq' = step Ready _ = Ready _. *)
          cbn. repeat (rewrite let_pair_eq). cbn. reflexivity.
        + (* Wait: rq' = step Ready _ = Ready _. *)
          cbn. repeat (rewrite let_pair_eq). cbn. reflexivity.
        + (* Done: rq' = consume Ready _ _ = Ready _ (or Ready if no ack). *)
          cbn. repeat (rewrite let_pair_eq). cbn.
          destruct (Ctrl.PA.Rp.out live None) as [resp |].
          * cbn. repeat (rewrite let_pair_eq). cbn. reflexivity.
          * cbn. repeat (rewrite let_pair_eq). cbn. reflexivity.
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

    (** [pa_aux_size_one_step]: the size carried in the alloc-protocol aux is
        preserved through one [pstep]. [Rq.step] is the identity (CheckReady /
        Request / Wait); [Rq.consume] preserves the size in every case (Done).
        Stated for a single step so the [alloc_traj] fixpoint is never
        destructed (only expanded one level by [alloc_traj_S]). *)
    Lemma pa_aux_size_one_step (ast : Ctrl.PA.state) (alloc : Alloc.t) :
      (match pa_aux ast with
       | Waiting1 sz => sz = 1
       | Waiting2 (_, sz) => sz = 1
       | Ready _ => True
       end) ->
      (match pa_aux (fst (Ctrl.PA.pstep ast alloc)) with
       | Waiting1 sz => sz = 1
       | Waiting2 (_, sz) => sz = 1
       | Ready _ => True
       end).
    Proof.
      intro Hsz.
      destruct ast as [[ph aux] snap].
      destruct ph.
      * (* CheckReady: Rq.step = identity, new aux = aux. *)
        cbn. repeat (rewrite let_pair_eq). cbn.
        exact Hsz.
      * (* Request: Rq.step = identity, new aux = aux. *)
        cbn. repeat (rewrite let_pair_eq). cbn.
        exact Hsz.
      * (* Wait: Rq.step = identity, new aux = aux. *)
        cbn. repeat (rewrite let_pair_eq). cbn.
        exact Hsz.
      * (* Done: Rq.consume preserves the size. *)
        cbn. repeat (rewrite let_pair_eq). cbn.
        destruct aux as [n_sz | a1_n_sz | a1_n2_sz].
        - (* Waiting1 n_sz: consume -> Waiting2 (a1, n_sz) [AOk] / Waiting1 n_sz [AOom, None]. *)
          cbn in Hsz.
          cbn.
          destruct (Ctrl.PA.Rp.out alloc (Some n_sz)) as [resp |].
          + destruct resp as [a1 |].
            cbn. trivial.
            cbn. exact Hsz.
          + cbn. exact Hsz.
        - (* Waiting2 (a1, n_sz): consume -> Ready (a1, n_sz) [AOk] / Waiting2 (a1, n_sz) [AOom, None]. *)
          destruct a1_n_sz as [a1 n_sz].
          cbn in Hsz.
          cbn.
          destruct (Ctrl.PA.Rp.out alloc (Some n_sz)) as [resp |].
          + destruct resp as [a1' |].
            cbn. trivial.
            cbn. exact Hsz.
          + cbn. exact Hsz.
        - (* Ready: consume -> Ready (a1, n_sz) (size irrelevant). Destruct
            the pair so [Ready (a1, n)] is a literal and [Rq.consume] reduces
            (a variable pair would generate a stuck let-pair). *)
          destruct a1_n2_sz as [a1 n].
          cbn.
          destruct (Ctrl.PA.Rp.out alloc None) as [resp |].
          + cbn. trivial.
          + cbn. trivial.
    Qed.

    (** [pa_aux_always_one]: if the initial aux is [Waiting1 1], the size in
        the aux is always 1 along any [alloc_traj] trajectory (whenever the aux
        is [Waiting1] or [Waiting2]). Built by induction on the step count,
        applying [pa_aux_size_one_step] at each step (so the [alloc_traj]
        fixpoint is never destructed, only expanded one level by
        [alloc_traj_S]). *)
    Lemma pa_aux_always_one (ast0 : Ctrl.PA.state) (alloc0 : Alloc.t) (n : nat) :
      pa_aux ast0 = Waiting1 1 ->
      forall k, k <= n ->
        (match pa_aux (fst (alloc_traj ast0 alloc0 k)) with
         | Waiting1 sz => sz = 1
         | Waiting2 (_, sz) => sz = 1
         | Ready _ => True
         end).
    Proof.
      intro Haux0.
      intros k Hk.
      induction k as [| k' IHk]; intros.
      - (* k = 0: the aux is the initial aux = Waiting1 1. *)
        assert (Htraj0 : alloc_traj ast0 alloc0 0 = (ast0, alloc0)). { reflexivity. }
        rewrite Htraj0.
        assert (Hfst : fst (ast0, alloc0) = ast0). { reflexivity. }
        rewrite Hfst.
        rewrite Haux0.
        cbn.
        reflexivity.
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

    (** [pf_phase_checkready_after_done]: the free-protocol analogue of
        [pa_phase_checkready_after_done] (GAP F for the free1/free2 progress
        lemmas). *)
    Lemma pf_phase_checkready_after_done (ast : Ctrl.PF.state) (live : Alloc.t) :
      fst (fst ast) = Ctrl.PF.Done ->
      fst (fst (fst (Ctrl.PF.pstep ast live))) = Ctrl.PF.CheckReady.
    Proof.
      intro Hdone.
      destruct ast as [[ph aux] alloc0].
      cbn in Hdone.
      unfold Ctrl.PF.pstep.
      rewrite Hdone.
      cbn.
      destruct (Ctrl.PF.Rp.out live (Ctrl.PF.Rq.req aux)) as [resp | ].
      - cbn. reflexivity.
      - cbn. reflexivity.
    Qed.

    (** [pf_fp_step_neq_freed]: a [PF.pstep] from a [FreePending] aux can never
        reach [Freed] (stated as a negation, avoiding the irreducible match).
        The [Done] case [Rq.consume] on [FreePending t] yields [FreePending2 t]
        on an ack or stays [FreePending t] without one; the other phases leave
        the aux unchanged ([Rq.step] is the identity). Used to close the Freed
        branch of the free1 endpoint (GAP F). *)
    Lemma pf_fp_step_neq_freed (ast : Ctrl.PF.state) (live : Alloc.t) (t : nat * nat) :
      pf_aux ast = FreePending t ->
      pf_aux (fst (Ctrl.PF.pstep ast live)) <> Freed.
    Proof.
      intro Haux0.
      destruct t as [b sz].
      destruct ast as [[ph aux] alloc0].
      cbn in Haux0.
      destruct ph.
      - (* CheckReady: aux unchanged = FreePending (b, sz), not Freed. *)
        cbn. repeat (rewrite let_pair_eq). cbn.
        rewrite Haux0. cbn.
        intros H. discriminate H.
      - (* Request: aux unchanged. *)
        cbn. repeat (rewrite let_pair_eq). cbn.
        rewrite Haux0. cbn.
        intros H. discriminate H.
      - (* Wait: aux unchanged. *)
        cbn. repeat (rewrite let_pair_eq). cbn.
        rewrite Haux0. cbn.
        intros H. discriminate H.
      - (* Done: aux becomes FreePending2 (b, sz) [ack] or stays FreePending (b, sz) [no ack]. *)
        cbn. repeat (rewrite let_pair_eq). cbn.
        rewrite Haux0. cbn.
        destruct (Ctrl.PF.Rp.out live (Some (b, sz))) as [resp | ].
        + cbn. intros H. discriminate H.
        + cbn. intros H. discriminate H.
    Qed.

    (** [pf_aux_fp_to_fp2_impl_done]: if a [PF.pstep] moves the aux from
        [FreePending t] to [FreePending2 t'], the step was in the [Done] phase
        (the only phase whose [Rq.consume] can advance the aux; the other
        phases leave it unchanged). Pins the pre-step phase for the
        [pf_phase_checkready_after_done] application (GAP F). *)
    Lemma pf_aux_fp_to_fp2_impl_done (ast : Ctrl.PF.state) (live : Alloc.t)
        (t t' : nat * nat) :
      pf_aux ast = FreePending t ->
      pf_aux (fst (Ctrl.PF.pstep ast live)) = FreePending2 t' ->
      fst (fst ast) = Ctrl.PF.Done.
    Proof.
      intros Haux0 Haux1.
      destruct ast as [[ph aux] alloc0].
      cbn in Haux0.
      destruct ph.
      - (* CheckReady: aux unchanged = FreePending t, contradicts Haux1. *)
        exfalso.
        cbn. repeat (rewrite let_pair_eq). cbn.
        cbn in Haux1.
        rewrite Haux0 in Haux1.
        cbn in Haux1.
        inversion Haux1.
      - (* Request: aux unchanged. *)
        exfalso.
        cbn. repeat (rewrite let_pair_eq). cbn.
        cbn in Haux1.
        rewrite Haux0 in Haux1.
        cbn in Haux1.
        inversion Haux1.
      - (* Wait: aux unchanged. *)
        exfalso.
        cbn. repeat (rewrite let_pair_eq). cbn.
        cbn in Haux1.
        rewrite Haux0 in Haux1.
        cbn in Haux1.
        inversion Haux1.
      - (* Done: the phase is Done. *)
        reflexivity.
    Qed.

    (** [in_flight_free_idle_alloc_traj]: the free-port in-flight window stays
        [false] over the [alloc_traj] trajectory (the free port is idle
        throughout, so [Alloc.idle_free_preserves_quiescence] applies at each
        step). Used for the [well_configured] carry-through at the CtlAlloc2 /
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

    (** [in_flight_alloc_idle_free_traj]: the alloc-port in-flight window stays
        [false] over the [free_traj] trajectory (the alloc port is idle
        throughout, so [Alloc.idle_alloc_preserves_quiescence] applies at each
        step). Used for the [well_configured] carry-through at the CtlFree2
        entry (the alloc port is idle during the free phases). *)
    Lemma in_flight_alloc_idle_free_traj (frst0 : Ctrl.PF.state) (alloc0 : Alloc.t)
        (n : nat) :
      Alloc.in_flight_alloc alloc0 = false ->
      Alloc.in_flight_alloc (snd (free_traj frst0 alloc0 n)) = false.
    Proof.
      induction n as [| n' IHn]; intros Hq.
      - cbn. exact Hq.
      - rewrite (free_traj_S frst0 alloc0 n').
        cbn.
        destruct (free_traj frst0 alloc0 n') as [frst alloc].
        cbn.
        destruct (Ctrl.PF.pstep frst alloc) as [frst' resp_in].
        cbn.
        apply (Alloc.idle_alloc_preserves_quiescence _ resp_in).
        apply IHn. exact Hq.
    Qed.

    (** [pa_w1_step_not_ready]: a [PA.pstep] from a [Waiting1] aux can never
        reach [Ready] (the [Done] case [Rq.consume] on [Waiting1 n] yields
        [Waiting2 (a1, n)] on [AOk] or stays [Waiting1 n] on [AOom]/[None]; the
        other phases leave the aux unchanged). Used to pin the alloc1 endpoint
        aux to [Waiting2] (not [Ready]) (GAP F). *)
    Lemma pa_w1_step_not_ready (ast : Ctrl.PA.state) (live : Alloc.t) (n : nat) :
      pa_aux ast = Waiting1 n ->
      (match pa_aux (fst (Ctrl.PA.pstep ast live)) with
       | Ready _ => False
       | _ => True end).
    Proof.
      intro Haux0.
      destruct ast as [[ph aux] alloc0].
      cbn in Haux0.
      destruct ph.
      - (* CheckReady: Rq.step = identity, aux unchanged. *)
        cbn. repeat (rewrite let_pair_eq). cbn.
        rewrite Haux0. cbn. trivial.
      - (* Request: Rq.step = identity, aux unchanged. *)
        cbn. repeat (rewrite let_pair_eq). cbn.
        rewrite Haux0. cbn. trivial.
      - (* Wait: Rq.step = identity, aux unchanged. *)
        cbn. repeat (rewrite let_pair_eq). cbn.
        rewrite Haux0. cbn. trivial.
      - (* Done: Rq.consume on Waiting1 n -> Waiting2 (a1, n) [AOk] / Waiting1 n [AOom, None]. *)
        cbn. repeat (rewrite let_pair_eq). cbn.
        rewrite Haux0. cbn.
        destruct (Ctrl.PA.Rp.out live (Some n)) as [resp | ].
        + destruct resp as [a1 | ].
          cbn. trivial.
          cbn. trivial.
        + cbn. trivial.
    Qed.

    (** [pa_w1_step_neq_ready]: a [PA.pstep] from a [Waiting1] aux can never
        reach [Ready] (stated as a negation, avoiding the irreducible match
        that [pa_w1_step_not_ready] concludes with). Used to close the Ready
        branch of the alloc1 endpoint (GAP F). *)
    Lemma pa_w1_step_neq_ready (ast : Ctrl.PA.state) (live : Alloc.t) (n : nat) :
      pa_aux ast = Waiting1 n ->
      forall (a1 sz : nat), pa_aux (fst (Ctrl.PA.pstep ast live)) <> Ready (a1, sz).
    Proof.
      intro Haux0.
      intros a1 sz.
      destruct ast as [[ph aux] alloc0].
      cbn in Haux0.
      destruct ph.
      - (* CheckReady: aux unchanged = Waiting1 n, not Ready. *)
        cbn. repeat (rewrite let_pair_eq). cbn.
        rewrite Haux0. cbn.
        intros H. discriminate H.
      - (* Request: aux unchanged. *)
        cbn. repeat (rewrite let_pair_eq). cbn.
        rewrite Haux0. cbn.
        intros H. discriminate H.
      - (* Wait: aux unchanged. *)
        cbn. repeat (rewrite let_pair_eq). cbn.
        rewrite Haux0. cbn.
        intros H. discriminate H.
      - (* Done: aux becomes Waiting2 (a1, n) [AOk] or Waiting1 n [AOom/None]. *)
        cbn. repeat (rewrite let_pair_eq). cbn.
        rewrite Haux0. cbn.
        destruct (Ctrl.PA.Rp.out live (Some n)) as [resp | ].
        + destruct resp as [a1' | ].
          cbn. intros H. discriminate H.
          cbn. intros H. discriminate H.
        + cbn. intros H. discriminate H.
    Qed.

    (** [pa_aux_w1_to_w2_impl_done]: if a [PA.pstep] moves the aux from
        [Waiting1 n] to [Waiting2 (a1, n)], the step was in the [Done] phase
        (the only phase whose [Rq.consume] can advance the aux; the other
        phases leave it unchanged). Pins the pre-step phase for the
        [pa_phase_checkready_after_done] application (GAP F). *)
    Lemma pa_aux_w1_to_w2_impl_done (ast : Ctrl.PA.state) (live : Alloc.t)
        (n : nat) (a1 : nat) :
      pa_aux ast = Waiting1 n ->
      pa_aux (fst (Ctrl.PA.pstep ast live)) = Waiting2 (a1, n) ->
      fst (fst ast) = Ctrl.PA.Done.
    Proof.
      intros Haux0 Haux1.
      destruct ast as [[ph aux] alloc0].
      cbn in Haux0.
      destruct ph.
      - (* CheckReady: aux unchanged = Waiting1 n, contradicts Haux1. *)
        exfalso.
        cbn. repeat (rewrite let_pair_eq). cbn.
        cbn in Haux1.
        rewrite Haux0 in Haux1.
        cbn in Haux1.
        inversion Haux1.
      - (* Request: aux unchanged = Waiting1 n, contradicts Haux1. *)
        exfalso.
        cbn. repeat (rewrite let_pair_eq). cbn.
        cbn in Haux1.
        rewrite Haux0 in Haux1.
        cbn in Haux1.
        inversion Haux1.
      - (* Wait: aux unchanged = Waiting1 n, contradicts Haux1. *)
        exfalso.
        cbn. repeat (rewrite let_pair_eq). cbn.
        cbn in Haux1.
        rewrite Haux0 in Haux1.
        cbn in Haux1.
        inversion Haux1.
      - (* Done: the phase is Done. *)
        reflexivity.
    Qed.

    (** [alloc_traj_from_checkready]: [alloc_traj] from the [CheckReady] entry
        phase (with a pending request and an idle allocator) is [PA.PQ] (which
        starts in [Request]) shifted by one step, at the post-[CheckReady]
        live allocator. This aligns the composite machine's [alloc_traj]
        trajectory with [PA.PQ] so that [PA.pprogress] (stated for [PQ])
        applies. *)
    Lemma alloc_traj_from_checkready (n : nat) (alloc0 : Alloc.t)
        (live : Alloc.t) (c : nat)
        (Hreq : Ctrl.PA.Rq.req (Waiting1 n) = Some n)
        (Hidle : Ctrl.PA.Rp.in_flight live = false) :
      alloc_traj (Ctrl.PA.CheckReady, Waiting1 n, alloc0) live (S c)
        = Ctrl.PA.PQ (Waiting1 n) alloc0 (Ctrl.PA.Rp.step live None) c.
    Proof.
      induction c as [| c' IH].
      - (* c = 0: alloc_traj ... 1 = (Request, Waiting1 n, alloc0, Rp.step live None)
           = PQ ... 0. The CheckReady->Request transition fires (ready = true). *)
        cbn.
        repeat (rewrite let_pair_eq).
        rewrite Hidle.
        cbn.
        repeat (rewrite let_pair_eq).
        cbn.
        reflexivity.
      - (* c = S c': expand both sides one level, rewrite the recursive call with IH. *)
        rewrite (alloc_traj_S (Ctrl.PA.CheckReady, Waiting1 n, alloc0) live (S c')).
        rewrite (PA_PQ_S (Waiting1 n) alloc0 (Ctrl.PA.Rp.step live None) c').
        rewrite IH.
        cbn.
        repeat (rewrite let_pair_eq).
        cbn.
        reflexivity.
    Qed.

    (** [alloc_traj_from_checkready2]: the [alloc_traj] / [PA.PQ] alignment for
        a joint state whose aux is [Waiting2 (a1, n)] (the **second** alloc
        phase's entry aux). Clone of [alloc_traj_from_checkready] with
        [Waiting2 (a1, n)]; the [CheckReady -> Request] transition fires
        whenever [req rq <> None], which holds for [Waiting2 (a1, n)]. *)
    Lemma alloc_traj_from_checkready2 (a1n : nat * nat) (alloc0 : Alloc.t)
        (live : Alloc.t) (c : nat)
        (Hreq : Ctrl.PA.Rq.req (Waiting2 a1n) = Some (snd a1n))
        (Hidle : Ctrl.PA.Rp.in_flight live = false) :
      alloc_traj (Ctrl.PA.CheckReady, Waiting2 a1n, alloc0) live (S c)
        = Ctrl.PA.PQ (Waiting2 a1n) alloc0 (Ctrl.PA.Rp.step live None) c.
    Proof.
      induction c as [| c' IH].
      - (* c = 0: alloc_traj ... 1 = (Request, Waiting2 a1n, alloc0, Rp.step live None)
           = PQ ... 0. The CheckReady->Request transition fires (ready = true). *)
        cbn.
        repeat (rewrite let_pair_eq).
        rewrite Hidle.
        cbn.
        repeat (rewrite let_pair_eq).
        cbn.
        reflexivity.
      - (* c = S c': expand both sides one level, rewrite the recursive call with IH. *)
        rewrite (alloc_traj_S (Ctrl.PA.CheckReady, Waiting2 a1n, alloc0) live (S c')).
        rewrite (PA_PQ_S (Waiting2 a1n) alloc0 (Ctrl.PA.Rp.step live None) c').
        rewrite IH.
        cbn.
        repeat (rewrite let_pair_eq).
        cbn.
        reflexivity.
    Qed.

    (** [pa_pq_no_done_before_impl_initial_aux]: in the Alloc protocol
        trajectory [PQ], if **no** earlier cycle is [Done], then the aux at
        cycle [c] is the **initial** aux [rq]. **Why.** The aux changes only
        on a [Done -> CheckReady] [pstep] (via [Rq.consume]); the
        [Request]/[Wait]/[CheckReady] [pstep]s leave the aux unchanged
        ([Rq.step] is the identity). Hence, before the first [Done], the aux
        is constant. (Unlike the Get protocol, where [req (Loaded _) = None]
        traps the phase in [CheckReady] after the first [Done], the Alloc
        protocol has [req (Waiting2 _) = Some _], so the phase can return to
        [Request]/[Wait] with a non-initial aux **after** the first [Done] —
        the "no earlier Done" precondition is essential.) Used by
        [alloc1_progress] / [alloc2_progress] to pin the held aux at the
        [pprogress] witness's predecessor (which is before the first [Done]). *)
    Lemma pa_pq_no_done_before_impl_initial_aux
        (rq : Ctrl.PA.Rq.t) (alloc0 : Alloc.t) (live : Alloc.t) (c : nat) :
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
        (* Destruct the phase at PQ c'. In every non-Done phase the pstep leaves
           the aux unchanged (rq' = step rq_c = rq_c); the Done phase contradicts
           Hprem (c' < S c'). *)
        destruct ph as [ | | | ].
        + (* CheckReady: rq' = step rq_c = rq_c. *)
          cbn. repeat (rewrite let_pair_eq). cbn.
          rewrite Haux_c'.
          reflexivity.
        + (* Request: rq' = step rq_c = rq_c. *)
          cbn. repeat (rewrite let_pair_eq). cbn.
          rewrite Haux_c'.
          reflexivity.
        + (* Wait: rq' = step rq_c = rq_c. *)
          cbn. repeat (rewrite let_pair_eq). cbn.
          rewrite Haux_c'.
          reflexivity.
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




   (** [save_traj sst0 stor0 n] is the **save-protocol trajectory**: the
       joint state + live storage after [n] iterations of one [PS.pstep] +
       one [PS.Rp.step], starting from the entry joint state [sst0] and entry
       storage [stor0]. This is the **generalized** [PS.PQ] trajectory:
       unlike [PS.PQ] (which starts in [PS.Request] at [c = 0]), [save_traj]
       starts in **any** phase (the entry phase of the composite machine's
       save protocol), so it models the composite trajectory from an
       arbitrary entry state. The storage is threaded by [PS.Rp.step]
       (= [Stor.step _ None _], the save port driven, the get port held
       idle), the same step the composite drive applies to the storage in
       [CtlSave]. *)
   Fixpoint save_traj (sst0 : Ctrl.PS.state) (stor0 : Stor.t) (n : nat)
     : Ctrl.PS.state * Stor.t :=
     match n with
     | 0 => (sst0, stor0)
     | S n' =>
         let (sst, stor) := save_traj sst0 stor0 n' in
         let (sst', resp_in) := Ctrl.PS.pstep sst stor in
         (sst', Ctrl.PS.Rp.step stor resp_in)
     end.

   (** [step_alloc1_eval]: in [CtlAlloc1], [step st] (= [Ctrl.cu_step st]) is
       the [CtlAlloc2] state (the joint state carried) if the first alloc
       protocol is done, else the driven state. This is the [CtlAlloc1]
       branch of [Ctrl.cu_step], isolated as a lemma so the bridge proof can
       [rewrite] with it robustly (the [step]/[cu_step] unfolding + let-zeta
       in the bridge goal is fragile). *)
   Lemma step_alloc1_eval (st : t) :
     Ctrl.cu_ctl (Ctrl.cu_drive st) = CtlAlloc1 ->
     step st =
       if Ctrl.ctl_alloc1_done (Ctrl.cu_drive st)
       then Ctrl.mkCuState CtlAlloc2 (Ctrl.cu_proto (Ctrl.cu_drive st))
            (Ctrl.cu_alloc (Ctrl.cu_drive st)) (Ctrl.cu_stor (Ctrl.cu_drive st))
            (Ctrl.cu_load (Ctrl.cu_drive st)) (Ctrl.cu_red (Ctrl.cu_drive st))
            (Ctrl.cu_proc (Ctrl.cu_drive st)) (Ctrl.cu_mem (Ctrl.cu_drive st))
       else Ctrl.cu_drive st.
   Proof.
     intro Hph.
     unfold step.
     unfold Ctrl.cu_step.
     cbv zeta.
     rewrite Hph.
     cbn.
     reflexivity.
   Qed.

   (** [step_alloc2_eval]: in [CtlAlloc2], [step st] (= [Ctrl.cu_step st]) is
       the [CtlReduce] state (the protocol-local state reset to [PLNone]) if
       the second alloc protocol is done, else the driven state. This is the
       [CtlAlloc2] branch of [Ctrl.cu_step], isolated as a lemma so the
       bridge proof can [rewrite] with it robustly (the [step]/[cu_step]
       unfolding + let-zeta in the bridge goal is fragile). *)
   Lemma step_alloc2_eval (st : t) :
     Ctrl.cu_ctl (Ctrl.cu_drive st) = CtlAlloc2 ->
     step st =
       if Ctrl.ctl_alloc2_done (Ctrl.cu_drive st)
       then Ctrl.mkCuState CtlReduce Ctrl.PLNone
            (Ctrl.cu_alloc (Ctrl.cu_drive st)) (Ctrl.cu_stor (Ctrl.cu_drive st))
            (Ctrl.cu_load (Ctrl.cu_drive st)) (Ctrl.cu_red (Ctrl.cu_drive st))
            (Ctrl.cu_proc (Ctrl.cu_drive st)) (Ctrl.cu_mem (Ctrl.cu_drive st))
       else Ctrl.cu_drive st.
   Proof.
     intro Hph.
     unfold step.
     unfold Ctrl.cu_step.
     cbv zeta.
     rewrite Hph.
     cbn.
     reflexivity.
   Qed.

   (** [step_free1_eval]: in [CtlFree1], [step st] (= [Ctrl.cu_step st]) is
       the [CtlFree2] state (the joint state carried) if the first free
       protocol is done, else the driven state. This is the [CtlFree1]
       branch of [Ctrl.cu_step], isolated as a lemma so the bridge proof can
       [rewrite] with it robustly (the [step]/[cu_step] unfolding + let-zeta
       in the bridge goal is fragile). *)
   Lemma step_free1_eval (st : t) :
     Ctrl.cu_ctl (Ctrl.cu_drive st) = CtlFree1 ->
     step st =
       if Ctrl.ctl_free1_done (Ctrl.cu_drive st)
       then Ctrl.mkCuState CtlFree2 (Ctrl.cu_proto (Ctrl.cu_drive st))
            (Ctrl.cu_alloc (Ctrl.cu_drive st)) (Ctrl.cu_stor (Ctrl.cu_drive st))
            (Ctrl.cu_load (Ctrl.cu_drive st)) (Ctrl.cu_red (Ctrl.cu_drive st))
            (Ctrl.cu_proc (Ctrl.cu_drive st)) (Ctrl.cu_mem (Ctrl.cu_drive st))
       else Ctrl.cu_drive st.
   Proof.
     intro Hph.
     unfold step.
     unfold Ctrl.cu_step.
     cbv zeta.
     rewrite Hph.
     cbn.
     reflexivity.
   Qed.

   (** [step_free2_eval]: in [CtlFree2], [step st] (= [Ctrl.cu_step st]) is
       the [CtlSave] state (the save protocol freshly initialized) if the
       second free protocol is done, else the driven state. This is the
       [CtlFree2] branch of [Ctrl.cu_step], isolated as a lemma so the
       bridge proof can [rewrite] with it robustly (the [step]/[cu_step]
       unfolding + let-zeta in the bridge goal is fragile). *)
   Lemma step_free2_eval (st : t) :
     Ctrl.cu_ctl (Ctrl.cu_drive st) = CtlFree2 ->
     step st =
       if Ctrl.ctl_free2_done (Ctrl.cu_drive st)
       then Ctrl.mkCuState CtlSave
            (Ctrl.PLSave (Ctrl.init_save_proto (Ctrl.cu_drive st)))
            (Ctrl.cu_alloc (Ctrl.cu_drive st)) (Ctrl.cu_stor (Ctrl.cu_drive st))
            (Ctrl.cu_load (Ctrl.cu_drive st)) (Ctrl.cu_red (Ctrl.cu_drive st))
            (Ctrl.cu_proc (Ctrl.cu_drive st)) (Ctrl.cu_mem (Ctrl.cu_drive st))
       else Ctrl.cu_drive st.
   Proof.
     intro Hph.
     unfold step.
     unfold Ctrl.cu_step.
     cbv zeta.
     rewrite Hph.
     cbn.
     reflexivity.
   Qed.

   (** [step_save_eval]: in [CtlSave], [step st] (= [Ctrl.cu_step st]) is
       **always** the [CtlIdle] state (the save transaction completes
       unconditionally — the [CtlSave → CtlIdle] transition has no completion
       predicate), so the controller never stays in [CtlSave] for a full
       step. This is the [CtlSave] branch of [Ctrl.cu_step], isolated as a
       lemma so the bridge proof can [rewrite] with it robustly (the
       [step]/[cu_step] unfolding + let-zeta in the bridge goal is fragile). *)
   Lemma step_save_eval (st : t) :
     Ctrl.cu_ctl (Ctrl.cu_drive st) = CtlSave ->
     step st =
       Ctrl.mkCuState CtlIdle Ctrl.PLNone
         (Ctrl.cu_alloc (Ctrl.cu_drive st)) (Ctrl.cu_stor (Ctrl.cu_drive st))
         (Ctrl.cu_load (Ctrl.cu_drive st)) (Ctrl.cu_red (Ctrl.cu_drive st))
         (Ctrl.cu_proc (Ctrl.cu_drive st)) (Ctrl.cu_mem (Ctrl.cu_drive st)).
   Proof.
     intro Hph.
     unfold step.
     unfold Ctrl.cu_step.
     cbv zeta.
     rewrite Hph.
     cbn.
     reflexivity.
   Qed.

   (** [alloc1_bridge]: the **Alloc1-phase bridge**. While the controller
       stays in [CtlAlloc1] (the [k <= n] premise), the composite machine's
       protocol joint state + allocator after [n] [step]s equal the
       [alloc_traj] trajectory from the entry joint state [ast0] and entry
       allocator [cu_alloc s].
       **Why it holds.** In [CtlAlloc1], [cu_drive] applies exactly one
       [PA.pstep] (to the joint state) + one [Alloc.step _ _ None] (=
       [PA.Rp.step]) to the allocator — the same recurrence [alloc_traj]
       iterates. The [k <= n] premise ensures [cu_step] never advances out of
       [CtlAlloc1] (so [cu_step s' = cu_drive s'], the driven state, at every
       step). Mirrors [get_bridge] for the [CtlAlloc1] phase. *)
   Lemma alloc1_bridge (s : t) (ast0 : Ctrl.PA.state) (n : nat) :
     Ctrl.cu_ctl s = CtlAlloc1 ->
     Ctrl.cu_proto s = Ctrl.PLAlloc ast0 ->
     (forall k, k <= n -> Ctrl.cu_ctl (iter step k s) = CtlAlloc1) ->
     let (ast, alloc) := alloc_traj ast0 (Ctrl.cu_alloc s) n in
     Ctrl.cu_proto (iter step n s) = Ctrl.PLAlloc ast /\
     Ctrl.cu_alloc (iter step n s) = alloc.
   Proof.
     intros Hctl Hproto Hstay.
     induction n as [| n' IH].
     - (* n = 0: iter step 0 s = s; the conclusion is the entry state. *)
       cbn. split.
       + exact Hproto.
       + reflexivity.
     - (* n = S n': step the IH state. *)
       assert (Hle : n' <= S n'). { lia. }
       assert (Hstay' : forall k, k <= n' -> Ctrl.cu_ctl (iter step k s) = CtlAlloc1).
       { intros k Hk.
         pose proof (Hstay k) as Hk'.
         refine (Hk' _).
         lia. }
       pose proof (IH Hstay') as HIH.
       repeat (rewrite let_pair_eq in HIH).
       cbn in HIH.
       destruct HIH as [Hproto' Halloc'].
       assert (Hctl' : Ctrl.cu_ctl (iter step n' s) = CtlAlloc1).
       { cbn in Hstay. exact (Hstay n' Hle). }
       (* cu_drive keeps the phase. *)
       assert (Hph : Ctrl.cu_ctl (Ctrl.cu_drive (iter step n' s)) = CtlAlloc1).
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
       (* Evaluate [step (iter step n' s)] via [step_alloc1_eval] (robust:
          avoids the fragile [step]/[cu_step] unfold + let-zeta in this goal). *)
       rewrite (step_alloc1_eval (iter step n' s) Hph).
       destruct (Ctrl.ctl_alloc1_done (Ctrl.cu_drive (iter step n' s))) eqn:Hdone.
       + (* done = true: [step] advances to [CtlAlloc2], contradicting
            [Hstay (S n')] (the controller stays in [CtlAlloc1] for all
            k <= n). *)
         exfalso.
         assert (HleS : S n' <= S n'). { lia. }
         pose proof (Hstay (S n') HleS) as HstayS.
         (* Normalize [HstayS]'s LHS [iter step (S n') s] to [step (iter step
            n' s)] (the same state, via the [iter] recursion laws) so it
            matches [Hnext]. *)
         rewrite (iter_S _ step n' s) in HstayS.
         rewrite (iter_comm _ step n' s) in HstayS.
         (* [step_alloc1_eval] + [Hdone = true]: [step (iter step n' s)] is
            the [CtlAlloc2] state, so its controller phase is [CtlAlloc2]. *)
         assert (Hnext : Ctrl.cu_ctl (step (iter step n' s)) = CtlAlloc2).
         { rewrite (step_alloc1_eval (iter step n' s) Hph).
           rewrite Hdone.
           cbn.
           reflexivity. }
         rewrite Hnext in HstayS.
         discriminate HstayS.
       + (* done = false: cu_step _ = cu_drive _. *)
         cbn.
         unfold Ctrl.cu_drive.
         cbn.
         rewrite Hctl'.
         rewrite Hproto'.
         cbn.
         rewrite Halloc'.
         cbn.
         repeat (rewrite let_pair_eq).
         cbn.
         split.
         * reflexivity.
         * unfold Ctrl.PA.Rp.step.
           cbn.
           reflexivity.
   Qed.

   (** [alloc_bridge_alloc12]: the **unified Alloc1/Alloc2-phase bridge**.
       While the controller stays in [CtlAlloc1] **or** [CtlAlloc2] (the
       [k <= n] premise), the composite machine's protocol joint state +
       allocator after [n] [step]s equal the [alloc_traj] trajectory from the
       entry joint state [ast0] and entry allocator [cu_alloc s].
       **Why it holds.** In **both** [CtlAlloc1] and [CtlAlloc2], [cu_drive]
       applies exactly one [PA.pstep] (to the joint state) + one
       [Alloc.step _ _ None] (= [PA.Rp.step]) to the allocator — the same
       recurrence [alloc_traj] iterates. The [k <= n] premise ensures
       [cu_step] never advances out of {[CtlAlloc1, CtlAlloc2]}: the
       [CtlAlloc1 -> CtlAlloc2] advancement carries the driven proto +
       allocator unchanged, and the [CtlAlloc2 -> CtlReduce] advancement is
       excluded by the premise. This unifies [alloc1_bridge] and
       [alloc2_bridge] and is the bridge the [alloc1_endpoint_alloc_state]
       crux applies at the [CtlAlloc2] entry (where a single-phase stay
       premise is unavailable). *)
   Lemma alloc_bridge_alloc12 (s : t) (ast0 : Ctrl.PA.state) (n : nat) :
     Ctrl.cu_ctl s = CtlAlloc1 ->
     Ctrl.cu_proto s = Ctrl.PLAlloc ast0 ->
     (forall k, k <= n -> Ctrl.cu_ctl (iter step k s) = CtlAlloc1 \/
                         Ctrl.cu_ctl (iter step k s) = CtlAlloc2) ->
     let (ast, alloc) := alloc_traj ast0 (Ctrl.cu_alloc s) n in
     Ctrl.cu_proto (iter step n s) = Ctrl.PLAlloc ast /\
     Ctrl.cu_alloc (iter step n s) = alloc.
   Proof.
     intros Hctl Hproto Hrange.
     induction n as [| n' IH].
     - (* n = 0: iter step 0 s = s; the conclusion is the entry state. *)
       cbn. split.
       + exact Hproto.
       + reflexivity.
     - (* n = S n': step the IH state. *)
       assert (Hle : n' <= S n'). { lia. }
       assert (Hrange' : forall k, k <= n' ->
                  Ctrl.cu_ctl (iter step k s) = CtlAlloc1 \/
                  Ctrl.cu_ctl (iter step k s) = CtlAlloc2).
       { intros k Hk.
         pose proof (Hrange k) as Hk'.
         refine (Hk' _).
         lia. }
       pose proof (IH Hrange') as HIH.
       repeat (rewrite let_pair_eq in HIH).
       cbn in HIH.
       destruct HIH as [Hproto' Halloc'].
       assert (Hctl' : Ctrl.cu_ctl (iter step n' s) = CtlAlloc1 \/
                      Ctrl.cu_ctl (iter step n' s) = CtlAlloc2).
       { cbn in Hrange. exact (Hrange n' Hle). }
       assert (iter_S : forall (A : Type) (f : A -> A) (n' : nat) (a : A),
                iter f (S n') a = iter f n' (f a)).
       { intros. reflexivity. }
       assert (iter_comm : forall (A : Type) (g : A -> A) (k : nat) (a : A),
                iter g k (g a) = g (iter g k a)).
       { intros A g k a. revert a. induction k; intros a; cbn; auto. }
       destruct Hctl' as [Hctl1 | Hctl2].
       + (* ---- CtlAlloc1 ---- *)
         assert (Hph : Ctrl.cu_ctl (Ctrl.cu_drive (iter step n' s)) = CtlAlloc1).
         { unfold Ctrl.cu_drive.
           cbn.
           rewrite Hctl1.
           rewrite Hproto'.
           cbn.
           repeat (rewrite let_pair_eq).
           cbn.
           reflexivity. }
         rewrite (iter_S _ step n' s).
         rewrite (iter_comm _ step n' s).
         repeat (rewrite let_pair_eq).
         rewrite (step_alloc1_eval (iter step n' s) Hph).
         destruct (Ctrl.ctl_alloc1_done (Ctrl.cu_drive (iter step n' s))) eqn:Hdone.
         * (* done = true: advance to CtlAlloc2; proto + alloc carried. *)
           cbn.
           unfold Ctrl.cu_drive.
           cbn.
           rewrite Hctl1.
           rewrite Hproto'.
           cbn.
           rewrite Halloc'.
           cbn.
           repeat (rewrite let_pair_eq).
           cbn.
           split.
           reflexivity.
           unfold Ctrl.PA.Rp.step.
           cbn.
           reflexivity.
         * (* done = false: cu_step _ = cu_drive _. *)
           cbn.
           unfold Ctrl.cu_drive.
           cbn.
           rewrite Hctl1.
           rewrite Hproto'.
           cbn.
           rewrite Halloc'.
           cbn.
           repeat (rewrite let_pair_eq).
           cbn.
           split.
           reflexivity.
           unfold Ctrl.PA.Rp.step.
           cbn.
           reflexivity.
       + (* ---- CtlAlloc2 ---- *)
         assert (Hph : Ctrl.cu_ctl (Ctrl.cu_drive (iter step n' s)) = CtlAlloc2).
         { unfold Ctrl.cu_drive.
           cbn.
           rewrite Hctl2.
           rewrite Hproto'.
           cbn.
           repeat (rewrite let_pair_eq).
           cbn.
           reflexivity. }
         rewrite (iter_S _ step n' s).
         rewrite (iter_comm _ step n' s).
         repeat (rewrite let_pair_eq).
         rewrite (step_alloc2_eval (iter step n' s) Hph).
         destruct (Ctrl.ctl_alloc2_done (Ctrl.cu_drive (iter step n' s))) eqn:Hdone.
         * (* done = true: advance to CtlReduce, contradicting the premise
              at S n'. *)
           exfalso.
           assert (HleS : S n' <= S n'). { lia. }
           pose proof (Hrange (S n') HleS) as HrangeS.
           rewrite (iter_S _ step n' s) in HrangeS.
           rewrite (iter_comm _ step n' s) in HrangeS.
           assert (Hnext : Ctrl.cu_ctl (step (iter step n' s)) = CtlReduce).
           { rewrite (step_alloc2_eval (iter step n' s) Hph).
             rewrite Hdone.
             cbn.
             reflexivity. }
           rewrite Hnext in HrangeS.
           destruct HrangeS as [Hr1 | Hr2].
           discriminate Hr1.
           discriminate Hr2.
         * (* done = false: cu_step _ = cu_drive _. *)
           cbn.
           unfold Ctrl.cu_drive.
           cbn.
           rewrite Hctl2.
           rewrite Hproto'.
           cbn.
           rewrite Halloc'.
           cbn.
           repeat (rewrite let_pair_eq).
           cbn.
           split.
           reflexivity.
           unfold Ctrl.PA.Rp.step.
           cbn.
           reflexivity.
   Qed.

   (** [in_flight_open_until_handling]: along the held-request [f]-trajectory
       from a quiescent [A0] (where [f s = Alloc.step s (Some 1) None]), the
       alloc in-flight window is [true] at the **handling cycle** [iter f (m-1)
       A0] — the first cycle at which the response becomes observable.
       **Why it holds.** The window opens on the first [Some 1] step
       ([in_flight_alloc_consistent], 2nd conjunct: quiescent + request =>
       in-flight) and stays open while the response is not yet observable
       ([in_flight_alloc_held], G5). Since [m-1] is the first observable
       cycle (the response is observable at [iter f (m-1) A0] but not at any
       earlier [iter f j A0]) and [m-1 >= 1] (the [2 <= m] premise: the
       response is not observable at the quiescent entry [A0]), the window is
       still open there (it clears one step *after* the response is produced,
       by the 3rd conjunct). *)
   Lemma in_flight_open_until_handling (A0 : Alloc.t) (m : nat) :
     Alloc.in_flight_alloc A0 = false ->
     2 <= m ->
     Alloc.alloc_out (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) (m - 1) A0) (Some 1) None <> None ->
     (forall j, j < m - 1 -> Alloc.alloc_out (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) j A0) (Some 1) None = None) ->
     Alloc.in_flight_alloc (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) (m - 1) A0) = true.
   Proof.
     set (f := fun s' : Alloc.t => Alloc.step s' (Some 1) None).
     change (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) (m - 1) A0) with (iter f (m - 1) A0) in *.
     intros Hq Hmpos Hobs Hnotobs.
     (* The window is open at every cycle [1..r] whenever the response is not
        observable at any cycle [< r] (it opens at cycle 1 and is held open by
        G5 until the response appears; at [r] itself it is still open). *)
     assert (Hopen : forall r,
              (forall j, j < r -> Alloc.alloc_out (iter f j A0) (Some 1) None = None) ->
              forall j, 1 <= j -> j <= r -> Alloc.in_flight_alloc (iter f j A0) = true).
     { intros r Hnot j Hj1 Hjr.
       (* Local iter laws (the global ones are defined later in the file). *)
       assert (iter_S : forall (A : Type) (g : A -> A) (n : nat) (a : A),
                iter g (S n) a = iter g n (g a)).
       { intros. reflexivity. }
       assert (iter_comm : forall (A : Type) (g : A -> A) (k : nat) (a : A),
                iter g k (g a) = g (iter g k a)).
       { intros A g k a. revert a. induction k; intros a; cbn; auto. }
       induction j as [| j' IHj]; intros.
       - (* j = 0: contradicts Hj1 : 1 <= 0. *)
         exfalso. lia.
       - (* j = S j'. *)
         destruct j' as [| j''].
         + (* j = 1: the window opens on the first Some-1 step (2nd conjunct). *)
           refine (proj1 (proj2 (Alloc.in_flight_alloc_consistent) A0 (Some 1) None) Hq _).
           cbn. intros. discriminate.
         + (* j = S (S j''): held open by G5 (in-flight + response not yet
              observable at the predecessor). Bridge the nested iter to the
              single-step form G5 expects. *)
           rewrite (iter_S _ f (S j'') A0).
           rewrite (iter_comm _ f (S j'') A0).
           apply (Alloc.in_flight_alloc_held (iter f (S j'') A0) 1).
           apply IHj. lia. lia.
           apply Hnot. lia. }
     (* m >= 2, so m - 1 >= 1. Apply Hopen at r = m - 1, j = m - 1 (the first
        observable cycle). *)
     apply (Hopen (m - 1) Hnotobs (m - 1)).
     - lia.
     - lia.
   Qed.
   (** [traj_alloc_shape]: the **shape** of the [alloc_traj] trajectory from a
       [CheckReady] entry with a [Waiting1 1] aux and a quiescent allocator,
       ending in a [CheckReady] / [Waiting2 (a1, 1)] state.
       **Why it holds.** The trajectory is [CheckReady -> Request -> Wait* ->
       Done -> CheckReady]. The aux advances [Waiting1 -> Waiting2] exactly once
       (on the [Done -> CheckReady] [consume]), and the endpoint is the **first**
       cycle where the aux is [Waiting2] (the [Haux_pre] premise: the aux is
       [Waiting1] at every earlier cycle). Aligning [alloc_traj] with [PA.PQ]
       (via [alloc_traj_from_checkready]) and applying [PA.pprogress] pins the
       first [Done] cycle [c_done]; the OOM guard + [corr_alloc] + [stable_alloc]
       force the response at [c_done] to be [AOk a1'], so the aux is
       [Waiting2 (a1', 1)] at [c_done + 1], which is the first [Waiting2] cycle;
       hence [n = c_done + 2], the final allocator is the [None]-step after
       [iter f c_done A0], and the response is first observable at
       [iter f (c_done - 1) A0]. *)
   Lemma traj_alloc_shape (ast0 : Ctrl.PA.state) (A0 : Alloc.t) (n : nat) (a1 : nat) :
     fst (fst ast0) = Ctrl.PA.CheckReady ->
     pa_aux ast0 = Waiting1 1 ->
     Alloc.in_flight_alloc A0 = false ->
     Alloc.in_flight_free A0 = false ->
     (forall k, k < n -> pa_aux (fst (alloc_traj ast0 A0 k)) = Waiting1 1) ->
     pa_aux (fst (alloc_traj ast0 A0 n)) = Waiting2 (a1, 1) ->
     fst (fst (fst (alloc_traj ast0 A0 n))) = Ctrl.PA.CheckReady ->
     snd (Alloc.alloc A0 1) <> Allocator.AOom ->
     exists m, n = m + 2
       /\ snd (alloc_traj ast0 A0 n) = Alloc.step (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) m A0) None None
       /\ Alloc.alloc_out (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) (m - 1) A0) (Some 1) None <> None
       /\ (forall j, j < m - 1 -> Alloc.alloc_out (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) j A0) (Some 1) None = None).
   Proof.
     set (f := fun s' : Alloc.t => Alloc.step s' (Some 1) None).
     intros Hph0 Haux0 Hqa Hqf Haux_pre Hauxn Hphn Hoomb.
     destruct ast0 as [[ph aux] snap].
     cbn in Hph0. cbn in Haux0.
     destruct n as [| n'].
     - (* n = 0: the aux at cycle 0 is the entry aux = Waiting1 1, not Waiting2. *)
       cbn in Hauxn.
       rewrite Haux0 in Hauxn.
       cbn in Hauxn.
       inversion Hauxn.
     - (* n = S n'. Bridge alloc_traj to PQ and apply pprogress. *)
       assert (Hreq : Ctrl.PA.Rq.req (Waiting1 1) = Some 1). { cbn. reflexivity. }
       assert (Hidle : Ctrl.PA.Rp.in_flight A0 = false).
       { change (Ctrl.PA.Rp.in_flight A0) with (Alloc.in_flight_alloc A0). exact Hqa. }
       assert (Hstep_idle : Ctrl.PA.Rp.step A0 None = A0).
       { change (Ctrl.PA.Rp.step A0 None) with (Alloc.step A0 None None).
         apply (Alloc.idle_preserves_alloc_state A0).
         * exact Hqa.
         * exact Hqf. }
       assert (Hbridge : alloc_traj (ph, aux, snap) A0 (S n')
                  = Ctrl.PA.PQ (Waiting1 1) snap A0 n').
       { rewrite Hph0. rewrite Haux0.
         transitivity (Ctrl.PA.PQ (Waiting1 1) snap (Ctrl.PA.Rp.step A0 None) n').
         - apply (alloc_traj_from_checkready 1 snap A0 n' Hreq Hidle).
         - f_equal. exact Hstep_idle. }
       assert (Hauxn_pq : pa_aux (fst (Ctrl.PA.PQ (Waiting1 1) snap A0 n')) = Waiting2 (a1, 1)).
       { rewrite Hbridge in Hauxn. exact Hauxn. }
       assert (Hphn_pq : fst (fst (fst (Ctrl.PA.PQ (Waiting1 1) snap A0 n'))) = Ctrl.PA.CheckReady).
       { rewrite Hbridge in Hphn. exact Hphn. }
       assert (Haux_pre_pq : forall k', k' < n' ->
                pa_aux (fst (Ctrl.PA.PQ (Waiting1 1) snap A0 k')) = Waiting1 1).
       { intros k' Hk'lt.
         assert (Hk'S : S k' < S n'). { lia. }
         specialize (Haux_pre (S k') Hk'S).
         assert (Hbr_k' : alloc_traj (ph, aux, snap) A0 (S k')
                    = Ctrl.PA.PQ (Waiting1 1) snap A0 k').
         { rewrite Hph0. rewrite Haux0.
           transitivity (Ctrl.PA.PQ (Waiting1 1) snap (Ctrl.PA.Rp.step A0 None) k').
           - apply (alloc_traj_from_checkready 1 snap A0 k' Hreq Hidle).
           - f_equal. exact Hstep_idle. }
         rewrite Hbr_k' in Haux_pre.
         cbn in Haux_pre.
         exact Haux_pre. }
       pose proof (Ctrl.PA.pprogress (Waiting1 1) snap A0 1 Hreq Hidle) as Hpp.
       destruct Hpp as [c_done [Hcb [Hdone [Hcpos [Hconn [Hph_c' Hfirst]]]]]].
       assert (Haux_cdone : pa_aux (fst (Ctrl.PA.PQ (Waiting1 1) snap A0 c_done)) = Waiting1 1).
       { apply (pa_pq_no_done_before_impl_initial_aux (Waiting1 1) snap A0 c_done).
         intros c'' Hc''lt.
         apply Hfirst. exact Hc''lt. }
       (* Before the first Done, the phase is always handshake (Request/Wait). *)
       assert (Hhs_before : forall j, j < c_done ->
                Ctrl.PA.is_handshake_at (Waiting1 1) snap A0 j).
       { intros j Hjlt.
         induction j as [| j' IH].
         - unfold Ctrl.PA.is_handshake_at.
           cbn. repeat (rewrite let_pair_eq). cbn.
           exact I.
         - assert (Hj'lt : j' < c_done). { lia. }
           assert (HIH : Ctrl.PA.is_handshake_at (Waiting1 1) snap A0 j').
           { apply IH. exact Hj'lt. }
           unfold Ctrl.PA.is_handshake_at in HIH.
           change (match fst (fst (fst (Ctrl.PA.PQ (Waiting1 1) snap A0 j'))) with
                  | Ctrl.PA.Request => True
                  | Ctrl.PA.Wait => True
                  | _ => False end) in HIH.
           unfold Ctrl.PA.is_handshake_at.
           change (match fst (fst (fst (Ctrl.PA.PQ (Waiting1 1) snap A0 (S j')))) with
                  | Ctrl.PA.Request => True
                  | Ctrl.PA.Wait => True
                  | _ => False end).
           change (match fst (fst (fst (let (st_prev, resp_prev) := Ctrl.PA.PQ (Waiting1 1) snap A0 j' in
                                        let (st, resp_in) := Ctrl.PA.pstep st_prev resp_prev in
                                        (st, Ctrl.PA.Rp.step resp_prev resp_in)))) with
                  | Ctrl.PA.Request => True
                  | Ctrl.PA.Wait => True
                  | _ => False end).
           cbn.
           repeat (rewrite let_pair_eq).
           cbn.
           destruct (Ctrl.PA.PQ (Waiting1 1) snap A0 j') as [st_j' live_j'] eqn:Hdestr_hs.
           destruct st_j' as [[ph_j' aux_j'] snap_j'].
           cbn in HIH.
           destruct ph_j'.
           + exfalso. cbn in HIH. inversion HIH.
           + cbn. repeat (rewrite let_pair_eq). cbn.
             destruct (Ctrl.PA.Rp.out live_j' (Ctrl.PA.Rq.req aux_j')) as [resp | ] eqn:Hout_j'.
             * exfalso.
               assert (Hdone_j1 : Ctrl.PA.is_done_at (Waiting1 1) snap A0 (S j')).
               { unfold Ctrl.PA.is_done_at.
                 change (match fst (let (st_prev, resp_prev) := Ctrl.PA.PQ (Waiting1 1) snap A0 j' in
                                    let (st, resp_in) := Ctrl.PA.pstep st_prev resp_prev in
                                    (st, Ctrl.PA.Rp.step resp_prev resp_in)) with
                         | (Ctrl.PA.Done, _, _) => True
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
               assert (Hdone_j1 : Ctrl.PA.is_done_at (Waiting1 1) snap A0 (S j')).
               { unfold Ctrl.PA.is_done_at.
                 change (match fst (let (st_prev, resp_prev) := Ctrl.PA.PQ (Waiting1 1) snap A0 j' in
                                    let (st, resp_in) := Ctrl.PA.pstep st_prev resp_prev in
                                    (st, Ctrl.PA.Rp.step resp_prev resp_in)) with
                         | (Ctrl.PA.Done, _, _) => True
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
             assert (Hdone_j' : Ctrl.PA.is_done_at (Waiting1 1) snap A0 j').
             { unfold Ctrl.PA.is_done_at.
               rewrite Hdestr_hs. cbn. exact I. }
             apply (Hfirst j'). lia.
             exact Hdone_j'. }
       (* Before the first Done, the PQ allocator threads by f. *)
       assert (Halloc_before : forall j, j < c_done ->
                snd (Ctrl.PA.PQ (Waiting1 1) snap A0 j) = iter f j A0).
       { intros j Hjlt.
         induction j as [| j' IH].
         - cbn. reflexivity.
         - assert (Hj'lt : j' < c_done). { lia. }
           assert (HIH : snd (Ctrl.PA.PQ (Waiting1 1) snap A0 j') = iter f j' A0).
           { apply IH. exact Hj'lt. }
           rewrite (PA_PQ_S (Waiting1 1) snap A0 j').
           cbn.
           repeat (rewrite let_pair_eq).
           cbn.
           (* The phase at j' is handshake (Hhs_before) and the aux is
              [Waiting1 1], so the resp_in of the pstep at j' is [Some 1].
              Stated in terms of [PQ j'] so it rewrites the main goal. *)
           assert (Hresp : snd (Ctrl.PA.pstep (fst (Ctrl.PA.PQ (Waiting1 1) snap A0 j'))
                                      (snd (Ctrl.PA.PQ (Waiting1 1) snap A0 j')))
                     = Some 1).
           { destruct (Ctrl.PA.PQ (Waiting1 1) snap A0 j') as [st_j' live_j'] eqn:Hdestr.
             destruct st_j' as [ph_aux snap_j'].
             destruct ph_aux as [ph_j' aux_j'].
             (* The phase at j' is handshake (Request or Wait). *)
             assert (Hph_hs : ph_j' = Ctrl.PA.Request \/ ph_j' = Ctrl.PA.Wait).
             { assert (HHs : Ctrl.PA.is_handshake_at (Waiting1 1) snap A0 j').
               { apply (Hhs_before j'). exact Hj'lt. }
               unfold Ctrl.PA.is_handshake_at in HHs.
               change (match fst (fst (fst (Ctrl.PA.PQ (Waiting1 1) snap A0 j'))) with
                      | Ctrl.PA.Request => True
                      | Ctrl.PA.Wait => True
                      | _ => False end) in HHs.
               rewrite Hdestr in HHs.
               cbn in HHs.
               destruct ph_j'.
               + exfalso. cbn in HHs. inversion HHs.
               + left. reflexivity.
               + right. reflexivity.
               + exfalso. cbn in HHs. inversion HHs. }
             (* The aux at j' is [Waiting1 1] (no Done before j'). *)
             assert (Haux : aux_j' = Waiting1 1).
             { assert (Haux_pq : snd (fst (fst (Ctrl.PA.PQ (Waiting1 1) snap A0 j'))) = Waiting1 1).
               { apply (pa_pq_no_done_before_impl_initial_aux (Waiting1 1) snap A0 j').
                 intros c'' Hc''lt. apply Hfirst. lia. }
               assert (Haux_proj : snd (fst (fst (Ctrl.PA.PQ (Waiting1 1) snap A0 j'))) = aux_j').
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
           assert (iter_comm_local : forall (A : Type) (g : A -> A) (k : nat) (a : A),
                    iter g k (g a) = g (iter g k a)).
           { intros A g k a. revert a. induction k; intros a; cbn; auto. }
           rewrite (iter_comm_local _ f j' A0).
           reflexivity. }
       (* The PQ allocator at c_done = iter f c_done A0 (handshake step). *)
        assert (Halloc_cd : snd (Ctrl.PA.PQ (Waiting1 1) snap A0 c_done) = iter f c_done A0).
        { assert (Hcd_S : c_done = S (c_done - 1)). { lia. }
          rewrite Hcd_S.
          rewrite (PA_PQ_S (Waiting1 1) snap A0 (c_done - 1)).
          cbn.
          repeat (rewrite let_pair_eq).
          cbn.
          (* The resp_in at (c_done - 1) is [Some 1] (handshake + aux [Waiting1 1]).
             Stated in terms of [PQ (c_done - 1)] so it rewrites the main goal. *)
          assert (Hresp : snd (Ctrl.PA.pstep (fst (Ctrl.PA.PQ (Waiting1 1) snap A0 (c_done - 1)))
                                     (snd (Ctrl.PA.PQ (Waiting1 1) snap A0 (c_done - 1))))
                     = Some 1).
          { destruct (Ctrl.PA.PQ (Waiting1 1) snap A0 (c_done - 1)) as [st_c' live_c'] eqn:Hdestr.
            destruct st_c' as [ph_aux snap_c'].
            destruct ph_aux as [ph_c' aux_c'].
            (* The phase at (c_done - 1) is handshake (Request or Wait). *)
            assert (Hph_hs : ph_c' = Ctrl.PA.Request \/ ph_c' = Ctrl.PA.Wait).
            { assert (HHs : Ctrl.PA.is_handshake_at (Waiting1 1) snap A0 (c_done - 1)).
              { exact Hph_c'. }
              unfold Ctrl.PA.is_handshake_at in HHs.
              change (match fst (fst (fst (Ctrl.PA.PQ (Waiting1 1) snap A0 (c_done - 1)))) with
                     | Ctrl.PA.Request => True
                     | Ctrl.PA.Wait => True
                     | _ => False end) in HHs.
              rewrite Hdestr in HHs.
              cbn in HHs.
              destruct ph_c'.
              + exfalso. cbn in HHs. inversion HHs.
              + left. reflexivity.
              + right. reflexivity.
              + exfalso. cbn in HHs. inversion HHs. }
            (* The aux at (c_done - 1) is [Waiting1 1] (no Done before c_done). *)
            assert (Haux : aux_c' = Waiting1 1).
            { assert (Haux_pq : snd (fst (fst (Ctrl.PA.PQ (Waiting1 1) snap A0 (c_done - 1)))) = Waiting1 1).
              { apply (pa_pq_no_done_before_impl_initial_aux (Waiting1 1) snap A0 (c_done - 1)).
                intros c'' Hc''lt. apply Hfirst. lia. }
              assert (Haux_proj : snd (fst (fst (Ctrl.PA.PQ (Waiting1 1) snap A0 (c_done - 1)))) = aux_c').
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
          assert (Halloc_c' : snd (Ctrl.PA.PQ (Waiting1 1) snap A0 (c_done - 1)) = iter f (c_done - 1) A0).
          { apply Halloc_before. lia. }
          rewrite Hresp.
          rewrite Halloc_c'.
          unfold Ctrl.PA.Rp.step.
          assert (iter_comm_local : forall (A : Type) (g : A -> A) (k : nat) (a : A),
                   iter g k (g a) = g (iter g k a)).
          { intros A g k a. revert a. induction k; intros a; cbn; auto. }
          rewrite (iter_comm_local _ f (c_done - 1) A0).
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
           unfold Ctrl.PA.is_done_at in Hdone.
           assert (Hcd_S : c_done = S (c_done - 1)). { lia. }
           rewrite Hcd_S in Hdone.
           cbn in Hdone.
           cbn in Hdone.
           destruct (Ctrl.PA.PQ (Waiting1 1) snap A0 (c_done - 1)) as [st_c' live_c'] eqn:Hdestr2.
           destruct st_c' as [[ph_c' aux_c'] snap_c'].
           cbn in Hdone.
           cbn in Hdone.
           unfold Ctrl.PA.pstep in Hdone.
           cbn in Hdone.
           cbn in Hdone.
           (* The phase at (c_done - 1) is handshake (Request or Wait). *)
           assert (Hph_hs : ph_c' = Ctrl.PA.Request \/ ph_c' = Ctrl.PA.Wait).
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
               assert (Haux_c' : aux_c' = Waiting1 1).
               { assert (Haux_pq : snd (fst (fst (Ctrl.PA.PQ (Waiting1 1) snap A0 (c_done - 1)))) = Waiting1 1).
                 { apply (pa_pq_no_done_before_impl_initial_aux (Waiting1 1) snap A0 (c_done - 1)).
                   intros c'' Hc''lt. apply Hfirst. lia. }
                 assert (Haux_proj : snd (fst (fst (Ctrl.PA.PQ (Waiting1 1) snap A0 (c_done - 1)))) = aux_c').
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
               assert (Haux_c' : aux_c' = Waiting1 1).
               { assert (Haux_pq : snd (fst (fst (Ctrl.PA.PQ (Waiting1 1) snap A0 (c_done - 1)))) = Waiting1 1).
                 { apply (pa_pq_no_done_before_impl_initial_aux (Waiting1 1) snap A0 (c_done - 1)).
                   intros c'' Hc''lt. apply Hfirst. lia. }
                 assert (Haux_proj : snd (fst (fst (Ctrl.PA.PQ (Waiting1 1) snap A0 (c_done - 1)))) = aux_c').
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
         (* The aux at c_done + 1 is Waiting2 (a1', 1) (the consume at c_done). *)
         assert (Haux_cd1 : pa_aux (fst (Ctrl.PA.PQ (Waiting1 1) snap A0 (S c_done))) = Waiting2 (a1', 1)).
          { rewrite (PA_PQ_S (Waiting1 1) snap A0 c_done).
            cbn.
            repeat (rewrite let_pair_eq).
            cbn.
            destruct (Ctrl.PA.PQ (Waiting1 1) snap A0 c_done) as [st_cd live_cd] eqn:Hdestr3.
            destruct st_cd as [[ph_cd aux_cd] snap_cd].
            (* The phase at c_done is Done (Hdone). *)
            assert (Hph_cd_done : ph_cd = Ctrl.PA.Done).
            { unfold Ctrl.PA.is_done_at in Hdone.
              change (match fst (Ctrl.PA.PQ (Waiting1 1) snap A0 c_done) with
                     | (Ctrl.PA.Done, _, _) => True
                     | _ => False end) in Hdone.
              rewrite Hdestr3 in Hdone.
              cbn in Hdone.
              destruct ph_cd.
              + exfalso. cbn in Hdone. inversion Hdone.
              + exfalso. cbn in Hdone. inversion Hdone.
              + exfalso. cbn in Hdone. inversion Hdone.
              + reflexivity. }
            (* The aux at c_done is Waiting1 1 (Haux_cdone). *)
            assert (Haux_cd : aux_cd = Waiting1 1).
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
                  pa_aux (fst (Ctrl.PA.PQ (Waiting1 1) snap A0 k2)) = Waiting1 1).
         { intros k2 Hk2lt.
           apply (pa_pq_no_done_before_impl_initial_aux (Waiting1 1) snap A0 k2).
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
               assert (Hauxn_w1 : pa_aux (fst (Ctrl.PA.PQ (Waiting1 1) snap A0 n')) = Waiting1 1).
               { apply Haux_pre_cd1. lia. }
               rewrite Hauxn_w1 in Hauxn_pq.
               cbn in Hauxn_pq.
               inversion Hauxn_pq. }
           assert (Hn'_le : n' <= S c_done).
           { destruct (classic (n' <= S c_done)) as [Hle | Hgt].
             - exact Hle.
             - exfalso.
               assert (Haux_cd1_w1 : pa_aux (fst (Ctrl.PA.PQ (Waiting1 1) snap A0 (S c_done))) = Waiting1 1).
               { apply (Haux_pre_pq (S c_done)). lia. }
               rewrite Haux_cd1_w1 in Haux_cd1.
               cbn in Haux_cd1.
               inversion Haux_cd1. }
           lia. }
         (* Set m = c_done. Extract the 4 conjuncts. *)
         exists c_done.
         split.
         rewrite Hn'_eq. lia.
         split.
         (* snd (alloc_traj ast0 A0 n) = Alloc.step (iter f c_done A0) None None. *)
           rewrite Hbridge.
           rewrite Hn'_eq.
           rewrite (PA_PQ_S (Waiting1 1) snap A0 c_done).
           cbn.
           repeat (rewrite let_pair_eq).
           cbn.
           rewrite Halloc_cd.
           (* The state at [c_done] is in the [Done] phase ([Hdone]); the [Done]
              branch of [pstep] returns [None] as resp_in. *)
           assert (Hresp_none : snd (Ctrl.PA.pstep (fst (Ctrl.PA.PQ (Waiting1 1) snap A0 c_done)) (iter f c_done A0)) = None).
           { unfold Ctrl.PA.pstep.
             destruct (Ctrl.PA.PQ (Waiting1 1) snap A0 c_done) as [st_cd live_cd] eqn:Hdestr4.
             destruct st_cd as [[ph_cd aux_cd] snap_cd].
             unfold Ctrl.PA.is_done_at in Hdone.
             change (match fst (Ctrl.PA.PQ (Waiting1 1) snap A0 c_done) with
                    | (Ctrl.PA.Done, _, _) => True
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
         (* alloc_out (iter f (c_done - 1) A0) (Some 1) None <> None. *)
           exact Hresp_c1_some.
         (* forall j < c_done - 1, alloc_out (iter f j A0) (Some 1) None = None. *)
           intros j Hjlt.
           assert (Hsj_lt : S j < c_done). { lia. }
           assert (Hno_done : ~ Ctrl.PA.is_done_at (Waiting1 1) snap A0 (S j)).
           { apply Hfirst. exact Hsj_lt. }
           assert (Hhs_j : Ctrl.PA.is_handshake_at (Waiting1 1) snap A0 j).
           { apply Hhs_before. lia. }
           assert (Halloc_j : snd (Ctrl.PA.PQ (Waiting1 1) snap A0 j) = iter f j A0).
           { apply Halloc_before. lia. }
           destruct (Alloc.alloc_out (iter f j A0) (Some 1) None) as [r | ] eqn:Hresp.
           * (* Response at cycle j => Done phase at cycle S j: contradicts Hno_done. *)
             exfalso.
             apply Hno_done.
             assert (Hdone_Sj : Ctrl.PA.is_done_at (Waiting1 1) snap A0 (S j)).
             {
               unfold Ctrl.PA.is_done_at.
               change (match fst (let (st_prev, resp_prev) := Ctrl.PA.PQ (Waiting1 1) snap A0 j in
                                    let (st, resp_in) := Ctrl.PA.pstep st_prev resp_prev in
                                    (st, Ctrl.PA.Rp.step resp_prev resp_in)) with
                       | (Ctrl.PA.Done, _, _) => True
                       | _ => False end).
               destruct (Ctrl.PA.PQ (Waiting1 1) snap A0 j) as [st_j live_j] eqn:Hdestr_j.
               cbn.
               repeat (rewrite let_pair_eq).
               cbn.
               destruct st_j as [[ph_j aux_j] snap_j].
               cbn in Halloc_j.
               assert (Hjn' : j < n'). { lia. }
               assert (Haux_j : aux_j = Waiting1 1).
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
                 assert (Hreq_j : Ctrl.PA.Rq.req aux_j = Some 1).
                 { rewrite Haux_j. cbn. reflexivity. }
                 rewrite Hreq_j.
                 unfold Ctrl.PA.Rp.out.
                 rewrite Halloc_j.
                 rewrite Hresp.
                 cbn.
                 exact I.
               + (* Wait: same. *)
                 cbn.
                 assert (Hreq_j : Ctrl.PA.Rq.req aux_j = Some 1).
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

   (** [alloc1_endpoint_alloc_state]: the **Alloc1-endpoint crux**. At the
       [CtlAlloc2] **entry** (the controller has just advanced from [CtlAlloc1]
       to [CtlAlloc2]; the [k < n] premise pins [n] to that first [CtlAlloc2]
       cycle), the composite machine's allocator equals the pure-core
       first-allocation result state [fst (Alloc.alloc (cu_alloc s) 1)].
       **Why it holds.** The unified bridge [alloc_bridge_alloc12] pins the
       composite allocator after [n] [step]s to [snd (alloc_traj ast0 A0 n)].
       The [k < n] premise (the controller is in [CtlAlloc1] for every earlier
       cycle) forces the aux to be [Waiting1 1] at every earlier cycle (the
       controller leaves [CtlAlloc1] exactly when the aux passes [Waiting1]),
       which is the [Haux_pre] premise of [traj_alloc_shape]. That lemma
       translates the [alloc_traj] endpoint into the held-request [f]-trajectory:
       [snd (alloc_traj ast0 A0 n) = Alloc.step (iter f m A0) None None] with
       the response first observable at [iter f (m-1) A0]. The response is not
       observable at the quiescent entry [A0] ([quiescent_no_response]), so
       [m >= 2] and the in-flight window is open at [m-1]
       ([in_flight_open_until_handling]) and clears on the step to [m] (3rd
       conjunct of [in_flight_alloc_consistent]). [corr_alloc] pins the
       handling state to [A1 = fst (Alloc.alloc A0 1)] at the handling cycle
       [k]; [k] is not [m-1] (the window is open there, but the result state
       [A1] is quiescent, [alloc_result_quiescent]), so [k >= m] and
       [alloc_state_stable_after_handling] (G2) gives [iter f m A0 = A1]; the
       state at [m] is quiescent, so the final [None]-step collapses via
       [idle_preserves_alloc_state] (G1). *)
   Lemma alloc1_endpoint_alloc_state (s : t) (n : nat) (a1 : nat)
       (ast0' : Ctrl.PA.state) :
     well_configured s ->
     Ctrl.cu_ctl s = CtlAlloc1 ->
     Ctrl.cu_proto s = Ctrl.PLAlloc (Ctrl.init_alloc_proto s) ->
     (forall k, k <= n -> Ctrl.cu_ctl (iter step k s) = CtlAlloc1 \/
                         Ctrl.cu_ctl (iter step k s) = CtlAlloc2) ->
     (forall k, k < n -> Ctrl.cu_ctl (iter step k s) = CtlAlloc1) ->
     Ctrl.cu_ctl (iter step n s) = CtlAlloc2 ->
     Ctrl.cu_proto (iter step n s) = Ctrl.PLAlloc ast0' ->
     pa_aux ast0' = Waiting2 (a1, 1) ->
     fst (fst ast0') = Ctrl.PA.CheckReady ->
     Ctrl.cu_alloc (iter step n s) = fst (Alloc.alloc (Ctrl.cu_alloc s) 1).
   Proof.
     set (A0 := Ctrl.cu_alloc s).
     set (A1 := fst (Alloc.alloc A0 1)).
     set (f := fun s' : Alloc.t => Alloc.step s' (Some 1) None).
     set (ast0 := Ctrl.init_alloc_proto s).
     intros Hwc Hctl Hproto Hrange Hentry Hctl_n Hproto_n Hauxn Hphn.
     unfold well_configured in Hwc.
     cbn in Hwc.
     rewrite Hctl in Hwc.
     cbn in Hwc.
     destruct Hwc as [Hidle [Hidle2 [Hidle_free [Hsz [Hbusy [Hpd [Ha1ok [Ha2ok [Hred [Hpf1 [Hpf2 _]]]]]]]]]]].
     (* ast0 = (CheckReady, Waiting1 1, A0). *)
     assert (Hast0 : ast0 = (Ctrl.PA.CheckReady, Waiting1 1, A0)).
     { unfold ast0, Ctrl.init_alloc_proto. cbn. rewrite Hsz. reflexivity. }
     (* The unified bridge pins the endpoint proto + allocator to the alloc_traj. *)
     pose proof (alloc_bridge_alloc12 s ast0 n Hctl Hproto Hrange) as Hbridge.
     repeat (rewrite let_pair_eq in Hbridge).
     destruct Hbridge as [Hproto_n' Halloc_n].
     change (Ctrl.cu_alloc s) with A0 in Hproto_n'.
     change (Ctrl.cu_alloc s) with A0 in Halloc_n.
     (* Derive the alloc_traj endpoint joint state = ast0'. *)
     assert (Hast_n : fst (alloc_traj ast0 A0 n) = ast0').
     {
       assert (Heq : Ctrl.PLAlloc (fst (alloc_traj ast0 A0 n)) = Ctrl.PLAlloc ast0').
       { rewrite <- Hproto_n'. exact Hproto_n. }
       injection Heq as Hx.
       exact Hx.
     }
     assert (Hauxn_traj : pa_aux (fst (alloc_traj ast0 A0 n)) = Waiting2 (a1, 1)).
     { rewrite Hast_n. exact Hauxn. }
     assert (Hphn_traj : fst (fst (fst (alloc_traj ast0 A0 n))) = Ctrl.PA.CheckReady).
     { rewrite Hast_n. exact Hphn. }
     (* Premise #5: the aux is Waiting1 1 for every cycle k < n. The controller
          is in CtlAlloc1 for every k < n (Hentry), and the controller leaves
          CtlAlloc1 exactly when the aux passes Waiting1, so the aux is Waiting1
          1 at every k < n. *)
     assert (Haux_pre : forall k, k < n ->
               pa_aux (fst (alloc_traj ast0 A0 k)) = Waiting1 1).
     {
       intros k Hklt.
       induction k as [| k' IH].
       - (* k = 0: alloc_traj ast0 A0 0 = (ast0, A0); the aux is the entry aux. *)
         rewrite Hast0.
         cbn.
         reflexivity.
       - (* k = S k', S k' < n: the controller is in CtlAlloc1 at S k' (Hentry),
            so it did not advance out of CtlAlloc1 on the step k' -> S k'; the
            advancement is gated on ctl_alloc1_done (the aux passing Waiting1),
            so the aux's progress at S k' is < 1, i.e. the aux is Waiting1; the
            size is 1 (pa_aux_always_one), so Waiting1 1. *)
         assert (Hk'lt : k' < n). { lia. }
         assert (Hctl_k' : Ctrl.cu_ctl (iter step k' s) = CtlAlloc1).
         { exact (Hentry k' Hk'lt). }
         (* The bridge at k': pins the proto + alloc at k' to the alloc_traj. *)
         assert (Hrange_k' : forall k, k <= k' ->
                    Ctrl.cu_ctl (iter step k s) = CtlAlloc1 \/
                    Ctrl.cu_ctl (iter step k s) = CtlAlloc2).
         { intros k Hk.
           assert (Hklt' : k < n). { lia. }
           left.
           exact (Hentry k Hklt'). }
         pose proof (alloc_bridge_alloc12 s ast0 k' Hctl Hproto Hrange_k')
           as Hbridge_k'.
         repeat (rewrite let_pair_eq in Hbridge_k').
         destruct Hbridge_k' as [Hproto_k' Halloc_k'].
         change (Ctrl.cu_alloc s) with A0 in Hproto_k'.
         change (Ctrl.cu_alloc s) with A0 in Halloc_k'.
         (* cu_drive preserves the controller phase. *)
         assert (Hph : Ctrl.cu_ctl (Ctrl.cu_drive (iter step k' s)) = CtlAlloc1).
         { unfold Ctrl.cu_drive.
           cbn.
           rewrite Hctl_k'.
           rewrite Hproto_k'.
           cbn.
           repeat (rewrite let_pair_eq).
           cbn.
           reflexivity. }
         (* The controller at S k' = ctl_next_phase (cu_drive (iter step k' s));
            it is CtlAlloc1 (Hentry), so ctl_alloc1_done (driven) = false. *)
         assert (Hctl_Sk' : Ctrl.cu_ctl (iter step (S k') s) = CtlAlloc1).
         { exact (Hentry (S k') Hklt). }
         cbn in Hctl_Sk'.
         (* iter step k' (step s) = step (iter step k' s) (by iter_comm). *)
         assert (iter_comm_local : forall (A : Type) (g : A -> A) (k2 : nat) (a : A),
                  iter g k2 (g a) = g (iter g k2 a)).
         { intros A g k2 a. revert a. induction k2; intros a; cbn; auto. }
         rewrite (iter_comm_local _ step k' s) in Hctl_Sk'.
         rewrite (step_ctl (iter step k' s)) in Hctl_Sk'.
         unfold Ctrl.ctl_next_phase in Hctl_Sk'.
         rewrite Hph in Hctl_Sk'.
         destruct (Ctrl.ctl_alloc1_done (Ctrl.cu_drive (iter step k' s))) eqn:Hdone.
         + (* done = true: contradicts Hctl_Sk' (the controller would be
              CtlAlloc2, not CtlAlloc1). *)
           exfalso.
           cbn in Hctl_Sk'.
           inversion Hctl_Sk'.
         + (* done = false: the aux's progress at S k' is < 1. *)
           (* The driven proto = PLAlloc (fst (alloc_traj ast0 A0 (S k'))). *)
           assert (Hpr : Ctrl.cu_proto (Ctrl.cu_drive (iter step k' s)) =
                      Ctrl.PLAlloc (fst (alloc_traj ast0 A0 (S k')))).
           { unfold Ctrl.cu_drive.
             cbn.
             rewrite Hctl_k'.
             rewrite Hproto_k'.
             cbn.
             rewrite Halloc_k'.
             cbn.
             repeat (rewrite let_pair_eq).
             cbn.
             reflexivity. }
           unfold Ctrl.ctl_alloc1_done, Ctrl.alloc_aux in Hdone.
           rewrite Hpr in Hdone.
           cbn in Hdone.
           (* Pose the size fact and reduce Hsize to the let form BEFORE
              destructing, so the destructs' substitutions reach its match
              scrutinee (Hdone was already reduced to the let form above). *)
           assert (Haux0_entry : pa_aux ast0 = Waiting1 1).
           { rewrite Hast0. cbn. reflexivity. }
           pose proof (pa_aux_always_one ast0 A0 (S k') Haux0_entry (S k')
                      (le_n (S k'))) as Hsize.
           cbn in Hsize.
           (* Reduce the goal to the let form, then destruct the let-bound
              terms so the projections expose the aux variable. *)
           cbn.
           destruct (alloc_traj ast0 A0 k') as [ast alloc].
           cbn.
           destruct (Ctrl.PA.pstep ast alloc) as [st resp_in].
           cbn.
           destruct st as [[ph aux] alloc0].
           cbn.
           cbn in Hdone.
           cbn in Hsize.
           (* Destruct the aux: Hdone (progress < 1) excludes Waiting2 and
              Ready; the size fact pins the Waiting1 size to 1. *)
           destruct aux as [sz | [b1 sz] | [b1 sz]].
           * (* aux = Waiting1 sz: the size is 1, so sz = 1. *)
             simpl in Hsize.
             rewrite Hsize.
             reflexivity.
           * (* aux = Waiting2: Hdone becomes true = false. *)
             cbn in Hdone.
             discriminate Hdone.
           * (* aux = Ready: Hdone becomes true = false. *)
             cbn in Hdone.
             discriminate Hdone.
     }
     (* Apply traj_alloc_shape. *)
     assert (Hph0 : fst (fst ast0) = Ctrl.PA.CheckReady).
     { rewrite Hast0. cbn. reflexivity. }
     assert (Haux0 : pa_aux ast0 = Waiting1 1).
     { rewrite Hast0. cbn. reflexivity. }
     pose proof (traj_alloc_shape ast0 A0 n a1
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
       assert (iter_S_local : forall (A : Type) (g : A -> A) (n : nat) (a : A),
                iter g (S n) a = iter g n (g a)).
       { intros. reflexivity. }
       assert (iter_comm_local : forall (A : Type) (g : A -> A) (k2 : nat) (a : A),
                iter g k2 (g a) = g (iter g k2 a)).
       { intros A g k2 a. revert a. induction k2; intros a; cbn; auto. }
       rewrite (iter_S_local Alloc.t
                  (fun s' : Alloc.t => Alloc.step s' (Some 1) None) (m - 1) A0).
       rewrite (iter_comm_local Alloc.t
                  (fun s' : Alloc.t => Alloc.step s' (Some 1) None) (m - 1) A0).
       reflexivity.
     }
     (* The window is open at m-1 (the first observable cycle, m-1 >= 1). *)
     assert (Hinflight_m1 : Alloc.in_flight_alloc
              (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) (m - 1) A0)
              = true).
     {
       exact (in_flight_open_until_handling A0 m Hidle Hm2 Hresp Hfirst).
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
         assert (iter_comm_local : forall (A : Type) (g : A -> A) (k2 : nat) (a : A),
                  iter g k2 (g a) = g (iter g k2 a)).
         { intros A g k2 a. revert a. induction k2; intros a; cbn; auto. }
         rewrite (iter_comm_local Alloc.t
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
         assert (iter_comm_local : forall (A : Type) (g : A -> A) (k2 : nat) (a : A),
                  iter g k2 (g a) = g (iter g k2 a)).
         { intros A g k2 a. revert a. induction k2; intros a; cbn; auto. }
         rewrite (iter_comm_local Alloc.t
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

   (** [alloc2_entry_oom_guard]: after the controller reaches [CtlAlloc2] (the
       [k < n] premise pins [n] to that first [CtlAlloc2] cycle), the OOM guard
       [snd (Alloc.alloc (cu_alloc s') 1) <> AOom] holds at the CtlAlloc2 entry
       state [s' = iter step n s]. This is the carry-through obligation for the
       [well_configured] CtlAlloc2 OOM-guard conjunct.
       **Why it holds.** The crux [alloc1_endpoint_alloc_state] pins the
       CtlAlloc2 entry allocator to [A1 = fst (Alloc.alloc (cu_alloc s) 1)];
       the [Ha2ok] conjunct of [well_configured] (at the CtlAlloc1 entry) is
       exactly [snd (Alloc.alloc A1 1) <> AOom]. *)
   Lemma alloc2_entry_oom_guard (s : t) (n : nat) (ast0' : Ctrl.PA.state) (a1 : nat) :
     well_configured s ->
     Ctrl.cu_ctl s = CtlAlloc1 ->
     Ctrl.cu_proto s = Ctrl.PLAlloc (Ctrl.init_alloc_proto s) ->
     (forall k, k <= n -> Ctrl.cu_ctl (iter step k s) = CtlAlloc1 \/
                         Ctrl.cu_ctl (iter step k s) = CtlAlloc2) ->
     (forall k, k < n -> Ctrl.cu_ctl (iter step k s) = CtlAlloc1) ->
     Ctrl.cu_ctl (iter step n s) = CtlAlloc2 ->
     Ctrl.cu_proto (iter step n s) = Ctrl.PLAlloc ast0' ->
     pa_aux ast0' = Waiting2 (a1, 1) ->
     fst (fst ast0') = Ctrl.PA.CheckReady ->
     snd (Alloc.alloc (Ctrl.cu_alloc (iter step n s)) 1) <> Allocator.AOom.
   Proof.
     intros Hwc Hctl Hproto Hrange Hentry Hctl2 Hproto2 Haux Hphase.
     set (A0 := Ctrl.cu_alloc s).
     set (A1 := fst (Alloc.alloc A0 1)).
     (* Save a copy of well_configured for the crux (destruct consumes Hwc). *)
     assert (Hwc_copy : well_configured s). { exact Hwc. }
     (* Destruct well_configured (CtlAlloc1) to get Ha2ok. *)
     unfold well_configured in Hwc.
     cbn in Hwc.
     rewrite Hctl in Hwc.
     cbn in Hwc.
     destruct Hwc as [Hidle [Hidle2 [Hidle_free [Hsz [Hbusy [Hpd [Ha1ok [Ha2ok [Hred [Hpf1 [Hpf2 _]]]]]]]]]]].
     (* The crux pins the CtlAlloc2 entry allocator to A1. *)
     assert (Halloc_eq : Ctrl.cu_alloc (iter step n s) = A1).
     {
       pose proof (alloc1_endpoint_alloc_state s n a1 ast0'
                  Hwc_copy Hctl Hproto Hrange Hentry Hctl2 Hproto2 Haux Hphase) as Hcrux.
       exact Hcrux.
     }
     rewrite Halloc_eq.
     change (snd (Alloc.alloc (fst (Alloc.alloc (Ctrl.cu_alloc s) 1)) 1) <> Allocator.AOom).
     exact Ha2ok.
   Qed.

   (** [alloc2_bridge]: the **Alloc2-phase bridge**. While the controller
       stays in [CtlAlloc2] (the [k <= n] premise), the composite machine's
       protocol joint state + allocator after [n] [step]s equal the
       [alloc_traj] trajectory from the entry joint state [ast0] and entry
       allocator [cu_alloc s].
       **Why it holds.** In [CtlAlloc2], [cu_drive] applies exactly one
       [PA.pstep] (to the joint state) + one [Alloc.step _ _ None] (=
       [PA.Rp.step]) to the allocator — the same recurrence [alloc_traj]
       iterates. The [k <= n] premise ensures [cu_step] never advances out of
       [CtlAlloc2] (so [cu_step s' = cu_drive s'], the driven state, at every
       step). Mirrors [get_bridge] for the [CtlAlloc2] phase. *)
   Lemma alloc2_bridge (s : t) (ast0 : Ctrl.PA.state) (n : nat) :
     Ctrl.cu_ctl s = CtlAlloc2 ->
     Ctrl.cu_proto s = Ctrl.PLAlloc ast0 ->
     (forall k, k <= n -> Ctrl.cu_ctl (iter step k s) = CtlAlloc2) ->
     let (ast, alloc) := alloc_traj ast0 (Ctrl.cu_alloc s) n in
     Ctrl.cu_proto (iter step n s) = Ctrl.PLAlloc ast /\
     Ctrl.cu_alloc (iter step n s) = alloc.
   Proof.
     intros Hctl Hproto Hstay.
     induction n as [| n' IH].
     - (* n = 0: iter step 0 s = s; the conclusion is the entry state. *)
       cbn. split.
       + exact Hproto.
       + reflexivity.
     - (* n = S n': step the IH state. *)
       assert (Hle : n' <= S n'). { lia. }
       assert (Hstay' : forall k, k <= n' -> Ctrl.cu_ctl (iter step k s) = CtlAlloc2).
       { intros k Hk.
         pose proof (Hstay k) as Hk'.
         refine (Hk' _).
         lia. }
       pose proof (IH Hstay') as HIH.
       repeat (rewrite let_pair_eq in HIH).
       cbn in HIH.
       destruct HIH as [Hproto' Halloc'].
       assert (Hctl' : Ctrl.cu_ctl (iter step n' s) = CtlAlloc2).
       { cbn in Hstay. exact (Hstay n' Hle). }
       (* cu_drive keeps the phase. *)
       assert (Hph : Ctrl.cu_ctl (Ctrl.cu_drive (iter step n' s)) = CtlAlloc2).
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
       (* Evaluate [step (iter step n' s)] via [step_alloc2_eval] (robust:
          avoids the fragile [step]/[cu_step] unfold + let-zeta in this goal). *)
       rewrite (step_alloc2_eval (iter step n' s) Hph).
       destruct (Ctrl.ctl_alloc2_done (Ctrl.cu_drive (iter step n' s))) eqn:Hdone.
       + (* done = true: [step] advances to [CtlReduce], contradicting
            [Hstay (S n')] (the controller stays in [CtlAlloc2] for all
            k <= n). *)
         exfalso.
         assert (HleS : S n' <= S n'). { lia. }
         pose proof (Hstay (S n') HleS) as HstayS.
         (* Normalize [HstayS]'s LHS [iter step (S n') s] to [step (iter step
            n' s)] (the same state, via the [iter] recursion laws) so it
            matches [Hnext]. *)
         rewrite (iter_S _ step n' s) in HstayS.
         rewrite (iter_comm _ step n' s) in HstayS.
         (* [step_alloc2_eval] + [Hdone = true]: [step (iter step n' s)] is
            the [CtlReduce] state, so its controller phase is [CtlReduce]. *)
         assert (Hnext : Ctrl.cu_ctl (step (iter step n' s)) = CtlReduce).
         { rewrite (step_alloc2_eval (iter step n' s) Hph).
           rewrite Hdone.
           cbn.
           reflexivity. }
         rewrite Hnext in HstayS.
         discriminate HstayS.
       + (* done = false: cu_step _ = cu_drive _. *)
         cbn.
         unfold Ctrl.cu_drive.
         cbn.
         rewrite Hctl'.
         rewrite Hproto'.
         cbn.
         rewrite Halloc'.
         cbn.
         repeat (rewrite let_pair_eq).
         cbn.
         split.
         * reflexivity.
         * unfold Ctrl.PA.Rp.step.
           cbn.
           reflexivity.
   Qed.

   (** [free1_bridge]: the **Free1-phase bridge**. While the controller stays
       in [CtlFree1] (the [k <= n] premise), the composite machine's protocol
       joint state + allocator after [n] [step]s equal the [free_traj]
       trajectory from the entry joint state [frst0] and entry allocator
       [cu_alloc s].
       **Why it holds.** In [CtlFree1], [cu_drive] applies exactly one
       [PF.pstep] (to the joint state) + one [Alloc.step _ None _] (=
       [PF.Rp.step]) to the allocator — the same recurrence [free_traj]
       iterates. The [k <= n] premise ensures [cu_step] never advances out of
       [CtlFree1] (so [cu_step s' = cu_drive s'], the driven state, at every
       step). Mirrors [get_bridge] for the [CtlFree1] phase. *)
   Lemma free1_bridge (s : t) (frst0 : Ctrl.PF.state) (n : nat) :
     Ctrl.cu_ctl s = CtlFree1 ->
     Ctrl.cu_proto s = Ctrl.PLFree frst0 ->
     (forall k, k <= n -> Ctrl.cu_ctl (iter step k s) = CtlFree1) ->
     let (frst, alloc) := free_traj frst0 (Ctrl.cu_alloc s) n in
     Ctrl.cu_proto (iter step n s) = Ctrl.PLFree frst /\
     Ctrl.cu_alloc (iter step n s) = alloc.
   Proof.
     intros Hctl Hproto Hstay.
     induction n as [| n' IH].
     - (* n = 0: iter step 0 s = s; the conclusion is the entry state. *)
       cbn. split.
       + exact Hproto.
       + reflexivity.
     - (* n = S n': step the IH state. *)
       assert (Hle : n' <= S n'). { lia. }
       assert (Hstay' : forall k, k <= n' -> Ctrl.cu_ctl (iter step k s) = CtlFree1).
       { intros k Hk.
         pose proof (Hstay k) as Hk'.
         refine (Hk' _).
         lia. }
       pose proof (IH Hstay') as HIH.
       repeat (rewrite let_pair_eq in HIH).
       cbn in HIH.
       destruct HIH as [Hproto' Halloc'].
       assert (Hctl' : Ctrl.cu_ctl (iter step n' s) = CtlFree1).
       { cbn in Hstay. exact (Hstay n' Hle). }
       (* cu_drive keeps the phase. *)
       assert (Hph : Ctrl.cu_ctl (Ctrl.cu_drive (iter step n' s)) = CtlFree1).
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
       (* Evaluate [step (iter step n' s)] via [step_free1_eval] (robust:
          avoids the fragile [step]/[cu_step] unfold + let-zeta in this goal). *)
       rewrite (step_free1_eval (iter step n' s) Hph).
       destruct (Ctrl.ctl_free1_done (Ctrl.cu_drive (iter step n' s))) eqn:Hdone.
       + (* done = true: [step] advances to [CtlFree2], contradicting
            [Hstay (S n')] (the controller stays in [CtlFree1] for all
            k <= n). *)
         exfalso.
         assert (HleS : S n' <= S n'). { lia. }
         pose proof (Hstay (S n') HleS) as HstayS.
         (* Normalize [HstayS]'s LHS [iter step (S n') s] to [step (iter step
            n' s)] (the same state, via the [iter] recursion laws) so it
            matches [Hnext]. *)
         rewrite (iter_S _ step n' s) in HstayS.
         rewrite (iter_comm _ step n' s) in HstayS.
         (* [step_free1_eval] + [Hdone = true]: [step (iter step n' s)] is
            the [CtlFree2] state, so its controller phase is [CtlFree2]. *)
         assert (Hnext : Ctrl.cu_ctl (step (iter step n' s)) = CtlFree2).
         { rewrite (step_free1_eval (iter step n' s) Hph).
           rewrite Hdone.
           cbn.
           reflexivity. }
         rewrite Hnext in HstayS.
         discriminate HstayS.
       + (* done = false: cu_step _ = cu_drive _. *)
         cbn.
         unfold Ctrl.cu_drive.
         cbn.
         rewrite Hctl'.
         rewrite Hproto'.
         cbn.
         rewrite Halloc'.
         cbn.
         repeat (rewrite let_pair_eq).
         cbn.
         split.
         * reflexivity.
         * unfold Ctrl.PF.Rp.step.
           cbn.
           reflexivity.
   Qed.

   (** [free2_bridge]: the **Free2-phase bridge**. While the controller stays
       in [CtlFree2] (the [k <= n] premise), the composite machine's protocol
       joint state + allocator after [n] [step]s equal the [free_traj]
       trajectory from the entry joint state [frst0] and entry allocator
       [cu_alloc s].
       **Why it holds.** In [CtlFree2], [cu_drive] applies exactly one
       [PF.pstep] (to the joint state) + one [Alloc.step _ None _] (=
       [PF.Rp.step]) to the allocator — the same recurrence [free_traj]
       iterates. The [k <= n] premise ensures [cu_step] never advances out of
       [CtlFree2] (so [cu_step s' = cu_drive s'], the driven state, at every
       step). Mirrors [get_bridge] for the [CtlFree2] phase. *)
   Lemma free2_bridge (s : t) (frst0 : Ctrl.PF.state) (n : nat) :
     Ctrl.cu_ctl s = CtlFree2 ->
     Ctrl.cu_proto s = Ctrl.PLFree frst0 ->
     (forall k, k <= n -> Ctrl.cu_ctl (iter step k s) = CtlFree2) ->
     let (frst, alloc) := free_traj frst0 (Ctrl.cu_alloc s) n in
     Ctrl.cu_proto (iter step n s) = Ctrl.PLFree frst /\
     Ctrl.cu_alloc (iter step n s) = alloc.
   Proof.
     intros Hctl Hproto Hstay.
     induction n as [| n' IH].
     - (* n = 0: iter step 0 s = s; the conclusion is the entry state. *)
       cbn. split.
       + exact Hproto.
       + reflexivity.
     - (* n = S n': step the IH state. *)
       assert (Hle : n' <= S n'). { lia. }
       assert (Hstay' : forall k, k <= n' -> Ctrl.cu_ctl (iter step k s) = CtlFree2).
       { intros k Hk.
         pose proof (Hstay k) as Hk'.
         refine (Hk' _).
         lia. }
       pose proof (IH Hstay') as HIH.
       repeat (rewrite let_pair_eq in HIH).
       cbn in HIH.
       destruct HIH as [Hproto' Halloc'].
       assert (Hctl' : Ctrl.cu_ctl (iter step n' s) = CtlFree2).
       { cbn in Hstay. exact (Hstay n' Hle). }
       (* cu_drive keeps the phase. *)
       assert (Hph : Ctrl.cu_ctl (Ctrl.cu_drive (iter step n' s)) = CtlFree2).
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
       (* Evaluate [step (iter step n' s)] via [step_free2_eval] (robust:
          avoids the fragile [step]/[cu_step] unfold + let-zeta in this goal). *)
       rewrite (step_free2_eval (iter step n' s) Hph).
       destruct (Ctrl.ctl_free2_done (Ctrl.cu_drive (iter step n' s))) eqn:Hdone.
       + (* done = true: [step] advances to [CtlSave], contradicting
            [Hstay (S n')] (the controller stays in [CtlFree2] for all
            k <= n). *)
         exfalso.
         assert (HleS : S n' <= S n'). { lia. }
         pose proof (Hstay (S n') HleS) as HstayS.
         (* Normalize [HstayS]'s LHS [iter step (S n') s] to [step (iter step
            n' s)] (the same state, via the [iter] recursion laws) so it
            matches [Hnext]. *)
         rewrite (iter_S _ step n' s) in HstayS.
         rewrite (iter_comm _ step n' s) in HstayS.
         (* [step_free2_eval] + [Hdone = true]: [step (iter step n' s)] is
            the [CtlSave] state, so its controller phase is [CtlSave]. *)
         assert (Hnext : Ctrl.cu_ctl (step (iter step n' s)) = CtlSave).
         { rewrite (step_free2_eval (iter step n' s) Hph).
           rewrite Hdone.
           cbn.
           reflexivity. }
         rewrite Hnext in HstayS.
         discriminate HstayS.
       + (* done = false: cu_step _ = cu_drive _. *)
         cbn.
         unfold Ctrl.cu_drive.
         cbn.
         rewrite Hctl'.
         rewrite Hproto'.
         cbn.
         rewrite Halloc'.
         cbn.
         repeat (rewrite let_pair_eq).
         cbn.
         split.
         * reflexivity.
         * unfold Ctrl.PF.Rp.step.
           cbn.
           reflexivity.
   Qed.

   (** [save_bridge]: the **Save-phase bridge**. While the controller stays
       in [CtlSave] (the [k <= n] premise), the composite machine's protocol
       joint state + storage after [n] [step]s equal the [save_traj]
       trajectory from the entry joint state [sst0] and entry storage
       [cu_stor s].
       **Why it holds.** In [CtlSave], [cu_drive] applies exactly one
       [PS.pstep] (to the joint state) + one [Stor.step _ None _] (=
       [PS.Rp.step]) to the storage — the same recurrence [save_traj]
       iterates. The [k <= n] premise ensures [cu_step] never advances out of
       [CtlSave] (so [cu_step s' = cu_drive s'], the driven state, at every
       step). Mirrors [get_bridge] for the [CtlSave] phase.
       **Note.** Unlike the other protocol phases, [cu_step] in [CtlSave]
       advances to [CtlIdle] **unconditionally** (the save transaction
       completes with no completion predicate), so the [k <= n] premise is
       satisfiable only for [n = 0]: the [S n'] case of the proof is a direct
       contradiction with [Hstay (S n')]. *)
   Lemma save_bridge (s : t) (sst0 : Ctrl.PS.state) (n : nat) :
     Ctrl.cu_ctl s = CtlSave ->
     Ctrl.cu_proto s = Ctrl.PLSave sst0 ->
     (forall k, k <= n -> Ctrl.cu_ctl (iter step k s) = CtlSave) ->
     let (sst, stor) := save_traj sst0 (Ctrl.cu_stor s) n in
     Ctrl.cu_proto (iter step n s) = Ctrl.PLSave sst /\
     Ctrl.cu_stor (iter step n s) = stor.
   Proof.
     intros Hctl Hproto Hstay.
     induction n as [| n' IH].
     - (* n = 0: iter step 0 s = s; the conclusion is the entry state. *)
       cbn. split.
       + exact Hproto.
       + reflexivity.
     - (* n = S n': contradiction — [cu_step] in [CtlSave] always advances to
          [CtlIdle], so the controller cannot stay in [CtlSave] for a full
          step (contradicting [Hstay (S n')]). *)
       assert (Hle : n' <= S n'). { lia. }
       assert (Hstay' : forall k, k <= n' -> Ctrl.cu_ctl (iter step k s) = CtlSave).
       { intros k Hk.
         pose proof (Hstay k) as Hk'.
         refine (Hk' _).
         lia. }
       pose proof (IH Hstay') as HIH.
       repeat (rewrite let_pair_eq in HIH).
       cbn in HIH.
       destruct HIH as [Hproto' Hstor'].
       assert (Hctl' : Ctrl.cu_ctl (iter step n' s) = CtlSave).
       { cbn in Hstay. exact (Hstay n' Hle). }
       (* cu_drive keeps the phase. *)
       assert (Hph : Ctrl.cu_ctl (Ctrl.cu_drive (iter step n' s)) = CtlSave).
       { unfold Ctrl.cu_drive.
         cbn.
         rewrite Hctl'.
         rewrite Hproto'.
         cbn.
         repeat (rewrite let_pair_eq).
         cbn.
         reflexivity. }
       exfalso.
       assert (HleS : S n' <= S n'). { lia. }
       pose proof (Hstay (S n') HleS) as HstayS.
       (* Normalize [HstayS]'s LHS [iter step (S n') s] to [step (iter step
          n' s)] (the same state, via the [iter] recursion laws) so it
          matches [Hidle]. *)
       assert (iter_S : forall (A : Type) (f : A -> A) (n' : nat) (a : A),
                iter f (S n') a = iter f n' (f a)).
       { intros. reflexivity. }
       assert (iter_comm : forall (A : Type) (g : A -> A) (k : nat) (a : A),
                iter g k (g a) = g (iter g k a)).
       { intros A g k a.
         revert a. induction k; intros a; cbn; auto. }
       rewrite (iter_S _ step n' s) in HstayS.
       rewrite (iter_comm _ step n' s) in HstayS.
       (* [step_save_eval]: [step (iter step n' s)] is the [CtlIdle] state,
          so its controller phase is [CtlIdle]. *)
       assert (Hidle : Ctrl.cu_ctl (step (iter step n' s)) = CtlIdle).
       { rewrite (step_save_eval (iter step n' s) Hph).
         cbn.
         reflexivity. }
       rewrite Hidle in HstayS.
       discriminate HstayS.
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
   Lemma inv_preservation (s : t) (N : Net reducer_cfg.A) :
     rep_inv s N -> exists (N' : Net reducer_cfg.A), rep_inv (step s) N'.
   Proof.
     intros Href. exists N. exact Href.
   Qed.

   (** [step_prepare_eval]: the [step] evaluation in the [CtlPrepare] phase.
       When the driven state's controller is in [CtlPrepare], [step st] is the
       [cu_step] [CtlPrepare] branch: advance to [CtlAlloc1] (initializing the
       alloc protocol) if the loader's [out] window is populated
       ([ctl_prepare_done]), else the driven state. Mirrors [step_get_eval]. *)
   Lemma step_prepare_eval (st : t) :
     Ctrl.cu_ctl (Ctrl.cu_drive st) = CtlPrepare ->
     step st =
       if Ctrl.ctl_prepare_done (Ctrl.cu_drive st)
       then Ctrl.mkCuState CtlAlloc1 (Ctrl.PLAlloc (Ctrl.init_alloc_proto (Ctrl.cu_drive st)))
            (Ctrl.cu_alloc (Ctrl.cu_drive st)) (Ctrl.cu_stor (Ctrl.cu_drive st))
            (Ctrl.cu_load (Ctrl.cu_drive st)) (Ctrl.cu_red (Ctrl.cu_drive st))
            (Ctrl.cu_proc (Ctrl.cu_drive st)) (Ctrl.cu_mem (Ctrl.cu_drive st))
       else Ctrl.cu_drive st.
   Proof.
     intro Hph.
     unfold step.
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
       assert (iter_S : forall (A : Type) (f : A -> A) (n' : nat) (a : A),
                iter f (S n') a = iter f n' (f a)).
       { intros. reflexivity. }
       assert (iter_comm : forall (A : Type) (g : A -> A) (k : nat) (a : A),
                iter g k (g a) = g (iter g k a)).
       { intros A g k a.
         revert a. induction k; intros a; cbn; auto. }
       rewrite (iter_S _ step n' s).
       rewrite (iter_comm _ step n' s).
       repeat (rewrite let_pair_eq).
       (* Evaluate [step (iter step n' s)] via [step_prepare_eval]. *)
       rewrite (step_prepare_eval (iter step n' s) Hph).
       destruct (Ctrl.ctl_prepare_done (Ctrl.cu_drive (iter step n' s))) eqn:Hdone.
       + (* done = true: [step] advances to [CtlAlloc1], contradicting
            [Hstay (S n')] (the controller stays in [CtlPrepare] for all k <= n). *)
         exfalso.
         assert (HleS : S n' <= S n'). { lia. }
         pose proof (Hstay (S n') HleS) as HstayS.
         rewrite (iter_S _ step n' s) in HstayS.
         rewrite (iter_comm _ step n' s) in HstayS.
         assert (Hadv : Ctrl.cu_ctl (step (iter step n' s)) = CtlAlloc1).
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
            (Ctrl.cu_proc (Ctrl.cu_drive st)) (Ctrl.cu_mem (Ctrl.cu_drive st))
       else Ctrl.cu_drive st.
   Proof.
     intro Hph.
     unfold step.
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
       assert (iter_S : forall (A : Type) (f : A -> A) (n' : nat) (a : A),
                iter f (S n') a = iter f n' (f a)).
       { intros. reflexivity. }
       assert (iter_comm : forall (A : Type) (g : A -> A) (k : nat) (a : A),
                iter g k (g a) = g (iter g k a)).
       { intros A g k a.
         revert a. induction k; intros a; cbn; auto. }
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
            (Ctrl.cu_proc (Ctrl.cu_drive st)) (Ctrl.cu_mem (Ctrl.cu_drive st))
       else Ctrl.cu_drive st.
   Proof.
     intro Hph.
     unfold step.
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
       assert (iter_S : forall (A : Type) (f : A -> A) (n' : nat) (a : A),
                iter f (S n') a = iter f n' (f a)).
       { intros. reflexivity. }
       assert (iter_comm : forall (A : Type) (g : A -> A) (k : nat) (a : A),
                iter g k (g a) = g (iter g k a)).
       { intros A g k a.
         revert a. induction k; intros a; cbn; auto. }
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

   (* Per-phase progress lemmas (S5d): bound the number of global cycles for
      the controller to advance from one phase to the next, starting from a
      [well_configured] state. Building blocks for [unit_progress]. *)

   (** [save_progress]: from [CtlSave], one [step] reaches [CtlIdle]
       (the save transaction completes unconditionally — no completion
       predicate). *)
   Lemma save_progress (s : t) :
     Ctrl.cu_ctl s = CtlSave ->
     Ctrl.cu_ctl (step s) = CtlIdle.
   Proof.
     intro Hctl.
     rewrite (step_ctl s).
     unfold Ctrl.ctl_next_phase.
     (* Show cu_ctl (cu_drive s) = CtlSave: cu_drive preserves the phase. *)
     assert (Hph : Ctrl.cu_ctl (Ctrl.cu_drive s) = CtlSave).
     { unfold Ctrl.cu_drive.
       rewrite Hctl.
       destruct (Ctrl.cu_proto s) as [ | g | a | f | s0].
       - (* PLNone: catch-all, cu_drive returns s unchanged *)
         exact Hctl.
       - (* PLGet: catch-all *)
         exact Hctl.
       - (* PLAlloc: catch-all *)
         exact Hctl.
       - (* PLFree: catch-all *)
         exact Hctl.
       - (* PLSave: specific case, cu_drive returns mkCuState CtlSave ... *)
         destruct (Ctrl.PS.pstep s0 (Ctrl.cu_stor s)) as [sst' resp_in] eqn:Hps.
         cbn. reflexivity. }
     rewrite Hph.
     cbn.
     reflexivity.
   Qed.

    (** [iter_comm]: [iter f k (f a) = f (iter f k a)] — commuting one [f]
        past [k] iterations of [f]. Relates [f (iter f k a)] to
        [iter f (S k) a] in the per-phase progress arguments. *)
    Lemma iter_comm (A : Type) (f : A -> A) (k : nat) (a : A) :
      iter f k (f a) = f (iter f k a).
    Proof.
      revert a. induction k; intros a; cbn; auto.
    Qed.

    (** [iter_S]: [iter f (S n) a = iter f n (f a)] (the [iter] recursion law).
        Together with [iter_comm], normalizes [iter f (S n) a] to
        [f (iter f n a)]. *)
    Lemma iter_S (A : Type) (f : A -> A) (n : nat) (a : A) :
      iter f (S n) a = iter f n (f a).
    Proof.
      intros. reflexivity.
    Qed.

   (** [prepare_stay_when_notdone]: while the loader's [out] window stays
       [None] along the [Loader.step] trajectory (for all steps [j <= k]),
       the controller stays in [CtlPrepare] (for all composite steps
       [j <= k]). The [CtlPrepare -> CtlAlloc1] transition at composite step
       [j+1] is gated on [out (Loader.step (cu_load (iter step j s)))], which
       the [prepare_bridge] pins to [out (iter Loader.step (S j) (cu_load s))];
       so the transition cannot fire while [out] is [None]. The protocol-local
       state is [PLNone] throughout (the [CtlPrepare] branch of [cu_drive]
       keeps it [PLNone]). *)
   Lemma prepare_stay_when_notdone (s : t) (k : nat) :
     Ctrl.cu_ctl s = CtlPrepare ->
     Ctrl.cu_proto s = Ctrl.PLNone ->
     (forall j, j <= k -> Loader.out (iter Loader.step j (Ctrl.cu_load s)) = None) ->
     (forall j, j <= k -> Ctrl.cu_ctl (iter step j s) = CtlPrepare /\
                           Ctrl.cu_proto (iter step j s) = Ctrl.PLNone).
   Proof.
     intros Hctl Hproto Hout.
     induction k as [| k IH]; intros j Hjle.
     - (* k = 0: j = 0, the entry state. *)
       assert (Hj0 : j = 0). { lia. }
       subst j. split; auto.
     - (* k = S k: j <= S k. *)
       assert (Hjle' : j <= k \/ j = S k). { lia. }
       destruct Hjle' as [Hjle' | Hjle'].
       + (* j <= k: IH. *)
         assert (Hout_k : forall j0, j0 <= k -> Loader.out (iter Loader.step j0 (Ctrl.cu_load s)) = None).
         { intros j0 Hj0.
           assert (Hj0S : j0 <= S k). { lia. }
           exact (Hout j0 Hj0S). }
         exact (IH Hout_k j Hjle').
       + (* j = S k: show the transition at step k does not fire. *) {
         subst j.
         assert (Hout_k : forall j0, j0 <= k -> Loader.out (iter Loader.step j0 (Ctrl.cu_load s)) = None).
         { intros j0 Hj0.
           assert (Hj0S : j0 <= S k). { lia. }
           exact (Hout j0 Hj0S). }
         assert (Hk : Ctrl.cu_ctl (iter step k s) = CtlPrepare).
         { exact (proj1 (IH Hout_k k (le_n k))). }
         assert (Hkproto : Ctrl.cu_proto (iter step k s) = Ctrl.PLNone).
         { exact (proj2 (IH Hout_k k (le_n k))). }
         (* The driven state stays in CtlPrepare / PLNone. *)
         assert (Hdrive : Ctrl.cu_ctl (Ctrl.cu_drive (iter step k s)) = CtlPrepare).
         { unfold Ctrl.cu_drive.
           rewrite Hk, Hkproto.
           cbn. reflexivity. }
         (* The loader's out window after one more Loader.step is None. *)
         assert (Hdone_false : Ctrl.ctl_prepare_done (Ctrl.cu_drive (iter step k s)) = false).
         { unfold Ctrl.ctl_prepare_done.
           (* cu_drive steps the loader: cu_load (cu_drive st) = Loader.step (cu_load st). *)
            assert (Hload_drive : Ctrl.cu_load (Ctrl.cu_drive (iter step k s))
                               = Loader.step (Ctrl.cu_load (iter step k s))).
            { unfold Ctrl.cu_drive.
              rewrite Hk, Hkproto.
              cbn. reflexivity. }
           rewrite Hload_drive.
           (* Bridge: cu_load (iter step k s) = iter Loader.step k (cu_load s). *)
           pose proof (prepare_bridge s k Hctl Hproto
                      (fun j Hj => proj1 (IH Hout_k j Hj))) as Hbr.
           rewrite Hbr.
           (* Loader.step (iter Loader.step k s0) = iter Loader.step (S k) s0. *)
           assert (HstepS : Loader.step (iter Loader.step k (Ctrl.cu_load s))
                         = iter Loader.step (S k) (Ctrl.cu_load s)).
           { cbn.
             rewrite (iter_comm _ Loader.step k (Ctrl.cu_load s)).
             reflexivity. }
           rewrite HstepS.
           (* Hout with j = S k: S k <= S k. Rewrite it to reduce the match. *)
           rewrite (Hout (S k) (le_n (S k))).
           cbn. reflexivity. }
         (* Normalize [iter step (S k) s] to [step (iter step k s)] (plain
            [cbn] does not iota-reduce the nested-recursive [iter]). *)
         rewrite (iter_S _ step k s).
         rewrite (iter_comm _ step k s).
         (* step_ctl: the next phase is CtlPrepare (done = false). *)
         rewrite (step_ctl (iter step k s)).
         unfold Ctrl.ctl_next_phase.
         rewrite Hdrive.
         cbn.
         rewrite Hdone_false.
         cbn.
         split.
         - (* cu_ctl = CtlPrepare *)
           reflexivity.
         - (* cu_proto = PLNone: step keeps the driven state (done = false),
              and cu_drive keeps PLNone in the CtlPrepare branch. *)
           assert (Hstep_eq : step (iter step k s) = Ctrl.cu_drive (iter step k s)).
           { rewrite (step_prepare_eval (iter step k s) Hdrive).
             cbn. rewrite Hdone_false. cbn. reflexivity. }
           rewrite Hstep_eq.
           unfold Ctrl.cu_drive.
           rewrite Hk, Hkproto.
           cbn. reflexivity. }
   Qed.

   (** [prepare_progress]: from a [well_configured] state in [CtlPrepare]
       (protocol-local state [PLNone]), the controller reaches [CtlAlloc1]
       within [Loader.cycle_bound (cu_load s)] global cycles. The loader's
       [progress] law bounds the [Loader.step] trajectory at which [out]
       becomes populated; [out_sticky] makes that predicate monotone, so
       [first_true] finds the first such step [m]; the stay lemma keeps the
       controller in [CtlPrepare] for all steps < m; at step m the
       [CtlPrepare -> CtlAlloc1] transition fires. *)
   Lemma prepare_progress (s : t) :
     well_configured s ->
     Ctrl.cu_ctl s = CtlPrepare ->
     Ctrl.cu_proto s = Ctrl.PLNone ->
     exists n,
       n <= Loader.cycle_bound (Ctrl.cu_load s)
       /\ Ctrl.cu_ctl (iter step n s) = CtlAlloc1.
   Proof.
     intros Hwc Hctl Hproto.
     (* Extract Loader.out (cu_load s) = None from well_configured. *)
     unfold well_configured in Hwc.
     cbn in Hwc.
     rewrite Hctl in Hwc.
     cbn in Hwc.
     destruct Hwc as [Hload0 _].
     (* Loader.progress: out becomes non-None within CB_L. *)
     pose proof (Loader.progress (Ctrl.cu_load s) Hload0) as Hprog.
     destruct Hprog as [n0 [Hn0le Hn0]].
      set (P := fun j : nat =>
        match Loader.out (iter Loader.step j (Ctrl.cu_load s)) with
        | None => false
        | Some _ => true
        end).
      assert (H0 : P 0 = false).
      { unfold P. cbn. rewrite Hload0. cbn. reflexivity. }
      assert (Hpn0 : P n0 = true).
      { unfold P.
        destruct (Loader.out (iter Loader.step n0 (Ctrl.cu_load s))) eqn:Hout_n0.
        - (* Some x: eqn-substitution already reduces the goal's match. *)
          cbn. reflexivity.
        - (* None: Hn0 is substituted to None <> None; apply leaves None = None. *)
          exfalso. apply Hn0. reflexivity. }
      (* P j = true <-> out_j <> None. *)
      assert (P_true : forall j, P j = true <-> Loader.out (iter Loader.step j (Ctrl.cu_load s)) <> None).
      { intros j. split.
        - intro Hp.
          unfold P in Hp.
          intro Hnone.
          rewrite Hnone in Hp. cbn in Hp. discriminate Hp.
        - intro Hneq.
          unfold P.
          destruct (Loader.out (iter Loader.step j (Ctrl.cu_load s))) eqn:Hout_j;
          [ cbn; reflexivity
          | exfalso; apply Hneq; reflexivity ]. }
      assert (Hmono : forall k, P k = true -> P (S k) = true).
      { intros k Hpk.
        pose proof (proj1 (P_true k) Hpk) as Hsome.
        pose proof (Loader.out_sticky (iter Loader.step k (Ctrl.cu_load s)) Hsome) as Hst.
        (* Bridge Hst's form to P_true (S k)'s form (iter_S + iter_comm). *)
        assert (Hiter : Loader.out (iter Loader.step (S k) (Ctrl.cu_load s))
                     = Loader.out (Loader.step (iter Loader.step k (Ctrl.cu_load s)))).
        { rewrite (iter_S _ Loader.step k (Ctrl.cu_load s)).
          rewrite (iter_comm _ Loader.step k (Ctrl.cu_load s)).
          reflexivity. }
        rewrite <- Hiter in Hst.
        exact (proj2 (P_true (S k)) Hst). }
      pose proof (first_true P n0 Hmono H0 Hpn0) as Hfirst.
      destruct Hfirst as [m [Hm [Hpm Hj]]].
      (* m > 0: P m = true and P 0 = false. *)
      assert (Hmneq0 : m <> 0).
      { intro Hm0. subst m. rewrite H0 in Hpm. discriminate Hpm. }
      assert (Hmpos : 0 < m). { lia. }
      (* Stay: controller in CtlPrepare for all steps <= m - 1. *)
      assert (Hout_false : forall j, j <= m - 1 -> Loader.out (iter Loader.step j (Ctrl.cu_load s)) = None).
      { intros j Hjle.
        assert (Hjlt : j < m). { lia. }
        pose proof (Hj j Hjlt) as HjP.
        unfold P in HjP.
        destruct (Loader.out (iter Loader.step j (Ctrl.cu_load s))) eqn:Hout_j;
        [ cbn in HjP; discriminate HjP
        | reflexivity ]. }
     pose proof (prepare_stay_when_notdone s (m - 1) Hctl Hproto Hout_false) as Hstay.
     assert (Hm1le : m - 1 <= m - 1). { lia. }
     pose proof (Hstay (m - 1) Hm1le) as Hstay_m1.
     destruct Hstay_m1 as [Hctl_m1 Hproto_m1].
     (* At step m - 1: the transition fires (P m = true). *)
     exists m.
     split.
     - (* m <= CB_L *)
       lia.
     - (* cu_ctl (iter step m s) = CtlAlloc1 *)
       assert (Hdrive : Ctrl.cu_ctl (Ctrl.cu_drive (iter step (m - 1) s)) = CtlPrepare).
       { unfold Ctrl.cu_drive.
         rewrite Hctl_m1, Hproto_m1.
         cbn. reflexivity. }
       assert (Hdone_true : Ctrl.ctl_prepare_done (Ctrl.cu_drive (iter step (m - 1) s)) = true).
       { unfold Ctrl.ctl_prepare_done.
         assert (Hload_drive : Ctrl.cu_load (Ctrl.cu_drive (iter step (m - 1) s))
                            = Loader.step (Ctrl.cu_load (iter step (m - 1) s))).
         { unfold Ctrl.cu_drive.
           rewrite Hctl_m1, Hproto_m1.
           cbn. reflexivity. }
         rewrite Hload_drive.
         pose proof (prepare_bridge s (m - 1) Hctl Hproto
                    (fun j Hj => proj1 (Hstay j Hj))) as Hbr.
         rewrite Hbr.
         assert (HstepS : Loader.step (iter Loader.step (m - 1) (Ctrl.cu_load s))
                       = iter Loader.step m (Ctrl.cu_load s)).
         { assert (HmS : m = S (m - 1)). { lia. }
           assert (Hrhs : iter Loader.step m (Ctrl.cu_load s)
                        = iter Loader.step (S (m - 1)) (Ctrl.cu_load s)).
           { rewrite HmS at 1. reflexivity. }
           rewrite Hrhs.
           cbn.
           rewrite (iter_comm _ Loader.step (m - 1) (Ctrl.cu_load s)).
           reflexivity. }
         rewrite HstepS.
         unfold P in Hpm.
         cbn in Hpm.
         exact Hpm. }
      (* Normalize iter step m s to step (iter step (m-1) s) (m = S (m-1)). *)
      assert (HmS2 : m = S (m - 1)). { lia. }
      rewrite HmS2 at 1.
      rewrite (iter_S _ step (m - 1) s).
      rewrite (iter_comm _ step (m - 1) s).
      rewrite (step_ctl (iter step (m - 1) s)).
      unfold Ctrl.ctl_next_phase.
      rewrite Hdrive.
      cbn.
      rewrite Hdone_true.
      cbn.
      reflexivity.
   Qed.


   (** [reduce_stay_when_notdone]: while the reducer's [done] window stays
       [false] along the [Reducer.step] trajectory (for all steps [j <= k]),
       the controller stays in [CtlReduce] (for all composite steps
       [j <= k]). The [CtlReduce -> CtlApply] transition at composite step
       [j+1] is gated on [done (Reducer.step (cu_red (iter step j s)))], which
       the [reduce_bridge] pins to [done (iter Reducer.step (S j) (cu_red s))];
       so the transition cannot fire while [done] is [false]. The
       protocol-local state is [PLNone] throughout (the [CtlReduce] branch of
       [cu_drive] keeps it [PLNone]). Mirrors [prepare_stay_when_notdone]. *)
   Lemma reduce_stay_when_notdone (s : t) (k : nat) :
     Ctrl.cu_ctl s = CtlReduce ->
     Ctrl.cu_proto s = Ctrl.PLNone ->
     (forall j, j <= k -> Reducer.done (iter Reducer.step j (Ctrl.cu_red s)) = false) ->
     (forall j, j <= k -> Ctrl.cu_ctl (iter step j s) = CtlReduce /\
                           Ctrl.cu_proto (iter step j s) = Ctrl.PLNone).
   Proof.
     intros Hctl Hproto Hdone.
     induction k as [| k IH]; intros j Hjle.
     - (* k = 0: j = 0, the entry state. *)
       assert (Hj0 : j = 0). { lia. }
       subst j. split; auto.
     - (* k = S k: j <= S k. *)
       assert (Hjle' : j <= k \/ j = S k). { lia. }
       destruct Hjle' as [Hjle' | Hjle'].
       + (* j <= k: IH. *)
         assert (Hdone_k : forall j0, j0 <= k -> Reducer.done (iter Reducer.step j0 (Ctrl.cu_red s)) = false).
         { intros j0 Hj0.
           assert (Hj0S : j0 <= S k). { lia. }
           exact (Hdone j0 Hj0S). }
         exact (IH Hdone_k j Hjle').
       + (* j = S k: show the transition at step k does not fire. *) {
         subst j.
         assert (Hdone_k : forall j0, j0 <= k -> Reducer.done (iter Reducer.step j0 (Ctrl.cu_red s)) = false).
         { intros j0 Hj0.
           assert (Hj0S : j0 <= S k). { lia. }
           exact (Hdone j0 Hj0S). }
         assert (Hk : Ctrl.cu_ctl (iter step k s) = CtlReduce).
         { exact (proj1 (IH Hdone_k k (le_n k))). }
         assert (Hkproto : Ctrl.cu_proto (iter step k s) = Ctrl.PLNone).
         { exact (proj2 (IH Hdone_k k (le_n k))). }
         (* The driven state stays in CtlReduce / PLNone. *)
         assert (Hdrive : Ctrl.cu_ctl (Ctrl.cu_drive (iter step k s)) = CtlReduce).
         { unfold Ctrl.cu_drive.
           rewrite Hk, Hkproto.
           cbn. reflexivity. }
         (* The reducer's done window after one more Reducer.step is false. *)
         assert (Hdone_false : Ctrl.ctl_reduce_done (Ctrl.cu_drive (iter step k s)) = false).
         { unfold Ctrl.ctl_reduce_done.
           (* cu_drive steps the reducer: cu_red (cu_drive st) = Reducer.step (cu_red st). *)
           assert (Hred_drive : Ctrl.cu_red (Ctrl.cu_drive (iter step k s))
                              = Reducer.step (Ctrl.cu_red (iter step k s))).
           { unfold Ctrl.cu_drive.
             rewrite Hk, Hkproto.
             cbn. reflexivity. }
           rewrite Hred_drive.
           (* Bridge: cu_red (iter step k s) = iter Reducer.step k (cu_red s). *)
           pose proof (reduce_bridge s k Hctl Hproto
                      (fun j Hj => proj1 (IH Hdone_k j Hj))) as Hbr.
           rewrite Hbr.
           (* Reducer.step (iter Reducer.step k s0) = iter Reducer.step (S k) s0. *)
           assert (HstepS : Reducer.step (iter Reducer.step k (Ctrl.cu_red s))
                         = iter Reducer.step (S k) (Ctrl.cu_red s)).
           { cbn.
             rewrite (iter_comm _ Reducer.step k (Ctrl.cu_red s)).
             reflexivity. }
           rewrite HstepS.
           (* Hdone with j = S k: S k <= S k. *)
           rewrite (Hdone (S k) (le_n (S k))).
           cbn. reflexivity. }
         (* Normalize [iter step (S k) s] to [step (iter step k s)] (plain
            [cbn] does not iota-reduce the nested-recursive [iter]). *)
         rewrite (iter_S _ step k s).
         rewrite (iter_comm _ step k s).
         (* step_ctl: the next phase is CtlReduce (done = false). *)
         rewrite (step_ctl (iter step k s)).
         unfold Ctrl.ctl_next_phase.
         rewrite Hdrive.
         cbn.
         rewrite Hdone_false.
         cbn.
         split.
         - (* cu_ctl = CtlReduce *)
           reflexivity.
         - (* cu_proto = PLNone: step keeps the driven state (done = false),
              and cu_drive keeps PLNone in the CtlReduce branch. *)
           assert (Hstep_eq : step (iter step k s) = Ctrl.cu_drive (iter step k s)).
           { rewrite (step_reduce_eval (iter step k s) Hdrive).
             cbn. rewrite Hdone_false. cbn. reflexivity. }
           rewrite Hstep_eq.
           unfold Ctrl.cu_drive.
           rewrite Hk, Hkproto.
           cbn. reflexivity. }
   Qed.

   (** [reduce_progress]: from a [well_configured] state in [CtlReduce]
       (protocol-local state [PLNone]), the controller reaches [CtlApply]
       within [Reducer.cycle_bound (cu_red s)] global cycles. The reducer's
       [progress] law bounds the [Reducer.step] trajectory at which [done]
       becomes true; [done_sticky] makes that predicate monotone, so
       [first_true] finds the first such step [m]; the stay lemma keeps the
       controller in [CtlReduce] for all steps < m; at step m the
       [CtlReduce -> CtlApply] transition fires. Mirrors
       [prepare_progress]. *)
   Lemma reduce_progress (s : t) :
     well_configured s ->
     Ctrl.cu_ctl s = CtlReduce ->
     Ctrl.cu_proto s = Ctrl.PLNone ->
     exists n,
       n <= Reducer.cycle_bound (Ctrl.cu_red s)
       /\ Ctrl.cu_ctl (iter step n s) = CtlApply.
   Proof.
     intros Hwc Hctl Hproto.
     (* Extract the CtlReduce preconditions from well_configured. *)
     unfold well_configured in Hwc.
     cbn in Hwc.
     rewrite Hctl in Hwc.
     cbn in Hwc.
     destruct Hwc as [Hbusy [Hdone0 [Hproc _]]].
     (* Reducer.progress: done becomes true within CB_R cycles. *)
     pose proof (Reducer.progress (Ctrl.cu_red s) Hbusy) as Hprog.
     destruct Hprog as [n0 [Hn0le Hn0]].
     (* P j = the reducer's done window at reducer step j. *)
     set (P := fun j : nat => Reducer.done (iter Reducer.step j (Ctrl.cu_red s))).
     assert (H0 : P 0 = false).
     { unfold P. cbn. exact Hdone0. }
     assert (Hpn0 : P n0 = true).
     { unfold P. exact Hn0. }
     (* P is monotone (done_sticky). *)
     assert (Hmono : forall k, P k = true -> P (S k) = true).
     { intros k Hpk.
       pose proof (Reducer.done_sticky (iter Reducer.step k (Ctrl.cu_red s)) Hpk) as Hst.
       unfold P.
       (* Bridge Hst's form to P (S k)'s form (iter_S + iter_comm). *)
       assert (Hiter : Reducer.done (iter Reducer.step (S k) (Ctrl.cu_red s))
                    = Reducer.done (Reducer.step (iter Reducer.step k (Ctrl.cu_red s)))).
       { rewrite (iter_S _ Reducer.step k (Ctrl.cu_red s)).
         rewrite (iter_comm _ Reducer.step k (Ctrl.cu_red s)).
         reflexivity. }
       rewrite Hiter.
       exact Hst. }
     pose proof (first_true P n0 Hmono H0 Hpn0) as Hfirst.
     destruct Hfirst as [m [Hm [Hpm Hj]]].
     (* m > 0: P m = true and P 0 = false. *)
     assert (Hmneq0 : m <> 0).
     { intro Hm0. subst m. rewrite H0 in Hpm. discriminate Hpm. }
     assert (Hmpos : 0 < m). { lia. }
     (* Stay: controller in CtlReduce for all steps <= m - 1. *)
     assert (Hdone_false : forall j, j <= m - 1 -> Reducer.done (iter Reducer.step j (Ctrl.cu_red s)) = false).
     { intros j Hjle.
       assert (Hjlt : j < m). { lia. }
       pose proof (Hj j Hjlt) as HjP.
       unfold P in HjP.
       exact HjP. }
     pose proof (reduce_stay_when_notdone s (m - 1) Hctl Hproto Hdone_false) as Hstay.
     assert (Hm1le : m - 1 <= m - 1). { lia. }
     pose proof (Hstay (m - 1) Hm1le) as Hstay_m1.
     destruct Hstay_m1 as [Hctl_m1 Hproto_m1].
     (* At step m - 1: the transition fires (P m = true). *)
     exists m.
     split.
     - (* m <= CB_R *)
       lia.
     - (* cu_ctl (iter step m s) = CtlApply *)
       assert (Hdrive : Ctrl.cu_ctl (Ctrl.cu_drive (iter step (m - 1) s)) = CtlReduce).
       { unfold Ctrl.cu_drive.
         rewrite Hctl_m1, Hproto_m1.
         cbn. reflexivity. }
       assert (Hdone_true : Ctrl.ctl_reduce_done (Ctrl.cu_drive (iter step (m - 1) s)) = true).
       { unfold Ctrl.ctl_reduce_done.
         assert (Hred_drive : Ctrl.cu_red (Ctrl.cu_drive (iter step (m - 1) s))
                            = Reducer.step (Ctrl.cu_red (iter step (m - 1) s))).
         { unfold Ctrl.cu_drive.
           rewrite Hctl_m1, Hproto_m1.
           cbn. reflexivity. }
         rewrite Hred_drive.
         pose proof (reduce_bridge s (m - 1) Hctl Hproto
                    (fun j Hj => proj1 (Hstay j Hj))) as Hbr.
         rewrite Hbr.
         assert (HstepS : Reducer.step (iter Reducer.step (m - 1) (Ctrl.cu_red s))
                       = iter Reducer.step m (Ctrl.cu_red s)).
         { assert (HmS : m = S (m - 1)). { lia. }
           assert (Hrhs : iter Reducer.step m (Ctrl.cu_red s)
                        = iter Reducer.step (S (m - 1)) (Ctrl.cu_red s)).
           { rewrite HmS at 1. reflexivity. }
           rewrite Hrhs.
           cbn.
           rewrite (iter_comm _ Reducer.step (m - 1) (Ctrl.cu_red s)).
           reflexivity. }
         rewrite HstepS.
         unfold P in Hpm.
         exact Hpm. }
       (* Normalize iter step m s to step (iter step (m-1) s) (m = S (m-1)). *)
       assert (HmS2 : m = S (m - 1)). { lia. }
       rewrite HmS2 at 1.
       rewrite (iter_S _ step (m - 1) s).
       rewrite (iter_comm _ step (m - 1) s).
       rewrite (step_ctl (iter step (m - 1) s)).
       unfold Ctrl.ctl_next_phase.
       rewrite Hdrive.
       cbn.
       rewrite Hdone_true.
       cbn.
       reflexivity.
   Qed.


   (** [apply_stay_when_notdone]: while the processor's [done] window stays
       [false] along the [Processor.step] trajectory (for all steps [j <= k]),
       the controller stays in [CtlApply] (for all composite steps
       [j <= k]). The [CtlApply -> CtlFree1] transition at composite step
       [j+1] is gated on [done (Processor.step (cu_proc (iter step j s)))], which
       the [apply_bridge] pins to [done (iter Processor.step (S j) (cu_proc s))];
       so the transition cannot fire while [done] is [false]. The
       protocol-local state is [PLNone] throughout (the [CtlApply] branch of
       [cu_drive] keeps it [PLNone]). Mirrors [reduce_stay_when_notdone]. *)
   Lemma apply_stay_when_notdone (s : t) (k : nat) :
     Ctrl.cu_ctl s = CtlApply ->
     Ctrl.cu_proto s = Ctrl.PLNone ->
     (forall j, j <= k -> Processor.done (iter Processor.step j (Ctrl.cu_proc s)) = false) ->
     (forall j, j <= k -> Ctrl.cu_ctl (iter step j s) = CtlApply /\
                           Ctrl.cu_proto (iter step j s) = Ctrl.PLNone).
   Proof.
     intros Hctl Hproto Hdone.
     induction k as [| k IH]; intros j Hjle.
     - (* k = 0: j = 0, the entry state. *)
       assert (Hj0 : j = 0). { lia. }
       subst j. split; auto.
     - (* k = S k: j <= S k. *)
       assert (Hjle' : j <= k \/ j = S k). { lia. }
       destruct Hjle' as [Hjle' | Hjle'].
       + (* j <= k: IH. *)
         assert (Hdone_k : forall j0, j0 <= k -> Processor.done (iter Processor.step j0 (Ctrl.cu_proc s)) = false).
         { intros j0 Hj0.
           assert (Hj0S : j0 <= S k). { lia. }
           exact (Hdone j0 Hj0S). }
         exact (IH Hdone_k j Hjle').
       + (* j = S k: show the transition at step k does not fire. *) {
         subst j.
         assert (Hdone_k : forall j0, j0 <= k -> Processor.done (iter Processor.step j0 (Ctrl.cu_proc s)) = false).
         { intros j0 Hj0.
           assert (Hj0S : j0 <= S k). { lia. }
           exact (Hdone j0 Hj0S). }
         assert (Hk : Ctrl.cu_ctl (iter step k s) = CtlApply).
         { exact (proj1 (IH Hdone_k k (le_n k))). }
         assert (Hkproto : Ctrl.cu_proto (iter step k s) = Ctrl.PLNone).
         { exact (proj2 (IH Hdone_k k (le_n k))). }
         (* The driven state stays in CtlApply / PLNone. *)
         assert (Hdrive : Ctrl.cu_ctl (Ctrl.cu_drive (iter step k s)) = CtlApply).
         { unfold Ctrl.cu_drive.
           rewrite Hk, Hkproto.
           cbn. reflexivity. }
         (* The reducer's done window after one more Processor.step is false. *)
         assert (Hdone_false : Ctrl.ctl_apply_done (Ctrl.cu_drive (iter step k s)) = false).
         { unfold Ctrl.ctl_apply_done.
           (* cu_drive steps the processor: cu_proc (cu_drive st) = Processor.step (cu_proc st). *)
           assert (Hred_drive : Ctrl.cu_proc (Ctrl.cu_drive (iter step k s))
                              = Processor.step (Ctrl.cu_proc (iter step k s))).
           { unfold Ctrl.cu_drive.
             rewrite Hk, Hkproto.
             cbn. reflexivity. }
           rewrite Hred_drive.
           (* Bridge: cu_proc (iter step k s) = iter Processor.step k (cu_proc s). *)
           pose proof (apply_bridge s k Hctl Hproto
                      (fun j Hj => proj1 (IH Hdone_k j Hj))) as Hbr.
           rewrite Hbr.
           (* Processor.step (iter Processor.step k s0) = iter Processor.step (S k) s0. *)
           assert (HstepS : Processor.step (iter Processor.step k (Ctrl.cu_proc s))
                         = iter Processor.step (S k) (Ctrl.cu_proc s)).
           { cbn.
             rewrite (iter_comm _ Processor.step k (Ctrl.cu_proc s)).
             reflexivity. }
           rewrite HstepS.
           (* Hdone with j = S k: S k <= S k. *)
           rewrite (Hdone (S k) (le_n (S k))).
           cbn. reflexivity. }
         (* Normalize [iter step (S k) s] to [step (iter step k s)] (plain
            [cbn] does not iota-reduce the nested-recursive [iter]). *)
         rewrite (iter_S _ step k s).
         rewrite (iter_comm _ step k s).
         (* step_ctl: the next phase is CtlApply (done = false). *)
         rewrite (step_ctl (iter step k s)).
         unfold Ctrl.ctl_next_phase.
         rewrite Hdrive.
         cbn.
         rewrite Hdone_false.
         cbn.
         split.
         - (* cu_ctl = CtlApply *)
           reflexivity.
         - (* cu_proto = PLNone: step keeps the driven state (done = false),
              and cu_drive keeps PLNone in the CtlApply branch. *)
           assert (Hstep_eq : step (iter step k s) = Ctrl.cu_drive (iter step k s)).
           { rewrite (step_apply_eval (iter step k s) Hdrive).
             cbn. rewrite Hdone_false. cbn. reflexivity. }
           rewrite Hstep_eq.
           unfold Ctrl.cu_drive.
           rewrite Hk, Hkproto.
           cbn. reflexivity. }
   Qed.

    (** [apply_to_free1]: from [CtlApply] (with the processor not done), the
        machine reaches [CtlFree1] at some step n > 0, within
        [Processor.cycle_bound (cu_proc s)] cycles. Provides the **bound**
        (n <= cycle_bound), the **stay property** (controller in [CtlApply]
        for all k < n), the **controller transition** (to [CtlFree1] at step
        n), and the **proto transition** (to [PLFree (init_free_proto ...)]
        at step n). This is the reusable core of the CtlApply -> CtlFree1
        transition: the reducer's [progress] law bounds the [Processor.step]
        trajectory at which [done] becomes true; [done_sticky] makes that
        predicate monotone, so [first_true] finds the first such step [m];
        the stay lemma keeps the controller in [CtlApply] for all steps < m;
        at step m the [CtlApply -> CtlFree1] transition fires. *)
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
      intros Hctl Hproto Hpd.
      (* Processor.progress: done becomes true within CB_P cycles. *)
      pose proof (Processor.progress (Ctrl.cu_proc s) Hpd) as Hprog.
      destruct Hprog as [n0 [Hn0le Hn0]].
      (* P j = the processor's done window at processor step j. *)
      set (P := fun j : nat => Processor.done (iter Processor.step j (Ctrl.cu_proc s))).
      assert (H0 : P 0 = false).
      { unfold P. cbn. exact Hpd. }
      assert (Hpn0 : P n0 = true).
      { unfold P. exact Hn0. }
      (* P is monotone (done_sticky). *)
      assert (Hmono : forall k, P k = true -> P (S k) = true).
      { intros k Hpk.
        pose proof (Processor.done_sticky (iter Processor.step k (Ctrl.cu_proc s)) Hpk) as Hst.
        unfold P.
        assert (Hiter : Processor.done (iter Processor.step (S k) (Ctrl.cu_proc s))
                     = Processor.done (Processor.step (iter Processor.step k (Ctrl.cu_proc s)))).
        { assert (iter_S : forall (A : Type) (f : A -> A) (n' : nat) (a : A),
            iter f (S n') a = iter f n' (f a)).
          { intros. reflexivity. }
          assert (iter_comm : forall (A : Type) (g : A -> A) (kk : nat) (a : A),
            iter g kk (g a) = g (iter g kk a)).
          { intros A g kk a.
            revert a. induction kk; intros a; cbn; auto. }
          rewrite (iter_S _ Processor.step k (Ctrl.cu_proc s)).
          rewrite (iter_comm _ Processor.step k (Ctrl.cu_proc s)).
          reflexivity. }
        rewrite Hiter.
        exact Hst. }
      pose proof (first_true P n0 Hmono H0 Hpn0) as Hfirst.
      destruct Hfirst as [m [Hm [Hpm Hj]]].
      (* m > 0: P m = true and P 0 = false. *)
      assert (Hmneq0 : m <> 0).
      { intro Hm0. subst m. rewrite H0 in Hpm. discriminate Hpm. }
      assert (Hmpos : 0 < m). { lia. }
      (* Stay: controller in CtlApply for all steps <= m - 1. *)
      assert (Hdone_false : forall j, j <= m - 1 -> Processor.done (iter Processor.step j (Ctrl.cu_proc s)) = false).
      { intros j Hjle.
        assert (Hjlt : j < m). { lia. }
        pose proof (Hj j Hjlt) as HjP.
        unfold P in HjP.
        exact HjP. }
      pose proof (apply_stay_when_notdone s (m - 1) Hctl Hproto Hdone_false) as Hstay.
      (* Stay property: forall k, k < m -> cu_ctl (iter step k s) = CtlApply. *)
      assert (Hstay_lt : forall k, k < m -> Ctrl.cu_ctl (iter step k s) = CtlApply).
      { intros k Hk.
        assert (Hkle : k <= m - 1). { lia. }
        pose proof (Hstay k Hkle) as Hsk.
        exact (proj1 Hsk). }
      (* At step m - 1: the controller is CtlApply and proto is PLNone. *)
      assert (Hm1le : m - 1 <= m - 1). { lia. }
      pose proof (Hstay (m - 1) Hm1le) as Hstay_m1.
      destruct Hstay_m1 as [Hctl_m1 Hproto_m1].
      (* st = the state just before the transition. *)
      set (st := iter step (m - 1) s).
      (* cu_drive st is still in CtlApply. *)
      assert (Hdrive : Ctrl.cu_ctl (Ctrl.cu_drive st) = CtlApply).
      { change (Ctrl.cu_ctl (Ctrl.cu_drive st))
        with (Ctrl.cu_ctl (Ctrl.cu_drive (iter step (m - 1) s))).
        unfold Ctrl.cu_drive.
        rewrite Hctl_m1, Hproto_m1.
        cbn. reflexivity. }
      (* The processor is done at the driven state. *)
      assert (Hdone_true : Ctrl.ctl_apply_done (Ctrl.cu_drive st) = true).
      { unfold Ctrl.ctl_apply_done.
        assert (Hred_drive : Ctrl.cu_proc (Ctrl.cu_drive st)
                           = Processor.step (Ctrl.cu_proc st)).
        { change (Ctrl.cu_proc (Ctrl.cu_drive st))
          with (Ctrl.cu_proc (Ctrl.cu_drive (iter step (m - 1) s))).
          change (Processor.step (Ctrl.cu_proc st))
          with (Processor.step (Ctrl.cu_proc (iter step (m - 1) s))).
          unfold Ctrl.cu_drive.
          rewrite Hctl_m1, Hproto_m1.
          cbn. reflexivity. }
        rewrite Hred_drive.
        pose proof (apply_bridge s (m - 1) Hctl Hproto
                   (fun j Hj => proj1 (Hstay j Hj))) as Hbr.
        change (Processor.done (Processor.step (Ctrl.cu_proc st)))
        with (Processor.done (Processor.step (Ctrl.cu_proc (iter step (m - 1) s)))).
        rewrite Hbr.
        assert (HstepS : Processor.step (iter Processor.step (m - 1) (Ctrl.cu_proc s))
                      = iter Processor.step m (Ctrl.cu_proc s)).
        { assert (HmS : m = S (m - 1)). { lia. }
          assert (Hrhs : iter Processor.step m (Ctrl.cu_proc s)
                       = iter Processor.step (S (m - 1)) (Ctrl.cu_proc s)).
          { rewrite HmS at 1. reflexivity. }
          rewrite Hrhs.
          cbn.
          assert (iter_comm : forall (A : Type) (g : A -> A) (kk : nat) (a : A),
            iter g kk (g a) = g (iter g kk a)).
          { intros A g kk a.
            revert a. induction kk; intros a; cbn; auto. }
          rewrite (iter_comm _ Processor.step (m - 1) (Ctrl.cu_proc s)).
          reflexivity. }
        rewrite HstepS.
        unfold P in Hpm.
        exact Hpm. }
      (* iter step m s = step st (m = S (m-1), by iter_S + iter_comm). *)
      assert (Hmstep : iter step m s = step st).
      { assert (HmS : m = S (m - 1)). { lia. }
        rewrite HmS.
        assert (iter_S : forall (A : Type) (f : A -> A) (n' : nat) (a : A),
          iter f (S n') a = iter f n' (f a)).
        { intros. reflexivity. }
        assert (iter_comm : forall (A : Type) (g : A -> A) (kk : nat) (a : A),
          iter g kk (g a) = g (iter g kk a)).
        { intros A g kk a.
          revert a. induction kk; intros a; cbn; auto. }
        rewrite (iter_S _ step (m - 1) s).
        rewrite (iter_comm _ step (m - 1) s).
        reflexivity. }
      exists m.
      (* 0 < m. *)
      constructor.
      exact Hmpos.
      (* m <= Processor.cycle_bound (cu_proc s). *)
      constructor.
      apply Nat.le_trans with n0.
      exact Hm.
      exact Hn0le.
      (* Stay property. *)
      constructor.
      exact Hstay_lt.
      (* cu_ctl (iter step m s) = CtlFree1. *)
      constructor.
      rewrite Hmstep.
      rewrite (step_ctl st).
      unfold Ctrl.ctl_next_phase.
      rewrite Hdrive.
      cbn.
      rewrite Hdone_true.
      cbn.
      reflexivity.
      (* cu_proto (iter step m s) = PLFree (init_free_proto (iter step m s)). *)
      rewrite Hmstep.
      rewrite (step_apply_eval st Hdrive).
      rewrite Hdone_true.
      cbn.
      (* LHS = PLFree (init_free_proto (cu_drive st)).
         RHS = PLFree (init_free_proto (step st)).
         Unfold step st to mkCuState ... and reduce. *)
      unfold step.
      cbn.
      reflexivity.
    Qed.

    (** [alloc1_stay_when_waiting1]: while the alloc protocol's aux state stays
        at [Waiting1] (progress < 1, i.e. [pa_is_waiting2 = false]) along the
        [alloc_traj] trajectory (from the entry joint state [ast], live
        allocator [cu_alloc s]), the composite controller stays in
        [CtlAlloc1]. The [CtlAlloc1 -> CtlAlloc2] transition is gated on
        [ctl_alloc1_done], which equals [pa_is_waiting2] of the driven joint
        state; so the transition cannot fire while the aux is [Waiting1].
        Clone of [free1_stay_when_pending] for the Alloc protocol. *)
    Lemma alloc1_stay_when_waiting1 (s : t) (ast : Ctrl.PA.state) (k : nat) :
      Ctrl.cu_ctl s = CtlAlloc1 ->
      Ctrl.cu_proto s = Ctrl.PLAlloc ast ->
      (forall j, j <= k -> pa_is_waiting2 (fst (alloc_traj ast (Ctrl.cu_alloc s) j)) = false) ->
      (forall j, j <= k -> Ctrl.cu_ctl (iter step j s) = CtlAlloc1).
    Proof.
      intros Hctl Hproto Haux.
      induction k as [| k' IH].
      - (* k = 0: the controller is in CtlAlloc1 at step 0. *)
        intros j Hj.
        assert (Hj0 : j = 0). { lia. }
        subst j.
        assumption.
      - (* k = S k'. *)
        assert (Hauxk : forall j, j <= k' ->
                        pa_is_waiting2 (fst (alloc_traj ast (Ctrl.cu_alloc s) j)) = false).
        { intros jj Hjj. apply Haux. lia. }
        intros j Hj.
        assert (Hj' : j <= k' \/ j = S k'). { lia. }
        destruct Hj' as [Hjle | HjS].
        + (* j <= k': use the IH. *)
          exact (IH Hauxk j Hjle).
        + (* j = S k': the controller is in CtlAlloc1 at step k' and does not
             advance (the aux is Waiting1 at step S k'). *)
          subst j.
          assert (Hstayk : Ctrl.cu_ctl (iter step k' s) = CtlAlloc1).
          { exact (IH Hauxk k' (le_n k')). }
          pose proof (alloc1_bridge s ast k' Hctl Hproto (fun kk Hkk => IH Hauxk kk Hkk))
            as Hbridge.
          repeat (rewrite let_pair_eq in Hbridge).
          cbn in Hbridge.
          destruct Hbridge as [Hproto' Halloc'].
          assert (Hpr : Ctrl.cu_proto (Ctrl.cu_drive (iter step k' s))
                     = Ctrl.PLAlloc (fst (alloc_traj ast (Ctrl.cu_alloc s) (S k')))).
          { unfold Ctrl.cu_drive.
            cbn.
            rewrite Hstayk.
            rewrite Hproto'.
            cbn.
            rewrite Halloc'.
            cbn.
            repeat (rewrite let_pair_eq).
            cbn.
            reflexivity. }
          assert (Hnotdone : Ctrl.ctl_alloc1_done (Ctrl.cu_drive (iter step k' s)) = false).
          { unfold Ctrl.ctl_alloc1_done, Ctrl.alloc_aux.
            rewrite Hpr.
            cbn.
            assert (HauxS : pa_is_waiting2 (fst (alloc_traj ast (Ctrl.cu_alloc s) (S k'))) = false).
            { apply Haux. lia. }
            unfold pa_is_waiting2, pa_aux in HauxS.
            exact HauxS. }
          assert (Hph : Ctrl.cu_ctl (Ctrl.cu_drive (iter step k' s)) = CtlAlloc1).
          { unfold Ctrl.cu_drive.
            cbn.
            rewrite Hstayk.
            rewrite Hproto'.
            cbn.
            repeat (rewrite let_pair_eq).
            cbn.
            reflexivity. }
          rewrite (iter_S _ step k' s).
          rewrite (iter_comm _ step k' s).
          rewrite (step_alloc1_eval (iter step k' s) Hph).
          rewrite Hnotdone.
          cbn.
          exact Hph.
    Qed.

    (** [alloc2_stay_when_waiting2]: while the second alloc protocol's aux has
        not yet reached [Ready] (progress >= 2), the controller stays in
        [CtlAlloc2]. Clone of [free2_stay_when_pending] for the Alloc
        protocol. *)
    Lemma alloc2_stay_when_waiting2 (s : t) (ast : Ctrl.PA.state) (k : nat) :
      Ctrl.cu_ctl s = CtlAlloc2 ->
      Ctrl.cu_proto s = Ctrl.PLAlloc ast ->
      (forall j, j <= k -> pa_is_ready (fst (alloc_traj ast (Ctrl.cu_alloc s) j)) = false) ->
      (forall j, j <= k -> Ctrl.cu_ctl (iter step j s) = CtlAlloc2).
    Proof.
      intros Hctl Hproto Haux.
      induction k as [| k' IH].
      - (* k = 0: the controller is in CtlAlloc2 at step 0. *)
        intros j Hj.
        assert (Hj0 : j = 0). { lia. }
        subst j.
        assumption.
      - (* k = S k'. *)
        assert (Hauxk : forall j, j <= k' ->
                        pa_is_ready (fst (alloc_traj ast (Ctrl.cu_alloc s) j)) = false).
        { intros jj Hjj. apply Haux. lia. }
        intros j Hj.
        assert (Hj' : j <= k' \/ j = S k'). { lia. }
        destruct Hj' as [Hjle | HjS].
        + (* j <= k': use the IH. *)
          exact (IH Hauxk j Hjle).
        + (* j = S k': the controller is in CtlAlloc2 at step k' and does not
             advance (the aux is not Ready at step S k'). *)
          subst j.
          assert (Hstayk : Ctrl.cu_ctl (iter step k' s) = CtlAlloc2).
          { exact (IH Hauxk k' (le_n k')). }
          pose proof (alloc2_bridge s ast k' Hctl Hproto (fun kk Hkk => IH Hauxk kk Hkk))
            as Hbridge.
          repeat (rewrite let_pair_eq in Hbridge).
          cbn in Hbridge.
          destruct Hbridge as [Hproto' Halloc'].
          assert (Hpr : Ctrl.cu_proto (Ctrl.cu_drive (iter step k' s))
                     = Ctrl.PLAlloc (fst (alloc_traj ast (Ctrl.cu_alloc s) (S k')))).
          { unfold Ctrl.cu_drive.
            cbn.
            rewrite Hstayk.
            rewrite Hproto'.
            cbn.
            rewrite Halloc'.
            cbn.
            repeat (rewrite let_pair_eq).
            cbn.
            reflexivity. }
          assert (Hnotdone : Ctrl.ctl_alloc2_done (Ctrl.cu_drive (iter step k' s)) = false).
          { unfold Ctrl.ctl_alloc2_done, Ctrl.alloc_aux.
            rewrite Hpr.
            cbn.
            assert (HauxS : pa_is_ready (fst (alloc_traj ast (Ctrl.cu_alloc s) (S k'))) = false).
            { apply Haux. lia. }
            unfold pa_is_ready, pa_aux in HauxS.
            exact HauxS. }
          assert (Hph : Ctrl.cu_ctl (Ctrl.cu_drive (iter step k' s)) = CtlAlloc2).
          { unfold Ctrl.cu_drive.
            cbn.
            rewrite Hstayk.
            rewrite Hproto'.
            cbn.
            repeat (rewrite let_pair_eq).
            cbn.
            reflexivity. }
          rewrite (iter_S _ step k' s).
          rewrite (iter_comm _ step k' s).
          rewrite (step_alloc2_eval (iter step k' s) Hph).
          rewrite Hnotdone.
          cbn.
          exact Hph.
    Qed.

    (** [alloc1_progress]: from a well-configured [CtlAlloc1] entry state whose
        proto is the freshly initialized alloc protocol, the composite machine
        reaches [CtlAlloc2] within [PA.Rp.cycle_bound (PA.Rp.step (cu_alloc s)
        None) (Some 1) + 3] steps. Clone of [free1_progress] for the Alloc
        protocol, with the OOM guard: the alloc response must be [AOk] (not
        [AOom]) for the aux to advance, established via
        [alloc_out_correct_on_traj] + [idle_preserves_alloc] + [a1ok]. *)
    Lemma alloc1_progress (s : t) :
      well_configured s ->
      Ctrl.cu_ctl s = CtlAlloc1 ->
      Ctrl.cu_proto s = Ctrl.PLAlloc (Ctrl.init_alloc_proto s) ->
      exists n,
        n <= Ctrl.PA.Rp.cycle_bound (Ctrl.PA.Rp.step (Ctrl.cu_alloc s) None) (Some 1) + 3
        /\ Ctrl.cu_ctl (iter step n s) = CtlAlloc2
        /\ (forall k, k < n -> Ctrl.cu_ctl (iter step k s) = CtlAlloc1)
        /\ exists (ast0' : Ctrl.PA.state) (a1 : nat),
             Ctrl.cu_proto (iter step n s) = Ctrl.PLAlloc ast0'
             /\ pa_aux ast0' = Waiting2 (a1, 1)
             /\ fst (fst ast0') = Ctrl.PA.CheckReady.
    Proof.
      intros Hwc Hctl Hproto.
      set (ast0 := Ctrl.init_alloc_proto s).
      change (Ctrl.PLAlloc (Ctrl.init_alloc_proto s)) with (Ctrl.PLAlloc ast0) in Hproto.
      (* Extract the quiescence facts from well_configured (CtlAlloc1 case: 8 conjuncts). *)
      unfold well_configured in Hwc.
      rewrite Hctl in Hwc.
      cbn in Hwc.
      destruct Hwc as [Hidle [Hidle2 [Hidle_free [Hsz [Hbusy [Hpd [Ha1ok [Ha2ok _]]]]]]]].
      (* Hsz : alloc_size s = 1. The entry aux is Waiting1 (alloc_size s) = Waiting1 1. *)
      assert (Hast0 : ast0 = (Ctrl.PA.CheckReady, Waiting1 1, Ctrl.cu_alloc s)).
      { unfold ast0, Ctrl.init_alloc_proto.
        cbn.
        rewrite Hsz.
        reflexivity. }
      (* The alloc request. *)
      assert (Hreq : Ctrl.PA.Rq.req (Waiting1 1) = Some 1).
      { cbn. reflexivity. }
      (* pprogress: the protocol reaches Done within the bound (c is the FIRST Done). *)
      pose proof (Ctrl.PA.pprogress (Waiting1 1) (Ctrl.cu_alloc s)
                 (Ctrl.PA.Rp.step (Ctrl.cu_alloc s) None) 1 Hreq Hidle2) as Hprog.
      destruct Hprog as [c [Hcb [Hdone [Hcpos [Hconn [Hph_c' Hfirst]]]]]].
      set (P := fun j : nat => pa_is_waiting2 (fst (alloc_traj ast0 (Ctrl.cu_alloc s) j))).
      (* P 0 = false: the aux is Waiting1 at step 0. *)
      assert (H0 : P 0 = false).
      { unfold P.
        assert (Hbase : alloc_traj ast0 (Ctrl.cu_alloc s) 0 = (ast0, Ctrl.cu_alloc s)).
        { reflexivity. }
        rewrite Hbase.
        assert (Hfst : fst (ast0, Ctrl.cu_alloc s) = ast0).
        { reflexivity. }
        rewrite Hfst.
        assert (Haux : pa_aux ast0 = Waiting1 1).
        { unfold pa_aux.
          rewrite Hast0.
          cbn.
          reflexivity. }
        unfold pa_is_waiting2.
        rewrite Haux.
        cbn.
        reflexivity. }
      (* Monotonicity: the aux, once waiting2, stays waiting2 along alloc_traj. *)
      assert (Hmono : forall k, P k = true -> P (S k) = true).
      { intros k Hpk.
        unfold P.
        rewrite (alloc_traj_S ast0 (Ctrl.cu_alloc s) k).
        repeat (rewrite let_pair_eq).
        cbn.
        apply pa_is_waiting2_mono.
        exact Hpk. }
      (* c > 0 (PQ 0 is Request, not Done) + expand PQ … c via PQ_S. *)
      destruct c as [| c'].
      * (* c = 0: PQ … 0 is in the Request phase, not Done. Contradiction. *)
        cbn in Hdone.
        exfalso.
        apply Hdone.
      * (* c = S c'. *)
        set (live0 := Ctrl.PA.Rp.step (Ctrl.cu_alloc s) None).
        set (f := fun s' : Alloc.t => Ctrl.PA.Rp.step s' (Some 1)).
        change (Ctrl.PA.Rp.step (Ctrl.cu_alloc s) None) with live0 in Hdone.
        set (live_c := iter f (S c') live0).
        pose proof (PA_PQ_S (Waiting1 1) (Ctrl.cu_alloc s) live0 c') as Hexp.
        unfold Ctrl.PA.is_done_at in Hdone.
        rewrite Hexp in Hdone.
        repeat (rewrite let_pair_eq in Hdone).
        destruct (Ctrl.PA.PQ (Waiting1 1) (Ctrl.cu_alloc s) live0 c')
          as [state_c' live_prev] eqn:Hdestr.
        destruct state_c' as [ph_rq alloc_c].
        destruct ph_rq as [ph rq_c].
        (* Hlive: the live allocator at step c' is the held-request iter trajectory. *)
        assert (Hlive : live_prev = iter f c' live0).
        { assert (Hsub' : S c' - 1 = c').
          { cbn. rewrite Nat.sub_0_r. reflexivity. }
          rewrite Hsub' in Hconn.
          change (Ctrl.PA.Rp.step (Ctrl.cu_alloc s) None) with live0 in Hconn.
          assert (Hsnd : snd (Ctrl.PA.PQ (Waiting1 1) (Ctrl.cu_alloc s) live0 c') = live_prev).
          { rewrite Hdestr. simpl. reflexivity. }
          rewrite Hsnd in Hconn.
          exact Hconn. }
        (* G5 fix: the aux at PQ c' is the initial aux (no Done before c'). *)
        assert (Hprem : forall c'', c'' < c' -> ~ Ctrl.PA.is_done_at (Waiting1 1) (Ctrl.cu_alloc s) live0 c'').
        { intros c'' Hlt.
          apply Hfirst.
          lia. }
        pose proof (pa_pq_no_done_before_impl_initial_aux (Waiting1 1) (Ctrl.cu_alloc s) live0 c' Hprem) as Haux_init.
        assert (Hrq_c : rq_c = snd (fst (fst (Ctrl.PA.PQ (Waiting1 1) (Ctrl.cu_alloc s) live0 c')))).
        { rewrite Hdestr. cbn. reflexivity. }
        rewrite <- Hrq_c in Haux_init.
        (* Haux_init : rq_c = Waiting1 1. *)
        destruct ph as [ | | | ].
        + (* CheckReady: pstep goes to Request/CheckReady, never Done. Contradiction. *)
          unfold Ctrl.PA.pstep in Hdone.
          cbn in Hdone.
          exfalso.
          assert (Hcr : match (if (match Ctrl.PA.Rq.req rq_c with Some _ => true | None => false end && negb (Ctrl.PA.Rp.in_flight live_prev)) then Ctrl.PA.Request else Ctrl.PA.CheckReady) with Ctrl.PA.Done => True | _ => False end = False).
          { destruct (Ctrl.PA.Rq.req rq_c).
            - destruct (Ctrl.PA.Rp.in_flight live_prev).
              + cbn. reflexivity.
              + cbn. reflexivity.
            - cbn. reflexivity. }
          rewrite Hcr in Hdone. apply Hdone.
        + (* Request: pstep goes to Done iff the response is available. *)
          subst rq_c.
          unfold Ctrl.PA.pstep in Hdone.
          cbn in Hdone.
          (* Hdone = match (if alloc_out live_prev (Some 1) None = Some _ then Done else Wait)
             with Done => True | _ => False end. *)
          (* Hout_prev: the response is available at step c'. *)
          assert (Hout_prev : exists r, Ctrl.PA.Rp.out live_prev (Some 1) = Some r).
          { destruct (Ctrl.PA.Rp.out live_prev (Some 1)) as [r' | ] eqn:Hout.
            - eexists r'. reflexivity.
            - exfalso. cbn in Hdone. exact Hdone. }
          destruct Hout_prev as [r_prev Hr_prev].
          (* C: response available at step S c' (by stability from c'). *)
          assert (Hout_c : Ctrl.PA.Rp.out (iter f (S c') live0) (Some 1) = Some r_prev).
          { unfold Ctrl.PA.Rp.out in Hr_prev.
            rewrite Hlive in Hr_prev.
            change (iter f c' live0) with
                   (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) c' live0) in Hr_prev.
            assert (Hle : c' <= S c'). { lia. }
            pose proof (Alloc.stable_alloc live0 (Some 1) None c' (S c') Hle) as Hstable.
            destruct (Alloc.alloc_out (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) c' live0) (Some 1) None) as [r | ] eqn:Hout0.
            + (* Some r: the response is available at c'; by stability it is at S c'. *)
              cbn in Hstable.
              unfold Ctrl.PA.Rp.out.
              change (iter f (S c') live0) with
                     (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) (S c') live0).
              assert (iter_S : forall (A : Type) (f : A -> A) (n' : nat) (a : A),
                       iter f (S n') a = iter f n' (f a)).
              { intros. reflexivity. }
              rewrite (iter_S _ (fun s' : Alloc.t => Alloc.step s' (Some 1) None) c' live0).
              rewrite Hstable.
              exact Hr_prev.
            + (* None: contradicts Hr_prev (the response is Some r_prev at c'). *)
              exfalso.
              discriminate Hr_prev. }
          (* OOM GUARD: the response is AOk (not AOom). This is the KEY difference
             from free1_progress. Use alloc_out_correct_on_traj + idle_preserves_alloc
             + a1ok. *)
          assert (Hoom : r_prev <> Allocator.AOom).
          { assert (Hcorr : r_prev = snd (Alloc.alloc live0 1)).
            { apply (Ctrl.PA.Rp.alloc_out_correct_on_traj live0 1 (S c') r_prev).
              change (iter (fun s' : Alloc.t => Ctrl.PA.Rp.step s' (Some 1)) (S c') live0) with (iter f (S c') live0).
              exact Hout_c. }
            pose proof (Alloc.idle_preserves_alloc (Ctrl.cu_alloc s) 1 Hidle Hidle_free) as Hipa.
            change (Alloc.step (Ctrl.cu_alloc s) None None) with live0 in Hipa.
            rewrite Hipa in Hcorr.
            intro Hoom0.
            rewrite Hcorr in Hoom0.
            apply Ha1ok.
            exact Hoom0. }
          (* F: aux waiting2 at PQ (c+1). The aux at PQ … c is Waiting1 1,
             so the Done->CheckReady pstep consumes AOk and sets the aux to
             Waiting2. (The OOM guard Hoom ensures the response is AOk, not AOom.) *)
          assert (Haux_loaded : pa_is_waiting2 (fst (Ctrl.PA.PQ (Waiting1 1) (Ctrl.cu_alloc s)
                                                              live0 ((S c') + 1))) = true).
          { unfold pa_is_waiting2.
            rewrite (Nat.add_1_r (S c')).
            pose proof (PA_PQ_S (Waiting1 1) (Ctrl.cu_alloc s) live0 (S c')) as Hexp2.
            rewrite Hexp2.
            repeat (rewrite let_pair_eq).
            rewrite Hexp.
            repeat (rewrite let_pair_eq).
            unfold Ctrl.PA.pstep.
            cbn.
            rewrite Hr_prev.
            cbn.
            assert (iter_S : forall (A : Type) (f : A -> A) (n' : nat) (a : A),
                     iter f (S n') a = iter f n' (f a)).
            { intros. reflexivity. }
            assert (iter_comm : forall (A : Type) (h : A -> A) (k : nat) (a : A),
                     iter h k (h a) = h (iter h k a)).
            { intros A h k a. revert a. induction k; intros a; cbn; auto. }
            assert (HliveS : Ctrl.PA.Rp.step live_prev (Some 1) = iter f (S c') live0).
            { change (Ctrl.PA.Rp.step live_prev (Some 1)) with (f live_prev).
              rewrite Hlive.
              rewrite (iter_S _ f c' live0).
              rewrite (iter_comm _ f c' live0).
              reflexivity. }
            rewrite HliveS.
            rewrite Hout_c.
            cbn.
            destruct r_prev as [a1 | ].
            - (* r_prev = AOk a1: consume = Waiting2 (a1, 1), progress 1. *)
              cbn. reflexivity.
            - (* r_prev = AOom: contradicts Hoom. *)
              exfalso.
              apply Hoom.
              reflexivity. }
          (* G: P (c+2) = true. *)
          assert (Hloaded : P ((S c') + 2) = true).
          { unfold P.
            assert (Hcnt : (S c') + 2 = S ((S c') + 1)). { lia. }
            rewrite Hcnt.
            pose proof (alloc_traj_from_checkready 1 (Ctrl.cu_alloc s)
                     (Ctrl.cu_alloc s) ((S c') + 1) Hreq Hidle) as Htraj.
            change (Ctrl.PA.Rp.step (Ctrl.cu_alloc s) None) with live0 in Htraj.
            rewrite Hast0.
            rewrite Htraj.
            exact Haux_loaded. }
          (* Tail: first_true, alloc1_stay_when_waiting1, step_alloc1_eval, bound. *)
          pose proof (first_true P ((S c') + 2) Hmono H0 Hloaded) as Hfirst_t.
          destruct Hfirst_t as [m [Hm [Hpm Hj]]].
          assert (Hmneq0 : m <> 0).
          { intro Hm0. subst m. rewrite H0 in Hpm. discriminate Hpm. }
          assert (Hmpos : 0 < m). { lia. }
          assert (Haux_false : forall j, j <= m - 1 -> P j = false).
          { intros j Hjle.
            assert (Hjlt : j < m). { lia. }
            exact (Hj j Hjlt). }
          pose proof (alloc1_stay_when_waiting1 s ast0 (m - 1) Hctl Hproto Haux_false) as Hstay.
          assert (Hm1le : m - 1 <= m - 1). { lia. }
          pose proof (Hstay (m - 1) Hm1le) as Hctl_m1.
          exists m.
          set (CB := Ctrl.PA.Rp.cycle_bound live0 (Some 1)).
          change (Ctrl.PA.Rp.cycle_bound (Ctrl.PA.Rp.step (Ctrl.cu_alloc s) None) (Some 1) + 3) with (CB + 3).
          change (Ctrl.PA.Rp.cycle_bound (Ctrl.PA.Rp.step (Ctrl.cu_alloc s) None) (Some 1)) with CB in Hcb.
          split.
          { assert (Hmid : S c' + 2 <= CB + 3).
            { lia. }
            exact (Nat.le_trans _ _ _ Hm Hmid). }
          (* cu_ctl (iter step m s) = CtlAlloc2. *)
          assert (HmS : m = S (m - 1)). { lia. }
          (* Bridge: proto + allocator at step m-1 match the trajectory. *)
          pose proof (alloc1_bridge s ast0 (m - 1) Hctl Hproto Hstay) as Hbr.
          repeat (rewrite let_pair_eq in Hbr).
          cbn in Hbr.
          destruct Hbr as [Hproto_m1 Halloc_m1].
          (* cu_drive advances the proto by one pstep (CtlAlloc1 branch). *)
          assert (Hproto_drive : Ctrl.cu_proto (Ctrl.cu_drive (iter step (m - 1) s))
                         = Ctrl.PLAlloc (fst (alloc_traj ast0 (Ctrl.cu_alloc s) m))).
          { unfold Ctrl.cu_drive.
            rewrite Hctl_m1, Hproto_m1, Halloc_m1.
            repeat (rewrite let_pair_eq).
            pose proof (alloc_traj_S ast0 (Ctrl.cu_alloc s) (m - 1)) as HtrajS.
            assert (Htraj_m : alloc_traj ast0 (Ctrl.cu_alloc s) m
                         = alloc_traj ast0 (Ctrl.cu_alloc s) (S (m - 1))).
            { f_equal. exact HmS. }
            rewrite Htraj_m.
            rewrite HtrajS.
            cbn.
            repeat (rewrite let_pair_eq).
            reflexivity. }
          (* ctl_alloc1_done (cu_drive (iter step (m-1) s)) = true. *)
          assert (Hdone_drive : Ctrl.ctl_alloc1_done (Ctrl.cu_drive (iter step (m - 1) s)) = true).
          { unfold Ctrl.ctl_alloc1_done, Ctrl.alloc_aux.
            rewrite Hproto_drive.
            unfold P in Hpm.
            destruct (pa_aux (fst (alloc_traj ast0 (Ctrl.cu_alloc s) m))) as [n | a1_n | a1_n2] eqn:Haux_eq.
            + (* Waiting1: progress 0, so pa_is_waiting2 = false. Contradicts Hpm. *)
              unfold pa_is_waiting2 in Hpm.
              rewrite Haux_eq in Hpm.
              cbn in Hpm.
              discriminate Hpm.
            + (* Waiting2: progress 1, so pa_is_waiting2 = true. *)
              unfold pa_aux in Haux_eq.
              rewrite Haux_eq.
              cbn.
              reflexivity.
            + (* Ready: progress 2, so pa_is_waiting2 = true. *)
              unfold pa_aux in Haux_eq.
              rewrite Haux_eq.
              cbn.
              reflexivity. }
          (* cu_ctl (cu_drive (iter step (m-1) s)) = CtlAlloc1. *)
          assert (Hph : Ctrl.cu_ctl (Ctrl.cu_drive (iter step (m - 1) s)) = CtlAlloc1).
          { unfold Ctrl.cu_drive.
            rewrite Hctl_m1, Hproto_m1.
            repeat (rewrite let_pair_eq).
            cbn.
            reflexivity. }
          assert (iter_comm : forall (A : Type) (h : A -> A) (k : nat) (a : A),
                   iter h k (h a) = h (iter h k a)).
          { intros A h k a. revert a. induction k; intros a; cbn; auto. }
          pose proof (step_alloc1_eval (iter step (m - 1) s) Hph) as Hsae.
          split.
          { (* B: cu_ctl (iter step m s) = CtlAlloc2. *)
            rewrite HmS.
            cbn.
            rewrite (iter_comm _ step (m - 1) s).
            rewrite Hsae.
            rewrite Hdone_drive.
            cbn.
            reflexivity. }
          split.
          { (* B': ENTRY fact (n is the first step reaching CtlAlloc2). *)
            intros k Hk. apply Hstay. lia. }
          (* C: the GAP-F facts at the CtlAlloc2 entry. *)
          (* Relate the m-th trajectory state to the one pstep from the m-1 state. *)
          assert (Hastm : fst (alloc_traj ast0 (Ctrl.cu_alloc s) m)
                     = fst (Ctrl.PA.pstep (fst (alloc_traj ast0 (Ctrl.cu_alloc s) (m - 1)))
                                        (snd (alloc_traj ast0 (Ctrl.cu_alloc s) (m - 1))))).
          { assert (Htraj_m : alloc_traj ast0 (Ctrl.cu_alloc s) m
                       = alloc_traj ast0 (Ctrl.cu_alloc s) (S (m - 1))).
            { f_equal. exact HmS. }
            rewrite Htraj_m.
            rewrite (alloc_traj_S ast0 (Ctrl.cu_alloc s) (m - 1)).
            repeat (rewrite let_pair_eq).
            cbn.
            reflexivity. }
          (* The initial aux is Waiting1 1. *)
          assert (Haux0 : pa_aux ast0 = Waiting1 1).
          { unfold pa_aux. rewrite Hast0. cbn. reflexivity. }
          (* The aux at m-1 is Waiting1 (P (m-1) = false). *)
          destruct (pa_aux (fst (alloc_traj ast0 (Ctrl.cu_alloc s) (m - 1)))) as [n0 | a1_n0 | a1_n2_0] eqn:Haux_m1_eq.
          - (* Waiting1 n0: proceed. *)
            (* The aux at m is not Ready (one-step from Waiting1 n0). *)
            assert (Hauxm_not_ready : match pa_aux (fst (alloc_traj ast0 (Ctrl.cu_alloc s) m)) with Ready _ => False | _ => True end).
            { rewrite Hastm.
              apply (pa_w1_step_not_ready (fst (alloc_traj ast0 (Ctrl.cu_alloc s) (m - 1)))
                                             (snd (alloc_traj ast0 (Ctrl.cu_alloc s) (m - 1))) n0).
              exact Haux_m1_eq. }
            (* The aux at m is Waiting2 (a1, 1). *)
             assert (Hauxm_w2_1 : exists a1, pa_aux (fst (alloc_traj ast0 (Ctrl.cu_alloc s) m)) = Waiting2 (a1, 1)).
             { destruct (pa_aux (fst (alloc_traj ast0 (Ctrl.cu_alloc s) m))) as [n | a1_n | a1_n2] eqn:Hauxm_eq.
               + (* Waiting1 n: contradicts Hpm (pa_is_waiting2 Waiting1 = false). *)
                 assert (Hpm_false : P m = false).
                 { unfold P. unfold pa_is_waiting2.
                   rewrite Hauxm_eq.
                   cbn.
                   reflexivity. }
                 rewrite Hpm_false in Hpm.
                 discriminate Hpm.
               + (* Waiting2 (a1, n): show n = 1, then eexists a1. *)
                 destruct a1_n as [a1 n].
                 assert (Hn1 : n = 1).
                 { pose proof (pa_aux_always_one ast0 (Ctrl.cu_alloc s) m Haux0) as Halways.
                   specialize (Halways m (Nat.le_refl m)).
                   rewrite Hauxm_eq in Halways.
                   cbn in Halways.
                   exact Halways. }
                 eexists a1.
                 rewrite <- Hn1.
                 unfold pa_aux.
                 reflexivity.
               + (* Ready (a1, n): contradicts pa_w1_step_neq_ready. *)
                 exfalso.
                 destruct a1_n2 as [a1r szr].
                 pose proof (pa_w1_step_neq_ready (fst (alloc_traj ast0 (Ctrl.cu_alloc s) (m - 1)))
                                                (snd (alloc_traj ast0 (Ctrl.cu_alloc s) (m - 1))) n0 Haux_m1_eq) as Hneq.
                 specialize (Hneq a1r szr).
                 apply Hneq.
                 rewrite <- Hastm.
                 exact Hauxm_eq. }
            destruct Hauxm_w2_1 as [a1 Hauxm_eq].
            (* n0 = 1 (size preserved at m-1). *)
            assert (Hn0_1 : n0 = 1).
            { pose proof (pa_aux_always_one ast0 (Ctrl.cu_alloc s) (m - 1) Haux0) as Halways.
              specialize (Halways (m - 1) (Nat.le_refl (m - 1))).
              rewrite Haux_m1_eq in Halways.
              cbn in Halways.
              exact Halways. }
            (* The phase at m-1 was Done (Waiting1 1 -> Waiting2 (a1, 1)). *)
            assert (Hph_m1_done : fst (fst (fst (alloc_traj ast0 (Ctrl.cu_alloc s) (m - 1)))) = Ctrl.PA.Done).
            { apply (pa_aux_w1_to_w2_impl_done (fst (alloc_traj ast0 (Ctrl.cu_alloc s) (m - 1)))
                                                (snd (alloc_traj ast0 (Ctrl.cu_alloc s) (m - 1))) 1 a1).
              - rewrite Haux_m1_eq. rewrite Hn0_1. reflexivity.
              - rewrite <- Hastm. exact Hauxm_eq. }
            (* The phase at m is CheckReady. *)
            assert (Hphase_cr : fst (fst (fst (alloc_traj ast0 (Ctrl.cu_alloc s) m))) = Ctrl.PA.CheckReady).
            { rewrite Hastm.
              apply (pa_phase_checkready_after_done (fst (alloc_traj ast0 (Ctrl.cu_alloc s) (m - 1)))
                                                     (snd (alloc_traj ast0 (Ctrl.cu_alloc s) (m - 1)))).
              exact Hph_m1_done. }
            eexists (fst (alloc_traj ast0 (Ctrl.cu_alloc s) m)).
            eexists a1.
            split.
            { (* cu_proto (iter step m s) = PLAlloc (fst (alloc_traj ... m)). *)
              rewrite HmS. cbn. rewrite (iter_comm _ step (m - 1) s).
              rewrite Hsae. rewrite Hdone_drive. cbn.
              rewrite Hproto_drive.
              (* Bridge the let form back to the fixpoint form (m-1 is not a
                 literal, so the fixpoint does not iota-reduce under
                 conversion): fold the let with [<- alloc_traj_S], then fold
                 [S (m-1)] back to [m] with [<- HmS]. *)
              rewrite <- (alloc_traj_S ast0 (Ctrl.cu_alloc s) (m - 1)).
              rewrite <- HmS.
              reflexivity. }
            split.
            { exact Hauxm_eq. }
            { exact Hphase_cr. }
          - (* Waiting2 (a1, n0): contradicts P (m-1) = false. *)
            exfalso.
            unfold P in Haux_false.
            specialize (Haux_false (m - 1) Hm1le).
            unfold pa_is_waiting2 in Haux_false.
            rewrite Haux_m1_eq in Haux_false.
            cbn in Haux_false.
            discriminate Haux_false.
          - (* Ready (a1, n0): contradicts P (m-1) = false. *)
            exfalso.
            unfold P in Haux_false.
            specialize (Haux_false (m - 1) Hm1le).
            unfold pa_is_waiting2 in Haux_false.
            rewrite Haux_m1_eq in Haux_false.
            cbn in Haux_false.
            discriminate Haux_false.
        + (* Wait: IDENTICAL to the Request branch (same pstep shape). *)
          subst rq_c.
          unfold Ctrl.PA.pstep in Hdone.
          cbn in Hdone.
          assert (Hout_prev : exists r, Ctrl.PA.Rp.out live_prev (Some 1) = Some r).
          { destruct (Ctrl.PA.Rp.out live_prev (Some 1)) as [r' | ] eqn:Hout.
            - eexists r'. reflexivity.
            - exfalso. cbn in Hdone. exact Hdone. }
          destruct Hout_prev as [r_prev Hr_prev].
          assert (Hout_c : Ctrl.PA.Rp.out (iter f (S c') live0) (Some 1) = Some r_prev).
          { unfold Ctrl.PA.Rp.out in Hr_prev.
            rewrite Hlive in Hr_prev.
            change (iter f c' live0) with
                   (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) c' live0) in Hr_prev.
            assert (Hle : c' <= S c'). { lia. }
            pose proof (Alloc.stable_alloc live0 (Some 1) None c' (S c') Hle) as Hstable.
            destruct (Alloc.alloc_out (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) c' live0) (Some 1) None) as [r | ] eqn:Hout0.
            + cbn in Hstable.
              unfold Ctrl.PA.Rp.out.
              change (iter f (S c') live0) with
                     (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) (S c') live0).
              assert (iter_S : forall (A : Type) (f : A -> A) (n' : nat) (a : A),
                       iter f (S n') a = iter f n' (f a)).
              { intros. reflexivity. }
              rewrite (iter_S _ (fun s' : Alloc.t => Alloc.step s' (Some 1) None) c' live0).
              rewrite Hstable.
              exact Hr_prev.
            + exfalso.
              discriminate Hr_prev. }
          assert (Hoom : r_prev <> Allocator.AOom).
          { assert (Hcorr : r_prev = snd (Alloc.alloc live0 1)).
            { apply (Ctrl.PA.Rp.alloc_out_correct_on_traj live0 1 (S c') r_prev).
              change (iter (fun s' : Alloc.t => Ctrl.PA.Rp.step s' (Some 1)) (S c') live0) with (iter f (S c') live0).
              exact Hout_c. }
            pose proof (Alloc.idle_preserves_alloc (Ctrl.cu_alloc s) 1 Hidle Hidle_free) as Hipa.
            change (Alloc.step (Ctrl.cu_alloc s) None None) with live0 in Hipa.
            rewrite Hipa in Hcorr.
            intro Hoom0.
            rewrite Hcorr in Hoom0.
            apply Ha1ok.
            exact Hoom0. }
          assert (Haux_loaded : pa_is_waiting2 (fst (Ctrl.PA.PQ (Waiting1 1) (Ctrl.cu_alloc s)
                                                              live0 ((S c') + 1))) = true).
          { unfold pa_is_waiting2.
            rewrite (Nat.add_1_r (S c')).
            pose proof (PA_PQ_S (Waiting1 1) (Ctrl.cu_alloc s) live0 (S c')) as Hexp2.
            rewrite Hexp2.
            repeat (rewrite let_pair_eq).
            rewrite Hexp.
            repeat (rewrite let_pair_eq).
            unfold Ctrl.PA.pstep.
            cbn.
            rewrite Hr_prev.
            cbn.
            assert (iter_S : forall (A : Type) (f : A -> A) (n' : nat) (a : A),
                     iter f (S n') a = iter f n' (f a)).
            { intros. reflexivity. }
            assert (iter_comm : forall (A : Type) (h : A -> A) (k : nat) (a : A),
                     iter h k (h a) = h (iter h k a)).
            { intros A h k a. revert a. induction k; intros a; cbn; auto. }
            assert (HliveS : Ctrl.PA.Rp.step live_prev (Some 1) = iter f (S c') live0).
            { change (Ctrl.PA.Rp.step live_prev (Some 1)) with (f live_prev).
              rewrite Hlive.
              rewrite (iter_S _ f c' live0).
              rewrite (iter_comm _ f c' live0).
              reflexivity. }
            rewrite HliveS.
            rewrite Hout_c.
            cbn.
            destruct r_prev as [a1 | ].
            - cbn. reflexivity.
            - exfalso.
              apply Hoom.
              reflexivity. }
          assert (Hloaded : P ((S c') + 2) = true).
          { unfold P.
            assert (Hcnt : (S c') + 2 = S ((S c') + 1)). { lia. }
            rewrite Hcnt.
            pose proof (alloc_traj_from_checkready 1 (Ctrl.cu_alloc s)
                     (Ctrl.cu_alloc s) ((S c') + 1) Hreq Hidle) as Htraj.
            change (Ctrl.PA.Rp.step (Ctrl.cu_alloc s) None) with live0 in Htraj.
            rewrite Hast0.
            rewrite Htraj.
            exact Haux_loaded. }
          pose proof (first_true P ((S c') + 2) Hmono H0 Hloaded) as Hfirst_t.
          destruct Hfirst_t as [m [Hm [Hpm Hj]]].
          assert (Hmneq0 : m <> 0).
          { intro Hm0. subst m. rewrite H0 in Hpm. discriminate Hpm. }
          assert (Hmpos : 0 < m). { lia. }
          assert (Haux_false : forall j, j <= m - 1 -> P j = false).
          { intros j Hjle.
            assert (Hjlt : j < m). { lia. }
            exact (Hj j Hjlt). }
          pose proof (alloc1_stay_when_waiting1 s ast0 (m - 1) Hctl Hproto Haux_false) as Hstay.
          assert (Hm1le : m - 1 <= m - 1). { lia. }
          pose proof (Hstay (m - 1) Hm1le) as Hctl_m1.
          exists m.
          set (CB := Ctrl.PA.Rp.cycle_bound live0 (Some 1)).
          change (Ctrl.PA.Rp.cycle_bound (Ctrl.PA.Rp.step (Ctrl.cu_alloc s) None) (Some 1) + 3) with (CB + 3).
          change (Ctrl.PA.Rp.cycle_bound (Ctrl.PA.Rp.step (Ctrl.cu_alloc s) None) (Some 1)) with CB in Hcb.
          split.
          { assert (Hmid : S c' + 2 <= CB + 3).
            { lia. }
            exact (Nat.le_trans _ _ _ Hm Hmid). }
          assert (HmS : m = S (m - 1)). { lia. }
          pose proof (alloc1_bridge s ast0 (m - 1) Hctl Hproto Hstay) as Hbr.
          repeat (rewrite let_pair_eq in Hbr).
          cbn in Hbr.
          destruct Hbr as [Hproto_m1 Halloc_m1].
          assert (Hproto_drive : Ctrl.cu_proto (Ctrl.cu_drive (iter step (m - 1) s))
                         = Ctrl.PLAlloc (fst (alloc_traj ast0 (Ctrl.cu_alloc s) m))).
          { unfold Ctrl.cu_drive.
            rewrite Hctl_m1, Hproto_m1, Halloc_m1.
            repeat (rewrite let_pair_eq).
            pose proof (alloc_traj_S ast0 (Ctrl.cu_alloc s) (m - 1)) as HtrajS.
            assert (Htraj_m : alloc_traj ast0 (Ctrl.cu_alloc s) m
                         = alloc_traj ast0 (Ctrl.cu_alloc s) (S (m - 1))).
            { f_equal. exact HmS. }
            rewrite Htraj_m.
            rewrite HtrajS.
            cbn.
            repeat (rewrite let_pair_eq).
            reflexivity. }
          assert (Hdone_drive : Ctrl.ctl_alloc1_done (Ctrl.cu_drive (iter step (m - 1) s)) = true).
          { unfold Ctrl.ctl_alloc1_done, Ctrl.alloc_aux.
            rewrite Hproto_drive.
            unfold P in Hpm.
            destruct (pa_aux (fst (alloc_traj ast0 (Ctrl.cu_alloc s) m))) as [n | a1_n | a1_n2] eqn:Haux_eq.
            + unfold pa_is_waiting2 in Hpm.
              rewrite Haux_eq in Hpm.
              cbn in Hpm.
              discriminate Hpm.
            + unfold pa_aux in Haux_eq.
              rewrite Haux_eq.
              cbn.
              reflexivity.
            + unfold pa_aux in Haux_eq.
              rewrite Haux_eq.
              cbn.
              reflexivity. }
          assert (Hph : Ctrl.cu_ctl (Ctrl.cu_drive (iter step (m - 1) s)) = CtlAlloc1).
          { unfold Ctrl.cu_drive.
            rewrite Hctl_m1, Hproto_m1.
            repeat (rewrite let_pair_eq).
            cbn.
            reflexivity. }
          assert (iter_comm : forall (A : Type) (h : A -> A) (k : nat) (a : A),
                   iter h k (h a) = h (iter h k a)).
          { intros A h k a. revert a. induction k; intros a; cbn; auto. }
          pose proof (step_alloc1_eval (iter step (m - 1) s) Hph) as Hsae.
          split.
          { (* B: cu_ctl (iter step m s) = CtlAlloc2. *)
            rewrite HmS.
            cbn.
            rewrite (iter_comm _ step (m - 1) s).
            rewrite Hsae.
            rewrite Hdone_drive.
            cbn.
            reflexivity. }
          split.
          { (* B': ENTRY fact (n is the first step reaching CtlAlloc2). *)
            intros k Hk. apply Hstay. lia. }
          (* C: the GAP-F facts at the CtlAlloc2 entry. *)
          (* Relate the m-th trajectory state to the one pstep from the m-1 state. *)
          assert (Hastm : fst (alloc_traj ast0 (Ctrl.cu_alloc s) m)
                     = fst (Ctrl.PA.pstep (fst (alloc_traj ast0 (Ctrl.cu_alloc s) (m - 1)))
                                        (snd (alloc_traj ast0 (Ctrl.cu_alloc s) (m - 1))))).
          { assert (Htraj_m : alloc_traj ast0 (Ctrl.cu_alloc s) m
                       = alloc_traj ast0 (Ctrl.cu_alloc s) (S (m - 1))).
            { f_equal. exact HmS. }
            rewrite Htraj_m.
            rewrite (alloc_traj_S ast0 (Ctrl.cu_alloc s) (m - 1)).
            repeat (rewrite let_pair_eq).
            cbn.
            reflexivity. }
          (* The initial aux is Waiting1 1. *)
          assert (Haux0 : pa_aux ast0 = Waiting1 1).
          { unfold pa_aux. rewrite Hast0. cbn. reflexivity. }
          (* The aux at m-1 is Waiting1 (P (m-1) = false). *)
          destruct (pa_aux (fst (alloc_traj ast0 (Ctrl.cu_alloc s) (m - 1)))) as [n0 | a1_n0 | a1_n2_0] eqn:Haux_m1_eq.
          - (* Waiting1 n0: proceed. *)
            (* The aux at m is not Ready (one-step from Waiting1 n0). *)
            assert (Hauxm_not_ready : match pa_aux (fst (alloc_traj ast0 (Ctrl.cu_alloc s) m)) with Ready _ => False | _ => True end).
            { rewrite Hastm.
              apply (pa_w1_step_not_ready (fst (alloc_traj ast0 (Ctrl.cu_alloc s) (m - 1)))
                                             (snd (alloc_traj ast0 (Ctrl.cu_alloc s) (m - 1))) n0).
              exact Haux_m1_eq. }
            (* The aux at m is Waiting2 (a1, 1). *)
             assert (Hauxm_w2_1 : exists a1, pa_aux (fst (alloc_traj ast0 (Ctrl.cu_alloc s) m)) = Waiting2 (a1, 1)).
             { destruct (pa_aux (fst (alloc_traj ast0 (Ctrl.cu_alloc s) m))) as [n | a1_n | a1_n2] eqn:Hauxm_eq.
               + (* Waiting1 n: contradicts Hpm (pa_is_waiting2 Waiting1 = false). *)
                 assert (Hpm_false : P m = false).
                 { unfold P. unfold pa_is_waiting2.
                   rewrite Hauxm_eq.
                   cbn.
                   reflexivity. }
                 rewrite Hpm_false in Hpm.
                 discriminate Hpm.
               + (* Waiting2 (a1, n): show n = 1, then eexists a1. *)
                 destruct a1_n as [a1 n].
                 assert (Hn1 : n = 1).
                 { pose proof (pa_aux_always_one ast0 (Ctrl.cu_alloc s) m Haux0) as Halways.
                   specialize (Halways m (Nat.le_refl m)).
                   rewrite Hauxm_eq in Halways.
                   cbn in Halways.
                   exact Halways. }
                 eexists a1.
                 rewrite <- Hn1.
                 unfold pa_aux.
                 reflexivity.
               + (* Ready (a1, n): contradicts pa_w1_step_neq_ready. *)
                 exfalso.
                 destruct a1_n2 as [a1r szr].
                 pose proof (pa_w1_step_neq_ready (fst (alloc_traj ast0 (Ctrl.cu_alloc s) (m - 1)))
                                                (snd (alloc_traj ast0 (Ctrl.cu_alloc s) (m - 1))) n0 Haux_m1_eq) as Hneq.
                 specialize (Hneq a1r szr).
                 apply Hneq.
                 rewrite <- Hastm.
                 exact Hauxm_eq. }
            destruct Hauxm_w2_1 as [a1 Hauxm_eq].
            (* n0 = 1 (size preserved at m-1). *)
            assert (Hn0_1 : n0 = 1).
            { pose proof (pa_aux_always_one ast0 (Ctrl.cu_alloc s) (m - 1) Haux0) as Halways.
              specialize (Halways (m - 1) (Nat.le_refl (m - 1))).
              rewrite Haux_m1_eq in Halways.
              cbn in Halways.
              exact Halways. }
            (* The phase at m-1 was Done (Waiting1 1 -> Waiting2 (a1, 1)). *)
            assert (Hph_m1_done : fst (fst (fst (alloc_traj ast0 (Ctrl.cu_alloc s) (m - 1)))) = Ctrl.PA.Done).
            { apply (pa_aux_w1_to_w2_impl_done (fst (alloc_traj ast0 (Ctrl.cu_alloc s) (m - 1)))
                                                (snd (alloc_traj ast0 (Ctrl.cu_alloc s) (m - 1))) 1 a1).
              - rewrite Haux_m1_eq. rewrite Hn0_1. reflexivity.
              - rewrite <- Hastm. exact Hauxm_eq. }
            (* The phase at m is CheckReady. *)
            assert (Hphase_cr : fst (fst (fst (alloc_traj ast0 (Ctrl.cu_alloc s) m))) = Ctrl.PA.CheckReady).
            { rewrite Hastm.
              apply (pa_phase_checkready_after_done (fst (alloc_traj ast0 (Ctrl.cu_alloc s) (m - 1)))
                                                     (snd (alloc_traj ast0 (Ctrl.cu_alloc s) (m - 1)))).
              exact Hph_m1_done. }
            eexists (fst (alloc_traj ast0 (Ctrl.cu_alloc s) m)).
            eexists a1.
            split.
            { (* cu_proto (iter step m s) = PLAlloc (fst (alloc_traj ... m)). *)
              rewrite HmS. cbn. rewrite (iter_comm _ step (m - 1) s).
              rewrite Hsae. rewrite Hdone_drive. cbn.
              rewrite Hproto_drive.
              (* Bridge the let form back to the fixpoint form (m-1 is not a
                 literal, so the fixpoint does not iota-reduce under
                 conversion): fold the let with [<- alloc_traj_S], then fold
                 [S (m-1)] back to [m] with [<- HmS]. *)
              rewrite <- (alloc_traj_S ast0 (Ctrl.cu_alloc s) (m - 1)).
              rewrite <- HmS.
              reflexivity. }
            split.
            { exact Hauxm_eq. }
            { exact Hphase_cr. }
          - (* Waiting2 (a1, n0): contradicts P (m-1) = false. *)
            exfalso.
            unfold P in Haux_false.
            specialize (Haux_false (m - 1) Hm1le).
            unfold pa_is_waiting2 in Haux_false.
            rewrite Haux_m1_eq in Haux_false.
            cbn in Haux_false.
            discriminate Haux_false.
          - (* Ready (a1, n0): contradicts P (m-1) = false. *)
            exfalso.
            unfold P in Haux_false.
            specialize (Haux_false (m - 1) Hm1le).
            unfold pa_is_waiting2 in Haux_false.
            rewrite Haux_m1_eq in Haux_false.
            cbn in Haux_false.
            discriminate Haux_false.
        + (* Done: pstep goes to CheckReady, never Done. Contradiction. *)
          unfold Ctrl.PA.pstep in Hdone.
          cbn in Hdone.
          destruct (Ctrl.PA.Rp.out live_prev (Ctrl.PA.Rq.req rq_c));
          cbn in Hdone; exfalso; apply Hdone.
    Qed.

    (** [alloc2_progress]: from a well-configured [CtlAlloc2] entry state whose
        proto is the carried alloc protocol [ast0] (aux [Waiting2 (a1, 1)],
        phase [CheckReady]), the composite machine reaches [CtlReduce] within
        [PA.Rp.cycle_bound (PA.Rp.step (cu_alloc s) None) (Some 1) + 3] steps.
        Clone of [free2_progress] (GAP F: the carried proto's alloc0 is frozen
        at the previous phase's entry while [cu_alloc s] has advanced) for the
        Alloc protocol, with the OOM guard: the alloc response must be [AOk]
        (not [AOom]) for the aux to advance to [Ready], established via
        [alloc_out_correct_on_traj] + [idle_preserves_alloc] + the CtlAlloc2
        [a1ok] conjunct. *)
    Lemma alloc2_progress (s : t) (ast0 : Ctrl.PA.state) (a1 : nat) :
      well_configured s ->
      Ctrl.cu_ctl s = CtlAlloc2 ->
      Ctrl.cu_proto s = Ctrl.PLAlloc ast0 ->
      pa_aux ast0 = Waiting2 (a1, 1) ->
      fst (fst ast0) = Ctrl.PA.CheckReady ->
      exists n,
        n <= Ctrl.PA.Rp.cycle_bound (Ctrl.PA.Rp.step (Ctrl.cu_alloc s) None) (Some 1) + 3
        /\ Ctrl.cu_ctl (iter step n s) = CtlReduce
        /\ (forall k, k < n -> Ctrl.cu_ctl (iter step k s) = CtlAlloc2)
        /\ (forall k, k < n ->
             pa_is_ready (fst (alloc_traj ast0 (Ctrl.cu_alloc s) k)) = false).
    Proof.
      intros Hwc Hctl Hproto Haux0 Hphase.
      (* Extract the quiescence facts from well_configured (CtlAlloc2 case: 6 conjuncts). *)
      unfold well_configured in Hwc.
      rewrite Hctl in Hwc.
      cbn in Hwc.
      destruct Hwc as [Hidle [Hidle2 [Hidle_free [Ha1ok [Hbusy [Hpd _]]]]]].
      (* The alloc request. *)
      assert (Hreq : Ctrl.PA.Rq.req (Waiting2 (a1, 1)) = Some 1).
      { cbn. reflexivity. }
      (* pprogress: the protocol reaches Done within the bound (c is the FIRST Done). *)
      pose proof (Ctrl.PA.pprogress (Waiting2 (a1, 1)) (snd ast0)
                 (Ctrl.PA.Rp.step (Ctrl.cu_alloc s) None) 1 Hreq Hidle2) as Hprog.
      destruct Hprog as [c [Hcb [Hdone [Hcpos [Hconn [Hph_c' Hfirst]]]]]].
      set (P := fun j : nat => pa_is_ready (fst (alloc_traj ast0 (Ctrl.cu_alloc s) j))).
      (* P 0 = false: the aux is Waiting2 at step 0 (progress 1 < 2). *)
      assert (H0 : P 0 = false).
      { unfold P.
        assert (Hbase : alloc_traj ast0 (Ctrl.cu_alloc s) 0 = (ast0, Ctrl.cu_alloc s)).
        { reflexivity. }
        rewrite Hbase.
        assert (Hfst : fst (ast0, Ctrl.cu_alloc s) = ast0).
        { reflexivity. }
        rewrite Hfst.
        unfold pa_is_ready.
        rewrite Haux0.
        cbn.
        reflexivity. }
      (* Monotonicity: the aux, once ready, stays ready along alloc_traj. *)
      assert (Hmono : forall k, P k = true -> P (S k) = true).
      { intros k Hpk.
        unfold P.
        rewrite (alloc_traj_S ast0 (Ctrl.cu_alloc s) k).
        repeat (rewrite let_pair_eq).
        cbn.
        apply pa_is_ready_mono.
        exact Hpk. }
      (* c > 0 (PQ 0 is Request, not Done) + expand PQ … c via PQ_S. *)
      destruct c as [| c'].
      * (* c = 0: PQ … 0 is in the Request phase, not Done. Contradiction. *)
        cbn in Hdone.
        exfalso.
        apply Hdone.
      * (* c = S c'. *)
        set (live0 := Ctrl.PA.Rp.step (Ctrl.cu_alloc s) None).
        set (f := fun s' : Alloc.t => Ctrl.PA.Rp.step s' (Some 1)).
        change (Ctrl.PA.Rp.step (Ctrl.cu_alloc s) None) with live0 in Hdone.
        set (live_c := iter f (S c') live0).
        pose proof (PA_PQ_S (Waiting2 (a1, 1)) (snd ast0) live0 c') as Hexp.
        unfold Ctrl.PA.is_done_at in Hdone.
        rewrite Hexp in Hdone.
        repeat (rewrite let_pair_eq in Hdone).
        destruct (Ctrl.PA.PQ (Waiting2 (a1, 1)) (snd ast0) live0 c')
          as [state_c' live_prev] eqn:Hdestr.
        destruct state_c' as [ph_rq alloc_c].
        destruct ph_rq as [ph rq_c].
        (* Hlive: the live allocator at step c' is the held-request iter trajectory. *)
        assert (Hlive : live_prev = iter f c' live0).
        { assert (Hsub' : S c' - 1 = c').
          { cbn. rewrite Nat.sub_0_r. reflexivity. }
          rewrite Hsub' in Hconn.
          change (Ctrl.PA.Rp.step (Ctrl.cu_alloc s) None) with live0 in Hconn.
          assert (Hsnd : snd (Ctrl.PA.PQ (Waiting2 (a1, 1)) (snd ast0) live0 c') = live_prev).
          { rewrite Hdestr. simpl. reflexivity. }
          rewrite Hsnd in Hconn.
          exact Hconn. }
        (* G5 fix: the aux at PQ c' is the initial aux (no Done before c'). *)
        assert (Hprem : forall c'', c'' < c' -> ~ Ctrl.PA.is_done_at (Waiting2 (a1, 1)) (snd ast0) live0 c'').
        { intros c'' Hlt.
          apply Hfirst.
          lia. }
        pose proof (pa_pq_no_done_before_impl_initial_aux (Waiting2 (a1, 1)) (snd ast0) live0 c' Hprem) as Haux_init.
        assert (Hrq_c : rq_c = snd (fst (fst (Ctrl.PA.PQ (Waiting2 (a1, 1)) (snd ast0) live0 c')))).
        { rewrite Hdestr. cbn. reflexivity. }
        rewrite <- Hrq_c in Haux_init.
        (* Haux_init : rq_c = Waiting2 (a1, 1). *)
        destruct ph as [ | | | ].
        + (* CheckReady: pstep goes to Request/CheckReady, never Done. Contradiction. *)
          unfold Ctrl.PA.pstep in Hdone.
          cbn in Hdone.
          exfalso.
          assert (Hcr : match (if (match Ctrl.PA.Rq.req rq_c with Some _ => true | None => false end && negb (Ctrl.PA.Rp.in_flight live_prev)) then Ctrl.PA.Request else Ctrl.PA.CheckReady) with Ctrl.PA.Done => True | _ => False end = False).
          { destruct (Ctrl.PA.Rq.req rq_c).
            - destruct (Ctrl.PA.Rp.in_flight live_prev).
              + cbn. reflexivity.
              + cbn. reflexivity.
            - cbn. reflexivity. }
          rewrite Hcr in Hdone. apply Hdone.
        + (* Request: pstep goes to Done iff the response is available. *)
          subst rq_c.
          unfold Ctrl.PA.pstep in Hdone.
          cbn in Hdone.
          (* Hout_prev: the response is available at step c'. *)
          assert (Hout_prev : exists r, Ctrl.PA.Rp.out live_prev (Some 1) = Some r).
          { destruct (Ctrl.PA.Rp.out live_prev (Some 1)) as [r' | ] eqn:Hout.
            - eexists r'. reflexivity.
            - exfalso. cbn in Hdone. exact Hdone. }
          destruct Hout_prev as [r_prev Hr_prev].
          (* C: response available at step S c' (by stability from c'). *)
          assert (Hout_c : Ctrl.PA.Rp.out (iter f (S c') live0) (Some 1) = Some r_prev).
          { unfold Ctrl.PA.Rp.out in Hr_prev.
            rewrite Hlive in Hr_prev.
            change (iter f c' live0) with
                   (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) c' live0) in Hr_prev.
            assert (Hle : c' <= S c'). { lia. }
            pose proof (Alloc.stable_alloc live0 (Some 1) None c' (S c') Hle) as Hstable.
            destruct (Alloc.alloc_out (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) c' live0) (Some 1) None) as [r | ] eqn:Hout0.
            + (* Some r: the response is available at c'; by stability it is at S c'. *)
              cbn in Hstable.
              unfold Ctrl.PA.Rp.out.
              change (iter f (S c') live0) with
                     (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) (S c') live0).
              assert (iter_S : forall (A : Type) (f : A -> A) (n' : nat) (a : A),
                       iter f (S n') a = iter f n' (f a)).
              { intros. reflexivity. }
              rewrite (iter_S _ (fun s' : Alloc.t => Alloc.step s' (Some 1) None) c' live0).
              rewrite Hstable.
              exact Hr_prev.
            + (* None: contradicts Hr_prev (the response is Some r_prev at c'). *)
              exfalso.
              discriminate Hr_prev. }
          (* OOM GUARD: the response is AOk (not AOom). Use alloc_out_correct_on_traj
             + idle_preserves_alloc + the CtlAlloc2 a1ok conjunct. *)
          assert (Hoom : r_prev <> Allocator.AOom).
          { assert (Hcorr : r_prev = snd (Alloc.alloc live0 1)).
            { apply (Ctrl.PA.Rp.alloc_out_correct_on_traj live0 1 (S c') r_prev).
              change (iter (fun s' : Alloc.t => Ctrl.PA.Rp.step s' (Some 1)) (S c') live0) with (iter f (S c') live0).
              exact Hout_c. }
            pose proof (Alloc.idle_preserves_alloc (Ctrl.cu_alloc s) 1 Hidle Hidle_free) as Hipa.
            change (Alloc.step (Ctrl.cu_alloc s) None None) with live0 in Hipa.
            rewrite Hipa in Hcorr.
            intro Hoom0.
            rewrite Hcorr in Hoom0.
            apply Ha1ok.
            exact Hoom0. }
          (* F: aux ready at PQ (c+1). The aux at PQ … c is Waiting2 (a1, 1),
             so the Done->CheckReady pstep consumes AOk and sets the aux to
             Ready. (The OOM guard Hoom ensures the response is AOk, not AOom.) *)
          assert (Haux_loaded : pa_is_ready (fst (Ctrl.PA.PQ (Waiting2 (a1, 1)) (snd ast0)
                                                            live0 ((S c') + 1))) = true).
          { unfold pa_is_ready.
            rewrite (Nat.add_1_r (S c')).
            pose proof (PA_PQ_S (Waiting2 (a1, 1)) (snd ast0) live0 (S c')) as Hexp2.
            rewrite Hexp2.
            repeat (rewrite let_pair_eq).
            rewrite Hexp.
            repeat (rewrite let_pair_eq).
            unfold Ctrl.PA.pstep.
            cbn.
            rewrite Hr_prev.
            cbn.
            assert (iter_S : forall (A : Type) (f : A -> A) (n' : nat) (a : A),
                     iter f (S n') a = iter f n' (f a)).
            { intros. reflexivity. }
            assert (iter_comm : forall (A : Type) (h : A -> A) (k : nat) (a : A),
                     iter h k (h a) = h (iter h k a)).
            { intros A h k a. revert a. induction k; intros a; cbn; auto. }
            assert (HliveS : Ctrl.PA.Rp.step live_prev (Some 1) = iter f (S c') live0).
            { change (Ctrl.PA.Rp.step live_prev (Some 1)) with (f live_prev).
              rewrite Hlive.
              rewrite (iter_S _ f c' live0).
              rewrite (iter_comm _ f c' live0).
              reflexivity. }
            rewrite HliveS.
            rewrite Hout_c.
            cbn.
            destruct r_prev as [a2 | ].
            - (* r_prev = AOk a2: consume = Ready (a1, 1), progress 2. *)
              cbn. reflexivity.
            - (* r_prev = AOom: contradicts Hoom. *)
              exfalso.
              apply Hoom.
              reflexivity. }
          (* G: P (c+2) = true. *)
          assert (Hloaded : P ((S c') + 2) = true).
          { unfold P.
            assert (Hcnt : (S c') + 2 = S ((S c') + 1)). { lia. }
            rewrite Hcnt.
            (* Decompose ast0 into components, then rewrite phase + aux. *)
            assert (Hdecomp : ast0 = (fst (fst ast0), snd (fst ast0), snd ast0)).
            { destruct ast0 as [ph_rq a0].
              destruct ph_rq as [ph rq].
              reflexivity. }
            rewrite Hdecomp.
            rewrite Hphase.
            change (snd (fst ast0)) with (pa_aux ast0).
            rewrite Haux0.
            pose proof (alloc_traj_from_checkready2 ((a1, 1)) (snd ast0)
                     (Ctrl.cu_alloc s) ((S c') + 1) Hreq Hidle) as Htraj.
            change (Ctrl.PA.Rp.step (Ctrl.cu_alloc s) None) with live0 in Htraj.
            rewrite <- Htraj in Haux_loaded.
            exact Haux_loaded. }
          (* Tail: first_true, alloc2_stay_when_waiting2, step_alloc2_eval, bound. *)
          pose proof (first_true P ((S c') + 2) Hmono H0 Hloaded) as Hfirst_t.
          destruct Hfirst_t as [m [Hm [Hpm Hj]]].
          assert (Hmneq0 : m <> 0).
          { intro Hm0. subst m. rewrite H0 in Hpm. discriminate Hpm. }
          assert (Hmpos : 0 < m). { lia. }
          assert (Haux_false : forall j, j <= m - 1 -> P j = false).
          { intros j Hjle.
            assert (Hjlt : j < m). { lia. }
            exact (Hj j Hjlt). }
          pose proof (alloc2_stay_when_waiting2 s ast0 (m - 1) Hctl Hproto Haux_false) as Hstay.
          assert (Hm1le : m - 1 <= m - 1). { lia. }
          pose proof (Hstay (m - 1) Hm1le) as Hctl_m1.
          exists m.
          set (CB := Ctrl.PA.Rp.cycle_bound live0 (Some 1)).
          change (Ctrl.PA.Rp.cycle_bound (Ctrl.PA.Rp.step (Ctrl.cu_alloc s) None) (Some 1) + 3) with (CB + 3).
          change (Ctrl.PA.Rp.cycle_bound (Ctrl.PA.Rp.step (Ctrl.cu_alloc s) None) (Some 1)) with CB in Hcb.
          split.
          { assert (Hmid : S c' + 2 <= CB + 3).
            { lia. }
            exact (Nat.le_trans _ _ _ Hm Hmid). }
          split.
          (* cu_ctl (iter step m s) = CtlReduce. *)
          assert (HmS : m = S (m - 1)). { lia. }
          (* Bridge: proto + allocator at step m-1 match the trajectory. *)
          pose proof (alloc2_bridge s ast0 (m - 1) Hctl Hproto Hstay) as Hbr.
          repeat (rewrite let_pair_eq in Hbr).
          cbn in Hbr.
          destruct Hbr as [Hproto_m1 Halloc_m1].
          (* cu_drive advances the proto by one pstep (CtlAlloc2 branch). *)
          assert (Hproto_drive : Ctrl.cu_proto (Ctrl.cu_drive (iter step (m - 1) s))
                         = Ctrl.PLAlloc (fst (alloc_traj ast0 (Ctrl.cu_alloc s) m))).
          { unfold Ctrl.cu_drive.
            rewrite Hctl_m1, Hproto_m1, Halloc_m1.
            repeat (rewrite let_pair_eq).
            pose proof (alloc_traj_S ast0 (Ctrl.cu_alloc s) (m - 1)) as HtrajS.
            assert (Htraj_m : alloc_traj ast0 (Ctrl.cu_alloc s) m
                         = alloc_traj ast0 (Ctrl.cu_alloc s) (S (m - 1))).
            { f_equal. exact HmS. }
            rewrite Htraj_m.
            rewrite HtrajS.
            cbn.
            repeat (rewrite let_pair_eq).
            reflexivity. }
          (* ctl_alloc2_done (cu_drive (iter step (m-1) s)) = true. *)
          assert (Hdone_drive : Ctrl.ctl_alloc2_done (Ctrl.cu_drive (iter step (m - 1) s)) = true).
          { unfold Ctrl.ctl_alloc2_done, Ctrl.alloc_aux.
            rewrite Hproto_drive.
            unfold P in Hpm.
            destruct (pa_aux (fst (alloc_traj ast0 (Ctrl.cu_alloc s) m))) as [n | a1_n | a1_n2] eqn:Haux_eq.
            + (* Waiting1: progress 0, so pa_is_ready = false. Contradicts Hpm. *)
              unfold pa_is_ready in Hpm.
              rewrite Haux_eq in Hpm.
              cbn in Hpm.
              discriminate Hpm.
            + (* Waiting2: progress 1, so pa_is_ready = false. Contradicts Hpm. *)
              unfold pa_is_ready in Hpm.
              rewrite Haux_eq in Hpm.
              cbn in Hpm.
              discriminate Hpm.
            + (* Ready: progress 2, so pa_is_ready = true. *)
              unfold pa_aux in Haux_eq.
              rewrite Haux_eq.
              cbn.
              reflexivity. }
          (* cu_ctl (cu_drive (iter step (m-1) s)) = CtlAlloc2. *)
          assert (Hph : Ctrl.cu_ctl (Ctrl.cu_drive (iter step (m - 1) s)) = CtlAlloc2).
          { unfold Ctrl.cu_drive.
            rewrite Hctl_m1, Hproto_m1.
            repeat (rewrite let_pair_eq).
            cbn.
            reflexivity. }
          assert (iter_comm : forall (A : Type) (h : A -> A) (k : nat) (a : A),
                   iter h k (h a) = h (iter h k a)).
          { intros A h k a. revert a. induction k; intros a; cbn; auto. }
          pose proof (step_alloc2_eval (iter step (m - 1) s) Hph) as Hsae.
          rewrite HmS.
          cbn.
          rewrite (iter_comm _ step (m - 1) s).
          rewrite Hsae.
          rewrite Hdone_drive.
          cbn.
          reflexivity.
          split.
          (* stay: forall k, k < m -> cu_ctl (iter step k s) = CtlAlloc2. *)
          intros k Hk.
          assert (Hkle : k <= m - 1). { lia. }
          exact (Hstay k Hkle).
          (* first-ready: forall k, k < m -> pa_is_ready (fst (alloc_traj ast0 A0 k)) = false. *)
          intros k Hk.
          assert (Hkle : k <= m - 1). { lia. }
          exact (Haux_false k Hkle).
        + (* Wait: IDENTICAL to the Request branch (same pstep shape). *)
          subst rq_c.
          unfold Ctrl.PA.pstep in Hdone.
          cbn in Hdone.
          assert (Hout_prev : exists r, Ctrl.PA.Rp.out live_prev (Some 1) = Some r).
          { destruct (Ctrl.PA.Rp.out live_prev (Some 1)) as [r' | ] eqn:Hout.
            - eexists r'. reflexivity.
            - exfalso. cbn in Hdone. exact Hdone. }
          destruct Hout_prev as [r_prev Hr_prev].
          assert (Hout_c : Ctrl.PA.Rp.out (iter f (S c') live0) (Some 1) = Some r_prev).
          { unfold Ctrl.PA.Rp.out in Hr_prev.
            rewrite Hlive in Hr_prev.
            change (iter f c' live0) with
                   (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) c' live0) in Hr_prev.
            assert (Hle : c' <= S c'). { lia. }
            pose proof (Alloc.stable_alloc live0 (Some 1) None c' (S c') Hle) as Hstable.
            destruct (Alloc.alloc_out (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) c' live0) (Some 1) None) as [r | ] eqn:Hout0.
            + cbn in Hstable.
              unfold Ctrl.PA.Rp.out.
              change (iter f (S c') live0) with
                     (iter (fun s' : Alloc.t => Alloc.step s' (Some 1) None) (S c') live0).
              assert (iter_S : forall (A : Type) (f : A -> A) (n' : nat) (a : A),
                       iter f (S n') a = iter f n' (f a)).
              { intros. reflexivity. }
              rewrite (iter_S _ (fun s' : Alloc.t => Alloc.step s' (Some 1) None) c' live0).
              rewrite Hstable.
              exact Hr_prev.
            + exfalso.
              discriminate Hr_prev. }
          assert (Hoom : r_prev <> Allocator.AOom).
          { assert (Hcorr : r_prev = snd (Alloc.alloc live0 1)).
            { apply (Ctrl.PA.Rp.alloc_out_correct_on_traj live0 1 (S c') r_prev).
              change (iter (fun s' : Alloc.t => Ctrl.PA.Rp.step s' (Some 1)) (S c') live0) with (iter f (S c') live0).
              exact Hout_c. }
            pose proof (Alloc.idle_preserves_alloc (Ctrl.cu_alloc s) 1 Hidle Hidle_free) as Hipa.
            change (Alloc.step (Ctrl.cu_alloc s) None None) with live0 in Hipa.
            rewrite Hipa in Hcorr.
            intro Hoom0.
            rewrite Hcorr in Hoom0.
            apply Ha1ok.
            exact Hoom0. }
          assert (Haux_loaded : pa_is_ready (fst (Ctrl.PA.PQ (Waiting2 (a1, 1)) (snd ast0)
                                                            live0 ((S c') + 1))) = true).
          { unfold pa_is_ready.
            rewrite (Nat.add_1_r (S c')).
            pose proof (PA_PQ_S (Waiting2 (a1, 1)) (snd ast0) live0 (S c')) as Hexp2.
            rewrite Hexp2.
            repeat (rewrite let_pair_eq).
            rewrite Hexp.
            repeat (rewrite let_pair_eq).
            unfold Ctrl.PA.pstep.
            cbn.
            rewrite Hr_prev.
            cbn.
            assert (iter_S : forall (A : Type) (f : A -> A) (n' : nat) (a : A),
                     iter f (S n') a = iter f n' (f a)).
            { intros. reflexivity. }
            assert (iter_comm : forall (A : Type) (h : A -> A) (k : nat) (a : A),
                     iter h k (h a) = h (iter h k a)).
            { intros A h k a. revert a. induction k; intros a; cbn; auto. }
            assert (HliveS : Ctrl.PA.Rp.step live_prev (Some 1) = iter f (S c') live0).
            { change (Ctrl.PA.Rp.step live_prev (Some 1)) with (f live_prev).
              rewrite Hlive.
              rewrite (iter_S _ f c' live0).
              rewrite (iter_comm _ f c' live0).
              reflexivity. }
            rewrite HliveS.
            rewrite Hout_c.
            cbn.
            destruct r_prev as [a2 | ].
            - cbn. reflexivity.
            - exfalso.
              apply Hoom.
              reflexivity. }
          assert (Hloaded : P ((S c') + 2) = true).
          { unfold P.
            assert (Hcnt : (S c') + 2 = S ((S c') + 1)). { lia. }
            rewrite Hcnt.
            assert (Hdecomp : ast0 = (fst (fst ast0), snd (fst ast0), snd ast0)).
            { destruct ast0 as [ph_rq a0].
              destruct ph_rq as [ph rq].
              reflexivity. }
            rewrite Hdecomp.
            rewrite Hphase.
            change (snd (fst ast0)) with (pa_aux ast0).
            rewrite Haux0.
            pose proof (alloc_traj_from_checkready2 ((a1, 1)) (snd ast0)
                     (Ctrl.cu_alloc s) ((S c') + 1) Hreq Hidle) as Htraj.
            change (Ctrl.PA.Rp.step (Ctrl.cu_alloc s) None) with live0 in Htraj.
            rewrite <- Htraj in Haux_loaded.
            exact Haux_loaded. }
          pose proof (first_true P ((S c') + 2) Hmono H0 Hloaded) as Hfirst_t.
          destruct Hfirst_t as [m [Hm [Hpm Hj]]].
          assert (Hmneq0 : m <> 0).
          { intro Hm0. subst m. rewrite H0 in Hpm. discriminate Hpm. }
          assert (Hmpos : 0 < m). { lia. }
          assert (Haux_false : forall j, j <= m - 1 -> P j = false).
          { intros j Hjle.
            assert (Hjlt : j < m). { lia. }
            exact (Hj j Hjlt). }
          pose proof (alloc2_stay_when_waiting2 s ast0 (m - 1) Hctl Hproto Haux_false) as Hstay.
          assert (Hm1le : m - 1 <= m - 1). { lia. }
          pose proof (Hstay (m - 1) Hm1le) as Hctl_m1.
          exists m.
          set (CB := Ctrl.PA.Rp.cycle_bound live0 (Some 1)).
          change (Ctrl.PA.Rp.cycle_bound (Ctrl.PA.Rp.step (Ctrl.cu_alloc s) None) (Some 1) + 3) with (CB + 3).
          change (Ctrl.PA.Rp.cycle_bound (Ctrl.PA.Rp.step (Ctrl.cu_alloc s) None) (Some 1)) with CB in Hcb.
          split.
          { assert (Hmid : S c' + 2 <= CB + 3).
            { lia. }
            exact (Nat.le_trans _ _ _ Hm Hmid). }
          split.
          assert (HmS : m = S (m - 1)). { lia. }
          pose proof (alloc2_bridge s ast0 (m - 1) Hctl Hproto Hstay) as Hbr.
          repeat (rewrite let_pair_eq in Hbr).
          cbn in Hbr.
          destruct Hbr as [Hproto_m1 Halloc_m1].
          assert (Hproto_drive : Ctrl.cu_proto (Ctrl.cu_drive (iter step (m - 1) s))
                         = Ctrl.PLAlloc (fst (alloc_traj ast0 (Ctrl.cu_alloc s) m))).
          { unfold Ctrl.cu_drive.
            rewrite Hctl_m1, Hproto_m1, Halloc_m1.
            repeat (rewrite let_pair_eq).
            pose proof (alloc_traj_S ast0 (Ctrl.cu_alloc s) (m - 1)) as HtrajS.
            assert (Htraj_m : alloc_traj ast0 (Ctrl.cu_alloc s) m
                         = alloc_traj ast0 (Ctrl.cu_alloc s) (S (m - 1))).
            { f_equal. exact HmS. }
            rewrite Htraj_m.
            rewrite HtrajS.
            cbn.
            repeat (rewrite let_pair_eq).
            reflexivity. }
          assert (Hdone_drive : Ctrl.ctl_alloc2_done (Ctrl.cu_drive (iter step (m - 1) s)) = true).
          { unfold Ctrl.ctl_alloc2_done, Ctrl.alloc_aux.
            rewrite Hproto_drive.
            unfold P in Hpm.
            destruct (pa_aux (fst (alloc_traj ast0 (Ctrl.cu_alloc s) m))) as [n | a1_n | a1_n2] eqn:Haux_eq.
            + unfold pa_is_ready in Hpm.
              rewrite Haux_eq in Hpm.
              cbn in Hpm.
              discriminate Hpm.
            + unfold pa_is_ready in Hpm.
              rewrite Haux_eq in Hpm.
              cbn in Hpm.
              discriminate Hpm.
            + unfold pa_aux in Haux_eq.
              rewrite Haux_eq.
              cbn.
              reflexivity. }
          assert (Hph : Ctrl.cu_ctl (Ctrl.cu_drive (iter step (m - 1) s)) = CtlAlloc2).
          { unfold Ctrl.cu_drive.
            rewrite Hctl_m1, Hproto_m1.
            repeat (rewrite let_pair_eq).
            cbn.
            reflexivity. }
          assert (iter_comm : forall (A : Type) (h : A -> A) (k : nat) (a : A),
                   iter h k (h a) = h (iter h k a)).
          { intros A h k a. revert a. induction k; intros a; cbn; auto. }
          pose proof (step_alloc2_eval (iter step (m - 1) s) Hph) as Hsae.
          rewrite HmS.
          cbn.
          rewrite (iter_comm _ step (m - 1) s).
          rewrite Hsae.
          rewrite Hdone_drive.
          cbn.
          reflexivity.
          split.
          (* stay: forall k, k < m -> cu_ctl (iter step k s) = CtlAlloc2. *)
          intros k Hk.
          assert (Hkle : k <= m - 1). { lia. }
          exact (Hstay k Hkle).
          (* first-ready: forall k, k < m -> pa_is_ready (fst (alloc_traj ast0 A0 k)) = false. *)
          intros k Hk.
          assert (Hkle : k <= m - 1). { lia. }
          exact (Haux_false k Hkle).
        + (* Done: pstep goes to CheckReady, never Done. Contradiction. *)
          unfold Ctrl.PA.pstep in Hdone.
          cbn in Hdone.
          destruct (Ctrl.PA.Rp.out live_prev (Ctrl.PA.Rq.req rq_c));
          cbn in Hdone; exfalso; apply Hdone.
    Qed.

   (** [free1_stay_when_pending]: while the free protocol's aux state stays at
       [FreePending] (progress < 1, i.e. [pf_is_pending2 = false]) along the
       [free_traj] trajectory (from the entry joint state [frst], live allocator
       [cu_alloc s]), the composite controller stays in [CtlFree1]. The
       [CtlFree1 -> CtlFree2] transition is gated on [ctl_free1_done], which
       equals [pf_is_pending2] of the driven joint state; so the transition
       cannot fire while the aux is [FreePending]. Mirrors
       [get_stay_when_notloaded]. *)
   Lemma free1_stay_when_pending (s : t) (frst : Ctrl.PF.state) (k : nat) :
     Ctrl.cu_ctl s = CtlFree1 ->
     Ctrl.cu_proto s = Ctrl.PLFree frst ->
     (forall j, j <= k -> pf_is_pending2 (fst (free_traj frst (Ctrl.cu_alloc s) j)) = false) ->
     (forall j, j <= k -> Ctrl.cu_ctl (iter step j s) = CtlFree1).
   Proof.
     intros Hctl Hproto Haux.
     induction k as [| k' IH].
     - (* k = 0: the controller is in CtlFree1 at step 0. *)
       intros j Hj.
       assert (Hj0 : j = 0). { lia. }
       subst j.
       assumption.
     - (* k = S k'. *)
       assert (Hauxk : forall j, j <= k' ->
                       pf_is_pending2 (fst (free_traj frst (Ctrl.cu_alloc s) j)) = false).
       { intros jj Hjj. apply Haux. lia. }
       intros j Hj.
       assert (Hj' : j <= k' \/ j = S k'). { lia. }
       destruct Hj' as [Hjle | HjS].
       + (* j <= k': use the IH. *)
         exact (IH Hauxk j Hjle).
       + (* j = S k': the controller is in CtlFree1 at step k' and does not
            advance (the aux is FreePending at step S k'). *)
         subst j.
         assert (Hstayk : Ctrl.cu_ctl (iter step k' s) = CtlFree1).
         { exact (IH Hauxk k' (le_n k')). }
         pose proof (free1_bridge s frst k' Hctl Hproto (fun kk Hkk => IH Hauxk kk Hkk))
           as Hbridge.
         repeat (rewrite let_pair_eq in Hbridge).
         cbn in Hbridge.
         destruct Hbridge as [Hproto' Halloc'].
         assert (Hpr : Ctrl.cu_proto (Ctrl.cu_drive (iter step k' s))
                    = Ctrl.PLFree (fst (free_traj frst (Ctrl.cu_alloc s) (S k')))).
         { unfold Ctrl.cu_drive.
           cbn.
           rewrite Hstayk.
           rewrite Hproto'.
           cbn.
           rewrite Halloc'.
           cbn.
           repeat (rewrite let_pair_eq).
           cbn.
           reflexivity. }
         assert (Hnotdone : Ctrl.ctl_free1_done (Ctrl.cu_drive (iter step k' s)) = false).
         { unfold Ctrl.ctl_free1_done, Ctrl.free_aux.
           rewrite Hpr.
           cbn.
           assert (HauxS : pf_is_pending2 (fst (free_traj frst (Ctrl.cu_alloc s) (S k'))) = false).
           { apply Haux. lia. }
           unfold pf_is_pending2, pf_aux in HauxS.
           exact HauxS. }
         assert (Hph : Ctrl.cu_ctl (Ctrl.cu_drive (iter step k' s)) = CtlFree1).
         { unfold Ctrl.cu_drive.
           cbn.
           rewrite Hstayk.
           rewrite Hproto'.
           cbn.
           repeat (rewrite let_pair_eq).
           cbn.
           reflexivity. }
         rewrite (iter_S _ step k' s).
         rewrite (iter_comm _ step k' s).
         rewrite (step_free1_eval (iter step k' s) Hph).
         rewrite Hnotdone.
         cbn.
         exact Hph.
   Qed.

   (** [free2_stay_while_not_freed]: while the second free protocol's aux has not
       yet reached [Freed] (progress >= 2), the controller stays in [CtlFree2].
       Clone of [free1_stay_when_pending] with [pf_is_freed] / [free2_bridge] /
       [step_free2_eval] / [ctl_free2_done]. *)
   Lemma free2_stay_when_pending (s : t) (frst : Ctrl.PF.state) (k : nat) :
     Ctrl.cu_ctl s = CtlFree2 ->
     Ctrl.cu_proto s = Ctrl.PLFree frst ->
     (forall j, j <= k -> pf_is_freed (fst (free_traj frst (Ctrl.cu_alloc s) j)) = false) ->
     (forall j, j <= k -> Ctrl.cu_ctl (iter step j s) = CtlFree2).
   Proof.
     intros Hctl Hproto Haux.
     induction k as [| k' IH].
     - (* k = 0: the controller is in CtlFree2 at step 0. *)
       intros j Hj.
       assert (Hj0 : j = 0). { lia. }
       subst j.
       assumption.
     - (* k = S k'. *)
       assert (Hauxk : forall j, j <= k' ->
                       pf_is_freed (fst (free_traj frst (Ctrl.cu_alloc s) j)) = false).
       { intros jj Hjj. apply Haux. lia. }
       intros j Hj.
       assert (Hj' : j <= k' \/ j = S k'). { lia. }
       destruct Hj' as [Hjle | HjS].
       + (* j <= k': use the IH. *)
         exact (IH Hauxk j Hjle).
       + (* j = S k': the controller is in CtlFree2 at step k' and does not
            advance (the aux is not Freed at step S k'). *)
         subst j.
         assert (Hstayk : Ctrl.cu_ctl (iter step k' s) = CtlFree2).
         { exact (IH Hauxk k' (le_n k')). }
         pose proof (free2_bridge s frst k' Hctl Hproto (fun kk Hkk => IH Hauxk kk Hkk))
           as Hbridge.
         repeat (rewrite let_pair_eq in Hbridge).
         cbn in Hbridge.
         destruct Hbridge as [Hproto' Halloc'].
         assert (Hpr : Ctrl.cu_proto (Ctrl.cu_drive (iter step k' s))
                    = Ctrl.PLFree (fst (free_traj frst (Ctrl.cu_alloc s) (S k')))).
         { unfold Ctrl.cu_drive.
           cbn.
           rewrite Hstayk.
           rewrite Hproto'.
           cbn.
           rewrite Halloc'.
           cbn.
           repeat (rewrite let_pair_eq).
           cbn.
           reflexivity. }
         assert (Hnotdone : Ctrl.ctl_free2_done (Ctrl.cu_drive (iter step k' s)) = false).
         { unfold Ctrl.ctl_free2_done, Ctrl.free_aux.
           rewrite Hpr.
           cbn.
           assert (HauxS : pf_is_freed (fst (free_traj frst (Ctrl.cu_alloc s) (S k'))) = false).
           { apply Haux. lia. }
           unfold pf_is_freed, pf_aux in HauxS.
           exact HauxS. }
         assert (Hph : Ctrl.cu_ctl (Ctrl.cu_drive (iter step k' s)) = CtlFree2).
         { unfold Ctrl.cu_drive.
           cbn.
           rewrite Hstayk.
           rewrite Hproto'.
           cbn.
           repeat (rewrite let_pair_eq).
           cbn.
           reflexivity. }
         rewrite (iter_S _ step k' s).
         rewrite (iter_comm _ step k' s).
         rewrite (step_free2_eval (iter step k' s) Hph).
         rewrite Hnotdone.
         cbn.
         exact Hph.
   Qed.

   (** [free1_progress]: entering [CtlFree1] with the freshly initialized free
       protocol, the controller reaches [CtlFree2] within the free1 budget.
       Clone of [get_progress] for the Free protocol: the response is an ack
       ([unit]), so the GPair / OOM / response-pinning sub-goals are dropped.
       The [rq_c] destruct collapses to the single [FreePending] case via
       [pf_pq_no_done_before_impl_initial_aux] (the [pprogress] witness [c] is
       the FIRST Done, so the aux at [c - 1] is still the initial aux). *)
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
     intros Hwc Hctl Hproto.
     set (frst0 := Ctrl.init_free_proto s).
     change (Ctrl.PLFree (Ctrl.init_free_proto s)) with (Ctrl.PLFree frst0) in Hproto.
     (* Extract the quiescence facts from well_configured (CtlFree1 case: 2 conjuncts). *)
     unfold well_configured in Hwc.
     rewrite Hctl in Hwc.
     cbn in Hwc.
     destruct Hwc as [Hpa Hrest].
     destruct Hrest as [Hidle Hrest2].
     destruct Hrest2 as [Hidle2 _].
     (* The free request. *)
     assert (Hreq : Ctrl.PF.Rq.req (FreePending (Ctrl.free_target s)) = Some (Ctrl.free_target s)).
     { cbn.
       repeat (rewrite let_pair_eq).
       f_equal.
       destruct (Ctrl.free_target s).
       reflexivity. }
     (* pprogress: the protocol reaches Done within the bound (c is the FIRST Done). *)
     pose proof (Ctrl.PF.pprogress (FreePending (Ctrl.free_target s)) (Ctrl.cu_alloc s)
                (Ctrl.PF.Rp.step (Ctrl.cu_alloc s) None) (Ctrl.free_target s) Hreq Hidle2) as Hprog.
     destruct Hprog as [c [Hcb [Hdone [Hcpos [Hconn [Hph_c' Hfirst]]]]]].
     set (P := fun j : nat => pf_is_pending2 (fst (free_traj frst0 (Ctrl.cu_alloc s) j))).
     (* P 0 = false: the aux is FreePending at step 0. *)
     assert (H0 : P 0 = false).
     { unfold P.
       assert (Hbase : free_traj frst0 (Ctrl.cu_alloc s) 0 = (frst0, Ctrl.cu_alloc s)).
       { reflexivity. }
       rewrite Hbase.
       assert (Hfst : fst (frst0, Ctrl.cu_alloc s) = frst0).
       { reflexivity. }
       rewrite Hfst.
       assert (Haux : pf_aux frst0 = FreePending (Ctrl.free_target s)).
       { unfold pf_aux.
         change (snd (fst frst0) = FreePending (Ctrl.free_target s)).
         cbn.
         reflexivity. }
       unfold pf_is_pending2.
       rewrite Haux.
       cbn.
       reflexivity. }
     (* Monotonicity: the aux, once pending2, stays pending2 along free_traj. *)
     assert (Hmono : forall k, P k = true -> P (S k) = true).
     { intros k Hpk.
       unfold P.
       rewrite (free_traj_S frst0 (Ctrl.cu_alloc s) k).
       repeat (rewrite let_pair_eq).
       cbn.
       apply pf_is_pending2_mono.
       exact Hpk. }
     (* c > 0 (PQ 0 is Request, not Done) + expand PQ … c via PQ_S. *)
     destruct c as [| c'].
     * (* c = 0: PQ … 0 is in the Request phase, not Done. Contradiction. *)
       cbn in Hdone.
       exfalso.
       apply Hdone.
     * (* c = S c'. *)
       set (live0 := Ctrl.PF.Rp.step (Ctrl.cu_alloc s) None).
       set (f := fun s' : Alloc.t => Ctrl.PF.Rp.step s' (Some (Ctrl.free_target s))).
       change (Ctrl.PF.Rp.step (Ctrl.cu_alloc s) None) with live0 in Hdone.
       set (live_c := iter f (S c') live0).
       pose proof (PF_PQ_S (FreePending (Ctrl.free_target s)) (Ctrl.cu_alloc s) live0 c') as Hexp.
       unfold Ctrl.PF.is_done_at in Hdone.
       rewrite Hexp in Hdone.
       repeat (rewrite let_pair_eq in Hdone).
       destruct (Ctrl.PF.PQ (FreePending (Ctrl.free_target s)) (Ctrl.cu_alloc s) live0 c')
         as [state_c' live_prev] eqn:Hdestr.
       destruct state_c' as [ph_rq alloc_c].
       destruct ph_rq as [ph rq_c].
       (* Hlive: the live allocator at step c' is the held-request iter trajectory. *)
       assert (Hlive : live_prev = iter f c' live0).
       { assert (Hsub' : S c' - 1 = c').
         { cbn. rewrite Nat.sub_0_r. reflexivity. }
         rewrite Hsub' in Hconn.
         change (Ctrl.PF.Rp.step (Ctrl.cu_alloc s) None) with live0 in Hconn.
         assert (Hsnd : snd (Ctrl.PF.PQ (FreePending (Ctrl.free_target s)) (Ctrl.cu_alloc s) live0 c') = live_prev).
         { rewrite Hdestr. simpl. reflexivity. }
         rewrite Hsnd in Hconn.
         exact Hconn. }
       (* G5 fix: the aux at PQ c' is the initial aux (no Done before c', since c
          is the first Done and c' = c - 1 < c). *)
       assert (Hprem : forall c'', c'' < c' -> ~ Ctrl.PF.is_done_at (FreePending (Ctrl.free_target s)) (Ctrl.cu_alloc s) live0 c'').
       { intros c'' Hlt.
         apply Hfirst.
         lia. }
       pose proof (pf_pq_no_done_before_impl_initial_aux (FreePending (Ctrl.free_target s)) (Ctrl.cu_alloc s) live0 c' Hprem) as Haux_init.
       assert (Hrq_c : rq_c = snd (fst (fst (Ctrl.PF.PQ (FreePending (Ctrl.free_target s)) (Ctrl.cu_alloc s) live0 c')))).
       { rewrite Hdestr. cbn. reflexivity. }
       rewrite <- Hrq_c in Haux_init.
       (* Haux_init : rq_c = FreePending (free_target s). *)
       destruct ph as [ | | | ].
       + (* CheckReady: pstep goes to Request/CheckReady, never Done. Contradiction. *)
         unfold Ctrl.PF.pstep in Hdone.
         cbn in Hdone.
         exfalso.
         assert (Hcr : match (if (match Ctrl.PF.Rq.req rq_c with Some _ => true | None => false end && negb (Ctrl.PF.Rp.in_flight live_prev)) then Ctrl.PF.Request else Ctrl.PF.CheckReady) with Ctrl.PF.Done => True | _ => False end = False).
         { destruct (Ctrl.PF.Rq.req rq_c).
           - destruct (Ctrl.PF.Rp.in_flight live_prev).
             + cbn. reflexivity.
             + cbn. reflexivity.
           - cbn. reflexivity. }
         rewrite Hcr in Hdone. apply Hdone.
       + (* Request: pstep goes to Done iff the ack is available. *)
         subst rq_c.
         unfold Ctrl.PF.pstep in Hdone.
         cbn in Hdone.
         (* Bridge the stuck let-pair in Hdone. *)
         replace (let (b, sz) := Ctrl.free_target s in Some (b, sz)) with (Some (Ctrl.free_target s)) in Hdone by
           (repeat (rewrite let_pair_eq); f_equal; destruct (Ctrl.free_target s); reflexivity).
          unfold Ctrl.PF.Rp.out in Hdone.
          cbn in Hdone.
         (* Hdone = match (if free_out live_prev None (Some (free_target s)) then Some tt else None)
            with None => False | Some _ => True end. *)
         assert (Hout_prev : Alloc.free_out live_prev None (Some (Ctrl.free_target s)) = true).
         { destruct (Alloc.free_out live_prev None (Some (Ctrl.free_target s))) eqn:Hout0.
           - (* true: the goal is true = true. *)
             reflexivity.
           - (* false: Hdone already has free_out := false (eqn substitution). *)
             cbn in Hdone.
             exfalso.
             exact Hdone. }
         (* C: ack available at step S c' (by stability from c'). *)
         assert (Hout_c : Alloc.free_out (iter f (S c') live0) None (Some (Ctrl.free_target s)) = true).
         { assert (Hle : c' <= S c'). { lia. }
           pose proof (Alloc.stable_free live0 None (Some (Ctrl.free_target s)) c' (S c') Hle) as Hstable.
           destruct (Alloc.free_out (iter (fun s' : Alloc.t => Alloc.step s' None (Some (Ctrl.free_target s))) c' live0) None (Some (Ctrl.free_target s))) eqn:Hout0.
           - (* true: by stability, true at S c' (eqn substitution already applied to Hstable). *)
             cbn in Hstable.
             exact Hstable.
           - (* false: contradicts Hout_prev (the ack is at c'). *)
             exfalso.
             unfold Ctrl.PF.Rp.out in Hout_prev.
             simpl in Hout_prev.
             rewrite Hlive in Hout_prev.
             change (iter f c' live0) with
                    (iter (fun s' : Alloc.t => Alloc.step s' None (Some (Ctrl.free_target s))) c' live0) in Hout_prev.
             rewrite Hout0 in Hout_prev.
             cbn in Hout_prev.
             discriminate Hout_prev. }
         (* F: aux pending2 at PQ (c+1). The aux at PQ … c is FreePending (rq_c),
            so the Done->CheckReady pstep consumes the ack and sets the aux to
            FreePending2. (NO GPair / NO pinning sub-goal.) *)
         assert (Haux_loaded : pf_is_pending2 (fst (Ctrl.PF.PQ (FreePending (Ctrl.free_target s)) (Ctrl.cu_alloc s)
                                                             live0 ((S c') + 1))) = true).
         { unfold pf_is_pending2.
           rewrite (Nat.add_1_r (S c')).
           pose proof (PF_PQ_S (FreePending (Ctrl.free_target s)) (Ctrl.cu_alloc s) live0 (S c')) as Hexp2.
           rewrite Hexp2.
           repeat (rewrite let_pair_eq).
           rewrite Hexp.
           repeat (rewrite let_pair_eq).
           unfold Ctrl.PF.pstep.
           cbn.
           repeat (replace (let (b, sz) := Ctrl.free_target s in Some (b, sz)) with (Some (Ctrl.free_target s)) by (repeat (rewrite let_pair_eq); f_equal; destruct (Ctrl.free_target s); reflexivity)).
           unfold Ctrl.PF.Rp.out.
           rewrite Hout_prev.
           cbn.
           assert (iter_S : forall (A : Type) (f : A -> A) (n' : nat) (a : A),
                    iter f (S n') a = iter f n' (f a)).
           { intros. reflexivity. }
           assert (iter_comm : forall (A : Type) (h : A -> A) (k : nat) (a : A),
                    iter h k (h a) = h (iter h k a)).
           { intros A h k a. revert a. induction k; intros a; cbn; auto. }
           assert (HliveS : Ctrl.PF.Rp.step live_prev (Some (Ctrl.free_target s)) = iter f (S c') live0).
           { change (Ctrl.PF.Rp.step live_prev (Some (Ctrl.free_target s))) with (f live_prev).
             rewrite Hlive.
             rewrite (iter_S _ f c' live0).
             rewrite (iter_comm _ f c' live0).
             reflexivity. }
           rewrite HliveS.
           rewrite Hout_c.
           cbn.
           destruct (Ctrl.free_target s) as [b sz].
           cbn.
           reflexivity. }
         (* G: P (c+2) = true. *)
         assert (Hloaded : P ((S c') + 2) = true).
         { unfold P.
           assert (Hcnt : (S c') + 2 = S ((S c') + 1)). { lia. }
           rewrite Hcnt.
             pose proof (free_traj_from_checkready (Ctrl.free_target s) (Ctrl.cu_alloc s)
                    (Ctrl.cu_alloc s) ((S c') + 1) Hreq Hidle) as Htraj.
           change (Ctrl.PF.Rp.step (Ctrl.cu_alloc s) None) with live0 in Htraj.
           change (frst0) with (Ctrl.PF.CheckReady, FreePending (Ctrl.free_target s), Ctrl.cu_alloc s).
           rewrite Htraj.
           exact Haux_loaded. }
         (* Tail: first_true, free1_stay_when_pending, step_free1_eval, bound. *)
         pose proof (first_true P ((S c') + 2) Hmono H0 Hloaded) as Hfirst_t.
         destruct Hfirst_t as [m [Hm [Hpm Hj]]].
         assert (Hmneq0 : m <> 0).
         { intro Hm0. subst m. rewrite H0 in Hpm. discriminate Hpm. }
         assert (Hmpos : 0 < m). { lia. }
         assert (Haux_false : forall j, j <= m - 1 -> P j = false).
         { intros j Hjle.
           assert (Hjlt : j < m). { lia. }
           exact (Hj j Hjlt). }
         pose proof (free1_stay_when_pending s frst0 (m - 1) Hctl Hproto Haux_false) as Hstay.
         assert (Hm1le : m - 1 <= m - 1). { lia. }
         pose proof (Hstay (m - 1) Hm1le) as Hctl_m1.
         exists m.
         (* Uniformity: PF.Rp.cycle_bound live0 (Some (free_target s)) = PF.Rp.cycle_bound live0 (Some (0,0)). *)
         assert (Huni : Ctrl.PF.Rp.cycle_bound live0 (Some (Ctrl.free_target s)) = Ctrl.PF.Rp.cycle_bound live0 (Some (0, 0))).
         { unfold Ctrl.PF.Rp.cycle_bound.
           change (Alloc.cycle_bound live0 None (Some (Ctrl.free_target s)) = Alloc.cycle_bound live0 None (Some (0, 0))).
           exact (Alloc.cycle_bound_free_uniform live0 (Ctrl.free_target s) (0, 0)). }
         change (Ctrl.PF.Rp.step (Ctrl.cu_alloc s) None) with live0 in Hcb.
         set (CB0 := Ctrl.PF.Rp.cycle_bound live0 (Some (0, 0))).
         (* cu_ctl (iter step m s) = CtlFree2. *)
         assert (HmS : m = S (m - 1)). { lia. }
         (* Bridge: proto + allocator at step m-1 match the trajectory. *)
         pose proof (free1_bridge s frst0 (m - 1) Hctl Hproto Hstay) as Hbr.
         repeat (rewrite let_pair_eq in Hbr).
         cbn in Hbr.
         destruct Hbr as [Hproto_m1 Halloc_m1].
         (* cu_drive advances the proto by one pstep (CtlFree1 branch). *)
         assert (Hproto_drive : Ctrl.cu_proto (Ctrl.cu_drive (iter step (m - 1) s))
                        = Ctrl.PLFree (fst (free_traj frst0 (Ctrl.cu_alloc s) m))).
         { unfold Ctrl.cu_drive.
           rewrite Hctl_m1, Hproto_m1, Halloc_m1.
           repeat (rewrite let_pair_eq).
           pose proof (free_traj_S frst0 (Ctrl.cu_alloc s) (m - 1)) as HtrajS.
           assert (Htraj_m : free_traj frst0 (Ctrl.cu_alloc s) m
                        = free_traj frst0 (Ctrl.cu_alloc s) (S (m - 1))).
           { f_equal. exact HmS. }
           rewrite Htraj_m.
           rewrite HtrajS.
           cbn.
           repeat (rewrite let_pair_eq).
           reflexivity. }
         (* ctl_free1_done (cu_drive (iter step (m-1) s)) = true. *)
         assert (Hdone_drive : Ctrl.ctl_free1_done (Ctrl.cu_drive (iter step (m - 1) s)) = true).
         { unfold Ctrl.ctl_free1_done, Ctrl.free_aux.
           rewrite Hproto_drive.
           unfold P in Hpm.
           destruct (pf_aux (fst (free_traj frst0 (Ctrl.cu_alloc s) m))) as [b_sz | b_sz2 | ] eqn:Haux_eq.
           + (* FreePending: progress 0, so pf_is_pending2 = false. Contradicts Hpm. *)
             unfold pf_is_pending2 in Hpm.
             rewrite Haux_eq in Hpm.
             cbn in Hpm.
             discriminate Hpm.
           + (* FreePending2: progress 1, so pf_is_pending2 = true. *)
             unfold pf_aux in Haux_eq.
             rewrite Haux_eq.
             cbn.
             reflexivity.
           + (* Freed: progress 2, so pf_is_pending2 = true. *)
             unfold pf_aux in Haux_eq.
             rewrite Haux_eq.
             cbn.
             reflexivity. }
         (* cu_ctl (cu_drive (iter step (m-1) s)) = CtlFree1. *)
         assert (Hph : Ctrl.cu_ctl (Ctrl.cu_drive (iter step (m - 1) s)) = CtlFree1).
         { unfold Ctrl.cu_drive.
           rewrite Hctl_m1, Hproto_m1.
           repeat (rewrite let_pair_eq).
           cbn.
           reflexivity. }
         assert (iter_comm : forall (A : Type) (h : A -> A) (k : nat) (a : A),
                  iter h k (h a) = h (iter h k a)).
         { intros A h k a. revert a. induction k; intros a; cbn; auto. }
         pose proof (step_free1_eval (iter step (m - 1) s) Hph) as Hsfe.
         split.
         { assert (Hmid : S c' + 2 <= CB0 + 3).
           { assert (Hcb0 : S c' <= CB0 + 1).
             { change (S c' <= Ctrl.PF.Rp.cycle_bound live0 (Some (0, 0)) + 1).
               rewrite <- Huni.
               exact Hcb. }
             lia. }
           exact (Nat.le_trans _ _ _ Hm Hmid). }
         split.
         { (* B: cu_ctl (iter step m s) = CtlFree2. *)
           rewrite HmS.
           cbn.
           rewrite (iter_comm _ step (m - 1) s).
           rewrite Hsfe.
           rewrite Hdone_drive.
           cbn.
           reflexivity. }
         split.
         { (* 0 < n *) exact Hmpos. }
         (* C: the GAP-F facts at the CtlFree2 entry. *)
         (* Relate the m-th trajectory state to the one pstep from the m-1 state. *)
         assert (Hastm : fst (free_traj frst0 (Ctrl.cu_alloc s) m)
                    = fst (Ctrl.PF.pstep (fst (free_traj frst0 (Ctrl.cu_alloc s) (m - 1)))
                                       (snd (free_traj frst0 (Ctrl.cu_alloc s) (m - 1))))).
         { assert (Htraj_m : free_traj frst0 (Ctrl.cu_alloc s) m
              = free_traj frst0 (Ctrl.cu_alloc s) (S (m - 1))).
           { f_equal. exact HmS. }
           rewrite Htraj_m.
           rewrite (free_traj_S frst0 (Ctrl.cu_alloc s) (m - 1)).
           repeat (rewrite let_pair_eq).
           cbn.
           reflexivity. }
         (* The aux at m-1 is FreePending (P (m-1) = false). *)
         destruct (pf_aux (fst (free_traj frst0 (Ctrl.cu_alloc s) (m - 1)))) as [t0 | t0p | ] eqn:Haux_m1_eq.
         - (* FreePending t0: proceed. *)
           (* The aux at m is FreePending2 t. *)
           assert (Hauxm_fp2 : exists t, pf_aux (fst (free_traj frst0 (Ctrl.cu_alloc s) m)) = FreePending2 t).
           { destruct (pf_aux (fst (free_traj frst0 (Ctrl.cu_alloc s) m))) as [t | t2 | ] eqn:Hauxm_eq.
             + (* FreePending t: contradicts Hpm (pf_is_pending2 FreePending = false). *)
               assert (Hpm_false : P m = false).
               { unfold P. unfold pf_is_pending2.
                 rewrite Hauxm_eq.
                 cbn.
                 reflexivity. }
               rewrite Hpm_false in Hpm.
               discriminate Hpm.
             + (* FreePending2 t2: the eqn substitution makes the goal
                  FreePending2 t2 = FreePending2 t2. *)
               eexists t2.
               reflexivity.
             + (* Freed: contradicts pf_fp_step_neq_freed. *)
               exfalso.
               pose proof (pf_fp_step_neq_freed (fst (free_traj frst0 (Ctrl.cu_alloc s) (m - 1)))
                                              (snd (free_traj frst0 (Ctrl.cu_alloc s) (m - 1))) t0 Haux_m1_eq) as Hneq.
               apply Hneq.
               rewrite <- Hastm.
               exact Hauxm_eq. }
           destruct Hauxm_fp2 as [t Hauxm_eq].
           (* The phase at m-1 was Done (FreePending t0 -> FreePending2 t). *)
           assert (Hph_m1_done : fst (fst (fst (free_traj frst0 (Ctrl.cu_alloc s) (m - 1)))) = Ctrl.PF.Done).
           { apply (pf_aux_fp_to_fp2_impl_done (fst (free_traj frst0 (Ctrl.cu_alloc s) (m - 1)))
                                               (snd (free_traj frst0 (Ctrl.cu_alloc s) (m - 1))) t0 t).
             - rewrite Haux_m1_eq. reflexivity.
             - rewrite <- Hastm. exact Hauxm_eq. }
           (* The phase at m is CheckReady. *)
           assert (Hphase_cr : fst (fst (fst (free_traj frst0 (Ctrl.cu_alloc s) m))) = Ctrl.PF.CheckReady).
           { rewrite Hastm.
             apply (pf_phase_checkready_after_done (fst (free_traj frst0 (Ctrl.cu_alloc s) (m - 1)))
                                                   (snd (free_traj frst0 (Ctrl.cu_alloc s) (m - 1)))).
             exact Hph_m1_done. }
           eexists (fst (free_traj frst0 (Ctrl.cu_alloc s) m)).
           eexists t.
           split.
           { (* cu_proto (iter step m s) = PLFree (fst (free_traj ... m)). *)
             rewrite HmS. cbn. rewrite (iter_comm _ step (m - 1) s).
             rewrite Hsfe. rewrite Hdone_drive. cbn.
             rewrite Hproto_drive.
             (* Bridge the let form back to the fixpoint form (m-1 is not a
                literal, so the fixpoint does not iota-reduce under
                conversion): fold the let with [<- free_traj_S], then fold
                [S (m-1)] back to [m] with [<- HmS]. *)
             rewrite <- (free_traj_S frst0 (Ctrl.cu_alloc s) (m - 1)).
             rewrite <- HmS.
             reflexivity. }
           split.
           { exact Hauxm_eq. }
           split.
           { exact Hphase_cr. }
           split.
           { (* frst0' = fst (free_traj (init_free_proto s) (cu_alloc s) n). *)
             change (free_traj frst0 (Ctrl.cu_alloc s) m)
               with (free_traj (Ctrl.init_free_proto s) (Ctrl.cu_alloc s) m).
             reflexivity. }
           (* forall k, k < n -> pf_is_pending2 ... = false. *)
           intros k Hk.
           assert (Hklt : k < m). { lia. }
           change (free_traj (Ctrl.init_free_proto s) (Ctrl.cu_alloc s) k)
             with (free_traj frst0 (Ctrl.cu_alloc s) k).
           exact (Hj k Hklt).
         - (* FreePending2 t0p: contradicts P (m-1) = false. *)
           exfalso.
           unfold P in Haux_false.
           specialize (Haux_false (m - 1) Hm1le).
           unfold pf_is_pending2 in Haux_false.
           rewrite Haux_m1_eq in Haux_false.
           cbn in Haux_false.
           discriminate Haux_false.
         - (* Freed: contradicts P (m-1) = false. *)
           exfalso.
           unfold P in Haux_false.
           specialize (Haux_false (m - 1) Hm1le).
           unfold pf_is_pending2 in Haux_false.
           rewrite Haux_m1_eq in Haux_false.
           cbn in Haux_false.
           discriminate Haux_false.
       + (* Wait: IDENTICAL to the Request branch (same pstep shape). *)
         subst rq_c.
         unfold Ctrl.PF.pstep in Hdone.
         cbn in Hdone.
         (* Bridge the stuck let-pair in Hdone. *)
         replace (let (b, sz) := Ctrl.free_target s in Some (b, sz)) with (Some (Ctrl.free_target s)) in Hdone by
           (repeat (rewrite let_pair_eq); f_equal; destruct (Ctrl.free_target s); reflexivity).
          unfold Ctrl.PF.Rp.out in Hdone.
          cbn in Hdone.
         (* Hdone = match (if free_out live_prev None (Some (free_target s)) then Some tt else None)
            with None => False | Some _ => True end. *)
         assert (Hout_prev : Alloc.free_out live_prev None (Some (Ctrl.free_target s)) = true).
         { destruct (Alloc.free_out live_prev None (Some (Ctrl.free_target s))) eqn:Hout0.
           - (* true: the goal is true = true. *)
             reflexivity.
           - (* false: Hdone already has free_out := false (eqn substitution). *)
             cbn in Hdone.
             exfalso.
             exact Hdone. }
         assert (Hout_c : Alloc.free_out (iter f (S c') live0) None (Some (Ctrl.free_target s)) = true).
         { assert (Hle : c' <= S c'). { lia. }
           pose proof (Alloc.stable_free live0 None (Some (Ctrl.free_target s)) c' (S c') Hle) as Hstable.
           destruct (Alloc.free_out (iter (fun s' : Alloc.t => Alloc.step s' None (Some (Ctrl.free_target s))) c' live0) None (Some (Ctrl.free_target s))) eqn:Hout0.
           - (* true: by stability, true at S c' (eqn substitution already applied to Hstable). *)
             cbn in Hstable.
             exact Hstable.
           - exfalso.
             unfold Ctrl.PF.Rp.out in Hout_prev.
             simpl in Hout_prev.
             rewrite Hlive in Hout_prev.
             change (iter f c' live0) with
                    (iter (fun s' : Alloc.t => Alloc.step s' None (Some (Ctrl.free_target s))) c' live0) in Hout_prev.
             rewrite Hout0 in Hout_prev.
             cbn in Hout_prev.
             discriminate Hout_prev. }
         assert (Haux_loaded : pf_is_pending2 (fst (Ctrl.PF.PQ (FreePending (Ctrl.free_target s)) (Ctrl.cu_alloc s)
                                                             live0 ((S c') + 1))) = true).
         { unfold pf_is_pending2.
           rewrite (Nat.add_1_r (S c')).
           pose proof (PF_PQ_S (FreePending (Ctrl.free_target s)) (Ctrl.cu_alloc s) live0 (S c')) as Hexp2.
           rewrite Hexp2.
           repeat (rewrite let_pair_eq).
           rewrite Hexp.
           repeat (rewrite let_pair_eq).
           unfold Ctrl.PF.pstep.
           cbn.
           repeat (replace (let (b, sz) := Ctrl.free_target s in Some (b, sz)) with (Some (Ctrl.free_target s)) by (repeat (rewrite let_pair_eq); f_equal; destruct (Ctrl.free_target s); reflexivity)).
           unfold Ctrl.PF.Rp.out.
           rewrite Hout_prev.
           cbn.
           assert (iter_S : forall (A : Type) (f : A -> A) (n' : nat) (a : A),
                    iter f (S n') a = iter f n' (f a)).
           { intros. reflexivity. }
           assert (iter_comm : forall (A : Type) (h : A -> A) (k : nat) (a : A),
                    iter h k (h a) = h (iter h k a)).
           { intros A h k a. revert a. induction k; intros a; cbn; auto. }
           assert (HliveS : Ctrl.PF.Rp.step live_prev (Some (Ctrl.free_target s)) = iter f (S c') live0).
           { change (Ctrl.PF.Rp.step live_prev (Some (Ctrl.free_target s))) with (f live_prev).
             rewrite Hlive.
             rewrite (iter_S _ f c' live0).
             rewrite (iter_comm _ f c' live0).
             reflexivity. }
           rewrite HliveS.
           rewrite Hout_c.
           cbn.
           destruct (Ctrl.free_target s) as [b sz].
           cbn.
           reflexivity. }
         assert (Hloaded : P ((S c') + 2) = true).
         { unfold P.
           assert (Hcnt : (S c') + 2 = S ((S c') + 1)). { lia. }
           rewrite Hcnt.
             pose proof (free_traj_from_checkready (Ctrl.free_target s) (Ctrl.cu_alloc s)
                    (Ctrl.cu_alloc s) ((S c') + 1) Hreq Hidle) as Htraj.
           change (Ctrl.PF.Rp.step (Ctrl.cu_alloc s) None) with live0 in Htraj.
           change (frst0) with (Ctrl.PF.CheckReady, FreePending (Ctrl.free_target s), Ctrl.cu_alloc s).
           rewrite Htraj.
           exact Haux_loaded. }
         pose proof (first_true P ((S c') + 2) Hmono H0 Hloaded) as Hfirst_t.
         destruct Hfirst_t as [m [Hm [Hpm Hj]]].
         assert (Hmneq0 : m <> 0).
         { intro Hm0. subst m. rewrite H0 in Hpm. discriminate Hpm. }
         assert (Hmpos : 0 < m). { lia. }
         assert (Haux_false : forall j, j <= m - 1 -> P j = false).
         { intros j Hjle.
           assert (Hjlt : j < m). { lia. }
           exact (Hj j Hjlt). }
         pose proof (free1_stay_when_pending s frst0 (m - 1) Hctl Hproto Haux_false) as Hstay.
         assert (Hm1le : m - 1 <= m - 1). { lia. }
         pose proof (Hstay (m - 1) Hm1le) as Hctl_m1.
         exists m.
         (* Uniformity: PF.Rp.cycle_bound live0 (Some (free_target s)) = PF.Rp.cycle_bound live0 (Some (0,0)). *)
         assert (Huni : Ctrl.PF.Rp.cycle_bound live0 (Some (Ctrl.free_target s)) = Ctrl.PF.Rp.cycle_bound live0 (Some (0, 0))).
         { unfold Ctrl.PF.Rp.cycle_bound.
           change (Alloc.cycle_bound live0 None (Some (Ctrl.free_target s)) = Alloc.cycle_bound live0 None (Some (0, 0))).
           exact (Alloc.cycle_bound_free_uniform live0 (Ctrl.free_target s) (0, 0)). }
         change (Ctrl.PF.Rp.step (Ctrl.cu_alloc s) None) with live0 in Hcb.
         set (CB0 := Ctrl.PF.Rp.cycle_bound live0 (Some (0, 0))).
         (* cu_ctl (iter step m s) = CtlFree2. *)
         assert (HmS : m = S (m - 1)). { lia. }
         (* Bridge: proto + allocator at step m-1 match the trajectory. *)
         pose proof (free1_bridge s frst0 (m - 1) Hctl Hproto Hstay) as Hbr.
         repeat (rewrite let_pair_eq in Hbr).
         cbn in Hbr.
         destruct Hbr as [Hproto_m1 Halloc_m1].
         (* cu_drive advances the proto by one pstep (CtlFree1 branch). *)
         assert (Hproto_drive : Ctrl.cu_proto (Ctrl.cu_drive (iter step (m - 1) s))
                        = Ctrl.PLFree (fst (free_traj frst0 (Ctrl.cu_alloc s) m))).
         { unfold Ctrl.cu_drive.
           rewrite Hctl_m1, Hproto_m1, Halloc_m1.
           repeat (rewrite let_pair_eq).
           pose proof (free_traj_S frst0 (Ctrl.cu_alloc s) (m - 1)) as HtrajS.
           assert (Htraj_m : free_traj frst0 (Ctrl.cu_alloc s) m
                        = free_traj frst0 (Ctrl.cu_alloc s) (S (m - 1))).
           { f_equal. exact HmS. }
           rewrite Htraj_m.
           rewrite HtrajS.
           cbn.
           repeat (rewrite let_pair_eq).
           reflexivity. }
         (* ctl_free1_done (cu_drive (iter step (m-1) s)) = true. *)
         assert (Hdone_drive : Ctrl.ctl_free1_done (Ctrl.cu_drive (iter step (m - 1) s)) = true).
         { unfold Ctrl.ctl_free1_done, Ctrl.free_aux.
           rewrite Hproto_drive.
           unfold P in Hpm.
           destruct (pf_aux (fst (free_traj frst0 (Ctrl.cu_alloc s) m))) as [b_sz | b_sz2 | ] eqn:Haux_eq.
           + (* FreePending: progress 0, so pf_is_pending2 = false. Contradicts Hpm. *)
             unfold pf_is_pending2 in Hpm.
             rewrite Haux_eq in Hpm.
             cbn in Hpm.
             discriminate Hpm.
           + (* FreePending2: progress 1, so pf_is_pending2 = true. *)
             unfold pf_aux in Haux_eq.
             rewrite Haux_eq.
             cbn.
             reflexivity.
           + (* Freed: progress 2, so pf_is_pending2 = true. *)
             unfold pf_aux in Haux_eq.
             rewrite Haux_eq.
             cbn.
             reflexivity. }
         (* cu_ctl (cu_drive (iter step (m-1) s)) = CtlFree1. *)
         assert (Hph : Ctrl.cu_ctl (Ctrl.cu_drive (iter step (m - 1) s)) = CtlFree1).
         { unfold Ctrl.cu_drive.
           rewrite Hctl_m1, Hproto_m1.
           repeat (rewrite let_pair_eq).
           cbn.
           reflexivity. }
         assert (iter_comm : forall (A : Type) (h : A -> A) (k : nat) (a : A),
                  iter h k (h a) = h (iter h k a)).
         { intros A h k a. revert a. induction k; intros a; cbn; auto. }
         pose proof (step_free1_eval (iter step (m - 1) s) Hph) as Hsfe.
         split.
         { assert (Hmid : S c' + 2 <= CB0 + 3).
           { assert (Hcb0 : S c' <= CB0 + 1).
             { change (S c' <= Ctrl.PF.Rp.cycle_bound live0 (Some (0, 0)) + 1).
               rewrite <- Huni.
               exact Hcb. }
             lia. }
           exact (Nat.le_trans _ _ _ Hm Hmid). }
         split.
         { (* B: cu_ctl (iter step m s) = CtlFree2. *)
           rewrite HmS.
           cbn.
           rewrite (iter_comm _ step (m - 1) s).
           rewrite Hsfe.
           rewrite Hdone_drive.
           cbn.
           reflexivity. }
         split.
         { (* 0 < n *) exact Hmpos. }
         (* C: the GAP-F facts at the CtlFree2 entry. *)
         (* Relate the m-th trajectory state to the one pstep from the m-1 state. *)
         assert (Hastm : fst (free_traj frst0 (Ctrl.cu_alloc s) m)
                    = fst (Ctrl.PF.pstep (fst (free_traj frst0 (Ctrl.cu_alloc s) (m - 1)))
                                       (snd (free_traj frst0 (Ctrl.cu_alloc s) (m - 1))))).
         { assert (Htraj_m : free_traj frst0 (Ctrl.cu_alloc s) m
              = free_traj frst0 (Ctrl.cu_alloc s) (S (m - 1))).
           { f_equal. exact HmS. }
           rewrite Htraj_m.
           rewrite (free_traj_S frst0 (Ctrl.cu_alloc s) (m - 1)).
           repeat (rewrite let_pair_eq).
           cbn.
           reflexivity. }
         (* The aux at m-1 is FreePending (P (m-1) = false). *)
         destruct (pf_aux (fst (free_traj frst0 (Ctrl.cu_alloc s) (m - 1)))) as [t0 | t0p | ] eqn:Haux_m1_eq.
         - (* FreePending t0: proceed. *)
           (* The aux at m is FreePending2 t. *)
           assert (Hauxm_fp2 : exists t, pf_aux (fst (free_traj frst0 (Ctrl.cu_alloc s) m)) = FreePending2 t).
           { destruct (pf_aux (fst (free_traj frst0 (Ctrl.cu_alloc s) m))) as [t | t2 | ] eqn:Hauxm_eq.
             + (* FreePending t: contradicts Hpm (pf_is_pending2 FreePending = false). *)
               assert (Hpm_false : P m = false).
               { unfold P. unfold pf_is_pending2.
                 rewrite Hauxm_eq.
                 cbn.
                 reflexivity. }
               rewrite Hpm_false in Hpm.
               discriminate Hpm.
             + (* FreePending2 t2: the eqn substitution makes the goal
                  FreePending2 t2 = FreePending2 t2. *)
               eexists t2.
               reflexivity.
             + (* Freed: contradicts pf_fp_step_neq_freed. *)
               exfalso.
               pose proof (pf_fp_step_neq_freed (fst (free_traj frst0 (Ctrl.cu_alloc s) (m - 1)))
                                              (snd (free_traj frst0 (Ctrl.cu_alloc s) (m - 1))) t0 Haux_m1_eq) as Hneq.
               apply Hneq.
               rewrite <- Hastm.
               exact Hauxm_eq. }
           destruct Hauxm_fp2 as [t Hauxm_eq].
           (* The phase at m-1 was Done (FreePending t0 -> FreePending2 t). *)
           assert (Hph_m1_done : fst (fst (fst (free_traj frst0 (Ctrl.cu_alloc s) (m - 1)))) = Ctrl.PF.Done).
           { apply (pf_aux_fp_to_fp2_impl_done (fst (free_traj frst0 (Ctrl.cu_alloc s) (m - 1)))
                                               (snd (free_traj frst0 (Ctrl.cu_alloc s) (m - 1))) t0 t).
             - rewrite Haux_m1_eq. reflexivity.
             - rewrite <- Hastm. exact Hauxm_eq. }
           (* The phase at m is CheckReady. *)
           assert (Hphase_cr : fst (fst (fst (free_traj frst0 (Ctrl.cu_alloc s) m))) = Ctrl.PF.CheckReady).
           { rewrite Hastm.
             apply (pf_phase_checkready_after_done (fst (free_traj frst0 (Ctrl.cu_alloc s) (m - 1)))
                                                   (snd (free_traj frst0 (Ctrl.cu_alloc s) (m - 1)))).
             exact Hph_m1_done. }
           eexists (fst (free_traj frst0 (Ctrl.cu_alloc s) m)).
           eexists t.
           split.
           { (* cu_proto (iter step m s) = PLFree (fst (free_traj ... m)). *)
             rewrite HmS. cbn. rewrite (iter_comm _ step (m - 1) s).
             rewrite Hsfe. rewrite Hdone_drive. cbn.
             rewrite Hproto_drive.
             (* Bridge the let form back to the fixpoint form (m-1 is not a
                literal, so the fixpoint does not iota-reduce under
                conversion): fold the let with [<- free_traj_S], then fold
                [S (m-1)] back to [m] with [<- HmS]. *)
             rewrite <- (free_traj_S frst0 (Ctrl.cu_alloc s) (m - 1)).
             rewrite <- HmS.
             reflexivity. }
           split.
           { exact Hauxm_eq. }
           split.
           { exact Hphase_cr. }
           split.
           { (* frst0' = fst (free_traj (init_free_proto s) (cu_alloc s) n). *)
             change (free_traj frst0 (Ctrl.cu_alloc s) m)
               with (free_traj (Ctrl.init_free_proto s) (Ctrl.cu_alloc s) m).
             reflexivity. }
           (* forall k, k < n -> pf_is_pending2 ... = false. *)
           intros k Hk.
           assert (Hklt : k < m). { lia. }
           change (free_traj (Ctrl.init_free_proto s) (Ctrl.cu_alloc s) k)
             with (free_traj frst0 (Ctrl.cu_alloc s) k).
           exact (Hj k Hklt).
         - (* FreePending2 t0p: contradicts P (m-1) = false. *)
           exfalso.
           unfold P in Haux_false.
           specialize (Haux_false (m - 1) Hm1le).
           unfold pf_is_pending2 in Haux_false.
           rewrite Haux_m1_eq in Haux_false.
           cbn in Haux_false.
           discriminate Haux_false.
         - (* Freed: contradicts P (m-1) = false. *)
           exfalso.
           unfold P in Haux_false.
           specialize (Haux_false (m - 1) Hm1le).
           unfold pf_is_pending2 in Haux_false.
           rewrite Haux_m1_eq in Haux_false.
           cbn in Haux_false.
           discriminate Haux_false.
       + (* Done: pstep goes to CheckReady, never Done. Contradiction. *)
         unfold Ctrl.PF.pstep in Hdone.
         cbn in Hdone.
         destruct (Ctrl.PF.Rp.out live_prev (Ctrl.PF.Rq.req rq_c));
         cbn in Hdone; exfalso; apply Hdone.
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
     intros Hwc Hctl Hproto Haux0 Hphase.
     (* Extract the quiescence facts from well_configured (CtlFree2 case: 2 conjuncts). *)
     unfold well_configured in Hwc.
     rewrite Hctl in Hwc.
     cbn in Hwc.
     destruct Hwc as [Hidle [Hidle2 _]].
     (* The free request. *)
     assert (Hreq : Ctrl.PF.Rq.req (FreePending2 t) = Some t).
     { cbn.
       repeat (rewrite let_pair_eq).
       f_equal.
       destruct t.
       reflexivity. }
     (* pprogress: the protocol reaches Done within the bound (c is the FIRST Done). *)
     pose proof (Ctrl.PF.pprogress (FreePending2 t) (snd frst0)
                (Ctrl.PF.Rp.step (Ctrl.cu_alloc s) None) (t) Hreq Hidle2) as Hprog.
     destruct Hprog as [c [Hcb [Hdone [Hcpos [Hconn [Hph_c' Hfirst]]]]]].
     set (P := fun j : nat => pf_is_freed (fst (free_traj frst0 (Ctrl.cu_alloc s) j))).
     (* P 0 = false: the aux is FreePending at step 0. *)
     assert (H0 : P 0 = false).
     { unfold P.
       assert (Hbase : free_traj frst0 (Ctrl.cu_alloc s) 0 = (frst0, Ctrl.cu_alloc s)).
       { reflexivity. }
       rewrite Hbase.
       assert (Hfst : fst (frst0, Ctrl.cu_alloc s) = frst0).
       { reflexivity. }
       rewrite Hfst.
       unfold pf_is_freed.
       rewrite Haux0.
       cbn.
       reflexivity. }
     (* Monotonicity: the aux, once pending2, stays pending2 along free_traj. *)
     assert (Hmono : forall k, P k = true -> P (S k) = true).
     { intros k Hpk.
       unfold P.
       rewrite (free_traj_S frst0 (Ctrl.cu_alloc s) k).
       repeat (rewrite let_pair_eq).
       cbn.
       apply pf_is_freed_mono.
       exact Hpk. }
     (* c > 0 (PQ 0 is Request, not Done) + expand PQ … c via PQ_S. *)
     destruct c as [| c'].
     * (* c = 0: PQ … 0 is in the Request phase, not Done. Contradiction. *)
       cbn in Hdone.
       exfalso.
       apply Hdone.
     * (* c = S c'. *)
       set (live0 := Ctrl.PF.Rp.step (Ctrl.cu_alloc s) None).
       set (f := fun s' : Alloc.t => Ctrl.PF.Rp.step s' (Some (t))).
       change (Ctrl.PF.Rp.step (Ctrl.cu_alloc s) None) with live0 in Hdone.
       set (live_c := iter f (S c') live0).
       pose proof (PF_PQ_S (FreePending2 t) (snd frst0) live0 c') as Hexp.
       unfold Ctrl.PF.is_done_at in Hdone.
       rewrite Hexp in Hdone.
       repeat (rewrite let_pair_eq in Hdone).
       destruct (Ctrl.PF.PQ (FreePending2 t) (snd frst0) live0 c')
         as [state_c' live_prev] eqn:Hdestr.
       destruct state_c' as [ph_rq alloc_c].
       destruct ph_rq as [ph rq_c].
       (* Hlive: the live allocator at step c' is the held-request iter trajectory. *)
       assert (Hlive : live_prev = iter f c' live0).
       { assert (Hsub' : S c' - 1 = c').
         { cbn. rewrite Nat.sub_0_r. reflexivity. }
         rewrite Hsub' in Hconn.
         change (Ctrl.PF.Rp.step (Ctrl.cu_alloc s) None) with live0 in Hconn.
         assert (Hsnd : snd (Ctrl.PF.PQ (FreePending2 t) (snd frst0) live0 c') = live_prev).
         { rewrite Hdestr. simpl. reflexivity. }
         rewrite Hsnd in Hconn.
         exact Hconn. }
       (* G5 fix: the aux at PQ c' is the initial aux (no Done before c', since c
          is the first Done and c' = c - 1 < c). *)
       assert (Hprem : forall c'', c'' < c' -> ~ Ctrl.PF.is_done_at (FreePending2 t) (snd frst0) live0 c'').
       { intros c'' Hlt.
         apply Hfirst.
         lia. }
       pose proof (pf_pq_no_done_before_impl_initial_aux (FreePending2 t) (snd frst0) live0 c' Hprem) as Haux_init.
       assert (Hrq_c : rq_c = snd (fst (fst (Ctrl.PF.PQ (FreePending2 t) (snd frst0) live0 c')))).
       { rewrite Hdestr. cbn. reflexivity. }
       rewrite <- Hrq_c in Haux_init.
       (* Haux_init : rq_c = FreePending (free_target s). *)
       destruct ph as [ | | | ].
       + (* CheckReady: pstep goes to Request/CheckReady, never Done. Contradiction. *)
         unfold Ctrl.PF.pstep in Hdone.
         cbn in Hdone.
         exfalso.
         assert (Hcr : match (if (match Ctrl.PF.Rq.req rq_c with Some _ => true | None => false end && negb (Ctrl.PF.Rp.in_flight live_prev)) then Ctrl.PF.Request else Ctrl.PF.CheckReady) with Ctrl.PF.Done => True | _ => False end = False).
         { destruct (Ctrl.PF.Rq.req rq_c).
           - destruct (Ctrl.PF.Rp.in_flight live_prev).
             + cbn. reflexivity.
             + cbn. reflexivity.
           - cbn. reflexivity. }
         rewrite Hcr in Hdone. apply Hdone.
       + (* Request: pstep goes to Done iff the ack is available. *)
         subst rq_c.
         unfold Ctrl.PF.pstep in Hdone.
         cbn in Hdone.
         (* Bridge the stuck let-pair in Hdone. *)
         replace (let (b, sz) := t in Some (b, sz)) with (Some (t)) in Hdone by
           (repeat (rewrite let_pair_eq); f_equal; destruct (t); reflexivity).
          unfold Ctrl.PF.Rp.out in Hdone.
          cbn in Hdone.
         (* Hdone = match (if free_out live_prev None (Some (free_target s)) then Some tt else None)
            with None => False | Some _ => True end. *)
         assert (Hout_prev : Alloc.free_out live_prev None (Some (t)) = true).
         { destruct (Alloc.free_out live_prev None (Some (t))) eqn:Hout0.
           - (* true: the goal is true = true. *)
             reflexivity.
           - (* false: Hdone already has free_out := false (eqn substitution). *)
             cbn in Hdone.
             exfalso.
             exact Hdone. }
         (* C: ack available at step S c' (by stability from c'). *)
         assert (Hout_c : Alloc.free_out (iter f (S c') live0) None (Some (t)) = true).
         { assert (Hle : c' <= S c'). { lia. }
           pose proof (Alloc.stable_free live0 None (Some (t)) c' (S c') Hle) as Hstable.
           destruct (Alloc.free_out (iter (fun s' : Alloc.t => Alloc.step s' None (Some (t))) c' live0) None (Some (t))) eqn:Hout0.
           - (* true: by stability, true at S c' (eqn substitution already applied to Hstable). *)
             cbn in Hstable.
             exact Hstable.
           - (* false: contradicts Hout_prev (the ack is at c'). *)
             exfalso.
             unfold Ctrl.PF.Rp.out in Hout_prev.
             simpl in Hout_prev.
             rewrite Hlive in Hout_prev.
             change (iter f c' live0) with
                    (iter (fun s' : Alloc.t => Alloc.step s' None (Some (t))) c' live0) in Hout_prev.
             rewrite Hout0 in Hout_prev.
             cbn in Hout_prev.
             discriminate Hout_prev. }
         (* F: aux pending2 at PQ (c+1). The aux at PQ … c is FreePending (rq_c),
            so the Done->CheckReady pstep consumes the ack and sets the aux to
            FreePending2. (NO GPair / NO pinning sub-goal.) *)
         assert (Haux_loaded : pf_is_freed (fst (Ctrl.PF.PQ (FreePending2 t) (snd frst0)
                                                             live0 ((S c') + 1))) = true).
         { unfold pf_is_freed.
           rewrite (Nat.add_1_r (S c')).
           pose proof (PF_PQ_S (FreePending2 t) (snd frst0) live0 (S c')) as Hexp2.
           rewrite Hexp2.
           repeat (rewrite let_pair_eq).
           rewrite Hexp.
           repeat (rewrite let_pair_eq).
           unfold Ctrl.PF.pstep.
           cbn.
           repeat (replace (let (b, sz) := t in Some (b, sz)) with (Some (t)) by (repeat (rewrite let_pair_eq); f_equal; destruct (t); reflexivity)).
           unfold Ctrl.PF.Rp.out.
           rewrite Hout_prev.
           cbn.
           assert (iter_S : forall (A : Type) (f : A -> A) (n' : nat) (a : A),
                    iter f (S n') a = iter f n' (f a)).
           { intros. reflexivity. }
           assert (iter_comm : forall (A : Type) (h : A -> A) (k : nat) (a : A),
                    iter h k (h a) = h (iter h k a)).
           { intros A h k a. revert a. induction k; intros a; cbn; auto. }
           assert (HliveS : Ctrl.PF.Rp.step live_prev (Some (t)) = iter f (S c') live0).
           { change (Ctrl.PF.Rp.step live_prev (Some (t))) with (f live_prev).
             rewrite Hlive.
             rewrite (iter_S _ f c' live0).
             rewrite (iter_comm _ f c' live0).
             reflexivity. }
           rewrite HliveS.
           rewrite Hout_c.
           cbn.
           destruct t as [b sz].
           cbn.
           reflexivity. }
         (* G: P (c+2) = true. *)
         assert (Hloaded : P ((S c') + 2) = true).
         { unfold P.
           assert (Hcnt : (S c') + 2 = S ((S c') + 1)). { lia. }
           rewrite Hcnt.
           (* Decompose frst0 into components, then rewrite phase + aux. *)
           assert (Hdecomp : frst0 = (fst (fst frst0), snd (fst frst0), snd frst0)).
           { destruct frst0 as [ph_rq a0].
             destruct ph_rq as [ph rq].
             reflexivity. }
           rewrite Hdecomp.
           rewrite Hphase.
           change (snd (fst frst0)) with (pf_aux frst0).
           rewrite Haux0.
           pose proof (free_traj_from_checkready2 (t) (snd frst0)
                    (Ctrl.cu_alloc s) ((S c') + 1) Hreq Hidle) as Htraj.
           change (Ctrl.PF.Rp.step (Ctrl.cu_alloc s) None) with live0 in Htraj.
           rewrite <- Htraj in Haux_loaded.
           exact Haux_loaded. }
         (* Tail: first_true, free2_stay_when_pending, step_free2_eval, bound. *)
         pose proof (first_true P ((S c') + 2) Hmono H0 Hloaded) as Hfirst_t.
         destruct Hfirst_t as [m [Hm [Hpm Hj]]].
         assert (Hmneq0 : m <> 0).
         { intro Hm0. subst m. rewrite H0 in Hpm. discriminate Hpm. }
         assert (Hmpos : 0 < m). { lia. }
         assert (Haux_false : forall j, j <= m - 1 -> P j = false).
         { intros j Hjle.
           assert (Hjlt : j < m). { lia. }
           exact (Hj j Hjlt). }
         pose proof (free2_stay_when_pending s frst0 (m - 1) Hctl Hproto Haux_false) as Hstay.
         assert (Hm1le : m - 1 <= m - 1). { lia. }
         pose proof (Hstay (m - 1) Hm1le) as Hctl_m1.
         exists m.
         (* Uniformity: PF.Rp.cycle_bound live0 (Some (free_target s)) = PF.Rp.cycle_bound live0 (Some (0,0)). *)
         assert (Huni : Ctrl.PF.Rp.cycle_bound live0 (Some (t)) = Ctrl.PF.Rp.cycle_bound live0 (Some (0, 0))).
         { unfold Ctrl.PF.Rp.cycle_bound.
           change (Alloc.cycle_bound live0 None (Some (t)) = Alloc.cycle_bound live0 None (Some (0, 0))).
           exact (Alloc.cycle_bound_free_uniform live0 (t) (0, 0)). }
         change (Ctrl.PF.Rp.step (Ctrl.cu_alloc s) None) with live0 in Hcb.
         set (CB0 := Ctrl.PF.Rp.cycle_bound live0 (Some (0, 0))).
         split.
         { assert (Hmid : S c' + 2 <= CB0 + 3).
           { assert (Hcb0 : S c' <= CB0 + 1).
             { change (S c' <= Ctrl.PF.Rp.cycle_bound live0 (Some (0, 0)) + 1).
               rewrite <- Huni.
               exact Hcb. }
             lia. }
           exact (Nat.le_trans _ _ _ Hm Hmid). }
         (* cu_ctl (iter step m s) = CtlFree2. *)
         assert (HmS : m = S (m - 1)). { lia. }
         (* Bridge: proto + allocator at step m-1 match the trajectory. *)
         pose proof (free2_bridge s frst0 (m - 1) Hctl Hproto Hstay) as Hbr.
         repeat (rewrite let_pair_eq in Hbr).
         cbn in Hbr.
         destruct Hbr as [Hproto_m1 Halloc_m1].
         (* cu_drive advances the proto by one pstep (CtlFree2 branch). *)
         assert (Hproto_drive : Ctrl.cu_proto (Ctrl.cu_drive (iter step (m - 1) s))
                        = Ctrl.PLFree (fst (free_traj frst0 (Ctrl.cu_alloc s) m))).
         { unfold Ctrl.cu_drive.
           rewrite Hctl_m1, Hproto_m1, Halloc_m1.
           repeat (rewrite let_pair_eq).
           pose proof (free_traj_S frst0 (Ctrl.cu_alloc s) (m - 1)) as HtrajS.
           assert (Htraj_m : free_traj frst0 (Ctrl.cu_alloc s) m
                        = free_traj frst0 (Ctrl.cu_alloc s) (S (m - 1))).
           { f_equal. exact HmS. }
           rewrite Htraj_m.
           rewrite HtrajS.
           cbn.
           repeat (rewrite let_pair_eq).
           reflexivity. }
         (* ctl_free2_done (cu_drive (iter step (m-1) s)) = true. *)
         assert (Hdone_drive : Ctrl.ctl_free2_done (Ctrl.cu_drive (iter step (m - 1) s)) = true).
         { unfold Ctrl.ctl_free2_done, Ctrl.free_aux.
           rewrite Hproto_drive.
           unfold P in Hpm.
           destruct (pf_aux (fst (free_traj frst0 (Ctrl.cu_alloc s) m))) as [b_sz | b_sz2 | ] eqn:Haux_eq.
           + (* FreePending: progress 0, so pf_is_freed = false. Contradicts Hpm. *)
             unfold pf_is_freed in Hpm.
             rewrite Haux_eq in Hpm.
             cbn in Hpm.
             discriminate Hpm.
           + (* FreePending2: progress 1, so pf_is_freed = false. Contradicts Hpm. *)
             unfold pf_is_freed in Hpm.
             rewrite Haux_eq in Hpm.
             cbn in Hpm.
             discriminate Hpm.
           + (* Freed: progress 2, so pf_is_freed = true. *)
             unfold pf_aux in Haux_eq.
             rewrite Haux_eq.
             cbn.
             reflexivity. }
         (* cu_ctl (cu_drive (iter step (m-1) s)) = CtlFree2. *)
         assert (Hph : Ctrl.cu_ctl (Ctrl.cu_drive (iter step (m - 1) s)) = CtlFree2).
         { unfold Ctrl.cu_drive.
           rewrite Hctl_m1, Hproto_m1.
           repeat (rewrite let_pair_eq).
           cbn.
           reflexivity. }
         assert (iter_comm : forall (A : Type) (h : A -> A) (k : nat) (a : A),
                  iter h k (h a) = h (iter h k a)).
         { intros A h k a. revert a. induction k; intros a; cbn; auto. }
         pose proof (step_free2_eval (iter step (m - 1) s) Hph) as Hsfe.
         rewrite HmS.
         cbn.
         rewrite (iter_comm _ step (m - 1) s).
         rewrite Hsfe.
         rewrite Hdone_drive.
         cbn.
         reflexivity.
       + (* Wait: IDENTICAL to the Request branch (same pstep shape). *)
         subst rq_c.
         unfold Ctrl.PF.pstep in Hdone.
         cbn in Hdone.
         (* Bridge the stuck let-pair in Hdone. *)
         replace (let (b, sz) := t in Some (b, sz)) with (Some (t)) in Hdone by
           (repeat (rewrite let_pair_eq); f_equal; destruct (t); reflexivity).
          unfold Ctrl.PF.Rp.out in Hdone.
          cbn in Hdone.
         (* Hdone = match (if free_out live_prev None (Some (free_target s)) then Some tt else None)
            with None => False | Some _ => True end. *)
         assert (Hout_prev : Alloc.free_out live_prev None (Some (t)) = true).
         { destruct (Alloc.free_out live_prev None (Some (t))) eqn:Hout0.
           - (* true: the goal is true = true. *)
             reflexivity.
           - (* false: Hdone already has free_out := false (eqn substitution). *)
             cbn in Hdone.
             exfalso.
             exact Hdone. }
         assert (Hout_c : Alloc.free_out (iter f (S c') live0) None (Some (t)) = true).
         { assert (Hle : c' <= S c'). { lia. }
           pose proof (Alloc.stable_free live0 None (Some (t)) c' (S c') Hle) as Hstable.
           destruct (Alloc.free_out (iter (fun s' : Alloc.t => Alloc.step s' None (Some (t))) c' live0) None (Some (t))) eqn:Hout0.
           - (* true: by stability, true at S c' (eqn substitution already applied to Hstable). *)
             cbn in Hstable.
             exact Hstable.
           - exfalso.
             unfold Ctrl.PF.Rp.out in Hout_prev.
             simpl in Hout_prev.
             rewrite Hlive in Hout_prev.
             change (iter f c' live0) with
                    (iter (fun s' : Alloc.t => Alloc.step s' None (Some (t))) c' live0) in Hout_prev.
             rewrite Hout0 in Hout_prev.
             cbn in Hout_prev.
             discriminate Hout_prev. }
         assert (Haux_loaded : pf_is_freed (fst (Ctrl.PF.PQ (FreePending2 t) (snd frst0)
                                                             live0 ((S c') + 1))) = true).
         { unfold pf_is_freed.
           rewrite (Nat.add_1_r (S c')).
           pose proof (PF_PQ_S (FreePending2 t) (snd frst0) live0 (S c')) as Hexp2.
           rewrite Hexp2.
           repeat (rewrite let_pair_eq).
           rewrite Hexp.
           repeat (rewrite let_pair_eq).
           unfold Ctrl.PF.pstep.
           cbn.
           repeat (replace (let (b, sz) := t in Some (b, sz)) with (Some (t)) by (repeat (rewrite let_pair_eq); f_equal; destruct (t); reflexivity)).
           unfold Ctrl.PF.Rp.out.
           rewrite Hout_prev.
           cbn.
           assert (iter_S : forall (A : Type) (f : A -> A) (n' : nat) (a : A),
                    iter f (S n') a = iter f n' (f a)).
           { intros. reflexivity. }
           assert (iter_comm : forall (A : Type) (h : A -> A) (k : nat) (a : A),
                    iter h k (h a) = h (iter h k a)).
           { intros A h k a. revert a. induction k; intros a; cbn; auto. }
           assert (HliveS : Ctrl.PF.Rp.step live_prev (Some (t)) = iter f (S c') live0).
           { change (Ctrl.PF.Rp.step live_prev (Some (t))) with (f live_prev).
             rewrite Hlive.
             rewrite (iter_S _ f c' live0).
             rewrite (iter_comm _ f c' live0).
             reflexivity. }
           rewrite HliveS.
           rewrite Hout_c.
           cbn.
           destruct t as [b sz].
           cbn.
           reflexivity. }
         assert (Hloaded : P ((S c') + 2) = true).
         { unfold P.
           assert (Hcnt : (S c') + 2 = S ((S c') + 1)). { lia. }
           rewrite Hcnt.
           (* Decompose frst0 into components, then rewrite phase + aux. *)
           assert (Hdecomp : frst0 = (fst (fst frst0), snd (fst frst0), snd frst0)).
           { destruct frst0 as [ph_rq a0].
             destruct ph_rq as [ph rq].
             reflexivity. }
           rewrite Hdecomp.
           rewrite Hphase.
           change (snd (fst frst0)) with (pf_aux frst0).
           rewrite Haux0.
           pose proof (free_traj_from_checkready2 (t) (snd frst0)
                    (Ctrl.cu_alloc s) ((S c') + 1) Hreq Hidle) as Htraj.
           change (Ctrl.PF.Rp.step (Ctrl.cu_alloc s) None) with live0 in Htraj.
           rewrite <- Htraj in Haux_loaded.
           exact Haux_loaded. }
         pose proof (first_true P ((S c') + 2) Hmono H0 Hloaded) as Hfirst_t.
         destruct Hfirst_t as [m [Hm [Hpm Hj]]].
         assert (Hmneq0 : m <> 0).
         { intro Hm0. subst m. rewrite H0 in Hpm. discriminate Hpm. }
         assert (Hmpos : 0 < m). { lia. }
         assert (Haux_false : forall j, j <= m - 1 -> P j = false).
         { intros j Hjle.
           assert (Hjlt : j < m). { lia. }
           exact (Hj j Hjlt). }
         pose proof (free2_stay_when_pending s frst0 (m - 1) Hctl Hproto Haux_false) as Hstay.
         assert (Hm1le : m - 1 <= m - 1). { lia. }
         pose proof (Hstay (m - 1) Hm1le) as Hctl_m1.
         exists m.
         (* Uniformity: PF.Rp.cycle_bound live0 (Some (free_target s)) = PF.Rp.cycle_bound live0 (Some (0,0)). *)
         assert (Huni : Ctrl.PF.Rp.cycle_bound live0 (Some (t)) = Ctrl.PF.Rp.cycle_bound live0 (Some (0, 0))).
         { unfold Ctrl.PF.Rp.cycle_bound.
           change (Alloc.cycle_bound live0 None (Some (t)) = Alloc.cycle_bound live0 None (Some (0, 0))).
           exact (Alloc.cycle_bound_free_uniform live0 (t) (0, 0)). }
         change (Ctrl.PF.Rp.step (Ctrl.cu_alloc s) None) with live0 in Hcb.
         set (CB0 := Ctrl.PF.Rp.cycle_bound live0 (Some (0, 0))).
         split.
         { assert (Hmid : S c' + 2 <= CB0 + 3).
           { assert (Hcb0 : S c' <= CB0 + 1).
             { change (S c' <= Ctrl.PF.Rp.cycle_bound live0 (Some (0, 0)) + 1).
               rewrite <- Huni.
               exact Hcb. }
             lia. }
           exact (Nat.le_trans _ _ _ Hm Hmid). }
         assert (HmS : m = S (m - 1)). { lia. }
         pose proof (free2_bridge s frst0 (m - 1) Hctl Hproto Hstay) as Hbr.
         repeat (rewrite let_pair_eq in Hbr).
         cbn in Hbr.
         destruct Hbr as [Hproto_m1 Halloc_m1].
         assert (Hproto_drive : Ctrl.cu_proto (Ctrl.cu_drive (iter step (m - 1) s))
                        = Ctrl.PLFree (fst (free_traj frst0 (Ctrl.cu_alloc s) m))).
         { unfold Ctrl.cu_drive.
           rewrite Hctl_m1, Hproto_m1, Halloc_m1.
           repeat (rewrite let_pair_eq).
           pose proof (free_traj_S frst0 (Ctrl.cu_alloc s) (m - 1)) as HtrajS.
           assert (Htraj_m : free_traj frst0 (Ctrl.cu_alloc s) m
                        = free_traj frst0 (Ctrl.cu_alloc s) (S (m - 1))).
           { f_equal. exact HmS. }
           rewrite Htraj_m.
           rewrite HtrajS.
           cbn.
           repeat (rewrite let_pair_eq).
           reflexivity. }
         assert (Hdone_drive : Ctrl.ctl_free2_done (Ctrl.cu_drive (iter step (m - 1) s)) = true).
         { unfold Ctrl.ctl_free2_done, Ctrl.free_aux.
           rewrite Hproto_drive.
           unfold P in Hpm.
           destruct (pf_aux (fst (free_traj frst0 (Ctrl.cu_alloc s) m))) as [b_sz | b_sz2 | ] eqn:Haux_eq.
           + unfold pf_is_freed in Hpm.
             rewrite Haux_eq in Hpm.
             cbn in Hpm.
             discriminate Hpm.
           + (* FreePending2: progress 1, so pf_is_freed = false. Contradicts Hpm. *)
             unfold pf_is_freed in Hpm.
             rewrite Haux_eq in Hpm.
             cbn in Hpm.
             discriminate Hpm.
           + unfold pf_aux in Haux_eq.
             rewrite Haux_eq.
             cbn.
             reflexivity. }
         assert (Hph : Ctrl.cu_ctl (Ctrl.cu_drive (iter step (m - 1) s)) = CtlFree2).
         { unfold Ctrl.cu_drive.
           rewrite Hctl_m1, Hproto_m1.
           repeat (rewrite let_pair_eq).
           cbn.
           reflexivity. }
         assert (iter_comm : forall (A : Type) (h : A -> A) (k : nat) (a : A),
                  iter h k (h a) = h (iter h k a)).
         { intros A h k a. revert a. induction k; intros a; cbn; auto. }
         pose proof (step_free2_eval (iter step (m - 1) s) Hph) as Hsfe.
         rewrite HmS.
         cbn.
         rewrite (iter_comm _ step (m - 1) s).
         rewrite Hsfe.
         rewrite Hdone_drive.
         cbn.
         reflexivity.
       + (* Done: pstep goes to CheckReady, never Done. Contradiction. *)
         unfold Ctrl.PF.pstep in Hdone.
         cbn in Hdone.
         destruct (Ctrl.PF.Rp.out live_prev (Ctrl.PF.Rq.req rq_c));
         cbn in Hdone; exfalso; apply Hdone.
   Qed.

   (**************************************************************************)
   (** ** The [well_configured] carry-through helpers (S5d) *)

   (** These helpers establish the in-flight / quiescence conjuncts of
       [well_configured] at each **phase-entry** state, carrying them through
       from the prior phase's exit. As the composite machine advances
       [CtlIdle -> CtlGet -> CtlPrepare -> CtlAlloc1 -> CtlAlloc2 -> CtlReduce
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
     unfold well_configured in Hwc.
     rewrite Hctl in Hwc.
     cbn in Hwc.
     destruct Hwc as [Hpg [Hload [Hbusy [Hpd [Ha1ok [Ha2ok [Hps [Hpa [Hpa2 [Hfree [Hred [Hpf [Hpf2 _]]]]]]]]]]]]].
     (* The dispatch does not step the storage: cu_stor (step s) = cu_stor s. *)
     assert (Hstor : Ctrl.cu_stor (step s) = Ctrl.cu_stor s).
     { unfold step, Ctrl.cu_step.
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
   (** ** Alloc1-phase entry: alloc_size (H4) *)

   (** [alloc1_entry_alloc_size]: at the **CtlAlloc1 entry** (the step that
       transitions from [CtlPrepare] to [CtlAlloc1]), [alloc_size = 1]. The
       transition fires exactly when [ctl_prepare_done] is [true] (the loader's
       [out] window is populated, [Some _]), and the CtlAlloc1 entry carries the
       driven loader state; hence [Loader.out (cu_load) = Some _] at the entry,
       so [alloc_size] (which is [1] iff [Loader.out = Some _]) is [1]. This is
       the [well_configured] CtlAlloc1 conjunct [Ctrl.alloc_size s = 1]. *)
   Lemma alloc1_entry_alloc_size (s : t) (n : nat) :
     n > 0 ->
     Ctrl.cu_ctl (iter step (n - 1) s) = CtlPrepare ->
     Ctrl.cu_ctl (iter step n s) = CtlAlloc1 ->
     Ctrl.alloc_size (iter step n s) = 1.
   Proof.
     intros Hnpos Hprep Halloc1.
     assert (HnS : n = S (n - 1)). { lia. }
     rewrite HnS in Halloc1.
     rewrite HnS.
     (* [iter] recursion laws (top-level, matching the [get_traj] pattern). *)
     assert (iter_S : forall (A : Type) (f : A -> A) (n' : nat) (a : A),
              iter f (S n') a = iter f n' (f a)).
     { intros. reflexivity. }
     assert (iter_comm : forall (A : Type) (g : A -> A) (k : nat) (a : A),
              iter g k (g a) = g (iter g k a)).
     { intros A g k a. revert a. induction k; intros a; cbn; auto. }
     (* iter step (S (n-1)) s = step (iter step (n-1) s). *)
     assert (Hiter : iter step (S (n - 1)) s = step (iter step (n - 1) s)).
     { rewrite (iter_S _ step (n - 1) s).
       rewrite (iter_comm _ step (n - 1) s).
       reflexivity. }
     rewrite Hiter in Halloc1.
     rewrite Hiter.
     (* Now: Halloc1 : cu_ctl (step (iter step (n - 1) s)) = CtlAlloc1.
        Goal: alloc_size (step (iter step (n - 1) s)) = 1. *)
     (* The driven state stays in CtlPrepare (the CtlPrepare drive keeps the
        phase; the catch-all also keeps it). *)
     assert (Hdrive_prep : Ctrl.cu_ctl (Ctrl.cu_drive (iter step (n - 1) s)) = CtlPrepare).
     { unfold Ctrl.cu_drive.
       cbn.
       rewrite Hprep.
       cbn.
       (* [proto_local] has 5 constructors; the [CtlPrepare, PLNone] arm keeps
          the phase, and every other proto falls to the catch-all [_, _ => st]
          (so [cu_drive st = st] and the phase is [cu_ctl st = CtlPrepare]). *)
       destruct (Ctrl.cu_proto (iter step (n - 1) s)).
       - cbn. reflexivity.
       - cbn. rewrite Hprep. reflexivity.
       - cbn. rewrite Hprep. reflexivity.
       - cbn. rewrite Hprep. reflexivity.
       - cbn. rewrite Hprep. reflexivity. }
     pose proof (step_prepare_eval (iter step (n - 1) s) Hdrive_prep) as Hstep.
     (* Hstep : step (iter step (n - 1) s) = if ctl_prepare_done (cu_drive (iter step (n - 1) s))
                 then mkCuState CtlAlloc1 ... (cu_load (cu_drive (iter step (n - 1) s))) ...
                 else cu_drive (iter step (n - 1) s). *)
     destruct (Ctrl.ctl_prepare_done (Ctrl.cu_drive (iter step (n - 1) s))) eqn:Hdone.
     - (* then branch: the entry carries cu_load (cu_drive (iter step (n - 1) s)), and
          ctl_prepare_done = true means Loader.out (cu_load (cu_drive (iter step (n - 1) s)))
          = Some _. *)
       rewrite Hstep.
       cbn.
       unfold Ctrl.alloc_size.
       cbn.
       unfold Ctrl.ctl_prepare_done in Hdone.
       cbn in Hdone.
       destruct (Loader.out (Ctrl.cu_load (Ctrl.cu_drive (iter step (n - 1) s)))) eqn:Hout.
       + cbn. reflexivity.
       + cbn in Hdone. discriminate Hdone.
     - (* else branch: step (iter step (n - 1) s) = cu_drive (iter step (n - 1) s), so cu_ctl (step (iter step (n - 1) s))
          = CtlPrepare, contradicting Halloc1. *)
       exfalso.
       (* [Hstep] gives [step ... = cu_drive ...] (the [if] reduces to the [else]
          arm since [ctl_prepare_done ... = false]); [Hdrive_prep] then gives
          [CtlPrepare], contradicting [Halloc1]'s [CtlAlloc1]. *)
       rewrite Hstep in Halloc1.
       rewrite Hdrive_prep in Halloc1.
       discriminate Halloc1.
   Qed.

   (**************************************************************************)
   (** ** Alloc2-phase entry quiescence (H2, H3) *)

   (** [alloc2_entry_pa_quiescent]: at the **CtlAlloc2 entry** (the [k < n]
       premise pins [n] to that first [CtlAlloc2] cycle), the alloc-port
       in-flight window is [false]. The crux [alloc1_endpoint_alloc_state]
       pins the entry allocator to [A1 = fst (Alloc.alloc (cu_alloc s) 1)],
       and [alloc_result_quiescent] says [A1] is quiescent (both windows
       [false]); this is the 1st conjunct. *)
   Lemma alloc2_entry_pa_quiescent (s : t) (n : nat) (ast0' : Ctrl.PA.state) (a1 : nat) :
     well_configured s ->
     Ctrl.cu_ctl s = CtlAlloc1 ->
     Ctrl.cu_proto s = Ctrl.PLAlloc (Ctrl.init_alloc_proto s) ->
     (forall k, k <= n -> Ctrl.cu_ctl (iter step k s) = CtlAlloc1 \/
                         Ctrl.cu_ctl (iter step k s) = CtlAlloc2) ->
     (forall k, k < n -> Ctrl.cu_ctl (iter step k s) = CtlAlloc1) ->
     Ctrl.cu_ctl (iter step n s) = CtlAlloc2 ->
     Ctrl.cu_proto (iter step n s) = Ctrl.PLAlloc ast0' ->
     pa_aux ast0' = Waiting2 (a1, 1) ->
     fst (fst ast0') = Ctrl.PA.CheckReady ->
     Ctrl.PA.Rp.in_flight (Ctrl.cu_alloc (iter step n s)) = false.
   Proof.
     intros Hwc Hctl Hproto Hrange Hentry Hctl2 Hproto2 Haux Hphase.
     set (A0 := Ctrl.cu_alloc s).
     set (A1 := fst (Alloc.alloc A0 1)).
     (* The crux pins the CtlAlloc2 entry allocator to A1. *)
     assert (Halloc_eq : Ctrl.cu_alloc (iter step n s) = A1).
     {
       pose proof (alloc1_endpoint_alloc_state s n a1 ast0'
                  Hwc Hctl Hproto Hrange Hentry Hctl2 Hproto2 Haux Hphase) as Hcrux.
       exact Hcrux.
     }
     rewrite Halloc_eq.
     (* Normalize to the allocator-level statement. *)
     change (Alloc.in_flight_alloc (fst (Alloc.alloc (Ctrl.cu_alloc s) 1)) = false).
     exact (proj1 (Alloc.alloc_result_quiescent (Ctrl.cu_alloc s) 1)).
   Qed.

   (** [alloc2_entry_pf_quiescent]: at the **CtlAlloc2 entry**, the free-port
       in-flight window is [false]. Same argument as [alloc2_entry_pa_quiescent]
       but for the free port (2nd conjunct of [alloc_result_quiescent]). *)
   Lemma alloc2_entry_pf_quiescent (s : t) (n : nat) (ast0' : Ctrl.PA.state) (a1 : nat) :
     well_configured s ->
     Ctrl.cu_ctl s = CtlAlloc1 ->
     Ctrl.cu_proto s = Ctrl.PLAlloc (Ctrl.init_alloc_proto s) ->
     (forall k, k <= n -> Ctrl.cu_ctl (iter step k s) = CtlAlloc1 \/
                         Ctrl.cu_ctl (iter step k s) = CtlAlloc2) ->
     (forall k, k < n -> Ctrl.cu_ctl (iter step k s) = CtlAlloc1) ->
     Ctrl.cu_ctl (iter step n s) = CtlAlloc2 ->
     Ctrl.cu_proto (iter step n s) = Ctrl.PLAlloc ast0' ->
     pa_aux ast0' = Waiting2 (a1, 1) ->
     fst (fst ast0') = Ctrl.PA.CheckReady ->
     Ctrl.PF.Rp.in_flight (Ctrl.cu_alloc (iter step n s)) = false.
   Proof.
     intros Hwc Hctl Hproto Hrange Hentry Hctl2 Hproto2 Haux Hphase.
     set (A0 := Ctrl.cu_alloc s).
     set (A1 := fst (Alloc.alloc A0 1)).
     (* The crux pins the CtlAlloc2 entry allocator to A1. *)
     assert (Halloc_eq : Ctrl.cu_alloc (iter step n s) = A1).
     {
       pose proof (alloc1_endpoint_alloc_state s n a1 ast0'
                  Hwc Hctl Hproto Hrange Hentry Hctl2 Hproto2 Haux Hphase) as Hcrux.
       exact Hcrux.
     }
     rewrite Halloc_eq.
     (* Normalize to the allocator-level statement. *)
     change (Alloc.in_flight_free (fst (Alloc.alloc (Ctrl.cu_alloc s) 1)) = false).
     exact (proj2 (Alloc.alloc_result_quiescent (Ctrl.cu_alloc s) 1)).
   Qed.

   (**************************************************************************)
   (** ** Reduce / Free2 / Save-phase entry quiescence (H5, H6, H7) *)

   (** [reduce_entry_pf_quiescent]: at the **CtlReduce entry** (after the
       CtlAlloc2 phase completes), the free-port in-flight window is [false].
       This is the [well_configured] CtlReduce conjunct
       [Ctrl.PF.Rp.in_flight (cu_alloc s) = false] (the free port is idle
       throughout the alloc phases, so the free window — false at the
       CtlAlloc2 entry by [alloc2_entry_pf_quiescent] — stays closed). *)
   Lemma reduce_entry_pf_quiescent (s : t) :
     well_configured s ->
     Ctrl.cu_ctl s = CtlReduce ->
     Ctrl.PF.Rp.in_flight (Ctrl.cu_alloc s) = false.
   Proof.
     intros Hwc Hctl.
     unfold well_configured in Hwc.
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
     unfold well_configured in Hwc.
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
     unfold well_configured in Hwc.
     cbn in Hwc.
     rewrite Hctl in Hwc.
     cbn in Hwc.
     destruct Hwc as [Hps Hps2].
     exact Hps.
   Qed.

  (**************************************************************************)
  (** ** Controller phase forward-only property (S5d) *)

  (** [phase_next p] is the **successor** of phase [p] in the cyclic
      controller order [CtlIdle -> CtlGet -> CtlPrepare -> CtlAlloc1 ->
      CtlAlloc2 -> CtlReduce -> CtlApply -> CtlFree1 -> CtlFree2 ->
      CtlSave -> CtlIdle]. *)
  Definition phase_next (p : ctl_phase) : ctl_phase :=
    match p with
    | CtlIdle => CtlGet
    | CtlGet => CtlPrepare
    | CtlPrepare => CtlAlloc1
    | CtlAlloc1 => CtlAlloc2
    | CtlAlloc2 => CtlReduce
    | CtlReduce => CtlApply
    | CtlApply => CtlFree1
    | CtlFree1 => CtlFree2
    | CtlFree2 => CtlSave
    | CtlSave => CtlIdle
    end.

  (** [cu_drive_preserves_ctl]: driving one cycle ([Ctrl.cu_drive]) keeps the
      controller phase unchanged: every branch of [cu_drive] reconstructs the
      state with the **same** [cu_ctl]. *)
  Lemma cu_drive_preserves_ctl (st : t) :
    Ctrl.cu_ctl (Ctrl.cu_drive st) = Ctrl.cu_ctl st.
  Proof.
    destruct st as [p pr al sto lo rd prc mem].
    unfold Ctrl.cu_drive.
    destruct p; destruct pr; cbn; repeat (rewrite let_pair_eq); cbn; reflexivity.
  Qed.

  (** [ctl_forward]: one [step] advances the controller phase to the **same**
      or the **next** phase in the cyclic order. The controller FSM is
      forward-only: [ctl_next_phase] maps each phase to itself (the
      completion condition is not met) or to its successor (the completion
      condition is met), and [cu_drive] preserves the phase. *)
  Lemma ctl_forward (s : t) :
    Ctrl.cu_ctl (step s) = Ctrl.cu_ctl s \/
    Ctrl.cu_ctl (step s) = phase_next (Ctrl.cu_ctl s).
  Proof.
    rewrite (step_ctl s).
    unfold Ctrl.ctl_next_phase.
    destruct (Ctrl.cu_ctl (Ctrl.cu_drive s)) eqn:Hctl.
    - destruct (Ctrl.ctl_has_reducible_pair (Ctrl.cu_drive s)) eqn:Hh.
      + right. cbn.
        assert (Hs : Ctrl.cu_ctl s = CtlIdle).
        { rewrite <- (cu_drive_preserves_ctl s). exact Hctl. }
        rewrite Hs. cbn. reflexivity.
      + left. cbn.
        assert (Hs : Ctrl.cu_ctl s = CtlIdle).
        { rewrite <- (cu_drive_preserves_ctl s). exact Hctl. }
        rewrite Hs. cbn. reflexivity.
    - destruct (Ctrl.ctl_get_done (Ctrl.cu_drive s)) eqn:Hh.
      + right. cbn.
        assert (Hs : Ctrl.cu_ctl s = CtlGet).
        { rewrite <- (cu_drive_preserves_ctl s). exact Hctl. }
        rewrite Hs. cbn. reflexivity.
      + left. cbn.
        assert (Hs : Ctrl.cu_ctl s = CtlGet).
        { rewrite <- (cu_drive_preserves_ctl s). exact Hctl. }
        rewrite Hs. cbn. reflexivity.
    - destruct (Ctrl.ctl_prepare_done (Ctrl.cu_drive s)) eqn:Hh.
      + right. cbn.
        assert (Hs : Ctrl.cu_ctl s = CtlPrepare).
        { rewrite <- (cu_drive_preserves_ctl s). exact Hctl. }
        rewrite Hs. cbn. reflexivity.
      + left. cbn.
        assert (Hs : Ctrl.cu_ctl s = CtlPrepare).
        { rewrite <- (cu_drive_preserves_ctl s). exact Hctl. }
        rewrite Hs. cbn. reflexivity.
    - destruct (Ctrl.ctl_alloc1_done (Ctrl.cu_drive s)) eqn:Hh.
      + right. cbn.
        assert (Hs : Ctrl.cu_ctl s = CtlAlloc1).
        { rewrite <- (cu_drive_preserves_ctl s). exact Hctl. }
        rewrite Hs. cbn. reflexivity.
      + left. cbn.
        assert (Hs : Ctrl.cu_ctl s = CtlAlloc1).
        { rewrite <- (cu_drive_preserves_ctl s). exact Hctl. }
        rewrite Hs. cbn. reflexivity.
    - destruct (Ctrl.ctl_alloc2_done (Ctrl.cu_drive s)) eqn:Hh.
      + right. cbn.
        assert (Hs : Ctrl.cu_ctl s = CtlAlloc2).
        { rewrite <- (cu_drive_preserves_ctl s). exact Hctl. }
        rewrite Hs. cbn. reflexivity.
      + left. cbn.
        assert (Hs : Ctrl.cu_ctl s = CtlAlloc2).
        { rewrite <- (cu_drive_preserves_ctl s). exact Hctl. }
        rewrite Hs. cbn. reflexivity.
    - destruct (Ctrl.ctl_reduce_done (Ctrl.cu_drive s)) eqn:Hh.
      + right. cbn.
        assert (Hs : Ctrl.cu_ctl s = CtlReduce).
        { rewrite <- (cu_drive_preserves_ctl s). exact Hctl. }
        rewrite Hs. cbn. reflexivity.
      + left. cbn.
        assert (Hs : Ctrl.cu_ctl s = CtlReduce).
        { rewrite <- (cu_drive_preserves_ctl s). exact Hctl. }
        rewrite Hs. cbn. reflexivity.
    - destruct (Ctrl.ctl_apply_done (Ctrl.cu_drive s)) eqn:Hh.
      + right. cbn.
        assert (Hs : Ctrl.cu_ctl s = CtlApply).
        { rewrite <- (cu_drive_preserves_ctl s). exact Hctl. }
        rewrite Hs. cbn. reflexivity.
      + left. cbn.
        assert (Hs : Ctrl.cu_ctl s = CtlApply).
        { rewrite <- (cu_drive_preserves_ctl s). exact Hctl. }
        rewrite Hs. cbn. reflexivity.
    - destruct (Ctrl.ctl_free1_done (Ctrl.cu_drive s)) eqn:Hh.
      + right. cbn.
        assert (Hs : Ctrl.cu_ctl s = CtlFree1).
        { rewrite <- (cu_drive_preserves_ctl s). exact Hctl. }
        rewrite Hs. cbn. reflexivity.
      + left. cbn.
        assert (Hs : Ctrl.cu_ctl s = CtlFree1).
        { rewrite <- (cu_drive_preserves_ctl s). exact Hctl. }
        rewrite Hs. cbn. reflexivity.
    - destruct (Ctrl.ctl_free2_done (Ctrl.cu_drive s)) eqn:Hh.
      + right. cbn.
        assert (Hs : Ctrl.cu_ctl s = CtlFree2).
        { rewrite <- (cu_drive_preserves_ctl s). exact Hctl. }
        rewrite Hs. cbn. reflexivity.
      + left. cbn.
        assert (Hs : Ctrl.cu_ctl s = CtlFree2).
        { rewrite <- (cu_drive_preserves_ctl s). exact Hctl. }
        rewrite Hs. cbn. reflexivity.
    - right. cbn.
      assert (Hs : Ctrl.cu_ctl s = CtlSave).
      { rewrite <- (cu_drive_preserves_ctl s). exact Hctl. }
      rewrite Hs. cbn. reflexivity.
  Qed.

  (** [ctl_alloc12_range]: the **range fact** for the alloc1->alloc2 window.
      If the controller starts in [CtlAlloc1] and **never** reaches [CtlReduce]
      within [n] steps, then every state [iter step k s] for [k <= n] is in
      [CtlAlloc1] or [CtlAlloc2].
      **Why.** The controller is forward-only ([ctl_forward]): from [CtlAlloc1]
      it can only move to [CtlAlloc2], and from [CtlAlloc2] only to [CtlReduce].
      Since [CtlReduce] is never reached in the window, the controller is
      trapped in {[CtlAlloc1, CtlAlloc2]} throughout. This is the RANGE premise
      of the crux [alloc1_endpoint_alloc_state]. *)
  Lemma ctl_alloc12_range (s : t) (n : nat) :
    Ctrl.cu_ctl s = CtlAlloc1 ->
    (forall k, k <= n -> Ctrl.cu_ctl (iter step k s) <> CtlReduce) ->
    forall k, k <= n ->
      Ctrl.cu_ctl (iter step k s) = CtlAlloc1 \/
      Ctrl.cu_ctl (iter step k s) = CtlAlloc2.
  Proof.
    induction n as [| n IH].
    - (* n = 0: k = 0, so cu_ctl (iter step 0 s) = cu_ctl s = CtlAlloc1. *)
      intros H1 H2 k Hk.
      assert (Heq : k = 0). { lia. }
      subst k.
      cbn.
      left. exact H1.
    - (* n = S n *)
      intros H1 H2 k Hk.
      (* Hk : k <= S n *)
      (* H2 restricted to the window [j <= n]. *)
      assert (H2n : forall j, j <= n -> Ctrl.cu_ctl (iter step j s) <> CtlReduce).
      { intros j Hj. apply H2. lia. }
      assert (Hnn : n <= n). { lia. }
      assert (Hcase : k <= n \/ k = S n). { lia. }
      destruct Hcase as [Hkn|Hkeq].
      + (* k <= n: apply IH *)
        exact (IH H1 H2n k Hkn).
      + (* k = S n *)
        subst k.
        rewrite (iter_S _ step n s).
        rewrite (iter_comm _ step n s).
        (* goal: cu_ctl (step (iter step n s)) = CtlAlloc1 \/ CtlAlloc2 *)
        destruct (ctl_forward (iter step n s)) as [Hstay|Hadv].
        * (* stay: cu_ctl (step (iter step n s)) = cu_ctl (iter step n s) *)
          rewrite Hstay.
          exact (IH H1 H2n n Hnn).
        * (* advance: = phase_next (cu_ctl (iter step n s)) *)
          rewrite Hadv.
          destruct (IH H1 H2n n Hnn) as [Ha|Hb];
            [ (* cu_ctl (iter step n s) = CtlAlloc1: next is CtlAlloc2 *)
              rewrite Ha; cbn; right; reflexivity
            | (* = CtlAlloc2: next is CtlReduce, contradicting H2 *)
              exfalso;
              apply (H2 (S n));
              [ lia
              | rewrite (iter_S _ step n s);
                rewrite (iter_comm _ step n s);
                rewrite Hadv;
                rewrite Hb;
                cbn;
                reflexivity ] ].
  Qed.

  (**************************************************************************)
  (** ** [unit_progress] (S5d final piece) *)

  (** Per-phase progress-to-idle helpers: from a well-configured state in
      phase [P] (with a reducible pair), the composite machine reaches
      [CtlIdle] (one completed reduction) within [global_cycle_bound s]
      cycles. Each helper chains the per-phase progress lemmas from [P] to
      [CtlIdle], carrying [well_configured] at each intermediate state, and
      sums the per-phase bounds (a suffix of the [global_cycle_bound] sum,
      hence [<= global_cycle_bound s]). *)

  (** [unit_progress_CtlSave]: from [CtlSave], one [step] reaches [CtlIdle]
      ([save_progress]); the state changes (the phase moves [CtlSave ->
      CtlIdle]). The bound [1] is trivially [<= global_cycle_bound s]. *)
  Lemma unit_progress_CtlSave (s : t) :
    well_configured s ->
    has_reducible_pair s ->
    Ctrl.cu_ctl s = CtlSave ->
    exists n, n <= global_cycle_bound s /\
              completed_reduction s (iter step n s).
  Proof.
    intros Hwc Hred Hctl.
    exists 1.
    split.
    - (* 1 <= global_cycle_bound s (the bound is >= 19). *)
      unfold global_cycle_bound.
      lia.
    - (* completed_reduction s (iter step 1 s). *)
      unfold completed_reduction.
      split.
      + (* cu_ctl (iter step 1 s) = CtlIdle. *)
        cbn.
        exact (save_progress s Hctl).
      + (* s <> iter step 1 s. *)
        intro Heq.
        cbn in Heq.
        assert (Hctl_s : Ctrl.cu_ctl s = Ctrl.cu_ctl (step s)).
        { f_equal. exact Heq. }
        rewrite Hctl in Hctl_s.
        rewrite (save_progress s Hctl) in Hctl_s.
        discriminate Hctl_s.
  Qed.

  (** [unit_progress_CtlFree2]: from [CtlFree2], the machine reaches [CtlIdle]
      (one completed reduction) within [global_cycle_bound s] cycles. Chains
      [free2_progress] (to [CtlSave]) + [save_progress] (to [CtlIdle]). *)
  Lemma unit_progress_CtlFree2 (s : t) :
    well_configured s ->
    has_reducible_pair s ->
    Ctrl.cu_ctl s = CtlFree2 ->
    exists n, n <= global_cycle_bound s /\
              completed_reduction s (iter step n s).
  Proof.
    intros Hwc Hred Hctl.
    (* Keep a copy of Hwc for free2_progress (which expects well_configured s). *)
    assert (Hwc_orig : well_configured s).
    { exact Hwc. }
    (* Extract the existential from well_configured (CtlFree2 case: 3 conjuncts). *)
    unfold well_configured in Hwc.
    rewrite Hctl in Hwc.
    cbn in Hwc.
    assert (Hexist : exists (frst0 : Ctrl.PF.state) (p : nat * nat),
      Ctrl.cu_proto s = Ctrl.PLFree frst0 /\
      snd (fst frst0) = FreePending2 p /\
      fst (fst frst0) = Ctrl.PF.CheckReady).
    { destruct Hwc as [_ [_ H3]]. exact H3. }
    destruct Hexist as [frst0 [p [Hproto [Haux Hphase]]]].
    (* free2_progress: CtlFree2 -> CtlSave. *)
    pose proof (free2_progress s frst0 p Hwc_orig Hctl Hproto Haux Hphase) as Hf2.
    destruct Hf2 as [n1 [Hn1 Hctl1]].
    (* save_progress: CtlSave -> CtlIdle. *)
    set (s1 := iter step n1 s).
    assert (Hctl_s1 : Ctrl.cu_ctl s1 = CtlSave).
    { exact Hctl1. }
    assert (Hsave : Ctrl.cu_ctl (step s1) = CtlIdle).
    { exact (save_progress s1 Hctl_s1). }
    (* n = n1 + 1. *)
    exists (n1 + 1).
    split.
    - (* n1 + 1 <= global_cycle_bound s. *)
      unfold global_cycle_bound.
      cbn.
      set (A0 := Ctrl.cu_alloc s).
      set (A1 := fst (Alloc.alloc A0 1)).
      set (A2 := fst (Alloc.alloc A1 1)).
      (* Shrink the goal: bind each CB term to a short name so the
          arithmetic solver constructs a small witness. *)
      set (CBg := Ctrl.PG.Rp.cycle_bound (Ctrl.PG.Rp.step (Ctrl.cu_stor s) None) (Some tt)).
      set (CBp := Loader.cycle_bound (Ctrl.cu_load s)).
      set (CBA1 := Ctrl.PA.Rp.cycle_bound (Ctrl.PA.Rp.step A0 None) (Some 1)).
      set (CBA2 := Ctrl.PA.Rp.cycle_bound A1 (Some 1)).
      set (CBr := Reducer.cycle_bound (Ctrl.cu_red s)).
      set (CBa := Processor.cycle_bound (Ctrl.cu_proc s)).
      set (X := Ctrl.PF.Rp.cycle_bound A2 (Some (0, 0))).
      (* Goal is now: n1 + 1 <= 19 + CBg + CBp + CBA1 + CBA2 + CBr + CBa + X + X. *)
      (* cycle_bound_step_mono: stepping does not increase the free cycle_bound. *)
      assert (Hstep_mono :
        Ctrl.PF.Rp.cycle_bound (Ctrl.PF.Rp.step A0 None) (Some (0, 0))
        <= Ctrl.PF.Rp.cycle_bound A0 (Some (0, 0))).
      { exact (Alloc.cycle_bound_step_mono A0 None None None (Some (0, 0))). }
      (* cycle_bound_alloc_free_mono (twice): allocating does not decrease
          the free cycle_bound. *)
      assert (Halloc_mono1 :
        Ctrl.PF.Rp.cycle_bound A0 (Some (0, 0))
        <= Ctrl.PF.Rp.cycle_bound A1 (Some (0, 0))).
      { exact (Alloc.cycle_bound_alloc_free_mono A0 1 (0, 0)). }
      assert (Halloc_mono2 :
        Ctrl.PF.Rp.cycle_bound A1 (Some (0, 0))
        <= Ctrl.PF.Rp.cycle_bound A2 (Some (0, 0))).
      { exact (Alloc.cycle_bound_alloc_free_mono A1 1 (0, 0)). }
      (* Chain: step_mono + alloc_mono1 + alloc_mono2. *)
      assert (Hchain :
        Ctrl.PF.Rp.cycle_bound (Ctrl.PF.Rp.step A0 None) (Some (0, 0))
        <= Ctrl.PF.Rp.cycle_bound A2 (Some (0, 0))).
      { apply Nat.le_trans with (Ctrl.PF.Rp.cycle_bound A0 (Some (0, 0))).
        exact Hstep_mono.
        apply Nat.le_trans with (Ctrl.PF.Rp.cycle_bound A1 (Some (0, 0))).
        exact Halloc_mono1.
        exact Halloc_mono2. }
      (* Rewrite Hn1 to use A0 (so lia can connect it to Hchain). *)
      change (Ctrl.cu_alloc s) with A0 in Hn1.
      (* n1 + 1 <= X + 4, from Hn1 (n1 <= T + 3) and Hchain (T <= X). *)
      assert (Hn1b : n1 + 1 <= X + 4).
      { lia. }
      (* X + 4 <= 19 + CBg + CBp + CBA1 + CBA2 + CBr + CBa + X + X:
          all CB terms and X are nat (>= 0) and 4 <= 19. *)
      apply Nat.le_trans with (X + 4).
      exact Hn1b.
      lia.
    - (* completed_reduction s (iter step (n1 + 1) s). *)
      unfold completed_reduction.
      (* iter step (n1 + 1) s = step (iter step n1 s) = step s1.
          (Cannot [revert s]: s is used in Hwc. Use iter_S + iter_comm.) *)
      assert (Hiter : iter step (n1 + 1) s = step (iter step n1 s)).
      { assert (iter_S : forall (A : Type) (f : A -> A) (n' : nat) (a : A),
          iter f (S n') a = iter f n' (f a)).
        { intros. reflexivity. }
        assert (iter_comm : forall (A : Type) (g : A -> A) (k : nat) (a : A),
          iter g k (g a) = g (iter g k a)).
        { intros A g k a.
          revert a. induction k; intros a; cbn; auto. }
        assert (Hadd : n1 + 1 = S n1).
        { lia. }
        rewrite Hadd.
        rewrite (iter_S _ step n1 s).
        rewrite (iter_comm _ step n1 s).
        reflexivity. }
      split.
      + (* cu_ctl (iter step (n1 + 1) s) = CtlIdle. *)
        rewrite Hiter.
        exact Hsave.
      + (* s <> iter step (n1 + 1) s. *)
        intro Heq.
        assert (Hctl_eq : Ctrl.cu_ctl s = Ctrl.cu_ctl (iter step (n1 + 1) s)).
        { f_equal. exact Heq. }
        rewrite Hctl in Hctl_eq.
        rewrite Hiter in Hctl_eq.
        (* Bridge the [set] variable: step (iter step n1 s) = step s1. *)
        change (step (iter step n1 s)) with (step s1) in Hctl_eq.
        rewrite Hsave in Hctl_eq.
        discriminate Hctl_eq.
  Qed.

 

  (** [step_preserves_alloc_in_apply]: one [step] in [CtlApply] preserves
      [cu_alloc] (the allocator is not driven; only the processor is stepped).
      Holds regardless of whether the phase transitions to [CtlFree1]. *)
  Lemma step_preserves_alloc_in_apply (s : t) :
    Ctrl.cu_ctl s = CtlApply ->
    Ctrl.cu_alloc (step s) = Ctrl.cu_alloc s.
  Proof.
    intro Hctl.
    unfold step. unfold Ctrl.cu_step.
    (* cu_step s = let st' := cu_drive s in match cu_ctl st' with ... *)
    (* cu_ctl (cu_drive s) = CtlApply (by cu_drive_preserves_ctl + Hctl). *)
    assert (Hctl_drive : Ctrl.cu_ctl (Ctrl.cu_drive s) = CtlApply).
    { rewrite <- Hctl. exact (cu_drive_preserves_ctl s). }
    (* cu_alloc (cu_drive s) = cu_alloc s (cu_drive preserves cu_alloc in CtlApply). *)
    assert (Halloc_drive : Ctrl.cu_alloc (Ctrl.cu_drive s) = Ctrl.cu_alloc s).
    { unfold Ctrl.cu_drive.
      destruct (Ctrl.cu_proto s) eqn:Hpr.
      - (* PLNone: the CtlApply branch of cu_drive. *)
        cbn. rewrite Hctl. cbn. reflexivity.
      - (* PLGet: fallback (returns s unchanged). *)
        cbn. rewrite Hctl. cbn. reflexivity.
      - (* PLAlloc: fallback (returns s unchanged). *)
        cbn. rewrite Hctl. cbn. reflexivity.
      - (* PLFree: fallback (returns s unchanged). *)
        cbn. rewrite Hctl. cbn. reflexivity.
      - (* PLSave: fallback (returns s unchanged). *)
        cbn. rewrite Hctl. cbn. reflexivity. }
    (* Expand the let-binding. *)
    simpl.
    (* Now the match is on cu_ctl (cu_drive s). *)
    (* Rewrite it to CtlApply using Hctl_drive. *)
    rewrite Hctl_drive.
    cbn.
    (* CtlApply branch: if ctl_apply_done then ... else st'. *)
    (* In both sub-cases, cu_alloc is cu_alloc (cu_drive s). *)
    destruct (Ctrl.ctl_apply_done (Ctrl.cu_drive s)) eqn:Hd.
    + cbn. rewrite <- Halloc_drive. reflexivity.
    + cbn. rewrite <- Halloc_drive. reflexivity.
  Qed.

  (** [apply_alloc_invariant]: [cu_alloc] is preserved by [iter step n]
      throughout the [CtlApply] phase (including the transition step to
      [CtlFree1]). Requires the stay property: the controller is [CtlApply]
      for all k < n. *)
  Lemma apply_alloc_invariant (s : t) (n : nat) :
    Ctrl.cu_ctl s = CtlApply ->
    (forall k, k <= n -> Ctrl.cu_ctl (iter step k s) = CtlApply) ->
    Ctrl.cu_alloc (iter step n s) = Ctrl.cu_alloc s.
  Proof.
    generalize s as s0.
    induction n as [| n' IH].
    - intros s0 Hctl Hstay. cbn. reflexivity.
    - intros s0 Hctl Hstay.
      (* n = S n'. *)
      simpl.
      (* Goal: cu_alloc (iter step n' (step s0)) = cu_alloc s0 *)
      (* Apply IH to step s0. *)
      assert (Hctl_step : Ctrl.cu_ctl (step s0) = CtlApply).
      { cbn in Hstay.
        assert (H1 : 1 <= S n'). { lia. }
        exact (Hstay 1 H1). }
      assert (Hstay_step : forall k, k <= n' ->
        Ctrl.cu_ctl (iter step k (step s0)) = CtlApply).
      { intros k Hk.
        assert (Hk' : k + 1 <= S n'). { lia. }
        pose proof (Hstay (k + 1) Hk') as Hk''.
        assert (Hadd : k + 1 = S k). { lia. }
        rewrite Hadd in Hk''.
        cbn in Hk''.
        exact Hk''. }
      pose proof (IH (step s0) Hctl_step Hstay_step) as Halloc_step.
      (* Halloc_step : cu_alloc (iter step n' (step s0)) = cu_alloc (step s0). *)
      assert (Halloc_one : Ctrl.cu_alloc (step s0) = Ctrl.cu_alloc s0).
      { exact (step_preserves_alloc_in_apply s0 Hctl). }
      rewrite Halloc_step.
      rewrite Halloc_one.
      reflexivity.
  Qed.

  (** [apply_alloc_invariant_lt]: [cu_alloc] is preserved by [iter step n]
      when the controller is [CtlApply] for all k < n (strict). This is the
      variant needed when the phase transitions at step n (e.g. CtlApply ->
      CtlFree1). *)
  Lemma apply_alloc_invariant_lt (s : t) (n : nat) :
    Ctrl.cu_ctl s = CtlApply ->
    (forall k, k < n -> Ctrl.cu_ctl (iter step k s) = CtlApply) ->
    Ctrl.cu_alloc (iter step n s) = Ctrl.cu_alloc s.
  Proof.
    intros Hctl Hstay.
    induction n as [| n' IH].
    - cbn. reflexivity.
    - (* n = S n'. *)
      assert (Hstay' : forall k, k < n' ->
        Ctrl.cu_ctl (iter step k s) = CtlApply).
      { intros k Hk.
        apply Hstay. lia. }
      pose proof (IH Hstay') as Halloc'.
      (* Halloc' : cu_alloc (iter step n' s) = cu_alloc s. *)
      assert (Hctl_n' : Ctrl.cu_ctl (iter step n' s) = CtlApply).
      { apply Hstay. lia. }
      assert (Hone : Ctrl.cu_alloc (step (iter step n' s)) =
                   Ctrl.cu_alloc (iter step n' s)).
      { exact (step_preserves_alloc_in_apply (iter step n' s) Hctl_n'). }
      (* iter step (S n') s = step (iter step n' s) by iter_S + iter_comm. *)
      assert (Hiter_S : iter step (S n') s = step (iter step n' s)).
      { assert (iter_S : forall (A : Type) (f : A -> A) (n' : nat) (a : A),
          iter f (S n') a = iter f n' (f a)).
        { intros. reflexivity. }
        assert (iter_comm : forall (A : Type) (g : A -> A) (k : nat) (a : A),
          iter g k (g a) = g (iter g k a)).
        { intros A g k a.
          revert a. induction k; intros a; cbn; auto. }
        rewrite (iter_S _ step n' s).
        rewrite (iter_comm _ step n' s).
        reflexivity. }
      rewrite Hiter_S.
      rewrite Hone.
      exact Halloc'.
  Qed.

  (** [free1_exit_alloc_eq_traj]: the allocator at the [n]-th step from a
      [CtlFree1] entry (where the controller stays in [CtlFree1] for steps
      [0..n-1]) equals the allocator in the [free_traj] trajectory at step [n].
      Bridges the [cu_step] trajectory to the [free_traj] trajectory at the
      exit point (the [CtlFree2] entry). *)
  Lemma free1_exit_alloc_eq_traj (s : t) (frst0 : Ctrl.PF.state) (n : nat) :
    Ctrl.cu_ctl s = CtlFree1 ->
    Ctrl.cu_proto s = Ctrl.PLFree frst0 ->
    (forall k, k < n -> Ctrl.cu_ctl (iter step k s) = CtlFree1) ->
    0 < n ->
    Ctrl.cu_alloc (iter step n s) = snd (free_traj frst0 (Ctrl.cu_alloc s) n).
  Proof.
    intros Hctl Hproto Hstay Hnpos.
    assert (Hstay_le : forall k, k <= n - 1 -> Ctrl.cu_ctl (iter step k s) = CtlFree1).
    { intros k Hk.
      assert (Hklt : k < n). { lia. }
      exact (Hstay k Hklt). }
    pose proof (free1_bridge s frst0 (n - 1) Hctl Hproto Hstay_le) as Hbridge.
    repeat (rewrite let_pair_eq in Hbridge).
    cbn in Hbridge.
    destruct Hbridge as [Hproto_mid Halloc_mid].
    assert (Hadd : S (n - 1) = n). { lia. }
    assert (Hsn_step : iter step n s = step (iter step (n - 1) s)).
    { assert (Hlhs : iter step n s = iter step (S (n - 1)) s).
      { f_equal. symmetry. exact Hadd. }
      rewrite Hlhs.
      rewrite (iter_S _ step (n - 1) s).
      rewrite (iter_comm _ step (n - 1) s).
      reflexivity. }
    rewrite Hsn_step.
    assert (Hctl_sm : Ctrl.cu_ctl (iter step (n - 1) s) = CtlFree1).
    { exact (Hstay_le (n - 1) (le_n (n - 1))). }
    (* [cu_alloc (step st)] = [cu_alloc (cu_drive st)]: in every branch of
       [cu_step] the [cu_alloc] field is [cu_alloc (cu_drive st)]. Evaluated
       via [step_free1_eval] (robust: avoids the fragile [step]/[cu_step]
       unfold + let-zeta in this goal). *)
    assert (Halloc_step : Ctrl.cu_alloc (step (iter step (n - 1) s)) =
                         Ctrl.cu_alloc (Ctrl.cu_drive (iter step (n - 1) s))).
    { assert (Hph : Ctrl.cu_ctl (Ctrl.cu_drive (iter step (n - 1) s)) = CtlFree1).
      { unfold Ctrl.cu_drive.
        rewrite Hctl_sm.
        rewrite Hproto_mid.
        cbn.
        repeat (rewrite let_pair_eq).
        cbn.
        reflexivity. }
      rewrite (step_free1_eval (iter step (n - 1) s) Hph).
      destruct (Ctrl.ctl_free1_done (Ctrl.cu_drive (iter step (n - 1) s))).
      - simpl. reflexivity.
      - reflexivity. }
    rewrite Halloc_step.
    unfold Ctrl.cu_drive.
    rewrite Hctl_sm.
    rewrite Hproto_mid.
    cbn.
    repeat (rewrite let_pair_eq).
    cbn.
    rewrite Halloc_mid.
    (* Bridge via [snd (F (S (n-1)))], where [F k := free_traj frst0 (cu_alloc s) k]:
       LHS = snd (F (S (n-1))) by [free_traj_S] + [PF.Rp.step]; and
       snd (F (S (n-1))) = snd (F n) by [Hadd : S (n-1) = n]. *)
    transitivity (snd (free_traj frst0 (Ctrl.cu_alloc s) (S (n - 1)))).
    - (* LHS = snd (F (S (n-1))): expand the RHS via [free_traj_S]. *)
      rewrite (free_traj_S frst0 (Ctrl.cu_alloc s) (n - 1)).
      cbn.
      repeat (rewrite let_pair_eq).
      cbn.
      unfold Ctrl.PF.Rp.step.
      reflexivity.
    - (* snd (F (S (n-1))) = snd (F n): by [Hadd]. *)
      rewrite Hadd.
      reflexivity.
  Qed.

  (** [free1_stay_until_exit]: from a quiescent [CtlFree1] entry (proto
      [PLFree frst0], [frst0] at [CheckReady]/[FreePending t], the free port
      idle, the request [t] held along the [free_traj] trajectory), if the
      [free_traj] trajectory reaches [CheckReady]/[FreePending2 t] at step [n]
      (the first free ack consumed at the transition [n-1 -> n]), then the
      machine stays in [CtlFree1] for every step [k < n]. This is the
      machine-level stay property that [free1_exit_alloc_eq_traj] needs as a
      hypothesis. Derived from [free_traj_fp2_checkready_first_ack] (the aux is
      [FreePending] at step [n-1]) + [pf_is_pending2_backward] (the aux is
      [FreePending] for all [j <= n-1]) + [free1_stay_when_pending] (the
      machine stays in [CtlFree1] while the aux is [FreePending]). *)
  Lemma free1_stay_until_exit (s : t) (frst0 : Ctrl.PF.state) (t : nat * nat) (n : nat) :
    Ctrl.cu_ctl s = CtlFree1 ->
    Ctrl.cu_proto s = Ctrl.PLFree frst0 ->
    fst (fst frst0) = Ctrl.PF.CheckReady ->
    pf_aux frst0 = FreePending t ->
    Alloc.in_flight_alloc (Ctrl.cu_alloc s) = false ->
    Alloc.in_flight_free (Ctrl.cu_alloc s) = false ->
    (forall k, k <= n ->
       Ctrl.PF.Rq.req (pf_aux (fst (free_traj frst0 (Ctrl.cu_alloc s) k))) = Some t) ->
    0 < n ->
    fst (fst (fst (free_traj frst0 (Ctrl.cu_alloc s) n))) = Ctrl.PF.CheckReady ->
    pf_aux (fst (free_traj frst0 (Ctrl.cu_alloc s) n)) = FreePending2 t ->
    (forall k, k < n -> Ctrl.cu_ctl (iter step k s) = CtlFree1).
  Proof.
    intros Hctl Hproto Hph0 Haux0 Halloc0 Hfree0 Hreq Hpos Hphn Hauxn.
    (* Step 1: the aux is [FreePending] at step [n-1] (the first free ack is
       consumed at the transition [n-1 -> n]). *)
    pose proof (free_traj_fp2_checkready_first_ack t frst0 (Ctrl.cu_alloc s) n
               Hph0 Haux0 Halloc0 Hfree0 Hreq Hpos Hphn Hauxn) as Hfp.
    (* Hfp : pf_aux (fst (free_traj frst0 (cu_alloc s) (n - 1))) = FreePending t.
       [FreePending] has progress 0, hence [pf_is_pending2] is [false]. *)
    assert (Hpend_false :
           pf_is_pending2 (fst (free_traj frst0 (Ctrl.cu_alloc s) (n - 1))) = false).
    {
      unfold pf_is_pending2.
      rewrite Hfp.
      cbn.
      reflexivity.
    }
    (* Step 2: the aux is [FreePending] for every step [j <= n-1] (backward
       propagation along the trajectory). *)
    pose proof (pf_is_pending2_backward frst0 (Ctrl.cu_alloc s) (n - 1) Hpend_false)
      as Hback.
    (* Hback : forall j, j <= n - 1 ->
                pf_is_pending2 (fst (free_traj frst0 (cu_alloc s) j)) = false. *)
    (* Step 3: the machine stays in [CtlFree1] while the aux is [FreePending]. *)
    pose proof (free1_stay_when_pending s frst0 (n - 1) Hctl Hproto Hback) as Hstay.
    (* Hstay : forall j, j <= n - 1 -> cu_ctl (iter step j s) = CtlFree1.
       [j <= n - 1] is [j < n] (with [0 < n]). *)
    intros k Hk.
    apply Hstay.
    lia.
  Qed.

  (** [pstep_req_held_freepending]: one [PF.pstep] from a state whose aux is
      [FreePending FT] keeps the free request [FT] held: the resulting aux is
      either [FreePending FT] (CheckReady/Request/Wait, or Done without the ack)
      or [FreePending2 FT] (Done with the ack), both of which carry [Some FT]. *)
  Lemma pstep_req_held_freepending (frst : Ctrl.PF.state) (alloc : Alloc.t)
      (FT : nat * nat) :
    pf_aux frst = FreePending FT ->
      Ctrl.PF.Rq.req (pf_aux (fst (Ctrl.PF.pstep frst alloc))) = Some FT.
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
      destruct (Ctrl.PF.Rp.out alloc (Some (b0, sz0))) as [s |].
      + (* ack: aux_next = FreePending2 (b0, sz0). *)
        cbn.
        reflexivity.
      + (* no ack: aux_next = FreePending (b0, sz0). *)
        cbn.
        reflexivity.
  Qed.

  (** [req_held_along_free_traj]: along the free trajectory starting from
      [init_free_proto s1], the free request ([free_target s1]) is held for
      every step [k <= n2]. The aux is monotone (FreePending -> FreePending2
      -> Freed) and the target is preserved; the "first pending2" fact ensures
      the aux is [FreePending] for [k < n2], hence never [Freed] for
      [k <= n2] (at [k = n2] it is at most [FreePending2]). *)
  Lemma req_held_along_free_traj (s1 : t) (n2 : nat)
      (Hfirst_pend2 : forall k, k < n2 ->
         pf_is_pending2 (fst (free_traj (Ctrl.init_free_proto s1) (Ctrl.cu_alloc s1) k)) = false) :
    forall k, k <= n2 ->
      Ctrl.PF.Rq.req (pf_aux (fst (free_traj (Ctrl.init_free_proto s1) (Ctrl.cu_alloc s1) k)))
      = Some (Ctrl.free_target s1).
  Proof.
    set (FT := Ctrl.free_target s1).
    change (forall k, k <= n2 ->
             Ctrl.PF.Rq.req (pf_aux (fst (free_traj (Ctrl.init_free_proto s1) (Ctrl.cu_alloc s1) k)))
             = Some FT).
    induction n2 as [| n2' IH].
    - (* n2 = 0: k = 0; aux_0 = FreePending FT. *)
      intros k Hk.
      assert (Hk0 : k = 0). { lia. }
      subst k.
      change (free_traj (Ctrl.init_free_proto s1) (Ctrl.cu_alloc s1) 0)
        with ((Ctrl.init_free_proto s1), (Ctrl.cu_alloc s1)).
      change (Ctrl.init_free_proto s1)
        with (Ctrl.PF.CheckReady, FreePending FT, Ctrl.cu_alloc s1).
      destruct FT as [b0 sz0].
      cbn.
      reflexivity.
    - (* n2 = S n2': k <= S n2' splits into k <= n2' or k = S n2'. *)
      intros k Hk.
      assert (Hprem : forall j, j < n2' ->
               pf_is_pending2 (fst (free_traj (Ctrl.init_free_proto s1) (Ctrl.cu_alloc s1) j)) = false).
      { intros j Hj. apply Hfirst_pend2. lia. }
      assert (Hk_split : k <= n2' \/ k = S n2'). { lia. }
      destruct Hk_split as [Hkle | Hkeq].
      + (* k <= n2': by IH. *)
        exact (IH Hprem k Hkle).
      + (* k = S n2': one pstep from n2'. *)
        subst k.
        rewrite (free_traj_S (Ctrl.init_free_proto s1) (Ctrl.cu_alloc s1) n2').
        repeat (rewrite let_pair_eq).
        cbn.
        (* Goal: Rq.req (pf_aux (fst (PF.pstep (fst (free_traj ... n2'))
             (snd (free_traj ... n2'))))) = Some FT. *)
        assert (Haux_n2' : pf_aux (fst (free_traj (Ctrl.init_free_proto s1) (Ctrl.cu_alloc s1) n2'))
                           = FreePending FT).
        {
          destruct (free_traj (Ctrl.init_free_proto s1) (Ctrl.cu_alloc s1) n2')
            as [[[ph1 aux1] A1pf] A1] eqn:HT1.
          assert (Hreq_n2' : Ctrl.PF.Rq.req (pf_aux (fst (free_traj (Ctrl.init_free_proto s1) (Ctrl.cu_alloc s1) n2'))) = Some FT).
          { exact (IH Hprem n2' (le_n n2')). }
          rewrite HT1 in Hreq_n2'.
          cbn in Hreq_n2'.
          assert (Hnot_pend2 : pf_is_pending2 (fst (free_traj (Ctrl.init_free_proto s1) (Ctrl.cu_alloc s1) n2')) = false).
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
               (fst (free_traj (Ctrl.init_free_proto s1) (Ctrl.cu_alloc s1) n2'))
               (snd (free_traj (Ctrl.init_free_proto s1) (Ctrl.cu_alloc s1) n2'))
               FT Haux_n2').
  Qed.

  (** [unit_progress_CtlApply]: from [CtlApply], the machine reaches [CtlIdle]
      (one completed reduction) within [global_cycle_bound s] cycles. Chains
      [apply_to_free1] (to [CtlFree1]) + [free1_progress] (to [CtlFree2]) +
      [free2_progress] (to [CtlSave]) + [save_progress] (to [CtlIdle]). *)
  Lemma unit_progress_CtlApply (s : t) :
    well_configured s ->
    has_reducible_pair s ->
    Ctrl.cu_ctl s = CtlApply ->
    exists n, n <= global_cycle_bound s /\
              completed_reduction s (iter step n s).
  Proof.
    intros Hwc Hred Hctl.
    (* Extract the conjuncts from well_configured (CtlApply case: 5 conjuncts). *)
    unfold well_configured in Hwc.
    rewrite Hctl in Hwc.
    cbn in Hwc.
    destruct Hwc as [Hpa [Hproc [Hpf [Hpf2 Hproto]]]].
    (* apply_to_free1: CtlApply -> CtlFree1 (with bound + stay + proto transition). *)
    pose proof (apply_to_free1 s Hctl Hproto Hproc) as Hatf.
    destruct Hatf as [n1 Hrest_atf].
    destruct Hrest_atf as [Hn1pos Hrest_atf2].
    destruct Hrest_atf2 as [Hn1 Hrest_atf3].
    destruct Hrest_atf3 as [Hstay Hrest_atf4].
    destruct Hrest_atf4 as [Hctl1 Hproto_atf].
    (* s1 = iter step n1 s is the CtlFree1 entry. *)
    set (s1 := iter step n1 s).
    assert (Hctl_s1 : Ctrl.cu_ctl s1 = CtlFree1).
    { exact Hctl1. }
    (* Carry-through: well_configured s1 (at the CtlFree1 entry). *)
    assert (Hwc_s1 : well_configured s1).
    {
      unfold well_configured.
      rewrite Hctl_s1.
      simpl.
      (* The allocator is not driven during CtlApply (cu_drive only steps
          the processor). So cu_alloc s1 = cu_alloc s. *)
      assert (Halloc_unchanged : Ctrl.cu_alloc s1 = Ctrl.cu_alloc s).
      { exact (apply_alloc_invariant_lt s n1 Hctl Hstay). }
      repeat split.
      - (* PA.Rp.in_flight (cu_alloc s1) = false. *)
        rewrite Halloc_unchanged.
        exact Hpa.
      - (* PF.Rp.in_flight (cu_alloc s1) = false. *)
        rewrite Halloc_unchanged.
        exact Hpf.
      - (* PF.Rp.in_flight (PF.Rp.step (cu_alloc s1) None) = false. *)
        rewrite Halloc_unchanged.
        exact Hpf2.
      - (* cu_proto s1 = PLFree (init_free_proto s1). *)
        exact Hproto_atf.
    }
    (* Keep a copy of Hwc_s1 for free1_progress. *)
    assert (Hwc_s1_orig : well_configured s1).
    { exact Hwc_s1. }
    (* Extract the CtlFree1 conjuncts (proto = PLFree (init_free_proto s1)). *)
    unfold well_configured in Hwc_s1.
    rewrite Hctl_s1 in Hwc_s1.
    cbn in Hwc_s1.
    destruct Hwc_s1 as [Hpa1 [Hpf1 [Hpf2_1 Hproto1]]].
    (* free1_progress: CtlFree1 -> CtlFree2. *)
    pose proof (free1_progress s1 Hwc_s1_orig Hctl_s1 Hproto1) as Hf1.
    destruct Hf1 as [n2 Hrest1].
    destruct Hrest1 as [Hn2 Hrest2].
    destruct Hrest2 as [Hctl2 Hrest3].
    destruct Hrest3 as [Hn2pos Hs2_proto].
    destruct Hs2_proto as [frst0' Hrest4].
    destruct Hrest4 as [t Hrest5].
    destruct Hrest5 as [Hproto2 Hrest6].
    destruct Hrest6 as [Haux2 Hrest7].
    destruct Hrest7 as [Hphase2 Hrest8].
    destruct Hrest8 as [Hfrst0_eq Hfirst_pend2].
    (* s2 = iter step n2 s1 is the CtlFree2 entry. *)
    set (s2 := iter step n2 s1).
    assert (Hctl_s2 : Ctrl.cu_ctl s2 = CtlFree2).
    { exact Hctl2. }
    (* Machine-level stay: the machine stays in CtlFree1 for every step k < n2.
       From the "first pending2" fact (Hfirst_pend2) + free1_stay_when_pending. *)
    assert (Hstay_s1 : forall k, k < n2 -> Ctrl.cu_ctl (iter step k s1) = CtlFree1).
    {
      assert (Haux_false : forall j, j <= n2 - 1 ->
                 pf_is_pending2 (fst (free_traj (Ctrl.init_free_proto s1) (Ctrl.cu_alloc s1) j)) = false).
      { intros j Hjle.
        assert (Hjlt : j < n2). { lia. }
        exact (Hfirst_pend2 j Hjlt). }
      pose proof (free1_stay_when_pending s1 (Ctrl.init_free_proto s1) (n2 - 1)
                 Hctl_s1 Hproto1 Haux_false) as Hstay_le.
      intros k Hk.
      assert (Hkle : k <= n2 - 1). { lia. }
      exact (Hstay_le k Hkle).
    }
    (* cu_alloc s2 = snd (free_traj (init_free_proto s1) (cu_alloc s1) n2).
       Bridges the machine allocator at the CtlFree2 entry to the trajectory. *)
    assert (Halloc_s2_traj :
      Ctrl.cu_alloc s2 = snd (free_traj (Ctrl.init_free_proto s1) (Ctrl.cu_alloc s1) n2)).
    {
      pose proof (free1_exit_alloc_eq_traj s1 (Ctrl.init_free_proto s1) n2
                 Hctl_s1 Hproto1 Hstay_s1 Hn2pos) as Hexit.
      exact Hexit.
    }
    (* Request-held: the free request (free_target s1) is held along the
       trajectory for every step k <= n2 (req_held_along_free_traj). *)
    pose proof (req_held_along_free_traj s1 n2 Hfirst_pend2) as Hreq_held.
    (* in_flight_free (cu_alloc s2) = false: the free port is quiescent at the
       CtlFree2 entry. Bridges cu_alloc s2 to the trajectory (Halloc_s2_traj),
       then free_traj_phase_inflight (phase@n2 = CheckReady, so the free port
       is closed, not in the Wait window). *)
    assert (Hinflight_s2 : Alloc.in_flight_free (Ctrl.cu_alloc s2) = false).
    {
      rewrite Halloc_s2_traj.
      set (frst0_s1 := Ctrl.init_free_proto s1).
      set (A0_s1 := Ctrl.cu_alloc s1).
      change (Alloc.in_flight_free (snd (free_traj (Ctrl.init_free_proto s1) (Ctrl.cu_alloc s1) n2)))
        with (Alloc.in_flight_free (snd (free_traj frst0_s1 A0_s1 n2))).
      (* phase@0 = CheckReady (init_free_proto enters at CheckReady). *)
      assert (Hph0 : fst (fst frst0_s1) = Ctrl.PF.CheckReady).
      { change (frst0_s1) with (Ctrl.init_free_proto s1).
        cbn.
        reflexivity. }
      (* phase@n2 = CheckReady (the CtlFree2 entry phase, via Hfrst0_eq + Hphase2). *)
      assert (Hph_n2 : fst (fst (fst (free_traj frst0_s1 A0_s1 n2))) = Ctrl.PF.CheckReady).
      { change (fst (fst (fst (free_traj frst0_s1 A0_s1 n2))))
          with (fst (fst (fst (free_traj (Ctrl.init_free_proto s1) (Ctrl.cu_alloc s1) n2)))).
        rewrite <- Hfrst0_eq.
        exact Hphase2. }
      pose proof (free_traj_phase_inflight (Ctrl.free_target s1) frst0_s1 A0_s1 n2
                 Hph0 Hpa1 Hpf1 Hreq_held) as Hip.
      destruct Hip as [_ Hfree_end].
      rewrite Hph_n2 in Hfree_end.
      cbn in Hfree_end.
      exact Hfree_end.
    }
    (* Carry-through: well_configured s2 (at the CtlFree2 entry). *)
    assert (Hwc_s2 : well_configured s2).
    {
      unfold well_configured.
      rewrite Hctl_s2.
      simpl.
      repeat split.
      - (* PF.Rp.in_flight (cu_alloc s2) = false. *)
        change (Ctrl.PF.Rp.in_flight (Ctrl.cu_alloc s2)) with (Alloc.in_flight_free (Ctrl.cu_alloc s2)).
        exact Hinflight_s2.
      - (* PF.Rp.in_flight (PF.Rp.step (cu_alloc s2) None) = false. *)
        change (Ctrl.PF.Rp.in_flight (Ctrl.PF.Rp.step (Ctrl.cu_alloc s2) None))
          with (Alloc.in_flight_free (Alloc.step (Ctrl.cu_alloc s2) None None)).
        exact (Alloc.idle_free_preserves_quiescence (Ctrl.cu_alloc s2) None Hinflight_s2).
      - (* exists conjunct. *)
        exists frst0'.
        exists t.
        change (Ctrl.cu_proto s2) with (Ctrl.cu_proto (iter step n2 s1)).
        assert (Hc1 : Ctrl.cu_proto (iter step n2 s1) = Ctrl.PLFree frst0').
        { exact Hproto2. }
        assert (Hc2 : pf_aux frst0' = FreePending2 t).
        { exact Haux2. }
        assert (Hc3 : fst (fst frst0') = Ctrl.PF.CheckReady).
        { exact Hphase2. }
        exact (conj Hc1 (conj Hc2 Hc3)).
    }
    (* free2_progress: CtlFree2 -> CtlSave. *)
    pose proof (free2_progress s2 frst0' t Hwc_s2 Hctl_s2 Hproto2 Haux2 Hphase2) as Hf2.
    destruct Hf2 as [n3 [Hn3 Hctl3]].
    (* save_progress: CtlSave -> CtlIdle. *)
    set (s3 := iter step n3 s2).
    assert (Hctl_s3 : Ctrl.cu_ctl s3 = CtlSave).
    { exact Hctl3. }
    assert (Hsave : Ctrl.cu_ctl (step s3) = CtlIdle).
    { exact (save_progress s3 Hctl_s3). }
    (* n = n1 + n2 + n3 + 1. *)
    exists (n1 + n2 + n3 + 1).
    split.
    - (* n1 + n2 + n3 + 1 <= global_cycle_bound s. *)
      unfold global_cycle_bound.
      cbn.
      set (A0 := Ctrl.cu_alloc s).
      set (A1 := fst (Alloc.alloc A0 1)).
      set (A2 := fst (Alloc.alloc A1 1)).
      set (CBg := Ctrl.PG.Rp.cycle_bound (Ctrl.PG.Rp.step (Ctrl.cu_stor s) None) (Some tt)).
      set (CBp := Loader.cycle_bound (Ctrl.cu_load s)).
      set (CBA1 := Ctrl.PA.Rp.cycle_bound (Ctrl.PA.Rp.step A0 None) (Some 1)).
      set (CBA2 := Ctrl.PA.Rp.cycle_bound A1 (Some 1)).
      set (CBr := Reducer.cycle_bound (Ctrl.cu_red s)).
      set (CBa := Processor.cycle_bound (Ctrl.cu_proc s)).
      set (X := Ctrl.PF.Rp.cycle_bound A2 (Some (0, 0))).
      (* T0: free1 bound (at CtlFree1 entry) chains to X. *)
      set (T0 := Ctrl.PF.Rp.cycle_bound (Ctrl.PF.Rp.step (Ctrl.cu_alloc s1) None) (Some (0, 0))).
      assert (Hstep_mono0 :
        Ctrl.PF.Rp.cycle_bound (Ctrl.PF.Rp.step (Ctrl.cu_alloc s1) None) (Some (0, 0))
        <= Ctrl.PF.Rp.cycle_bound (Ctrl.cu_alloc s1) (Some (0, 0))).
      { exact (Alloc.cycle_bound_step_mono (Ctrl.cu_alloc s1) None None None (Some (0, 0))). }
      (* cu_alloc s1 = A0 (the allocator is not driven during CtlApply). *)
      assert (Halloc_s1 : Ctrl.cu_alloc s1 = A0).
      { exact (apply_alloc_invariant_lt s n1 Hctl Hstay). }
      rewrite Halloc_s1 in Hstep_mono0.
      (* cycle_bound A0 <= cycle_bound A1 <= cycle_bound A2 = X. *)
      assert (Halloc_mono0a :
        Ctrl.PF.Rp.cycle_bound A0 (Some (0, 0))
        <= Ctrl.PF.Rp.cycle_bound A1 (Some (0, 0))).
      { exact (Alloc.cycle_bound_alloc_free_mono A0 1 (0, 0)). }
      assert (Halloc_mono0b :
        Ctrl.PF.Rp.cycle_bound A1 (Some (0, 0))
        <= Ctrl.PF.Rp.cycle_bound A2 (Some (0, 0))).
      { exact (Alloc.cycle_bound_alloc_free_mono A1 1 (0, 0)). }
      assert (HT0 : T0 <= X).
      { unfold T0.
        rewrite Halloc_s1.
        apply Nat.le_trans with (Ctrl.PF.Rp.cycle_bound A0 (Some (0, 0))).
        exact Hstep_mono0.
        apply Nat.le_trans with (Ctrl.PF.Rp.cycle_bound A1 (Some (0, 0))).
        exact Halloc_mono0a.
        exact Halloc_mono0b. }
      (* T1: free2 bound (at CtlFree2 entry) chains to X. *)
      set (T1 := Ctrl.PF.Rp.cycle_bound (Ctrl.PF.Rp.step (Ctrl.cu_alloc s2) None) (Some (0, 0))).
      assert (Hstep_mono1 :
        Ctrl.PF.Rp.cycle_bound (Ctrl.PF.Rp.step (Ctrl.cu_alloc s2) None) (Some (0, 0))
        <= Ctrl.PF.Rp.cycle_bound (Ctrl.cu_alloc s2) (Some (0, 0))).
      { exact (Alloc.cycle_bound_step_mono (Ctrl.cu_alloc s2) None None None (Some (0, 0))). }
      (* cu_alloc s2 = snd (free_traj (init_free_proto s1) (cu_alloc s1) n2)
         (Halloc_s2_traj); the trajectory's cycle_bound decreases to cu_alloc s1,
         which equals A0 (Halloc_s1: the allocator is not driven during CtlApply). *)
      assert (Hcb_dec :
        Ctrl.PF.Rp.cycle_bound (snd (free_traj (Ctrl.init_free_proto s1) (Ctrl.cu_alloc s1) n2)) (Some (0, 0))
        <= Ctrl.PF.Rp.cycle_bound (Ctrl.cu_alloc s1) (Some (0, 0))).
      { exact (free_traj_cb_decreasing (Ctrl.init_free_proto s1) (Ctrl.cu_alloc s1) n2 (Some (0, 0))). }
      assert (HT1 : T1 <= X).
      { unfold T1.
        apply Nat.le_trans with (Ctrl.PF.Rp.cycle_bound (Ctrl.cu_alloc s2) (Some (0, 0))).
        - exact Hstep_mono1.
        - rewrite Halloc_s2_traj.
          apply Nat.le_trans with (Ctrl.PF.Rp.cycle_bound (Ctrl.cu_alloc s1) (Some (0, 0))).
          + exact Hcb_dec.
          + rewrite Halloc_s1.
            apply Nat.le_trans with (Ctrl.PF.Rp.cycle_bound A1 (Some (0, 0))).
            * exact (Alloc.cycle_bound_alloc_free_mono A0 1 (0, 0)).
            * exact (Alloc.cycle_bound_alloc_free_mono A1 1 (0, 0)). }
      (* n1 + n2 + n3 + 1 <= CBa + T0 + T1 + 7. *)
      assert (Hbound : n1 + n2 + n3 + 1 <= CBa + T0 + T1 + 7).
      { lia. }
      (* CBa + T0 + T1 + 7 <= 19 + CBg + CBp + CBA1 + CBA2 + CBr + CBa + X + X. *)
      apply Nat.le_trans with (CBa + T0 + T1 + 7).
      exact Hbound.
      apply Nat.le_trans with (CBa + X + X + 7).
      { lia. }
      lia.
    - (* completed_reduction s (iter step (n1 + n2 + n3 + 1) s). *)
      unfold completed_reduction.
      (* iter step (n1 + n2 + n3 + 1) s = step (iter step (n1 + n2 + n3) s). *)
      assert (Hiter : iter step (n1 + n2 + n3 + 1) s = step (iter step (n1 + n2 + n3) s)).
      { assert (iter_S : forall (A : Type) (f : A -> A) (n' : nat) (a : A),
          iter f (S n') a = iter f n' (f a)).
        { intros. reflexivity. }
        assert (iter_comm : forall (A : Type) (g : A -> A) (k : nat) (a : A),
          iter g k (g a) = g (iter g k a)).
        { intros A g k a.
          revert a. induction k; intros a; cbn; auto. }
        assert (Hadd : n1 + n2 + n3 + 1 = S (n1 + n2 + n3)).
        { lia. }
        rewrite Hadd.
        rewrite (iter_S _ step (n1 + n2 + n3) s).
        rewrite (iter_comm _ step (n1 + n2 + n3) s).
        reflexivity. }
      split.
      + (* cu_ctl (iter step (n1 + n2 + n3 + 1) s) = CtlIdle. *)
        rewrite Hiter.
        (* iter step (n1 + n2 + n3) s = iter step n3 (iter step (n1 + n2) s) = iter step n3 s2 = s3. *)
        assert (Hiter2 : iter step (n1 + n2 + n3) s = s3).
        { assert (iter_add : forall (A : Type) (f : A -> A) (m n' : nat) (a : A),
            iter f (m + n') a = iter f n' (iter f m a)).
          { intros A f m n' a.
            revert a. induction m; intros a; cbn; auto. }
          rewrite (iter_add _ step (n1 + n2) n3 s).
          rewrite (iter_add _ step n1 n2 s).
          change (iter step n3 (iter step n2 (iter step n1 s))) with (iter step n3 s2).
          change (iter step n3 s2) with s3.
          reflexivity. }
        rewrite Hiter2.
        exact Hsave.
      + (* s <> iter step (n1 + n2 + n3 + 1) s. *)
        intro Heq.
        assert (Hctl_eq : Ctrl.cu_ctl s = Ctrl.cu_ctl (iter step (n1 + n2 + n3 + 1) s)).
        { f_equal. exact Heq. }
        rewrite Hctl in Hctl_eq.
        rewrite Hiter in Hctl_eq.
        assert (Hiter2 : iter step (n1 + n2 + n3) s = s3).
        { assert (iter_add : forall (A : Type) (f : A -> A) (m n' : nat) (a : A),
            iter f (m + n') a = iter f n' (iter f m a)).
          { intros A f m n' a.
            revert a. induction m; intros a; cbn; auto. }
          rewrite (iter_add _ step (n1 + n2) n3 s).
          rewrite (iter_add _ step n1 n2 s).
          change (iter step n3 (iter step n2 (iter step n1 s))) with (iter step n3 s2).
          change (iter step n3 s2) with s3.
          reflexivity. }
        rewrite Hiter2 in Hctl_eq.
        rewrite Hsave in Hctl_eq.
        discriminate Hctl_eq.
  Qed.

  (** [unit_progress_CtlFree1]: from [CtlFree1], the machine reaches [CtlIdle]
      (one completed reduction) within [global_cycle_bound s] cycles. Chains
      [free1_progress] (to [CtlFree2]) + [free2_progress] (to [CtlSave]) +
      [save_progress] (to [CtlIdle]). *)
  Lemma unit_progress_CtlFree1 (s : t) :
    well_configured s ->
    has_reducible_pair s ->
    Ctrl.cu_ctl s = CtlFree1 ->
    exists n, n <= global_cycle_bound s /\
              completed_reduction s (iter step n s).
  Proof.
    intros Hwc Hred Hctl.
    (* Keep a copy of Hwc for free1_progress (which expects well_configured s). *)
    assert (Hwc_orig : well_configured s).
    { exact Hwc. }
    (* Extract the conjuncts from well_configured (CtlFree1 case: 4 conjuncts). *)
    unfold well_configured in Hwc.
    rewrite Hctl in Hwc.
    cbn in Hwc.
    assert (Hpa_q : Ctrl.PA.Rp.in_flight (Ctrl.cu_alloc s) = false).
    { exact (proj1 Hwc). }
    assert (Hpf_q : Ctrl.PF.Rp.in_flight (Ctrl.cu_alloc s) = false).
    { exact (proj1 (proj2 Hwc)). }
    assert (Hpf_q2 : Ctrl.PF.Rp.in_flight (Ctrl.PF.Rp.step (Ctrl.cu_alloc s) None) = false).
    { exact (proj1 (proj2 (proj2 Hwc))). }
    assert (Hproto : Ctrl.cu_proto s = Ctrl.PLFree (Ctrl.init_free_proto s)).
    { exact (proj2 (proj2 (proj2 Hwc))). }
    (* free1_progress: CtlFree1 -> CtlFree2. *)
    pose proof (free1_progress s Hwc_orig Hctl Hproto) as Hf1.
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
    (* s1 = iter step n1 s is the CtlFree2 entry. *)
    set (s1 := iter step n1 s).
    assert (Hctl_s1 : Ctrl.cu_ctl s1 = CtlFree2).
    { exact Hctl1. }
    (* Machine-level stay: the machine stays in CtlFree1 for every step k < n1.
       From the "first pending2" fact (Hfirst_pend2) + free1_stay_when_pending. *)
    assert (Hstay_s : forall k, k < n1 -> Ctrl.cu_ctl (iter step k s) = CtlFree1).
    {
      assert (Haux_false : forall j, j <= n1 - 1 ->
                 pf_is_pending2 (fst (free_traj (Ctrl.init_free_proto s) (Ctrl.cu_alloc s) j)) = false).
      { intros j Hjle.
        assert (Hjlt : j < n1). { lia. }
        exact (Hfirst_pend2 j Hjlt). }
      pose proof (free1_stay_when_pending s (Ctrl.init_free_proto s) (n1 - 1)
                 Hctl Hproto Haux_false) as Hstay_le.
      intros k Hk.
      assert (Hkle : k <= n1 - 1). { lia. }
      exact (Hstay_le k Hkle).
    }
    (* cu_alloc s1 = snd (free_traj (init_free_proto s) (cu_alloc s) n1).
       Bridges the machine allocator at the CtlFree2 entry to the trajectory. *)
    assert (Halloc_s1_traj :
      Ctrl.cu_alloc s1 = snd (free_traj (Ctrl.init_free_proto s) (Ctrl.cu_alloc s) n1)).
    {
      pose proof (free1_exit_alloc_eq_traj s (Ctrl.init_free_proto s) n1
                 Hctl Hproto Hstay_s Hn1pos) as Hexit.
      exact Hexit.
    }
    (* Request-held: the free request (free_target s) is held along the
       trajectory for every step k <= n1 (req_held_along_free_traj). *)
    pose proof (req_held_along_free_traj s n1 Hfirst_pend2) as Hreq_held.
    (* in_flight_free (cu_alloc s1) = false: the free port is quiescent at the
       CtlFree2 entry. Bridges cu_alloc s1 to the trajectory (Halloc_s1_traj),
       then free_traj_phase_inflight (phase@n1 = CheckReady, so the free port
       is closed, not in the Wait window). *)
    assert (Hinflight_s1 : Alloc.in_flight_free (Ctrl.cu_alloc s1) = false).
    {
      rewrite Halloc_s1_traj.
      set (frst0_s := Ctrl.init_free_proto s).
      set (A0_s := Ctrl.cu_alloc s).
      change (Alloc.in_flight_free (snd (free_traj (Ctrl.init_free_proto s) (Ctrl.cu_alloc s) n1)))
        with (Alloc.in_flight_free (snd (free_traj frst0_s A0_s n1))).
      (* phase@0 = CheckReady (init_free_proto enters at CheckReady). *)
      assert (Hph0 : fst (fst frst0_s) = Ctrl.PF.CheckReady).
      { change (frst0_s) with (Ctrl.init_free_proto s).
        cbn.
        reflexivity. }
      (* phase@n1 = CheckReady (the CtlFree2 entry phase, via Hfrst0_eq + Hphase1). *)
      assert (Hph_n1 : fst (fst (fst (free_traj frst0_s A0_s n1))) = Ctrl.PF.CheckReady).
      { change (fst (fst (fst (free_traj frst0_s A0_s n1))))
          with (fst (fst (fst (free_traj (Ctrl.init_free_proto s) (Ctrl.cu_alloc s) n1)))).
        rewrite <- Hfrst0_eq.
        exact Hphase1. }
      pose proof (free_traj_phase_inflight (Ctrl.free_target s) frst0_s A0_s n1
                 Hph0 Hpa_q Hpf_q Hreq_held) as Hip.
      destruct Hip as [_ Hfree_end].
      rewrite Hph_n1 in Hfree_end.
      cbn in Hfree_end.
      exact Hfree_end.
    }
    (* ADMIT 1: well_configured carry-through to the CtlFree2 entry. *)
    assert (Hwc_s1 : well_configured s1).
    {
      unfold well_configured.
      rewrite Hctl_s1.
      simpl.
      repeat split.
      - (* PF.Rp.in_flight (cu_alloc s1) = false. *)
        change (Ctrl.PF.Rp.in_flight (Ctrl.cu_alloc s1)) with (Alloc.in_flight_free (Ctrl.cu_alloc s1)).
        exact Hinflight_s1.
      - (* PF.Rp.in_flight (PF.Rp.step (cu_alloc s1) None) = false. *)
        change (Ctrl.PF.Rp.in_flight (Ctrl.PF.Rp.step (Ctrl.cu_alloc s1) None))
          with (Alloc.in_flight_free (Alloc.step (Ctrl.cu_alloc s1) None None)).
        exact (Alloc.idle_free_preserves_quiescence (Ctrl.cu_alloc s1) None Hinflight_s1).
      - (* exists conjunct. *)
        exists frst0'.
        exists t.
        change (Ctrl.cu_proto s1) with (Ctrl.cu_proto (iter step n1 s)).
        assert (Hc1 : Ctrl.cu_proto (iter step n1 s) = Ctrl.PLFree frst0').
        { exact Hproto1. }
        assert (Hc2 : pf_aux frst0' = FreePending2 t).
        { exact Haux1. }
        assert (Hc3 : fst (fst frst0') = Ctrl.PF.CheckReady).
        { exact Hphase1. }
        exact (conj Hc1 (conj Hc2 Hc3)).
    }
    (* free2_progress: CtlFree2 -> CtlSave. *)
    pose proof (free2_progress s1 frst0' t Hwc_s1 Hctl_s1 Hproto1 Haux1 Hphase1) as Hf2.
    destruct Hf2 as [n2 [Hn2 Hctl2]].
    (* save_progress: CtlSave -> CtlIdle. *)
    set (s2 := iter step n2 s1).
    assert (Hctl_s2 : Ctrl.cu_ctl s2 = CtlSave).
    { exact Hctl2. }
    assert (Hsave : Ctrl.cu_ctl (step s2) = CtlIdle).
    { exact (save_progress s2 Hctl_s2). }
    (* n = n1 + n2 + 1. *)
    exists (n1 + n2 + 1).
    split.
    - (* n1 + n2 + 1 <= global_cycle_bound s. *)
      unfold global_cycle_bound.
      cbn.
      set (A0 := Ctrl.cu_alloc s).
      set (A1 := fst (Alloc.alloc A0 1)).
      set (A2 := fst (Alloc.alloc A1 1)).
      set (CBg := Ctrl.PG.Rp.cycle_bound (Ctrl.PG.Rp.step (Ctrl.cu_stor s) None) (Some tt)).
      set (CBp := Loader.cycle_bound (Ctrl.cu_load s)).
      set (CBA1 := Ctrl.PA.Rp.cycle_bound (Ctrl.PA.Rp.step A0 None) (Some 1)).
      set (CBA2 := Ctrl.PA.Rp.cycle_bound A1 (Some 1)).
      set (CBr := Reducer.cycle_bound (Ctrl.cu_red s)).
      set (CBa := Processor.cycle_bound (Ctrl.cu_proc s)).
      set (X := Ctrl.PF.Rp.cycle_bound A2 (Some (0, 0))).
      (* T0: free1 bound chains to X via step_mono + alloc_free_mono x2. *)
      set (T0 := Ctrl.PF.Rp.cycle_bound (Ctrl.PF.Rp.step A0 None) (Some (0, 0))).
      assert (Hstep_mono0 :
        Ctrl.PF.Rp.cycle_bound (Ctrl.PF.Rp.step A0 None) (Some (0, 0))
        <= Ctrl.PF.Rp.cycle_bound A0 (Some (0, 0))).
      { exact (Alloc.cycle_bound_step_mono A0 None None None (Some (0, 0))). }
      assert (Halloc_mono0a :
        Ctrl.PF.Rp.cycle_bound A0 (Some (0, 0))
        <= Ctrl.PF.Rp.cycle_bound A1 (Some (0, 0))).
      { exact (Alloc.cycle_bound_alloc_free_mono A0 1 (0, 0)). }
      assert (Halloc_mono0b :
        Ctrl.PF.Rp.cycle_bound A1 (Some (0, 0))
        <= Ctrl.PF.Rp.cycle_bound A2 (Some (0, 0))).
      { exact (Alloc.cycle_bound_alloc_free_mono A1 1 (0, 0)). }
      assert (HT0 : T0 <= X).
      { apply Nat.le_trans with (Ctrl.PF.Rp.cycle_bound A0 (Some (0, 0))).
        exact Hstep_mono0.
        apply Nat.le_trans with (Ctrl.PF.Rp.cycle_bound A1 (Some (0, 0))).
        exact Halloc_mono0a.
        exact Halloc_mono0b. }
      (* T1: free2 bound chains to X via step_mono + free_mono + alloc chain. *)
      set (T1 := Ctrl.PF.Rp.cycle_bound (Ctrl.PF.Rp.step (Ctrl.cu_alloc s1) None) (Some (0, 0))).
      assert (Hstep_mono1 :
        Ctrl.PF.Rp.cycle_bound (Ctrl.PF.Rp.step (Ctrl.cu_alloc s1) None) (Some (0, 0))
        <= Ctrl.PF.Rp.cycle_bound (Ctrl.cu_alloc s1) (Some (0, 0))).
      { exact (Alloc.cycle_bound_step_mono (Ctrl.cu_alloc s1) None None None (Some (0, 0))). }
      (* cu_alloc s1 = snd (free_traj (init_free_proto s) (cu_alloc s) n1)
         (Halloc_s1_traj); the trajectory's cycle_bound decreases to cu_alloc s
         (= A0), then the alloc chain A0 <= A1 <= A2 = X. *)
      assert (Hcb_dec :
        Ctrl.PF.Rp.cycle_bound (snd (free_traj (Ctrl.init_free_proto s) (Ctrl.cu_alloc s) n1)) (Some (0, 0))
        <= Ctrl.PF.Rp.cycle_bound (Ctrl.cu_alloc s) (Some (0, 0))).
      { exact (free_traj_cb_decreasing (Ctrl.init_free_proto s) (Ctrl.cu_alloc s) n1 (Some (0, 0))). }
      assert (HT1 : T1 <= X).
      { unfold T1.
        apply Nat.le_trans with (Ctrl.PF.Rp.cycle_bound (Ctrl.cu_alloc s1) (Some (0, 0))).
        - exact Hstep_mono1.
        - rewrite Halloc_s1_traj.
          apply Nat.le_trans with (Ctrl.PF.Rp.cycle_bound (Ctrl.cu_alloc s) (Some (0, 0))).
          + exact Hcb_dec.
          + change (Ctrl.cu_alloc s) with A0.
            apply Nat.le_trans with (Ctrl.PF.Rp.cycle_bound A1 (Some (0, 0))).
            * exact (Alloc.cycle_bound_alloc_free_mono A0 1 (0, 0)).
            * exact (Alloc.cycle_bound_alloc_free_mono A1 1 (0, 0)). }
      (* n1 + n2 + 1 <= T0 + T1 + 7, from Hn1 (n1 <= T0 + 3) and Hn2 (n2 <= T1 + 3). *)
      change (Ctrl.cu_alloc s) with A0 in Hn1.
      assert (Hbound : n1 + n2 + 1 <= T0 + T1 + 7).
      { lia. }
      (* T0 + T1 + 7 <= 19 + CBg + CBp + CBA1 + CBA2 + CBr + CBa + X + X:
          T0 <= X, T1 <= X, 7 <= 19, all CB terms >= 0. *)
      apply Nat.le_trans with (T0 + T1 + 7).
      exact Hbound.
      apply Nat.le_trans with (X + X + 7).
      { lia. }
      lia.
    - (* completed_reduction s (iter step (n1 + n2 + 1) s). *)
      unfold completed_reduction.
      (* iter step (n1 + n2 + 1) s = step (iter step (n1 + n2) s). *)
      assert (Hiter : iter step (n1 + n2 + 1) s = step (iter step (n1 + n2) s)).
      { assert (iter_S : forall (A : Type) (f : A -> A) (n' : nat) (a : A),
          iter f (S n') a = iter f n' (f a)).
        { intros. reflexivity. }
        assert (iter_comm : forall (A : Type) (g : A -> A) (k : nat) (a : A),
          iter g k (g a) = g (iter g k a)).
        { intros A g k a.
          revert a. induction k; intros a; cbn; auto. }
        assert (Hadd : n1 + n2 + 1 = S (n1 + n2)).
        { lia. }
        rewrite Hadd.
        rewrite (iter_S _ step (n1 + n2) s).
        rewrite (iter_comm _ step (n1 + n2) s).
        reflexivity. }
      split.
      + (* cu_ctl (iter step (n1 + n2 + 1) s) = CtlIdle. *)
        rewrite Hiter.
        assert (Hiter2 : iter step (n1 + n2) s = iter step n2 (iter step n1 s)).
        { assert (iter_add : forall (A : Type) (f : A -> A) (m n' : nat) (a : A),
            iter f (m + n') a = iter f n' (iter f m a)).
          { intros A f m n' a.
            revert a. induction m; intros a; cbn; auto. }
          rewrite (iter_add _ step n1 n2 s).
          reflexivity. }
        rewrite Hiter2.
        change (iter step n2 (iter step n1 s)) with (iter step n2 s1).
        assert (Hstep_s2 : step (iter step n2 s1) = step s2).
        { change (iter step n2 s1) with s2. reflexivity. }
        rewrite Hstep_s2.
        exact Hsave.
      + (* s <> iter step (n1 + n2 + 1) s. *)
        intro Heq.
        assert (Hctl_eq : Ctrl.cu_ctl s = Ctrl.cu_ctl (iter step (n1 + n2 + 1) s)).
        { f_equal. exact Heq. }
        rewrite Hctl in Hctl_eq.
        rewrite Hiter in Hctl_eq.
        assert (Hiter2 : iter step (n1 + n2) s = iter step n2 (iter step n1 s)).
        { assert (iter_add : forall (A : Type) (f : A -> A) (m n' : nat) (a : A),
            iter f (m + n') a = iter f n' (iter f m a)).
          { intros A f m n' a.
            revert a. induction m; intros a; cbn; auto. }
          rewrite (iter_add _ step n1 n2 s).
          reflexivity. }
        rewrite Hiter2 in Hctl_eq.
        change (iter step n2 (iter step n1 s)) with (iter step n2 s1) in Hctl_eq.
        assert (Hstep_s2 : step (iter step n2 s1) = step s2).
        { change (iter step n2 s1) with s2. reflexivity. }
        rewrite Hstep_s2 in Hctl_eq.
        rewrite Hsave in Hctl_eq.
        discriminate Hctl_eq.
  Qed.

  (** [alloc2_exit_alloc_eq_traj]: at the [CtlReduce] entry reached from
      [CtlAlloc2] (after [n1] steps, the machine having stayed in [CtlAlloc2]
      for every step [k < n1]), the allocator is exactly the [alloc_traj]
      endpoint. Bridges [cu_alloc] to the allocator trajectory, the analogue of
      [free1_exit_alloc_eq_traj] for the allocation phase. *)
  Lemma alloc2_exit_alloc_eq_traj (s : t) (ast0 : Ctrl.PA.state) (n1 : nat) :
    Ctrl.cu_ctl s = CtlAlloc2 ->
    Ctrl.cu_proto s = Ctrl.PLAlloc ast0 ->
    (forall k, k < n1 -> Ctrl.cu_ctl (iter step k s) = CtlAlloc2) ->
    Ctrl.cu_ctl (iter step n1 s) = CtlReduce ->
    Ctrl.cu_alloc (iter step n1 s) = snd (alloc_traj ast0 (Ctrl.cu_alloc s) n1).
  Proof.
    intros Hctl Hproto Hstay Hctl1.
    (* n1 > 0 (the machine transitions to CtlReduce at step n1). *)
    assert (Hn1nz : n1 <> 0).
    { intro Hn1z. subst n1. cbn in Hctl1. rewrite Hctl in Hctl1. discriminate Hctl1. }
    assert (HmS : n1 = S (n1 - 1)).
    { destruct n1 as [| n1'].
      - exfalso. apply Hn1nz. reflexivity.
      - lia. }
    (* Bridge at n1 - 1 (the machine stays in CtlAlloc2 for all k <= n1 - 1). *)
    assert (Hstay_b : forall k, k <= n1 - 1 -> Ctrl.cu_ctl (iter step k s) = CtlAlloc2).
    { intros k Hk.
      apply Hstay. lia. }
    pose proof (alloc2_bridge s ast0 (n1 - 1) Hctl Hproto Hstay_b) as Hbr.
    repeat (rewrite let_pair_eq in Hbr).
    cbn in Hbr.
    destruct Hbr as [Hproto_b Halloc_b].
    (* s1 = step (iter step (n1 - 1) s). *)
    assert (Hs1 : iter step n1 s = step (iter step (n1 - 1) s)).
    { rewrite HmS at 1.
      assert (iter_S : forall (A : Type) (f : A -> A) (n' : nat) (a : A),
               iter f (S n') a = iter f n' (f a)).
      { intros. reflexivity. }
      assert (iter_comm : forall (A : Type) (g : A -> A) (k : nat) (a : A),
               iter g k (g a) = g (iter g k a)).
      { intros A g k a. revert a. induction k; intros a; cbn; auto. }
      rewrite (iter_S _ step (n1 - 1) s).
      rewrite (iter_comm _ step (n1 - 1) s).
      reflexivity. }
    rewrite Hs1.
    assert (Hprev : Ctrl.cu_ctl (iter step (n1 - 1) s) = CtlAlloc2).
    { apply Hstay. lia. }
    assert (Hprev_drive : Ctrl.cu_ctl (Ctrl.cu_drive (iter step (n1 - 1) s)) = CtlAlloc2).
    { rewrite (cu_drive_preserves_ctl (iter step (n1 - 1) s)). exact Hprev. }
    (* In CtlAlloc2, cu_alloc (step t) = cu_alloc (cu_drive t) regardless of
       [done] (both the advance and the stay case carry cu_alloc from cu_drive). *)
    assert (Halloc_step : Ctrl.cu_alloc (step (iter step (n1 - 1) s))
                         = Ctrl.cu_alloc (Ctrl.cu_drive (iter step (n1 - 1) s))).
    { pose proof (step_alloc2_eval (iter step (n1 - 1) s) Hprev_drive) as Hsae.
      rewrite Hsae.
      destruct (Ctrl.ctl_alloc2_done (Ctrl.cu_drive (iter step (n1 - 1) s))) eqn:Hd.
      - cbn. unfold Ctrl.cu_alloc. reflexivity.
      - cbn. unfold Ctrl.cu_alloc. reflexivity. }
    rewrite Halloc_step.
    (* cu_alloc (cu_drive (iter step (n1-1) s)) = Alloc.step (cu_alloc ...) resp_in None. *)
    unfold Ctrl.cu_drive.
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
    rewrite (alloc_traj_S ast0 (Ctrl.cu_alloc s) (n1 - 1)).
    repeat (rewrite let_pair_eq).
    cbn.
    reflexivity.
  Qed.

  (** [alloc_traj_ready_quiescent]: the **first** time the [alloc_traj]
      trajectory becomes [pa_is_ready] (i.e. the allocation has been fully
      handled and the protocol is back to a quiescent, ready-to-accept state),
      the alloc-port in-flight window is closed. This is the allocation-phase
      analogue of the free trajectory's first-ack / first-pending2
      characterization: the [pa_is_ready] flag flips to [true] exactly one step
      after the handling cycle (the response is produced), at which point
      [in_flight_alloc] has cleared. The "first" precondition
      ([forall k < n, pa_is_ready ... = false]) rules out earlier ready states
      so that [n] is pinned to the post-handling cycle. *)
  Lemma alloc_traj_ready_quiescent (ast0 : Ctrl.PA.state) (A0 : Alloc.t) (n : nat) :
    n > 1 ->
    Alloc.in_flight_free A0 = false ->
    pa_is_ready (fst (alloc_traj ast0 A0 n)) = true ->
    (forall k, k < n -> pa_is_ready (fst (alloc_traj ast0 A0 k)) = false) ->
    Alloc.in_flight_alloc (snd (alloc_traj ast0 A0 n)) = false.
  Proof.
    intros Hn Hqf Hauxn Haux_pre.
    (* The free port stays idle throughout the trajectory. *)
    assert (Hfree : forall k, Alloc.in_flight_free (snd (alloc_traj ast0 A0 k)) = false).
    { intros k. apply (in_flight_free_idle_alloc_traj ast0 A0 k). exact Hqf. }
    (* The aux at step n-1 is not Ready (n-1 < n). *)
    assert (Haux_n1 : pa_is_ready (fst (alloc_traj ast0 A0 (n - 1))) = false).
    { apply Haux_pre. lia. }
    (* Destruct the trajectory at step n-1. *)
    destruct (alloc_traj ast0 A0 (n - 1)) as [ast_n1 A_n1] eqn:Htraj_n1.
    (* Destruct the PA state at step n-1. *)
    destruct ast_n1 as [[ph_n1 rq_n1] alloc0_n1] eqn:Hast_n1.
    change (pa_is_ready (ph_n1, rq_n1, alloc0_n1) = false) in Haux_n1.
    (* Destruct the phase at step n-1. *)
    destruct ph_n1.
    - (* CheckReady: the aux is unchanged, so it is not Ready at step n. Contradiction. *)
      exfalso.
      assert (Hrq_n : pa_aux (fst (alloc_traj ast0 A0 n)) = rq_n1).
      {
        assert (HnS : n = S (n - 1)). { lia. }
        rewrite HnS.
        rewrite (alloc_traj_S ast0 A0 (n - 1)).
        repeat (rewrite let_pair_eq).
        rewrite Htraj_n1.
        subst ast_n1.
        cbn.
        reflexivity.
      }
      unfold pa_is_ready in Hauxn.
      rewrite Hrq_n in Hauxn.
      cbn in Hauxn.
      unfold pa_is_ready, pa_aux in Haux_n1.
      cbn in Haux_n1.
      rewrite Haux_n1 in Hauxn.
      discriminate Hauxn.
    - (* Request: the aux is unchanged. Contradiction. *)
      exfalso.
      assert (Hrq_n : pa_aux (fst (alloc_traj ast0 A0 n)) = rq_n1).
      {
        assert (HnS : n = S (n - 1)). { lia. }
        rewrite HnS.
        rewrite (alloc_traj_S ast0 A0 (n - 1)).
        repeat (rewrite let_pair_eq).
        rewrite Htraj_n1.
        subst ast_n1.
        cbn.
        reflexivity.
      }
      unfold pa_is_ready in Hauxn.
      rewrite Hrq_n in Hauxn.
      cbn in Hauxn.
      unfold pa_is_ready, pa_aux in Haux_n1.
      cbn in Haux_n1.
      rewrite Haux_n1 in Hauxn.
      discriminate Hauxn.
    - (* Wait: the aux is unchanged. Contradiction. *)
      exfalso.
      assert (Hrq_n : pa_aux (fst (alloc_traj ast0 A0 n)) = rq_n1).
      {
        assert (HnS : n = S (n - 1)). { lia. }
        rewrite HnS.
        rewrite (alloc_traj_S ast0 A0 (n - 1)).
        repeat (rewrite let_pair_eq).
        rewrite Htraj_n1.
        subst ast_n1.
        cbn.
        reflexivity.
      }
      unfold pa_is_ready in Hauxn.
      rewrite Hrq_n in Hauxn.
      cbn in Hauxn.
      unfold pa_is_ready, pa_aux in Haux_n1.
      cbn in Haux_n1.
      rewrite Haux_n1 in Hauxn.
      discriminate Hauxn.
    - (* Done: the aux changes via consume. *)
      (* The aux at step n is Ready (Hauxn). The aux only changes in the Done
         phase (via Rq.consume), and Rq.consume produces Ready only from
         Waiting2 on AOk. Hence rq_n1 = Waiting2 (a1, sz) and the response is
         AOk. *)
      (* Compute the aux at step n in terms of rq_n1 and the response. *)
      assert (Haux_n : pa_aux (fst (alloc_traj ast0 A0 n)) =
        match Ctrl.PA.Rp.out A_n1 (Ctrl.PA.Rq.req rq_n1) with
        | Some s => Ctrl.PA.Rq.consume rq_n1 s
        | None => rq_n1
        end).
      {
        assert (HnS : n = S (n - 1)). { lia. }
        rewrite HnS.
        rewrite (alloc_traj_S ast0 A0 (n - 1)).
        repeat (rewrite let_pair_eq).
        rewrite Htraj_n1.
        subst ast_n1.
        cbn.
        unfold Ctrl.PA.pstep.
        cbn.
        destruct (Ctrl.PA.Rp.out A_n1 (Ctrl.PA.Rq.req rq_n1)) as [s |].
        - cbn. reflexivity.
        - cbn. reflexivity.
      }
      unfold pa_is_ready in Hauxn.
      rewrite Haux_n in Hauxn.
      (* Destruct rq_n1 to determine its form. *)
      destruct rq_n1 as [n_sz | a1n | a1n2].
      + (* rq_n1 = Waiting1 n_sz: consume gives Waiting2 or Waiting1, never Ready. *)
        exfalso.
        cbn in Hauxn.
        destruct (Ctrl.PA.Rp.out A_n1 (Some n_sz)) as [resp |].
        * destruct resp as [a1' |].
          cbn in Hauxn. discriminate Hauxn.
          cbn in Hauxn. discriminate Hauxn.
        * cbn in Hauxn. discriminate Hauxn.
      + (* rq_n1 = Waiting2 (a1, sz): consume gives Ready iff AOk. *)
        destruct a1n as [a1 sz].
        cbn in Hauxn.
        destruct (Ctrl.PA.Rp.out A_n1 (Some sz)) as [resp |].
        * (* Some resp. *)
          destruct resp as [a1' |].
          -- (* AOk: aux becomes Ready (consistent with Hauxn). Show the goal. *)
             (* The Done step feeds None to the allocator, so
                snd (alloc_traj ast0 A0 n) = Alloc.step A_n1 None None. *)
             (* It suffices to show in_flight_alloc A_n1 = false. *)
             (* A_n1 = Alloc.step A_{n-2} (Some sz) None (the request step). *)
             (* Destruct the trajectory at step n-2. *)
             destruct (alloc_traj ast0 A0 (n - 2)) as [ast_n2 A_n2] eqn:Htraj_n2.
             destruct ast_n2 as [[ph_n2 rq_n2] alloc0_n2] eqn:Hast_n2.
             (* The phase at step n-1 is Done, reached only from Request or Wait. *)
             destruct ph_n2.
             ++ (* CheckReady: cannot reach Done. *)
                exfalso.
                (* Connect the trajectory at steps n-2 and n-1. The destruct of
                   ast_n2 already substituted it, so cbn fully reduces PA.pstep and
                   the single injection yields the phase (H1), rq (H2), alloc0 (H3)
                   and allocator (H4) equations. *)
                assert (HnS2 : n - 1 = S (n - 2)). { lia. }
                rewrite HnS2 in Htraj_n1.
                rewrite (alloc_traj_S ast0 A0 (n - 2)) in Htraj_n1.
                repeat (rewrite let_pair_eq in Htraj_n1).
                rewrite Htraj_n2 in Htraj_n1.
                cbn in Htraj_n1.
                injection Htraj_n1 as H1 H2 H3 H4.
                subst ast_n2.
                (* H1 : if ready then Request else CheckReady = Done. Split on the
                   request and the in-flight flag to reduce the if, then discriminate. *)
                destruct (Ctrl.PA.Rq.req rq_n2) as [n_sz |].
                { (* req = Some n_sz. *)
                  destruct (Ctrl.PA.Rp.in_flight A_n2) eqn:Hinf.
                  { (* in_flight = true: ready = false. *) cbn in H1. discriminate H1. }
                  { (* in_flight = false: ready = true. *) cbn in H1. discriminate H1. }
                }
                { (* req = None: ready = false. *) cbn in H1. discriminate H1. }
             ++ (* Request: reachable. *)
                (* The Done step feeds None to the allocator. *)
                assert (Hsnd_n : snd (alloc_traj ast0 A0 n) = Alloc.step A_n1 None None).
                {
                  assert (HnS : n = S (n - 1)). { lia. }
                  rewrite HnS.
                  rewrite (alloc_traj_S ast0 A0 (n - 1)).
                  repeat (rewrite let_pair_eq).
                  rewrite Htraj_n1.
                  cbn.
                  unfold Ctrl.PA.pstep.
                  cbn.
                  destruct (Ctrl.PA.Rp.out A_n1 (Some sz)) as [s |].
                  - cbn. reflexivity.
                  - cbn. reflexivity.
                }
                (* in_flight_free A_n2 = false. *)
                assert (Hfree_n2 : Alloc.in_flight_free A_n2 = false).
                {
                  pose proof (Hfree (n - 2)) as Hf.
                  rewrite Htraj_n2 in Hf.
                  cbn in Hf.
                  exact Hf.
                }
                (* Connect the trajectory at steps n-2 and n-1. The destruct of
                   ast_n2 already substituted it, so cbn fully reduces PA.pstep and
                   the single injection yields the phase (H1), rq (H2), alloc0 (H3)
                   and allocator (H4) equations. *)
                assert (HnS2 : n - 1 = S (n - 2)). { lia. }
                rewrite HnS2 in Htraj_n1.
                rewrite (alloc_traj_S ast0 A0 (n - 2)) in Htraj_n1.
                repeat (rewrite let_pair_eq in Htraj_n1).
                rewrite Htraj_n2 in Htraj_n1.
                cbn in Htraj_n1.
                injection Htraj_n1 as H1 H2 H3 H4.
                subst ast_n2.
                (* H2 : Rq.step rq_n2 = Waiting2 (a1, sz); Rq.step is the identity. *)
                change (rq_n2 = Waiting2 (a1, sz)) in H2.
                assert (Hreq : Ctrl.PA.Rq.req rq_n2 = Some sz).
                { rewrite H2. cbn. reflexivity. }
                (* H1 : the phase became Done, so the response was Some. *)
                assert (Hout : Ctrl.PA.Rp.out A_n2 (Some sz) <> None).
                {
                  intro Heq.
                  rewrite Hreq in H1.
                  rewrite Heq in H1.
                  cbn in H1.
                  discriminate H1.
                }
                unfold Ctrl.PA.Rp.out in Hout.
                (* H4 : A_n1 = Alloc.step A_n2 (Some sz) None (the request step). *)
                change (Alloc.step A_n2 (Ctrl.PA.Rq.req rq_n2) None = A_n1) in H4.
                rewrite Hreq in H4.
                (* in_flight_alloc A_n2 = true (quiescent_no_response, contraposed). *)
                assert (Hnot_false : Alloc.in_flight_alloc A_n2 = false -> False).
                {
                  intro Hcontra.
                  apply Hout.
                  apply (Alloc.quiescent_no_response A_n2 sz).
                  - exact Hcontra.
                  - exact Hfree_n2.
                }
                assert (Halloc_true : Alloc.in_flight_alloc A_n2 = true).
                {
                  destruct (Alloc.in_flight_alloc A_n2) eqn:Hia.
                  - reflexivity.
                  - exfalso. apply Hnot_false. reflexivity.
                }
                (* in_flight_alloc A_n1 = false (clearing conjunct). *)
                assert (Halloc_false : Alloc.in_flight_alloc A_n1 = false).
                {
                  rewrite <- H4.
                  exact (proj2 (proj2 (Alloc.in_flight_alloc_consistent)
                    A_n2 (Some sz) None) Halloc_true Hout).
                }
                rewrite Hsnd_n.
                apply (Alloc.idle_alloc_preserves_quiescence A_n1 None).
                exact Halloc_false.
             ++ (* Wait: reachable. *)
                (* The Done step feeds None to the allocator. *)
                assert (Hsnd_n : snd (alloc_traj ast0 A0 n) = Alloc.step A_n1 None None).
                {
                  assert (HnS : n = S (n - 1)). { lia. }
                  rewrite HnS.
                  rewrite (alloc_traj_S ast0 A0 (n - 1)).
                  repeat (rewrite let_pair_eq).
                  rewrite Htraj_n1.
                  cbn.
                  unfold Ctrl.PA.pstep.
                  cbn.
                  destruct (Ctrl.PA.Rp.out A_n1 (Some sz)) as [s |].
                  - cbn. reflexivity.
                  - cbn. reflexivity.
                }
                (* in_flight_free A_n2 = false. *)
                assert (Hfree_n2 : Alloc.in_flight_free A_n2 = false).
                {
                  pose proof (Hfree (n - 2)) as Hf.
                  rewrite Htraj_n2 in Hf.
                  cbn in Hf.
                  exact Hf.
                }
                (* Connect the trajectory at steps n-2 and n-1. The destruct of
                   ast_n2 already substituted it, so cbn fully reduces PA.pstep and
                   the single injection yields the phase (H1), rq (H2), alloc0 (H3)
                   and allocator (H4) equations. *)
                assert (HnS2 : n - 1 = S (n - 2)). { lia. }
                rewrite HnS2 in Htraj_n1.
                rewrite (alloc_traj_S ast0 A0 (n - 2)) in Htraj_n1.
                repeat (rewrite let_pair_eq in Htraj_n1).
                rewrite Htraj_n2 in Htraj_n1.
                cbn in Htraj_n1.
                injection Htraj_n1 as H1 H2 H3 H4.
                subst ast_n2.
                (* H2 : Rq.step rq_n2 = Waiting2 (a1, sz); Rq.step is the identity. *)
                change (rq_n2 = Waiting2 (a1, sz)) in H2.
                assert (Hreq : Ctrl.PA.Rq.req rq_n2 = Some sz).
                { rewrite H2. cbn. reflexivity. }
                (* H1 : the phase became Done, so the response was Some. *)
                assert (Hout : Ctrl.PA.Rp.out A_n2 (Some sz) <> None).
                {
                  intro Heq.
                  rewrite Hreq in H1.
                  rewrite Heq in H1.
                  cbn in H1.
                  discriminate H1.
                }
                unfold Ctrl.PA.Rp.out in Hout.
                (* H4 : A_n1 = Alloc.step A_n2 (Some sz) None (the request step). *)
                change (Alloc.step A_n2 (Ctrl.PA.Rq.req rq_n2) None = A_n1) in H4.
                rewrite Hreq in H4.
                (* in_flight_alloc A_n2 = true (quiescent_no_response, contraposed). *)
                assert (Hnot_false : Alloc.in_flight_alloc A_n2 = false -> False).
                {
                  intro Hcontra.
                  apply Hout.
                  apply (Alloc.quiescent_no_response A_n2 sz).
                  - exact Hcontra.
                  - exact Hfree_n2.
                }
                assert (Halloc_true : Alloc.in_flight_alloc A_n2 = true).
                {
                  destruct (Alloc.in_flight_alloc A_n2) eqn:Hia.
                  - reflexivity.
                  - exfalso. apply Hnot_false. reflexivity.
                }
                (* in_flight_alloc A_n1 = false (clearing conjunct). *)
                assert (Halloc_false : Alloc.in_flight_alloc A_n1 = false).
                {
                  rewrite <- H4.
                  exact (proj2 (proj2 (Alloc.in_flight_alloc_consistent)
                    A_n2 (Some sz) None) Halloc_true Hout).
                }
                rewrite Hsnd_n.
                apply (Alloc.idle_alloc_preserves_quiescence A_n1 None).
                exact Halloc_false.
             ++ (* Done: cannot reach Done. *)
                exfalso.
                (* Connect the trajectory at steps n-2 and n-1. The Done branch of
                   PA.pstep returns a match on the opaque Rp.out scrutinee, so cbn leaves
                   fst/snd of that match unreduced (injection would see only the top-level
                   pair). Force the match by destructing the scrutinee, then cbn reduces
                   it to a full constructor and injection yields the phase equation. *)
                assert (HnS2 : n - 1 = S (n - 2)). { lia. }
                rewrite HnS2 in Htraj_n1.
                rewrite (alloc_traj_S ast0 A0 (n - 2)) in Htraj_n1.
                repeat (rewrite let_pair_eq in Htraj_n1).
                rewrite Htraj_n2 in Htraj_n1.
                cbn in Htraj_n1.
                destruct (Ctrl.PA.Rp.out A_n2 (Ctrl.PA.Rq.req rq_n2)) as [ds |].
                { (* Some ds. *) cbn in Htraj_n1.
                  injection Htraj_n1 as H1 H2 H3 H4.
                  discriminate H1. }
                { (* None. *) cbn in Htraj_n1.
                  injection Htraj_n1 as H1 H2 H3 H4.
                  discriminate H1. }
          -- (* AOom: aux stays Waiting2, not Ready. Contradiction. *)
             cbn in Hauxn. discriminate Hauxn.
        * (* None: aux stays Waiting2, not Ready. Contradiction. *)
          cbn in Hauxn. discriminate Hauxn.
      + (* rq_n1 = Ready (a1, sz): contradicts Haux_n1. *)
        exfalso.
        cbn in Haux_n1. discriminate Haux_n1.
  Qed.

  (** [reduce_progress_stay]: from a [well_configured] state in [CtlReduce]
      (protocol-local state [PLNone]), the controller reaches [CtlApply] within
      [Reducer.cycle_bound (cu_red s)] global cycles, **staying in [CtlReduce]**
      for every step [k < n]. This is [reduce_progress] with the stay property
      exposed (needed to carry the undriven parts — allocator and processor —
      through the [CtlReduce] phase). *)
  Lemma reduce_progress_stay (s : t) :
    well_configured s ->
    Ctrl.cu_ctl s = CtlReduce ->
    Ctrl.cu_proto s = Ctrl.PLNone ->
    exists n,
      n <= Reducer.cycle_bound (Ctrl.cu_red s)
      /\ (forall k, k < n -> Ctrl.cu_ctl (iter step k s) = CtlReduce)
      /\ Ctrl.cu_ctl (iter step n s) = CtlApply.
  Proof.
    intros Hwc Hctl Hproto.
    (* Extract the CtlReduce preconditions from well_configured. *)
    unfold well_configured in Hwc.
    cbn in Hwc.
    rewrite Hctl in Hwc.
    cbn in Hwc.
    destruct Hwc as [Hbusy [Hdone0 [Hproc _]]].
    (* Reducer.progress: done becomes true within CB_R cycles. *)
    pose proof (Reducer.progress (Ctrl.cu_red s) Hbusy) as Hprog.
    destruct Hprog as [n0 [Hn0le Hn0]].
    (* P j = the reducer's done window at reducer step j. *)
    set (P := fun j : nat => Reducer.done (iter Reducer.step j (Ctrl.cu_red s))).
    assert (H0 : P 0 = false).
    { unfold P. cbn. exact Hdone0. }
    assert (Hpn0 : P n0 = true).
    { unfold P. exact Hn0. }
    (* P is monotone (done_sticky). *)
    assert (Hmono : forall k, P k = true -> P (S k) = true).
    { intros k Hpk.
      pose proof (Reducer.done_sticky (iter Reducer.step k (Ctrl.cu_red s)) Hpk) as Hst.
      unfold P.
      assert (Hiter : Reducer.done (iter Reducer.step (S k) (Ctrl.cu_red s))
                   = Reducer.done (Reducer.step (iter Reducer.step k (Ctrl.cu_red s)))).
      { rewrite (iter_S _ Reducer.step k (Ctrl.cu_red s)).
        rewrite (iter_comm _ Reducer.step k (Ctrl.cu_red s)).
        reflexivity. }
      rewrite Hiter.
      exact Hst. }
    pose proof (first_true P n0 Hmono H0 Hpn0) as Hfirst.
    destruct Hfirst as [m [Hm [Hpm Hj]]].
    (* m > 0: P m = true and P 0 = false. *)
    assert (Hmneq0 : m <> 0).
    { intro Hm0. subst m. rewrite H0 in Hpm. discriminate Hpm. }
    assert (Hmpos : 0 < m). { lia. }
    (* Stay: controller in CtlReduce for all steps <= m - 1. *)
    assert (Hdone_false : forall j, j <= m - 1 -> Reducer.done (iter Reducer.step j (Ctrl.cu_red s)) = false).
    { intros j Hjle.
      assert (Hjlt : j < m). { lia. }
      pose proof (Hj j Hjlt) as HjP.
      unfold P in HjP.
      exact HjP. }
    pose proof (reduce_stay_when_notdone s (m - 1) Hctl Hproto Hdone_false) as Hstay.
    assert (Hm1le : m - 1 <= m - 1). { lia. }
    pose proof (Hstay (m - 1) Hm1le) as Hstay_m1.
    destruct Hstay_m1 as [Hctl_m1 Hproto_m1].
    (* At step m - 1: the transition fires (P m = true). *)
    exists m.
    split.
    - (* m <= CB_R *)
      lia.
    - split.
      + (* forall k, k < m -> Ctrl.cu_ctl (iter step k s) = CtlReduce *)
        intros k Hk.
        assert (Hkle : k <= m - 1). { lia. }
        exact (proj1 (Hstay k Hkle)).
      + (* cu_ctl (iter step m s) = CtlApply *)
        assert (Hdrive : Ctrl.cu_ctl (Ctrl.cu_drive (iter step (m - 1) s)) = CtlReduce).
        { unfold Ctrl.cu_drive.
          rewrite Hctl_m1, Hproto_m1.
          cbn. reflexivity. }
        assert (Hdone_true : Ctrl.ctl_reduce_done (Ctrl.cu_drive (iter step (m - 1) s)) = true).
        { unfold Ctrl.ctl_reduce_done.
          assert (Hred_drive : Ctrl.cu_red (Ctrl.cu_drive (iter step (m - 1) s))
                             = Reducer.step (Ctrl.cu_red (iter step (m - 1) s))).
          { unfold Ctrl.cu_drive.
            rewrite Hctl_m1, Hproto_m1.
            cbn. reflexivity. }
          rewrite Hred_drive.
          pose proof (reduce_bridge s (m - 1) Hctl Hproto
                     (fun j Hj => proj1 (Hstay j Hj))) as Hbr.
          rewrite Hbr.
          assert (HstepS : Reducer.step (iter Reducer.step (m - 1) (Ctrl.cu_red s))
                        = iter Reducer.step m (Ctrl.cu_red s)).
          { assert (HmS : m = S (m - 1)). { lia. }
            assert (Hrhs : iter Reducer.step m (Ctrl.cu_red s)
                         = iter Reducer.step (S (m - 1)) (Ctrl.cu_red s)).
            { rewrite HmS at 1. reflexivity. }
            rewrite Hrhs.
            cbn.
            rewrite (iter_comm _ Reducer.step (m - 1) (Ctrl.cu_red s)).
            reflexivity. }
          rewrite HstepS.
          unfold P in Hpm.
          exact Hpm. }
        (* Normalize iter step m s to step (iter step (m-1) s) (m = S (m-1)). *)
        assert (HmS2 : m = S (m - 1)). { lia. }
        rewrite HmS2 at 1.
        rewrite (iter_S _ step (m - 1) s).
        rewrite (iter_comm _ step (m - 1) s).
        rewrite (step_ctl (iter step (m - 1) s)).
        unfold Ctrl.ctl_next_phase.
        rewrite Hdrive.
        cbn.
        rewrite Hdone_true.
        cbn.
        reflexivity.
  Qed.

  (** [step_preserves_alloc_proc_in_reduce]: one [step] in [CtlReduce] preserves
      both [cu_alloc] and [cu_proc] (neither the allocator nor the processor is
      driven; only the reducer is stepped). Holds regardless of whether the
      phase transitions to [CtlApply]. *)
  Lemma step_preserves_alloc_proc_in_reduce (s : t) :
    Ctrl.cu_ctl s = CtlReduce ->
    Ctrl.cu_alloc (step s) = Ctrl.cu_alloc s /\
    Ctrl.cu_proc (step s) = Ctrl.cu_proc s.
  Proof.
    intro Hctl.
    unfold step. unfold Ctrl.cu_step.
    (* cu_ctl (cu_drive s) = CtlReduce (by cu_drive_preserves_ctl + Hctl). *)
    assert (Hctl_drive : Ctrl.cu_ctl (Ctrl.cu_drive s) = CtlReduce).
    { rewrite <- Hctl. exact (cu_drive_preserves_ctl s). }
    (* cu_alloc (cu_drive s) = cu_alloc s (cu_drive preserves cu_alloc in CtlReduce). *)
    assert (Halloc_drive : Ctrl.cu_alloc (Ctrl.cu_drive s) = Ctrl.cu_alloc s).
    { unfold Ctrl.cu_drive.
      destruct (Ctrl.cu_proto s) eqn:Hpr.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity. }
    (* cu_proc (cu_drive s) = cu_proc s (cu_drive preserves cu_proc in CtlReduce). *)
    assert (Hproc_drive : Ctrl.cu_proc (Ctrl.cu_drive s) = Ctrl.cu_proc s).
    { unfold Ctrl.cu_drive.
      destruct (Ctrl.cu_proto s) eqn:Hpr.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity. }
    (* Expand the let-binding. *)
    simpl.
    (* Now the match is on cu_ctl (cu_drive s). *)
    (* Rewrite it to CtlReduce using Hctl_drive. *)
    rewrite Hctl_drive.
    cbn.
    (* CtlReduce branch: if ctl_reduce_done then ... else st'. *)
    (* In both sub-cases, cu_alloc and cu_proc are those of (cu_drive s). *)
    destruct (Ctrl.ctl_reduce_done (Ctrl.cu_drive s)) eqn:Hd.
    + cbn. split.
      - rewrite <- Halloc_drive. reflexivity.
      - rewrite <- Hproc_drive. reflexivity.
    + cbn. split.
      - rewrite <- Halloc_drive. reflexivity.
      - rewrite <- Hproc_drive. reflexivity.
  Qed.

  (** [reduce_alloc_proc_invariant_lt]: [cu_alloc] and [cu_proc] are preserved
      by [iter step n] when the controller is [CtlReduce] for all k < n (strict).
      This is the variant needed when the phase transitions at step n
      (e.g. CtlReduce -> CtlApply). *)
  Lemma reduce_alloc_proc_invariant_lt (s : t) (n : nat) :
    Ctrl.cu_ctl s = CtlReduce ->
    (forall k, k < n -> Ctrl.cu_ctl (iter step k s) = CtlReduce) ->
    Ctrl.cu_alloc (iter step n s) = Ctrl.cu_alloc s /\
    Ctrl.cu_proc (iter step n s) = Ctrl.cu_proc s.
  Proof.
    intros Hctl Hstay.
    induction n as [| n' IH].
    - cbn. split; reflexivity.
    - (* n = S n'. *)
      assert (Hstay' : forall k, k < n' ->
        Ctrl.cu_ctl (iter step k s) = CtlReduce).
      { intros k Hk.
        apply Hstay. lia. }
      pose proof (IH Hstay') as Halloc_proc'.
      destruct Halloc_proc' as [Halloc' Hproc'].
      (* Halloc' : cu_alloc (iter step n' s) = cu_alloc s. *)
      (* Hproc' : cu_proc (iter step n' s) = cu_proc s. *)
      assert (Hctl_n' : Ctrl.cu_ctl (iter step n' s) = CtlReduce).
      { apply Hstay. lia. }
      pose proof (step_preserves_alloc_proc_in_reduce (iter step n' s) Hctl_n') as Hone.
      destruct Hone as [Halloc_one Hproc_one].
      (* Halloc_one : cu_alloc (step (iter step n' s)) = cu_alloc (iter step n' s). *)
      (* Hproc_one : cu_proc (step (iter step n' s)) = cu_proc (iter step n' s). *)
      (* iter step (S n') s = step (iter step n' s) by iter_S + iter_comm. *)
      assert (Hiter_S : iter step (S n') s = step (iter step n' s)).
      { rewrite (iter_S _ step n' s).
        rewrite (iter_comm _ step n' s).
        reflexivity. }
      split.
      + rewrite Hiter_S. rewrite Halloc_one. exact Halloc'.
      + rewrite Hiter_S. rewrite Hproc_one. exact Hproc'.
  Qed.

  (** [reduce_exit_proto_none]: at the **CtlApply entry** reached from a
      [CtlReduce] state (the machine stays in [CtlReduce] for steps [0..n-1]
      and transitions at step [n]), the protocol-local state is [PLNone]. The
      [CtlReduce -> CtlApply] transition of [cu_step] initializes the protocol
      to [PLNone] (see [step_reduce_eval]). *)
  Lemma reduce_exit_proto_none (s : t) (n : nat) :
    Ctrl.cu_ctl s = CtlReduce ->
    Ctrl.cu_proto s = Ctrl.PLNone ->
    (forall k, k < n -> Ctrl.cu_ctl (iter step k s) = CtlReduce) ->
    Ctrl.cu_ctl (iter step n s) = CtlApply ->
    Ctrl.cu_proto (iter step n s) = Ctrl.PLNone.
  Proof.
    intros Hctl Hproto Hstay Hctl_n.
    induction n as [| n' IH].
    - (* n = 0: Ctrl.cu_ctl (iter step 0 s) = CtlApply and Ctrl.cu_ctl s = CtlReduce. Contradiction. *)
      cbn in Hctl_n.
      rewrite Hctl in Hctl_n.
      discriminate Hctl_n.
    - (* n = S n'. *)
      (* iter step (S n') s = step (iter step n' s). *)
      assert (Hiter_S : iter step (S n') s = step (iter step n' s)).
      { rewrite (iter_S _ step n' s).
        rewrite (iter_comm _ step n' s).
        reflexivity. }
      rewrite Hiter_S.
      rewrite Hiter_S in Hctl_n.
      (* Goal: Ctrl.cu_proto (step (iter step n' s)) = Ctrl.PLNone. *)
      (* Hctl_n : Ctrl.cu_ctl (step (iter step n' s)) = CtlApply. *)
      (* The previous state is in CtlReduce (stay fact). *)
      assert (Hctl_n' : Ctrl.cu_ctl (iter step n' s) = CtlReduce).
      { apply Hstay. lia. }
      (* cu_drive keeps the phase. *)
      assert (Hctl_drive : Ctrl.cu_ctl (Ctrl.cu_drive (iter step n' s)) = CtlReduce).
      { rewrite <- Hctl_n'. exact (cu_drive_preserves_ctl (iter step n' s)). }
      (* step_reduce_eval: the step is the CtlReduce branch of cu_step. *)
      assert (Hstep_eq : step (iter step n' s) =
        if Ctrl.ctl_reduce_done (Ctrl.cu_drive (iter step n' s))
        then Ctrl.mkCuState CtlApply Ctrl.PLNone
             (Ctrl.cu_alloc (Ctrl.cu_drive (iter step n' s)))
             (Ctrl.cu_stor (Ctrl.cu_drive (iter step n' s)))
             (Ctrl.cu_load (Ctrl.cu_drive (iter step n' s)))
             (Ctrl.cu_red (Ctrl.cu_drive (iter step n' s)))
             (Ctrl.cu_proc (Ctrl.cu_drive (iter step n' s)))
             (Ctrl.cu_mem (Ctrl.cu_drive (iter step n' s)))
        else Ctrl.cu_drive (iter step n' s)).
      { exact (step_reduce_eval (iter step n' s) Hctl_drive). }
      rewrite Hstep_eq.
      rewrite Hstep_eq in Hctl_n.
      (* Goal: Ctrl.cu_proto (if ctl_reduce_done ... then mkCuState CtlApply PLNone ... else cu_drive ...) = PLNone. *)
      (* Hctl_n : Ctrl.cu_ctl (if ctl_reduce_done ... then mkCuState CtlApply PLNone ... else cu_drive ...) = CtlApply. *)
      destruct (Ctrl.ctl_reduce_done (Ctrl.cu_drive (iter step n' s))) eqn:Hd.
      + (* Transition fired: the new state is mkCuState CtlApply PLNone ... *)
        cbn. reflexivity.
      + (* No transition: the new state is cu_drive (iter step n' s) (in CtlReduce). Contradiction. *)
        cbn in Hctl_n.
        rewrite Hctl_drive in Hctl_n.
        discriminate Hctl_n.
  Qed.

  (** [unit_progress_CtlReduce]: from a [well_configured] state in [CtlReduce]
      with a reducible pair, the machine reaches [CtlIdle] (one completed
      reduction) within [global_cycle_bound s] cycles. Chains
      [reduce_progress_stay] (to [CtlApply]) + [apply_to_free1] (to [CtlFree1])
      + [free1_progress] (to [CtlFree2]) + [free2_progress] (to [CtlSave]) +
      [save_progress] (to [CtlIdle]). The allocator and processor are undriven
      throughout [CtlReduce] and [CtlApply], so their quiescence facts (PA / PF
      in-flight windows, processor [done]) carry through unchanged to the
      [CtlFree1] entry, where [well_configured] is re-established. *)
  (** [reduce_suffix_tight]: from a [well_configured] [CtlReduce] entry, the
      machine completes a reduction within the **tight** reduce-suffix bound
      [CBr + CBa + 2*X + 7] where [CBr] / [CBa] are the reducer / processor cycle
      bounds and [X] is the free-port cycle bound two allocs ahead of the entry
      allocator. This is the tight analogue of [unit_progress_CtlReduce] (whose
      conclusion is the loose [global_cycle_bound s]); it is the reusable suffix
      needed by the early-phase lemmas (CtlAlloc2 / CtlAlloc1 / CtlPrepare /
      CtlGet) to sum a tight alloc-prefix bound with the reduce-suffix bound. *)
  Lemma reduce_suffix_tight (s : t) :
    well_configured s ->
    has_reducible_pair s ->
    Ctrl.cu_ctl s = CtlReduce ->
    exists n, n <= (Reducer.cycle_bound (Ctrl.cu_red s)
                   + Processor.cycle_bound (Ctrl.cu_proc s)
                   + 2 * Ctrl.PF.Rp.cycle_bound
                       (fst (Alloc.alloc (fst (Alloc.alloc (Ctrl.cu_alloc s) 1)) 1))
                       (Some (0, 0))
                   + 7) /\
              completed_reduction s (iter step n s).
  Proof.
    intros Hwc Hred Hctl.
    (* Keep a copy of Hwc for reduce_progress_stay. *)
    assert (Hwc_orig : well_configured s).
    { exact Hwc. }
    (* Extract the conjuncts from well_configured (CtlReduce case: 7 conjuncts). *)
    unfold well_configured in Hwc.
    rewrite Hctl in Hwc.
    cbn in Hwc.
    destruct Hwc as [Hbusy [Hdone0 [Hproc [Hpf [Hpf2 [Hproto Hpa]]]]]].
    (* reduce_progress_stay: CtlReduce -> CtlApply (with bound + stay). *)
    pose proof (reduce_progress_stay s Hwc_orig Hctl Hproto) as Hr.
    destruct Hr as [n1 Hrest_r].
    destruct Hrest_r as [Hn1 Hrest_r2].
    destruct Hrest_r2 as [Hstay Hctl1].
    (* s1 = iter step n1 s is the CtlApply entry. *)
    set (s1 := iter step n1 s).
    assert (Hctl_s1 : Ctrl.cu_ctl s1 = CtlApply).
    { exact Hctl1. }
    (* Carry-through facts at the CtlApply entry. *)
    (* Proto: PLNone at the CtlApply entry. *)
    assert (Hproto_s1 : Ctrl.cu_proto s1 = Ctrl.PLNone).
    { exact (reduce_exit_proto_none s n1 Hctl Hproto Hstay Hctl1). }
    (* Alloc + Proc: preserved during CtlReduce. *)
    pose proof (reduce_alloc_proc_invariant_lt s n1 Hctl Hstay) as Halloc_proc.
    destruct Halloc_proc as [Halloc_s1 Hproc_s1].
    (* Processor.done at the CtlApply entry. *)
    assert (Hproc_done_s1 : Processor.done (Ctrl.cu_proc s1) = false).
    { change (Processor.done (Ctrl.cu_proc (iter step n1 s)) = false).
      rewrite Hproc_s1. exact Hproc. }
    (* apply_to_free1: CtlApply -> CtlFree1 (with bound + stay + proto transition). *)
    pose proof (apply_to_free1 s1 Hctl_s1 Hproto_s1 Hproc_done_s1) as Hatf.
    destruct Hatf as [n2 Hrest_atf].
    destruct Hrest_atf as [Hn2pos Hrest_atf2].
    destruct Hrest_atf2 as [Hn2 Hrest_atf3].
    destruct Hrest_atf3 as [Hstay2 Hrest_atf4].
    destruct Hrest_atf4 as [Hctl2 Hproto_atf].
    (* s2 = iter step n2 s1 is the CtlFree1 entry. *)
    set (s2 := iter step n2 s1).
    assert (Hctl_s2 : Ctrl.cu_ctl s2 = CtlFree1).
    { exact Hctl2. }
    (* The allocator is not driven during CtlApply (cu_drive only steps the processor). *)
    assert (Halloc_unchanged : Ctrl.cu_alloc s2 = Ctrl.cu_alloc s1).
    { exact (apply_alloc_invariant_lt s1 n2 Hctl_s1 Hstay2). }
    (* cu_alloc s1 = cu_alloc s (the allocator is not driven during CtlReduce). *)
    assert (Halloc_s1_eq : Ctrl.cu_alloc s1 = Ctrl.cu_alloc s).
    { exact Halloc_s1. }
    (* Carry-through: well_configured s2 (at the CtlFree1 entry). *)
    assert (Hwc_s2 : well_configured s2).
    {
      unfold well_configured.
      rewrite Hctl_s2.
      simpl.
      repeat split.
      - (* PA.Rp.in_flight (cu_alloc s2) = false. *)
        rewrite Halloc_unchanged.
        rewrite Halloc_s1_eq.
        exact Hpa.
      - (* PF.Rp.in_flight (cu_alloc s2) = false. *)
        rewrite Halloc_unchanged.
        rewrite Halloc_s1_eq.
        exact Hpf.
      - (* PF.Rp.in_flight (PF.Rp.step (cu_alloc s2) None) = false. *)
        rewrite Halloc_unchanged.
        rewrite Halloc_s1_eq.
        exact Hpf2.
      - (* cu_proto s2 = PLFree (init_free_proto s2). *)
        exact Hproto_atf.
    }
    (* Keep a copy of Hwc_s2 for free1_progress. *)
    assert (Hwc_s2_orig : well_configured s2).
    { exact Hwc_s2. }
    (* Extract the CtlFree1 conjuncts (proto = PLFree (init_free_proto s2)). *)
    unfold well_configured in Hwc_s2.
    rewrite Hctl_s2 in Hwc_s2.
    cbn in Hwc_s2.
    destruct Hwc_s2 as [Hpa2 [Hpf2_2 [Hpf2_2_2 Hproto2]]].
    (* free1_progress: CtlFree1 -> CtlFree2. *)
    pose proof (free1_progress s2 Hwc_s2_orig Hctl_s2 Hproto2) as Hf1.
    destruct Hf1 as [n3 Hrest1].
    destruct Hrest1 as [Hn3 Hrest2].
    destruct Hrest2 as [Hctl3 Hrest3].
    destruct Hrest3 as [Hn3pos Hs3_proto].
    destruct Hs3_proto as [frst0' Hrest4].
    destruct Hrest4 as [t Hrest5].
    destruct Hrest5 as [Hproto3 Hrest6].
    destruct Hrest6 as [Haux3 Hrest7].
    destruct Hrest7 as [Hphase3 Hrest8].
    destruct Hrest8 as [Hfrst0_eq Hfirst_pend2].
    (* s3 = iter step n3 s2 is the CtlFree2 entry. *)
    set (s3 := iter step n3 s2).
    assert (Hctl_s3 : Ctrl.cu_ctl s3 = CtlFree2).
    { exact Hctl3. }
    (* Machine-level stay: the machine stays in CtlFree1 for every step k < n3. *)
    assert (Hstay_s2 : forall k, k < n3 -> Ctrl.cu_ctl (iter step k s2) = CtlFree1).
    {
      assert (Haux_false : forall j, j <= n3 - 1 ->
                 pf_is_pending2 (fst (free_traj (Ctrl.init_free_proto s2) (Ctrl.cu_alloc s2) j)) = false).
      { intros j Hjle.
        assert (Hjlt : j < n3). { lia. }
        exact (Hfirst_pend2 j Hjlt). }
      pose proof (free1_stay_when_pending s2 (Ctrl.init_free_proto s2) (n3 - 1)
                 Hctl_s2 Hproto2 Haux_false) as Hstay_le.
      intros k Hk.
      assert (Hkle : k <= n3 - 1). { lia. }
      exact (Hstay_le k Hkle).
    }
    (* cu_alloc s3 = snd (free_traj (init_free_proto s2) (cu_alloc s2) n3). *)
    assert (Halloc_s3_traj :
      Ctrl.cu_alloc s3 = snd (free_traj (Ctrl.init_free_proto s2) (Ctrl.cu_alloc s2) n3)).
    {
      pose proof (free1_exit_alloc_eq_traj s2 (Ctrl.init_free_proto s2) n3
                 Hctl_s2 Hproto2 Hstay_s2 Hn3pos) as Hexit.
      exact Hexit.
    }
    (* Request-held: the free request (free_target s2) is held along the trajectory. *)
    pose proof (req_held_along_free_traj s2 n3 Hfirst_pend2) as Hreq_held.
    (* in_flight_free (cu_alloc s3) = false: the free port is quiescent at the CtlFree2 entry. *)
    assert (Hinflight_s3 : Alloc.in_flight_free (Ctrl.cu_alloc s3) = false).
    {
      rewrite Halloc_s3_traj.
      set (frst0_s2 := Ctrl.init_free_proto s2).
      set (A0_s2 := Ctrl.cu_alloc s2).
      change (Alloc.in_flight_free (snd (free_traj (Ctrl.init_free_proto s2) (Ctrl.cu_alloc s2) n3)))
        with (Alloc.in_flight_free (snd (free_traj frst0_s2 A0_s2 n3))).
      (* phase@0 = CheckReady (init_free_proto enters at CheckReady). *)
      assert (Hph0 : fst (fst frst0_s2) = Ctrl.PF.CheckReady).
      { change (frst0_s2) with (Ctrl.init_free_proto s2).
        cbn.
        reflexivity. }
      (* phase@n3 = CheckReady (the CtlFree2 entry phase, via Hfrst0_eq + Hphase3). *)
      assert (Hph_n3 : fst (fst (fst (free_traj frst0_s2 A0_s2 n3))) = Ctrl.PF.CheckReady).
      { change (fst (fst (fst (free_traj frst0_s2 A0_s2 n3))))
          with (fst (fst (fst (free_traj (Ctrl.init_free_proto s2) (Ctrl.cu_alloc s2) n3)))).
        rewrite <- Hfrst0_eq.
        exact Hphase3. }
      pose proof (free_traj_phase_inflight (Ctrl.free_target s2) frst0_s2 A0_s2 n3
                 Hph0 Hpa2 Hpf2_2 Hreq_held) as Hip.
      destruct Hip as [_ Hfree_end].
      rewrite Hph_n3 in Hfree_end.
      cbn in Hfree_end.
      exact Hfree_end.
    }
    (* Carry-through: well_configured s3 (at the CtlFree2 entry). *)
    assert (Hwc_s3 : well_configured s3).
    {
      unfold well_configured.
      rewrite Hctl_s3.
      simpl.
      repeat split.
      - (* PF.Rp.in_flight (cu_alloc s3) = false. *)
        change (Ctrl.PF.Rp.in_flight (Ctrl.cu_alloc s3)) with (Alloc.in_flight_free (Ctrl.cu_alloc s3)).
        exact Hinflight_s3.
      - (* PF.Rp.in_flight (PF.Rp.step (cu_alloc s3) None) = false. *)
        change (Ctrl.PF.Rp.in_flight (Ctrl.PF.Rp.step (Ctrl.cu_alloc s3) None))
          with (Alloc.in_flight_free (Alloc.step (Ctrl.cu_alloc s3) None None)).
        exact (Alloc.idle_free_preserves_quiescence (Ctrl.cu_alloc s3) None Hinflight_s3).
      - (* exists conjunct. *)
        exists frst0'.
        exists t.
        change (Ctrl.cu_proto s3) with (Ctrl.cu_proto (iter step n3 s2)).
        assert (Hc1 : Ctrl.cu_proto (iter step n3 s2) = Ctrl.PLFree frst0').
        { exact Hproto3. }
        assert (Hc2 : pf_aux frst0' = FreePending2 t).
        { exact Haux3. }
        assert (Hc3 : fst (fst frst0') = Ctrl.PF.CheckReady).
        { exact Hphase3. }
        exact (conj Hc1 (conj Hc2 Hc3)).
    }
    (* free2_progress: CtlFree2 -> CtlSave. *)
    pose proof (free2_progress s3 frst0' t Hwc_s3 Hctl_s3 Hproto3 Haux3 Hphase3) as Hf2.
    destruct Hf2 as [n4 [Hn4 Hctl4]].
    (* save_progress: CtlSave -> CtlIdle. *)
    set (s4 := iter step n4 s3).
    assert (Hctl_s4 : Ctrl.cu_ctl s4 = CtlSave).
    { exact Hctl4. }
    assert (Hsave : Ctrl.cu_ctl (step s4) = CtlIdle).
    { exact (save_progress s4 Hctl_s4). }
    (* n = n1 + n2 + n3 + n4 + 1. *)
    exists (n1 + n2 + n3 + n4 + 1).
    split.
    - (* n1 + n2 + n3 + n4 + 1 <= global_cycle_bound s. *)
      cbn.
      set (A0 := Ctrl.cu_alloc s).
      set (A1 := fst (Alloc.alloc A0 1)).
      set (A2 := fst (Alloc.alloc A1 1)).
      set (CBg := Ctrl.PG.Rp.cycle_bound (Ctrl.PG.Rp.step (Ctrl.cu_stor s) None) (Some tt)).
      set (CBp := Loader.cycle_bound (Ctrl.cu_load s)).
      set (CBA1 := Ctrl.PA.Rp.cycle_bound (Ctrl.PA.Rp.step A0 None) (Some 1)).
      set (CBA2 := Ctrl.PA.Rp.cycle_bound A1 (Some 1)).
      set (CBr := Reducer.cycle_bound (Ctrl.cu_red s)).
      set (CBa := Processor.cycle_bound (Ctrl.cu_proc s)).
      set (X := Ctrl.PF.Rp.cycle_bound A2 (Some (0, 0))).
      (* T0: free1 bound (at CtlFree1 entry) chains to X. *)
      set (T0 := Ctrl.PF.Rp.cycle_bound (Ctrl.PF.Rp.step (Ctrl.cu_alloc s2) None) (Some (0, 0))).
      assert (Hstep_mono0 :
        Ctrl.PF.Rp.cycle_bound (Ctrl.PF.Rp.step (Ctrl.cu_alloc s2) None) (Some (0, 0))
        <= Ctrl.PF.Rp.cycle_bound (Ctrl.cu_alloc s2) (Some (0, 0))).
      { exact (Alloc.cycle_bound_step_mono (Ctrl.cu_alloc s2) None None None (Some (0, 0))). }
      (* cu_alloc s2 = A0 (the allocator is not driven during CtlReduce/CtlApply). *)
      assert (Halloc_s2_A0 : Ctrl.cu_alloc s2 = A0).
      { rewrite Halloc_unchanged. rewrite Halloc_s1_eq. reflexivity. }
      rewrite Halloc_s2_A0 in Hstep_mono0.
      (* cycle_bound A0 <= cycle_bound A1 <= cycle_bound A2 = X. *)
      assert (Halloc_mono0a :
        Ctrl.PF.Rp.cycle_bound A0 (Some (0, 0))
        <= Ctrl.PF.Rp.cycle_bound A1 (Some (0, 0))).
      { exact (Alloc.cycle_bound_alloc_free_mono A0 1 (0, 0)). }
      assert (Halloc_mono0b :
        Ctrl.PF.Rp.cycle_bound A1 (Some (0, 0))
        <= Ctrl.PF.Rp.cycle_bound A2 (Some (0, 0))).
      { exact (Alloc.cycle_bound_alloc_free_mono A1 1 (0, 0)). }
      assert (HT0 : T0 <= X).
      { unfold T0.
        rewrite Halloc_s2_A0.
        apply Nat.le_trans with (Ctrl.PF.Rp.cycle_bound A0 (Some (0, 0))).
        exact Hstep_mono0.
        apply Nat.le_trans with (Ctrl.PF.Rp.cycle_bound A1 (Some (0, 0))).
        exact Halloc_mono0a.
        exact Halloc_mono0b. }
      (* T1: free2 bound (at CtlFree2 entry) chains to X. *)
      set (T1 := Ctrl.PF.Rp.cycle_bound (Ctrl.PF.Rp.step (Ctrl.cu_alloc s3) None) (Some (0, 0))).
      assert (Hstep_mono1 :
        Ctrl.PF.Rp.cycle_bound (Ctrl.PF.Rp.step (Ctrl.cu_alloc s3) None) (Some (0, 0))
        <= Ctrl.PF.Rp.cycle_bound (Ctrl.cu_alloc s3) (Some (0, 0))).
      { exact (Alloc.cycle_bound_step_mono (Ctrl.cu_alloc s3) None None None (Some (0, 0))). }
      (* cu_alloc s3 = snd (free_traj (init_free_proto s2) (cu_alloc s2) n3) (Halloc_s3_traj);
         the trajectory's cycle_bound decreases to cu_alloc s2, which equals A0. *)
      assert (Hcb_dec :
        Ctrl.PF.Rp.cycle_bound (snd (free_traj (Ctrl.init_free_proto s2) (Ctrl.cu_alloc s2) n3)) (Some (0, 0))
        <= Ctrl.PF.Rp.cycle_bound (Ctrl.cu_alloc s2) (Some (0, 0))).
      { exact (free_traj_cb_decreasing (Ctrl.init_free_proto s2) (Ctrl.cu_alloc s2) n3 (Some (0, 0))). }
      assert (HT1 : T1 <= X).
      { unfold T1.
        apply Nat.le_trans with (Ctrl.PF.Rp.cycle_bound (Ctrl.cu_alloc s3) (Some (0, 0))).
        - exact Hstep_mono1.
        - rewrite Halloc_s3_traj.
          apply Nat.le_trans with (Ctrl.PF.Rp.cycle_bound (Ctrl.cu_alloc s2) (Some (0, 0))).
          + exact Hcb_dec.
          + rewrite Halloc_s2_A0.
            apply Nat.le_trans with (Ctrl.PF.Rp.cycle_bound A1 (Some (0, 0))).
            * exact (Alloc.cycle_bound_alloc_free_mono A0 1 (0, 0)).
            * exact (Alloc.cycle_bound_alloc_free_mono A1 1 (0, 0)). }
      (* Bridge Hn2 to CBa: cu_proc s1 = cu_proc s (processor undriven in CtlReduce). *)
      change (n2 <= Processor.cycle_bound (Ctrl.cu_proc (iter step n1 s))) in Hn2.
      rewrite Hproc_s1 in Hn2.
      (* n1 + n2 + n3 + n4 + 1 <= CBr + CBa + T0 + T1 + 7. *)
      assert (Hbound : n1 + n2 + n3 + n4 + 1 <= CBr + CBa + T0 + T1 + 7).
      { lia. }
      (* CBr + CBa + T0 + T1 + 7 <= CBr + CBa + 2*X + 7 (since T0 <= X, T1 <= X). *)
      apply Nat.le_trans with (CBr + CBa + T0 + T1 + 7).
      exact Hbound.
      lia.
    - (* completed_reduction s (iter step (n1 + n2 + n3 + n4 + 1) s). *)
      unfold completed_reduction.
      (* iter step (n1 + n2 + n3 + n4 + 1) s = step (iter step (n1 + n2 + n3 + n4) s). *)
      assert (Hiter : iter step (n1 + n2 + n3 + n4 + 1) s = step (iter step (n1 + n2 + n3 + n4) s)).
      { assert (Hadd : n1 + n2 + n3 + n4 + 1 = S (n1 + n2 + n3 + n4)).
        { lia. }
        rewrite Hadd.
        rewrite (iter_S _ step (n1 + n2 + n3 + n4) s).
        rewrite (iter_comm _ step (n1 + n2 + n3 + n4) s).
        reflexivity. }
      split.
      + (* cu_ctl (iter step (n1 + n2 + n3 + n4 + 1) s) = CtlIdle. *)
        rewrite Hiter.
        (* iter step (n1 + n2 + n3 + n4) s = iter step n4 (iter step (n1 + n2 + n3) s) = iter step n4 s3 = s4. *)
        assert (Hiter2 : iter step (n1 + n2 + n3 + n4) s = s4).
        { assert (iter_add : forall (A : Type) (f : A -> A) (m n' : nat) (a : A),
            iter f (m + n') a = iter f n' (iter f m a)).
          { intros A f m n' a.
            revert a. induction m; intros a; cbn; auto. }
          rewrite (iter_add _ step (n1 + n2 + n3) n4 s).
          rewrite (iter_add _ step (n1 + n2) n3 s).
          rewrite (iter_add _ step n1 n2 s).
          change (iter step n4 (iter step n3 (iter step n2 (iter step n1 s)))) with (iter step n4 s3).
          change (iter step n4 s3) with s4.
          reflexivity. }
        rewrite Hiter2.
        exact Hsave.
      + (* s <> iter step (n1 + n2 + n3 + n4 + 1) s. *)
        intro Heq.
        assert (Hctl_eq : Ctrl.cu_ctl s = Ctrl.cu_ctl (iter step (n1 + n2 + n3 + n4 + 1) s)).
        { f_equal. exact Heq. }
        rewrite Hctl in Hctl_eq.
        rewrite Hiter in Hctl_eq.
        assert (Hiter2 : iter step (n1 + n2 + n3 + n4) s = s4).
        { assert (iter_add : forall (A : Type) (f : A -> A) (m n' : nat) (a : A),
            iter f (m + n') a = iter f n' (iter f m a)).
          { intros A f m n' a.
            revert a. induction m; intros a; cbn; auto. }
          rewrite (iter_add _ step (n1 + n2 + n3) n4 s).
          rewrite (iter_add _ step (n1 + n2) n3 s).
          rewrite (iter_add _ step n1 n2 s).
          change (iter step n4 (iter step n3 (iter step n2 (iter step n1 s)))) with (iter step n4 s3).
          change (iter step n4 s3) with s4.
          reflexivity. }
        rewrite Hiter2 in Hctl_eq.
        rewrite Hsave in Hctl_eq.
        discriminate Hctl_eq.
  Qed.

  Lemma unit_progress_CtlReduce (s : t) :
    well_configured s ->
    has_reducible_pair s ->
    Ctrl.cu_ctl s = CtlReduce ->
    exists n, n <= global_cycle_bound s /\
              completed_reduction s (iter step n s).
  Proof.
    intros Hwc Hred Hctl.
    (* Keep a copy of Hwc for reduce_progress_stay. *)
    assert (Hwc_orig : well_configured s).
    { exact Hwc. }
    (* Extract the conjuncts from well_configured (CtlReduce case: 7 conjuncts). *)
    unfold well_configured in Hwc.
    rewrite Hctl in Hwc.
    cbn in Hwc.
    destruct Hwc as [Hbusy [Hdone0 [Hproc [Hpf [Hpf2 [Hproto Hpa]]]]]].
    (* reduce_progress_stay: CtlReduce -> CtlApply (with bound + stay). *)
    pose proof (reduce_progress_stay s Hwc_orig Hctl Hproto) as Hr.
    destruct Hr as [n1 Hrest_r].
    destruct Hrest_r as [Hn1 Hrest_r2].
    destruct Hrest_r2 as [Hstay Hctl1].
    (* s1 = iter step n1 s is the CtlApply entry. *)
    set (s1 := iter step n1 s).
    assert (Hctl_s1 : Ctrl.cu_ctl s1 = CtlApply).
    { exact Hctl1. }
    (* Carry-through facts at the CtlApply entry. *)
    (* Proto: PLNone at the CtlApply entry. *)
    assert (Hproto_s1 : Ctrl.cu_proto s1 = Ctrl.PLNone).
    { exact (reduce_exit_proto_none s n1 Hctl Hproto Hstay Hctl1). }
    (* Alloc + Proc: preserved during CtlReduce. *)
    pose proof (reduce_alloc_proc_invariant_lt s n1 Hctl Hstay) as Halloc_proc.
    destruct Halloc_proc as [Halloc_s1 Hproc_s1].
    (* Processor.done at the CtlApply entry. *)
    assert (Hproc_done_s1 : Processor.done (Ctrl.cu_proc s1) = false).
    { change (Processor.done (Ctrl.cu_proc (iter step n1 s)) = false).
      rewrite Hproc_s1. exact Hproc. }
    (* apply_to_free1: CtlApply -> CtlFree1 (with bound + stay + proto transition). *)
    pose proof (apply_to_free1 s1 Hctl_s1 Hproto_s1 Hproc_done_s1) as Hatf.
    destruct Hatf as [n2 Hrest_atf].
    destruct Hrest_atf as [Hn2pos Hrest_atf2].
    destruct Hrest_atf2 as [Hn2 Hrest_atf3].
    destruct Hrest_atf3 as [Hstay2 Hrest_atf4].
    destruct Hrest_atf4 as [Hctl2 Hproto_atf].
    (* s2 = iter step n2 s1 is the CtlFree1 entry. *)
    set (s2 := iter step n2 s1).
    assert (Hctl_s2 : Ctrl.cu_ctl s2 = CtlFree1).
    { exact Hctl2. }
    (* The allocator is not driven during CtlApply (cu_drive only steps the processor). *)
    assert (Halloc_unchanged : Ctrl.cu_alloc s2 = Ctrl.cu_alloc s1).
    { exact (apply_alloc_invariant_lt s1 n2 Hctl_s1 Hstay2). }
    (* cu_alloc s1 = cu_alloc s (the allocator is not driven during CtlReduce). *)
    assert (Halloc_s1_eq : Ctrl.cu_alloc s1 = Ctrl.cu_alloc s).
    { exact Halloc_s1. }
    (* Carry-through: well_configured s2 (at the CtlFree1 entry). *)
    assert (Hwc_s2 : well_configured s2).
    {
      unfold well_configured.
      rewrite Hctl_s2.
      simpl.
      repeat split.
      - (* PA.Rp.in_flight (cu_alloc s2) = false. *)
        rewrite Halloc_unchanged.
        rewrite Halloc_s1_eq.
        exact Hpa.
      - (* PF.Rp.in_flight (cu_alloc s2) = false. *)
        rewrite Halloc_unchanged.
        rewrite Halloc_s1_eq.
        exact Hpf.
      - (* PF.Rp.in_flight (PF.Rp.step (cu_alloc s2) None) = false. *)
        rewrite Halloc_unchanged.
        rewrite Halloc_s1_eq.
        exact Hpf2.
      - (* cu_proto s2 = PLFree (init_free_proto s2). *)
        exact Hproto_atf.
    }
    (* Keep a copy of Hwc_s2 for free1_progress. *)
    assert (Hwc_s2_orig : well_configured s2).
    { exact Hwc_s2. }
    (* Extract the CtlFree1 conjuncts (proto = PLFree (init_free_proto s2)). *)
    unfold well_configured in Hwc_s2.
    rewrite Hctl_s2 in Hwc_s2.
    cbn in Hwc_s2.
    destruct Hwc_s2 as [Hpa2 [Hpf2_2 [Hpf2_2_2 Hproto2]]].
    (* free1_progress: CtlFree1 -> CtlFree2. *)
    pose proof (free1_progress s2 Hwc_s2_orig Hctl_s2 Hproto2) as Hf1.
    destruct Hf1 as [n3 Hrest1].
    destruct Hrest1 as [Hn3 Hrest2].
    destruct Hrest2 as [Hctl3 Hrest3].
    destruct Hrest3 as [Hn3pos Hs3_proto].
    destruct Hs3_proto as [frst0' Hrest4].
    destruct Hrest4 as [t Hrest5].
    destruct Hrest5 as [Hproto3 Hrest6].
    destruct Hrest6 as [Haux3 Hrest7].
    destruct Hrest7 as [Hphase3 Hrest8].
    destruct Hrest8 as [Hfrst0_eq Hfirst_pend2].
    (* s3 = iter step n3 s2 is the CtlFree2 entry. *)
    set (s3 := iter step n3 s2).
    assert (Hctl_s3 : Ctrl.cu_ctl s3 = CtlFree2).
    { exact Hctl3. }
    (* Machine-level stay: the machine stays in CtlFree1 for every step k < n3. *)
    assert (Hstay_s2 : forall k, k < n3 -> Ctrl.cu_ctl (iter step k s2) = CtlFree1).
    {
      assert (Haux_false : forall j, j <= n3 - 1 ->
                 pf_is_pending2 (fst (free_traj (Ctrl.init_free_proto s2) (Ctrl.cu_alloc s2) j)) = false).
      { intros j Hjle.
        assert (Hjlt : j < n3). { lia. }
        exact (Hfirst_pend2 j Hjlt). }
      pose proof (free1_stay_when_pending s2 (Ctrl.init_free_proto s2) (n3 - 1)
                 Hctl_s2 Hproto2 Haux_false) as Hstay_le.
      intros k Hk.
      assert (Hkle : k <= n3 - 1). { lia. }
      exact (Hstay_le k Hkle).
    }
    (* cu_alloc s3 = snd (free_traj (init_free_proto s2) (cu_alloc s2) n3). *)
    assert (Halloc_s3_traj :
      Ctrl.cu_alloc s3 = snd (free_traj (Ctrl.init_free_proto s2) (Ctrl.cu_alloc s2) n3)).
    {
      pose proof (free1_exit_alloc_eq_traj s2 (Ctrl.init_free_proto s2) n3
                 Hctl_s2 Hproto2 Hstay_s2 Hn3pos) as Hexit.
      exact Hexit.
    }
    (* Request-held: the free request (free_target s2) is held along the trajectory. *)
    pose proof (req_held_along_free_traj s2 n3 Hfirst_pend2) as Hreq_held.
    (* in_flight_free (cu_alloc s3) = false: the free port is quiescent at the CtlFree2 entry. *)
    assert (Hinflight_s3 : Alloc.in_flight_free (Ctrl.cu_alloc s3) = false).
    {
      rewrite Halloc_s3_traj.
      set (frst0_s2 := Ctrl.init_free_proto s2).
      set (A0_s2 := Ctrl.cu_alloc s2).
      change (Alloc.in_flight_free (snd (free_traj (Ctrl.init_free_proto s2) (Ctrl.cu_alloc s2) n3)))
        with (Alloc.in_flight_free (snd (free_traj frst0_s2 A0_s2 n3))).
      (* phase@0 = CheckReady (init_free_proto enters at CheckReady). *)
      assert (Hph0 : fst (fst frst0_s2) = Ctrl.PF.CheckReady).
      { change (frst0_s2) with (Ctrl.init_free_proto s2).
        cbn.
        reflexivity. }
      (* phase@n3 = CheckReady (the CtlFree2 entry phase, via Hfrst0_eq + Hphase3). *)
      assert (Hph_n3 : fst (fst (fst (free_traj frst0_s2 A0_s2 n3))) = Ctrl.PF.CheckReady).
      { change (fst (fst (fst (free_traj frst0_s2 A0_s2 n3))))
          with (fst (fst (fst (free_traj (Ctrl.init_free_proto s2) (Ctrl.cu_alloc s2) n3)))).
        rewrite <- Hfrst0_eq.
        exact Hphase3. }
      pose proof (free_traj_phase_inflight (Ctrl.free_target s2) frst0_s2 A0_s2 n3
                 Hph0 Hpa2 Hpf2_2 Hreq_held) as Hip.
      destruct Hip as [_ Hfree_end].
      rewrite Hph_n3 in Hfree_end.
      cbn in Hfree_end.
      exact Hfree_end.
    }
    (* Carry-through: well_configured s3 (at the CtlFree2 entry). *)
    assert (Hwc_s3 : well_configured s3).
    {
      unfold well_configured.
      rewrite Hctl_s3.
      simpl.
      repeat split.
      - (* PF.Rp.in_flight (cu_alloc s3) = false. *)
        change (Ctrl.PF.Rp.in_flight (Ctrl.cu_alloc s3)) with (Alloc.in_flight_free (Ctrl.cu_alloc s3)).
        exact Hinflight_s3.
      - (* PF.Rp.in_flight (PF.Rp.step (cu_alloc s3) None) = false. *)
        change (Ctrl.PF.Rp.in_flight (Ctrl.PF.Rp.step (Ctrl.cu_alloc s3) None))
          with (Alloc.in_flight_free (Alloc.step (Ctrl.cu_alloc s3) None None)).
        exact (Alloc.idle_free_preserves_quiescence (Ctrl.cu_alloc s3) None Hinflight_s3).
      - (* exists conjunct. *)
        exists frst0'.
        exists t.
        change (Ctrl.cu_proto s3) with (Ctrl.cu_proto (iter step n3 s2)).
        assert (Hc1 : Ctrl.cu_proto (iter step n3 s2) = Ctrl.PLFree frst0').
        { exact Hproto3. }
        assert (Hc2 : pf_aux frst0' = FreePending2 t).
        { exact Haux3. }
        assert (Hc3 : fst (fst frst0') = Ctrl.PF.CheckReady).
        { exact Hphase3. }
        exact (conj Hc1 (conj Hc2 Hc3)).
    }
    (* free2_progress: CtlFree2 -> CtlSave. *)
    pose proof (free2_progress s3 frst0' t Hwc_s3 Hctl_s3 Hproto3 Haux3 Hphase3) as Hf2.
    destruct Hf2 as [n4 [Hn4 Hctl4]].
    (* save_progress: CtlSave -> CtlIdle. *)
    set (s4 := iter step n4 s3).
    assert (Hctl_s4 : Ctrl.cu_ctl s4 = CtlSave).
    { exact Hctl4. }
    assert (Hsave : Ctrl.cu_ctl (step s4) = CtlIdle).
    { exact (save_progress s4 Hctl_s4). }
    (* n = n1 + n2 + n3 + n4 + 1. *)
    exists (n1 + n2 + n3 + n4 + 1).
    split.
    - (* n1 + n2 + n3 + n4 + 1 <= global_cycle_bound s. *)
      unfold global_cycle_bound.
      cbn.
      set (A0 := Ctrl.cu_alloc s).
      set (A1 := fst (Alloc.alloc A0 1)).
      set (A2 := fst (Alloc.alloc A1 1)).
      set (CBg := Ctrl.PG.Rp.cycle_bound (Ctrl.PG.Rp.step (Ctrl.cu_stor s) None) (Some tt)).
      set (CBp := Loader.cycle_bound (Ctrl.cu_load s)).
      set (CBA1 := Ctrl.PA.Rp.cycle_bound (Ctrl.PA.Rp.step A0 None) (Some 1)).
      set (CBA2 := Ctrl.PA.Rp.cycle_bound A1 (Some 1)).
      set (CBr := Reducer.cycle_bound (Ctrl.cu_red s)).
      set (CBa := Processor.cycle_bound (Ctrl.cu_proc s)).
      set (X := Ctrl.PF.Rp.cycle_bound A2 (Some (0, 0))).
      (* T0: free1 bound (at CtlFree1 entry) chains to X. *)
      set (T0 := Ctrl.PF.Rp.cycle_bound (Ctrl.PF.Rp.step (Ctrl.cu_alloc s2) None) (Some (0, 0))).
      assert (Hstep_mono0 :
        Ctrl.PF.Rp.cycle_bound (Ctrl.PF.Rp.step (Ctrl.cu_alloc s2) None) (Some (0, 0))
        <= Ctrl.PF.Rp.cycle_bound (Ctrl.cu_alloc s2) (Some (0, 0))).
      { exact (Alloc.cycle_bound_step_mono (Ctrl.cu_alloc s2) None None None (Some (0, 0))). }
      (* cu_alloc s2 = A0 (the allocator is not driven during CtlReduce/CtlApply). *)
      assert (Halloc_s2_A0 : Ctrl.cu_alloc s2 = A0).
      { rewrite Halloc_unchanged. rewrite Halloc_s1_eq. reflexivity. }
      rewrite Halloc_s2_A0 in Hstep_mono0.
      (* cycle_bound A0 <= cycle_bound A1 <= cycle_bound A2 = X. *)
      assert (Halloc_mono0a :
        Ctrl.PF.Rp.cycle_bound A0 (Some (0, 0))
        <= Ctrl.PF.Rp.cycle_bound A1 (Some (0, 0))).
      { exact (Alloc.cycle_bound_alloc_free_mono A0 1 (0, 0)). }
      assert (Halloc_mono0b :
        Ctrl.PF.Rp.cycle_bound A1 (Some (0, 0))
        <= Ctrl.PF.Rp.cycle_bound A2 (Some (0, 0))).
      { exact (Alloc.cycle_bound_alloc_free_mono A1 1 (0, 0)). }
      assert (HT0 : T0 <= X).
      { unfold T0.
        rewrite Halloc_s2_A0.
        apply Nat.le_trans with (Ctrl.PF.Rp.cycle_bound A0 (Some (0, 0))).
        exact Hstep_mono0.
        apply Nat.le_trans with (Ctrl.PF.Rp.cycle_bound A1 (Some (0, 0))).
        exact Halloc_mono0a.
        exact Halloc_mono0b. }
      (* T1: free2 bound (at CtlFree2 entry) chains to X. *)
      set (T1 := Ctrl.PF.Rp.cycle_bound (Ctrl.PF.Rp.step (Ctrl.cu_alloc s3) None) (Some (0, 0))).
      assert (Hstep_mono1 :
        Ctrl.PF.Rp.cycle_bound (Ctrl.PF.Rp.step (Ctrl.cu_alloc s3) None) (Some (0, 0))
        <= Ctrl.PF.Rp.cycle_bound (Ctrl.cu_alloc s3) (Some (0, 0))).
      { exact (Alloc.cycle_bound_step_mono (Ctrl.cu_alloc s3) None None None (Some (0, 0))). }
      (* cu_alloc s3 = snd (free_traj (init_free_proto s2) (cu_alloc s2) n3) (Halloc_s3_traj);
         the trajectory's cycle_bound decreases to cu_alloc s2, which equals A0. *)
      assert (Hcb_dec :
        Ctrl.PF.Rp.cycle_bound (snd (free_traj (Ctrl.init_free_proto s2) (Ctrl.cu_alloc s2) n3)) (Some (0, 0))
        <= Ctrl.PF.Rp.cycle_bound (Ctrl.cu_alloc s2) (Some (0, 0))).
      { exact (free_traj_cb_decreasing (Ctrl.init_free_proto s2) (Ctrl.cu_alloc s2) n3 (Some (0, 0))). }
      assert (HT1 : T1 <= X).
      { unfold T1.
        apply Nat.le_trans with (Ctrl.PF.Rp.cycle_bound (Ctrl.cu_alloc s3) (Some (0, 0))).
        - exact Hstep_mono1.
        - rewrite Halloc_s3_traj.
          apply Nat.le_trans with (Ctrl.PF.Rp.cycle_bound (Ctrl.cu_alloc s2) (Some (0, 0))).
          + exact Hcb_dec.
          + rewrite Halloc_s2_A0.
            apply Nat.le_trans with (Ctrl.PF.Rp.cycle_bound A1 (Some (0, 0))).
            * exact (Alloc.cycle_bound_alloc_free_mono A0 1 (0, 0)).
            * exact (Alloc.cycle_bound_alloc_free_mono A1 1 (0, 0)). }
      (* Bridge Hn2 to CBa: cu_proc s1 = cu_proc s (processor undriven in CtlReduce). *)
      change (n2 <= Processor.cycle_bound (Ctrl.cu_proc (iter step n1 s))) in Hn2.
      rewrite Hproc_s1 in Hn2.
      (* n1 + n2 + n3 + n4 + 1 <= CBr + CBa + T0 + T1 + 7. *)
      assert (Hbound : n1 + n2 + n3 + n4 + 1 <= CBr + CBa + T0 + T1 + 7).
      { lia. }
      (* CBr + CBa + T0 + T1 + 7 <= 19 + CBg + CBp + CBA1 + CBA2 + CBr + CBa + X + X. *)
      apply Nat.le_trans with (CBr + CBa + T0 + T1 + 7).
      exact Hbound.
      apply Nat.le_trans with (CBr + CBa + X + X + 7).
      { lia. }
      lia.
    - (* completed_reduction s (iter step (n1 + n2 + n3 + n4 + 1) s). *)
      unfold completed_reduction.
      (* iter step (n1 + n2 + n3 + n4 + 1) s = step (iter step (n1 + n2 + n3 + n4) s). *)
      assert (Hiter : iter step (n1 + n2 + n3 + n4 + 1) s = step (iter step (n1 + n2 + n3 + n4) s)).
      { assert (Hadd : n1 + n2 + n3 + n4 + 1 = S (n1 + n2 + n3 + n4)).
        { lia. }
        rewrite Hadd.
        rewrite (iter_S _ step (n1 + n2 + n3 + n4) s).
        rewrite (iter_comm _ step (n1 + n2 + n3 + n4) s).
        reflexivity. }
      split.
      + (* cu_ctl (iter step (n1 + n2 + n3 + n4 + 1) s) = CtlIdle. *)
        rewrite Hiter.
        (* iter step (n1 + n2 + n3 + n4) s = iter step n4 (iter step (n1 + n2 + n3) s) = iter step n4 s3 = s4. *)
        assert (Hiter2 : iter step (n1 + n2 + n3 + n4) s = s4).
        { assert (iter_add : forall (A : Type) (f : A -> A) (m n' : nat) (a : A),
            iter f (m + n') a = iter f n' (iter f m a)).
          { intros A f m n' a.
            revert a. induction m; intros a; cbn; auto. }
          rewrite (iter_add _ step (n1 + n2 + n3) n4 s).
          rewrite (iter_add _ step (n1 + n2) n3 s).
          rewrite (iter_add _ step n1 n2 s).
          change (iter step n4 (iter step n3 (iter step n2 (iter step n1 s)))) with (iter step n4 s3).
          change (iter step n4 s3) with s4.
          reflexivity. }
        rewrite Hiter2.
        exact Hsave.
      + (* s <> iter step (n1 + n2 + n3 + n4 + 1) s. *)
        intro Heq.
        assert (Hctl_eq : Ctrl.cu_ctl s = Ctrl.cu_ctl (iter step (n1 + n2 + n3 + n4 + 1) s)).
        { f_equal. exact Heq. }
        rewrite Hctl in Hctl_eq.
        rewrite Hiter in Hctl_eq.
        assert (Hiter2 : iter step (n1 + n2 + n3 + n4) s = s4).
        { assert (iter_add : forall (A : Type) (f : A -> A) (m n' : nat) (a : A),
            iter f (m + n') a = iter f n' (iter f m a)).
          { intros A f m n' a.
            revert a. induction m; intros a; cbn; auto. }
          rewrite (iter_add _ step (n1 + n2 + n3) n4 s).
          rewrite (iter_add _ step (n1 + n2) n3 s).
          rewrite (iter_add _ step n1 n2 s).
          change (iter step n4 (iter step n3 (iter step n2 (iter step n1 s)))) with (iter step n4 s3).
          change (iter step n4 s3) with s4.
          reflexivity. }
        rewrite Hiter2 in Hctl_eq.
        rewrite Hsave in Hctl_eq.
        discriminate Hctl_eq.
  Qed.

  (** [step_preserves_red_proc_stor_in_alloc2]: in [CtlAlloc2], [step s] drives
      only the allocator (the alloc port); the reducer, processor and storage
      parts are carried unchanged. This is the [CtlAlloc2] analogue of
      [step_preserves_alloc_proc_in_reduce] (which preserves the parts the
      [CtlReduce] phase does *not* drive). *)
  Lemma step_preserves_red_proc_stor_in_alloc2 (s : t) :
    Ctrl.cu_ctl s = CtlAlloc2 ->
    Ctrl.cu_red (step s) = Ctrl.cu_red s /\
    Ctrl.cu_proc (step s) = Ctrl.cu_proc s /\
    Ctrl.cu_stor (step s) = Ctrl.cu_stor s.
  Proof.
    intro Hctl.
    unfold step. unfold Ctrl.cu_step.
    (* cu_ctl (cu_drive s) = CtlAlloc2 (by cu_drive_preserves_ctl + Hctl). *)
    assert (Hctl_drive : Ctrl.cu_ctl (Ctrl.cu_drive s) = CtlAlloc2).
    { rewrite <- Hctl. exact (cu_drive_preserves_ctl s). }
    (* cu_red (cu_drive s) = cu_red s (cu_drive preserves cu_red in CtlAlloc2).
       The CtlAlloc2 branch body has a let-binding, so a second [cbn] is needed
       to push the projection through the let. *)
    assert (Hred_drive : Ctrl.cu_red (Ctrl.cu_drive s) = Ctrl.cu_red s).
    { unfold Ctrl.cu_drive.
      destruct (Ctrl.cu_proto s) eqn:Hpr.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - (* PLAlloc: the branch body has a let-pair binding over [PA.pstep]
          that [cbn] will not zeta-reduce. Bind the pair with [set], [change]
          the goal to use it, [destruct] it so the let is over a concrete
          pair, then [cbn] reduces the projection. *)
        cbn. rewrite Hctl. cbn.
        set (Hpair := Ctrl.PA.pstep s0 (Ctrl.cu_alloc s)).
        change (Ctrl.PA.pstep s0 (Ctrl.cu_alloc s)) with Hpair.
        destruct Hpair as [ast2 resp2].
        cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity. }
    (* cu_proc (cu_drive s) = cu_proc s. *)
    assert (Hproc_drive : Ctrl.cu_proc (Ctrl.cu_drive s) = Ctrl.cu_proc s).
    { unfold Ctrl.cu_drive.
      destruct (Ctrl.cu_proto s) eqn:Hpr.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - (* PLAlloc: the branch body has a let-pair binding over [PA.pstep]
          that [cbn] will not zeta-reduce. Bind the pair with [set], [change]
          the goal to use it, [destruct] it so the let is over a concrete
          pair, then [cbn] reduces the projection. *)
        cbn. rewrite Hctl. cbn.
        set (Hpair := Ctrl.PA.pstep s0 (Ctrl.cu_alloc s)).
        change (Ctrl.PA.pstep s0 (Ctrl.cu_alloc s)) with Hpair.
        destruct Hpair as [ast2 resp2].
        cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity. }
    (* cu_stor (cu_drive s) = cu_stor s. *)
    assert (Hstor_drive : Ctrl.cu_stor (Ctrl.cu_drive s) = Ctrl.cu_stor s).
    { unfold Ctrl.cu_drive.
      destruct (Ctrl.cu_proto s) eqn:Hpr.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - (* PLAlloc: the branch body has a let-pair binding over [PA.pstep]
          that [cbn] will not zeta-reduce. Bind the pair with [set], [change]
          the goal to use it, [destruct] it so the let is over a concrete
          pair, then [cbn] reduces the projection. *)
        cbn. rewrite Hctl. cbn.
        set (Hpair := Ctrl.PA.pstep s0 (Ctrl.cu_alloc s)).
        change (Ctrl.PA.pstep s0 (Ctrl.cu_alloc s)) with Hpair.
        destruct Hpair as [ast2 resp2].
        cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity. }
    (* Expand the let-binding. *)
    simpl.
    (* Now the match is on cu_ctl (cu_drive s). *)
    rewrite Hctl_drive.
    cbn.
    (* CtlAlloc2 branch: if ctl_alloc2_done then ... else st'. *)
    (* In both sub-cases, cu_red / cu_proc / cu_stor are those of (cu_drive s). *)
    destruct (Ctrl.ctl_alloc2_done (Ctrl.cu_drive s)) eqn:Hd.
    * cbn. split.
      + rewrite <- Hred_drive. reflexivity.
      + split.
        - rewrite <- Hproc_drive. reflexivity.
        - rewrite <- Hstor_drive. reflexivity.
    * cbn. split.
      + rewrite <- Hred_drive. reflexivity.
      + split.
        - rewrite <- Hproc_drive. reflexivity.
        - rewrite <- Hstor_drive. reflexivity.
  Qed.

  (** [alloc2_red_proc_stor_invariant_lt]: [cu_red], [cu_proc] and [cu_stor]
      are preserved by [iter step n] when the controller is [CtlAlloc2] for all
      k < n (strict). This is the variant needed when the phase transitions at
      step n (e.g. CtlAlloc2 -> CtlReduce): the step taken *from* a CtlAlloc2
      state carries these parts unchanged, even though the resulting state is
      already in the next phase. Mirrors [reduce_alloc_proc_invariant_lt]. *)
  Lemma alloc2_red_proc_stor_invariant_lt (s : t) (n : nat) :
    Ctrl.cu_ctl s = CtlAlloc2 ->
    (forall k, k < n -> Ctrl.cu_ctl (iter step k s) = CtlAlloc2) ->
    Ctrl.cu_red (iter step n s) = Ctrl.cu_red s /\
    Ctrl.cu_proc (iter step n s) = Ctrl.cu_proc s /\
    Ctrl.cu_stor (iter step n s) = Ctrl.cu_stor s.
  Proof.
    intros Hctl Hstay.
    induction n as [| n' IH].
    - cbn. repeat split; reflexivity.
    - (* n = S n'. *)
      assert (Hstay' : forall k, k < n' ->
        Ctrl.cu_ctl (iter step k s) = CtlAlloc2).
      { intros k Hk.
        apply Hstay. lia. }
      pose proof (IH Hstay') as Hrp'.
      destruct Hrp' as [Hred' [Hproc' Hstor']].
      (* Hred' : cu_red (iter step n' s) = cu_red s. *)
      (* Hproc' : cu_proc (iter step n' s) = cu_proc s. *)
      (* Hstor' : cu_stor (iter step n' s) = cu_stor s. *)
      assert (Hctl_n' : Ctrl.cu_ctl (iter step n' s) = CtlAlloc2).
      { apply Hstay. lia. }
      pose proof (step_preserves_red_proc_stor_in_alloc2 (iter step n' s) Hctl_n') as Hone.
      destruct Hone as [Hred_one [Hproc_one Hstor_one]].
      (* iter step (S n') s = step (iter step n' s) by iter_S + iter_comm. *)
      assert (Hiter_S : iter step (S n') s = step (iter step n' s)).
      { rewrite (iter_S _ step n' s).
        rewrite (iter_comm _ step n' s).
        reflexivity. }
      split.
      + rewrite Hiter_S. rewrite Hred_one. exact Hred'.
      + split.
        * rewrite Hiter_S. rewrite Hproc_one. exact Hproc'.
        * rewrite Hiter_S. rewrite Hstor_one. exact Hstor'.
  Qed.

  (** [alloc2_not_ready_at_1]: one [PA.pstep] from a [CheckReady] state whose
      aux is [Waiting2 (a1, 1)] keeps the aux at [Waiting2 (a1, 1)] (progress 1),
      so the alloc is not ready at step 1 of the trajectory. This is the fact
      that forces the CtlAlloc2 -> CtlReduce transition to happen at step >= 2. *)
  Lemma alloc2_not_ready_at_1 (ast0 : Ctrl.PA.state) (A0 : Alloc.t) (a1 : nat) :
    pa_aux ast0 = Waiting2 (a1, 1) ->
    fst (fst ast0) = Ctrl.PA.CheckReady ->
    Alloc.in_flight_alloc A0 = false ->
    pa_is_ready (fst (alloc_traj ast0 A0 1)) = false.
  Proof.
    intros Haux Hphase Hq.
    destruct ast0 as [[phase rq_act] alloc0_in].
    cbn in Haux, Hphase.
    subst phase rq_act.
    unfold pa_is_ready.
    cbn.
    repeat (rewrite let_pair_eq).
    cbn.
    cbn.
    reflexivity.
  Qed.

  (** [alloc2_ready_at_transition]: if the machine transitions from [CtlAlloc2]
      to [CtlReduce] at step [n] (staying in [CtlAlloc2] for all k < n), then the
      alloc protocol is ready at step [n] of the trajectory. The transition
      requires [ctl_alloc2_done] to be true at the drive of step [n-1], which
      checks [pa_is_ready] on the PA state at step [n]. *)
  Lemma alloc2_ready_at_transition (s : t) (ast0 : Ctrl.PA.state) (n : nat) :
    Ctrl.cu_ctl s = CtlAlloc2 ->
    Ctrl.cu_proto s = Ctrl.PLAlloc ast0 ->
    (forall k, k < n -> Ctrl.cu_ctl (iter step k s) = CtlAlloc2) ->
    Ctrl.cu_ctl (iter step n s) = CtlReduce ->
    n <> 0 ->
    pa_is_ready (fst (alloc_traj ast0 (Ctrl.cu_alloc s) n)) = true.
  Proof.
    intros Hctl Hproto_eq Hstay Hctl1 Hnnz.
    set (s1 := iter step n s).
    (* s1 = step (iter step (n-1) s) (the transition step). *)
    assert (Hs1 : s1 = step (iter step (n - 1) s)).
    { change (s1) with (iter step n s).
      assert (Hadd : S (n - 1) = n). { lia. }
      assert (Hlhs : iter step n s = iter step (S (n - 1)) s).
      { f_equal. symmetry. exact Hadd. }
      rewrite Hlhs.
      assert (iter_S : forall (A : Type) (f : A -> A) (n' : nat) (a : A), iter f (S n') a = iter f n' (f a)).
      { intros. reflexivity. }
      assert (iter_comm : forall (A : Type) (g : A -> A) (k : nat) (a : A), iter g k (g a) = g (iter g k a)).
      { intros A g k a. revert a. induction k; intros a; cbn; auto. }
      rewrite (iter_S _ step (n - 1) s).
      rewrite (iter_comm _ step (n - 1) s).
      reflexivity. }
    assert (Hprev : Ctrl.cu_ctl (iter step (n - 1) s) = CtlAlloc2).
    { apply Hstay. lia. }
    assert (Hprev_drive : Ctrl.cu_ctl (Ctrl.cu_drive (iter step (n - 1) s)) = CtlAlloc2).
    { rewrite (cu_drive_preserves_ctl (iter step (n - 1) s)). exact Hprev. }
    pose proof (step_alloc2_eval (iter step (n - 1) s) Hprev_drive) as Hsae.
    (* The PA/alloc state at step n-1 (the machine stays in CtlAlloc2 up to n-1). *)
    assert (Hstay_n1 : forall k, k <= n - 1 -> Ctrl.cu_ctl (iter step k s) = CtlAlloc2).
    { intros k Hk. apply Hstay. lia. }
    pose proof (alloc2_bridge s ast0 (n - 1) Hctl Hproto_eq Hstay_n1) as HB.
    repeat (rewrite let_pair_eq in HB).
    destruct HB as [Hproto_n1 Halloc_n1].
    (* The PA state in cu_drive (iter step (n-1) s) is fst (alloc_traj ast0 (cu_alloc s) n). *)
    assert (Hproto_drive : Ctrl.cu_proto (Ctrl.cu_drive (iter step (n - 1) s)) = Ctrl.PLAlloc (fst (alloc_traj ast0 (Ctrl.cu_alloc s) n))).
    { unfold Ctrl.cu_drive.
      rewrite Hprev.
      rewrite Hproto_n1.
      cbn.
      repeat (rewrite let_pair_eq).
      rewrite Halloc_n1.
      cbn.
      repeat (rewrite let_pair_eq).
      f_equal.
      assert (Htraj_n : alloc_traj ast0 (Ctrl.cu_alloc s) n = alloc_traj ast0 (Ctrl.cu_alloc s) (S (n - 1))).
      { f_equal. lia. }
      rewrite Htraj_n.
      rewrite (alloc_traj_S ast0 (Ctrl.cu_alloc s) (n - 1)).
      repeat (rewrite let_pair_eq).
      reflexivity. }
    (* ctl_alloc2_done on the driven state checks pa_is_ready on the step-n PA state. *)
    assert (Hlink : Ctrl.ctl_alloc2_done (Ctrl.cu_drive (iter step (n - 1) s)) = pa_is_ready (fst (alloc_traj ast0 (Ctrl.cu_alloc s) n))).
    { unfold Ctrl.ctl_alloc2_done, Ctrl.alloc_aux.
      rewrite Hproto_drive.
      cbn.
      unfold pa_is_ready, pa_aux.
      cbn.
      reflexivity. }
    rewrite <- Hlink.
    (* The transition to CtlReduce requires ctl_alloc2_done = true at the drive of
       step n-1; if it were false we would stay in CtlAlloc2 (contradiction). *)
    destruct (Ctrl.ctl_alloc2_done (Ctrl.cu_drive (iter step (n - 1) s))) eqn:Hd.
    - cbn. reflexivity.
    - exfalso.
      (* In this branch Hsae reduces to step (iter step (n-1) s) = cu_drive (iter step (n-1) s). *)
      assert (Hs1d : s1 = Ctrl.cu_drive (iter step (n - 1) s)).
      { rewrite Hs1. exact Hsae. }
      assert (Hctl_s1_alloc2 : Ctrl.cu_ctl s1 = CtlAlloc2).
      { rewrite Hs1d. exact Hprev_drive. }
      change (Ctrl.cu_ctl (iter step n s)) with (Ctrl.cu_ctl s1) in Hctl1.
      rewrite Hctl_s1_alloc2 in Hctl1.
      discriminate Hctl1.
  Qed.

  (** [alloc2_endpoint_alloc_state]: at the [CtlAlloc2 -> CtlReduce] exit, the
      allocator is exactly one alloc (of size 1) ahead of the entry allocator.
      The [CtlAlloc2] phase performs exactly one size-1 alloc (the aux goes
      [Waiting2 (a1, 1)] -> [Ready]). This is the [CtlAlloc2] analogue of
      [alloc1_endpoint_alloc_state] and yields the free-budget monotonicity
      ([X' <= X]) needed for the [CtlAlloc2] cycle bound. *)
  Lemma alloc2_endpoint_alloc_state (s : t) (n : nat) (ast0 : Ctrl.PA.state) (a1 : nat) :
    well_configured s ->
    Ctrl.cu_ctl s = CtlAlloc2 ->
    Ctrl.cu_proto s = Ctrl.PLAlloc ast0 ->
    pa_aux ast0 = Waiting2 (a1, 1) ->
    fst (fst ast0) = Ctrl.PA.CheckReady ->
    (forall k, k < n -> Ctrl.cu_ctl (iter step k s) = CtlAlloc2) ->
    Ctrl.cu_ctl (iter step n s) = CtlReduce ->
    Ctrl.cu_alloc (iter step n s) = fst (Alloc.alloc (Ctrl.cu_alloc s) 1).
  Proof.
    admit.
  Admitted. (* TODO(S5d-4): prove via alloc2_exit_alloc_eq_traj + the
                alloc_traj endpoint-allocator fact (Waiting2 -> Ready = one alloc). *)

  (** [unit_progress_CtlAlloc2]: from a [well_configured] [CtlAlloc2] state with
      a reducible pair, the machine completes a reduction within the global
      cycle bound. Structure: the [alloc2_progress] prefix drives the second
      allocation to completion (entering [CtlReduce]), then the
      [unit_progress_CtlReduce] suffix completes the reduction. The carry-through
      to the [CtlReduce] entry establishes [well_configured] (7 conjuncts) and
      [has_reducible_pair]. *)
  Lemma unit_progress_CtlAlloc2 (s : t) :
    well_configured s ->
    has_reducible_pair s ->
    Ctrl.cu_ctl s = CtlAlloc2 ->
    exists n, n <= global_cycle_bound s /\
              completed_reduction s (iter step n s).
  Proof.
    intros Hwc Hred Hctl.
    (* Keep a copy of Hwc for alloc2_progress. *)
    assert (Hwc_orig : well_configured s).
    { exact Hwc. }
    (* Extract the conjuncts from well_configured (CtlAlloc2 case: 10 conjuncts). *)
    unfold well_configured in Hwc.
    rewrite Hctl in Hwc.
    cbn in Hwc.
    destruct Hwc as [Hpa [Hpa2 [Hpf [Ha1ok [Hbusy [Hproc [Hdone [Hpf2 [Hpf2_2 Hexist]]]]]]]]].
    (* Extract the existential: cu_proto s = PLAlloc ast0 /\ snd (fst ast0) = Waiting2 p /\ snd p = 1 /\ fst (fst ast0) = CheckReady. *)
    destruct Hexist as [ast0 [p Hproto]].
    destruct p as [a1 a2].
    destruct Hproto as [Hproto_eq Hrest].
    destruct Hrest as [Haux0 Hrest2].
    destruct Hrest2 as [Hp1 Hphase].
    (* Hproto_eq : cu_proto s = PLAlloc ast0. *)
    (* Haux0 : snd (fst ast0) = Waiting2 (a1, 1). *)
    (* Hphase : fst (fst ast0) = CheckReady. *)
    (* pa_aux ast0 = Waiting2 (a1, 1). *)
    assert (Haux0' : pa_aux ast0 = Waiting2 (a1, 1)).
    { change (pa_aux ast0) with (snd (fst ast0)).
      cbn in Hp1.
      rewrite Hp1 in Haux0.
      exact Haux0. }
    (* alloc2_progress: CtlAlloc2 -> CtlReduce (with bound + stay + first-ready). *)
    pose proof (alloc2_progress s ast0 a1 Hwc_orig Hctl Hproto_eq Haux0' Hphase) as Hp.
    destruct Hp as [n Hrest_p].
    destruct Hrest_p as [Hn Hrest_p2].
    destruct Hrest_p2 as [Hctl1 Hrest_p3].
    destruct Hrest_p3 as [Hstay Hfirst_ready].
    (* s1 = iter step n s is the CtlReduce entry. *)
    set (s1 := iter step n s).
    assert (Hctl_s1 : Ctrl.cu_ctl s1 = CtlReduce).
    { exact Hctl1. }
    (* n > 0 (the machine transitions to CtlReduce at step n). *)
    assert (Hnnz : n <> 0).
    { intro Hnz. subst n. cbn in Hctl1. rewrite Hctl in Hctl1. discriminate Hctl1. }
    (* Carry-through: cu_red/cu_proc/cu_stor preserved during CtlAlloc2. *)
    pose proof (alloc2_red_proc_stor_invariant_lt s n Hctl Hstay) as Hrp.
    destruct Hrp as [Hred_s1 [Hproc_s1 Hstor_s1]].
    (* Carry-through: has_reducible_pair s1 (storage undriven in CtlAlloc2). *)
    assert (Hred_s1' : has_reducible_pair s1).
    { unfold has_reducible_pair, Ctrl.ctl_has_reducible_pair.
      change (Ctrl.cu_stor s1) with (Ctrl.cu_stor (iter step n s)).
      rewrite Hstor_s1.
      cbn.
      unfold has_reducible_pair, Ctrl.ctl_has_reducible_pair in Hred.
      cbn in Hred.
      exact Hred. }
    (* Carry-through: well_configured s1 (at the CtlReduce entry, 7 conjuncts). *)
    assert (Hwc_s1 : well_configured s1).
    {
      unfold well_configured.
      rewrite Hctl_s1.
      simpl.
      repeat split.
      - (* Reducer.busy (cu_red s1) = true. *)
        change (Ctrl.cu_red s1) with (Ctrl.cu_red (iter step n s)).
        rewrite Hred_s1. exact Hbusy.
      - (* Reducer.done (cu_red s1) = false. *)
        change (Ctrl.cu_red s1) with (Ctrl.cu_red (iter step n s)).
        rewrite Hred_s1. exact Hdone.
      - (* Processor.done (cu_proc s1) = false. *)
        change (Ctrl.cu_proc s1) with (Ctrl.cu_proc (iter step n s)).
        rewrite Hproc_s1. exact Hproc.
      - (* PF.Rp.in_flight (cu_alloc s1) = false. *)
        change (Ctrl.PF.Rp.in_flight (Ctrl.cu_alloc s1)) with (Alloc.in_flight_free (Ctrl.cu_alloc s1)).
        change (Ctrl.cu_alloc s1) with (Ctrl.cu_alloc (iter step n s)).
        pose proof (alloc2_exit_alloc_eq_traj s ast0 n Hctl Hproto_eq Hstay Hctl1) as Hexit.
        rewrite Hexit.
        exact (in_flight_free_idle_alloc_traj ast0 (Ctrl.cu_alloc s) n Hpf).
      - (* PF.Rp.in_flight (PF.Rp.step (cu_alloc s1) None) = false. *)
        change (Ctrl.PF.Rp.in_flight (Ctrl.PF.Rp.step (Ctrl.cu_alloc s1) None))
          with (Alloc.in_flight_free (Alloc.step (Ctrl.cu_alloc s1) None None)).
        change (Ctrl.cu_alloc s1) with (Ctrl.cu_alloc (iter step n s)).
        pose proof (alloc2_exit_alloc_eq_traj s ast0 n Hctl Hproto_eq Hstay Hctl1) as Hexit.
        rewrite Hexit.
        assert (Hqf : Alloc.in_flight_free (snd (alloc_traj ast0 (Ctrl.cu_alloc s) n)) = false).
        { exact (in_flight_free_idle_alloc_traj ast0 (Ctrl.cu_alloc s) n Hpf). }
        exact (Alloc.idle_free_preserves_quiescence (snd (alloc_traj ast0 (Ctrl.cu_alloc s) n)) None Hqf).
      - (* cu_proto s1 = PLNone. The step from (iter step (n-1) s) [in CtlAlloc2]
          to s1 = iter step n s is the CtlAlloc2 -> CtlReduce transition, which
          sets cu_proto := PLNone. *)
        assert (Hs1 : s1 = step (iter step (n - 1) s)).
        { change (s1) with (iter step n s).
          assert (Hadd : S (n - 1) = n). { lia. }
          assert (Hlhs : iter step n s = iter step (S (n - 1)) s).
          { f_equal. symmetry. exact Hadd. }
          rewrite Hlhs.
          assert (iter_S : forall (A : Type) (f : A -> A) (n' : nat) (a : A), iter f (S n') a = iter f n' (f a)).
          { intros. reflexivity. }
          assert (iter_comm : forall (A : Type) (g : A -> A) (k : nat) (a : A), iter g k (g a) = g (iter g k a)).
          { intros A g k a. revert a. induction k; intros a; cbn; auto. }
          rewrite (iter_S _ step (n - 1) s).
          rewrite (iter_comm _ step (n - 1) s).
          reflexivity. }
        rewrite Hs1.
        assert (Hprev : Ctrl.cu_ctl (iter step (n - 1) s) = CtlAlloc2).
        { apply Hstay. lia. }
        assert (Hprev_drive : Ctrl.cu_ctl (Ctrl.cu_drive (iter step (n - 1) s)) = CtlAlloc2).
        { rewrite (cu_drive_preserves_ctl (iter step (n - 1) s)). exact Hprev. }
        pose proof (step_alloc2_eval (iter step (n - 1) s) Hprev_drive) as Hsae.
        rewrite Hsae.
        destruct (Ctrl.ctl_alloc2_done (Ctrl.cu_drive (iter step (n - 1) s))) eqn:Hd.
        + cbn. reflexivity.
        + exfalso.
          assert (Hs1d : s1 = Ctrl.cu_drive (iter step (n - 1) s)).
          { rewrite Hs1. exact Hsae. }
          assert (Hctl_s1_alloc2 : Ctrl.cu_ctl s1 = CtlAlloc2).
          { rewrite Hs1d. exact Hprev_drive. }
          change (Ctrl.cu_ctl (iter step n s)) with (Ctrl.cu_ctl s1) in Hctl1.
          rewrite Hctl_s1_alloc2 in Hctl1.
          discriminate Hctl1.
      - (* PA.Rp.in_flight (cu_alloc s1) = false. The alloc protocol has just
          completed (reached Ready) at the CtlReduce entry, so the PA port is
          quiescent. The first-ready is at step n: not ready before (Hfirst_ready),
          ready at n (alloc2_ready_at_transition), and n > 1 (not ready at step 1). *)
        change (Ctrl.PA.Rp.in_flight (Ctrl.cu_alloc s1)) with (Alloc.in_flight_alloc (Ctrl.cu_alloc s1)).
        change (Ctrl.cu_alloc s1) with (Ctrl.cu_alloc (iter step n s)).
        pose proof (alloc2_exit_alloc_eq_traj s ast0 n Hctl Hproto_eq Hstay Hctl1) as Hexit.
        rewrite Hexit.
        apply (alloc_traj_ready_quiescent ast0 (Ctrl.cu_alloc s) n).
        + (* n > 1: n <> 0 (Hnnz) and n <> 1 (ready at n contradicts not-ready at 1). *)
          assert (Hn_ne_1 : n <> 1).
          { intro Hn1. subst n.
            pose proof (alloc2_ready_at_transition s ast0 1 Hctl Hproto_eq Hstay Hctl1 Hnnz) as Hauxn1.
            pose proof (alloc2_not_ready_at_1 ast0 (Ctrl.cu_alloc s) a1 Haux0' Hphase Hpa) as Hnr1.
            rewrite Hnr1 in Hauxn1.
            discriminate Hauxn1. }
          lia.
        + (* in_flight_free (cu_alloc s) = false. *)
          exact Hpf.
        + (* pa_is_ready (fst (alloc_traj ast0 (cu_alloc s) n)) = true. *)
          pose proof (alloc2_ready_at_transition s ast0 n Hctl Hproto_eq Hstay Hctl1 Hnnz) as Hauxn.
          exact Hauxn.
        + (* forall k < n, pa_is_ready ... = false. *)
          exact Hfirst_ready.
    }
    (* unit_progress_CtlReduce: CtlReduce -> completed reduction. *)
    pose proof (unit_progress_CtlReduce s1 Hwc_s1 Hred_s1' Hctl_s1) as Hsuf.
    destruct Hsuf as [n2 Hrest_suf].
    destruct Hrest_suf as [Hn2 Hcomp].
    (* n = n + n2. *)
    exists (n + n2).
    split.
    - (* n + n2 <= global_cycle_bound s. *)
      admit.
    - (* completed_reduction s (iter step (n + n2) s). *)
      unfold completed_reduction.
      split.
      + (* cu_ctl (iter step (n + n2) s) = CtlIdle. *)
        unfold completed_reduction in Hcomp.
        destruct Hcomp as [Hidle _].
        assert (Hiter : iter step (n + n2) s = iter step n2 s1).
        { assert (iter_add : forall (A : Type) (f : A -> A) (m n' : nat) (a : A),
            iter f (m + n') a = iter f n' (iter f m a)).
          { intros A f m n' a. revert a. induction m; intros a; cbn; auto. }
          rewrite (iter_add _ step n n2 s).
          change (iter step n2 (iter step n s)) with (iter step n2 s1).
          reflexivity. }
        rewrite Hiter.
        exact Hidle.
      + (* s <> iter step (n + n2) s. *)
        intro Heq.
        unfold completed_reduction in Hcomp.
        destruct Hcomp as [Hidle _].
        assert (Hiter : iter step (n + n2) s = iter step n2 s1).
        { assert (iter_add : forall (A : Type) (f : A -> A) (m n' : nat) (a : A),
            iter f (m + n') a = iter f n' (iter f m a)).
          { intros A f m n' a. revert a. induction m; intros a; cbn; auto. }
          rewrite (iter_add _ step n n2 s).
          change (iter step n2 (iter step n s)) with (iter step n2 s1).
          reflexivity. }
        assert (Hctl_s_idle : Ctrl.cu_ctl s = CtlIdle).
        { rewrite Heq. rewrite Hiter. exact Hidle. }
        rewrite Hctl in Hctl_s_idle.
        discriminate Hctl_s_idle.
  Admitted. (* TODO(S5d-4 bound): n + n2 <= global_cycle_bound s — needs a tight
               reduce-suffix bound or budget-decrease lemmas. *)

  (** [step_preserves_red_proc_stor_in_alloc1]: in [CtlAlloc1], [step s] drives
      only the allocator (the alloc port); the reducer, processor and storage
      parts are carried unchanged. This is the [CtlAlloc1] analogue of
      [step_preserves_red_proc_stor_in_alloc2]. *)
  Lemma step_preserves_red_proc_stor_in_alloc1 (s : t) :
    Ctrl.cu_ctl s = CtlAlloc1 ->
    Ctrl.cu_red (step s) = Ctrl.cu_red s /\
    Ctrl.cu_proc (step s) = Ctrl.cu_proc s /\
    Ctrl.cu_stor (step s) = Ctrl.cu_stor s.
  Proof.
    intro Hctl.
    unfold step. unfold Ctrl.cu_step.
    (* cu_ctl (cu_drive s) = CtlAlloc1 (by cu_drive_preserves_ctl + Hctl). *)
    assert (Hctl_drive : Ctrl.cu_ctl (Ctrl.cu_drive s) = CtlAlloc1).
    { rewrite <- Hctl. exact (cu_drive_preserves_ctl s). }
    (* cu_red (cu_drive s) = cu_red s (cu_drive preserves cu_red in CtlAlloc1).
       The CtlAlloc1 branch body has a let-binding, so a second [cbn] is needed
       to push the projection through the let. *)
    assert (Hred_drive : Ctrl.cu_red (Ctrl.cu_drive s) = Ctrl.cu_red s).
    { unfold Ctrl.cu_drive.
      destruct (Ctrl.cu_proto s) eqn:Hpr.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - (* PLAlloc: the branch body has a let-pair binding over [PA.pstep]
          that [cbn] will not zeta-reduce. Bind the pair with [set], [change]
          the goal to use it, [destruct] it so the let is over a concrete
          pair, then [cbn] reduces the projection. *)
        cbn. rewrite Hctl. cbn.
        set (Hpair := Ctrl.PA.pstep s0 (Ctrl.cu_alloc s)).
        change (Ctrl.PA.pstep s0 (Ctrl.cu_alloc s)) with Hpair.
        destruct Hpair as [ast2 resp2].
        cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity. }
    (* cu_proc (cu_drive s) = cu_proc s. *)
    assert (Hproc_drive : Ctrl.cu_proc (Ctrl.cu_drive s) = Ctrl.cu_proc s).
    { unfold Ctrl.cu_drive.
      destruct (Ctrl.cu_proto s) eqn:Hpr.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn.
        set (Hpair := Ctrl.PA.pstep s0 (Ctrl.cu_alloc s)).
        change (Ctrl.PA.pstep s0 (Ctrl.cu_alloc s)) with Hpair.
        destruct Hpair as [ast2 resp2].
        cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity. }
    (* cu_stor (cu_drive s) = cu_stor s. *)
    assert (Hstor_drive : Ctrl.cu_stor (Ctrl.cu_drive s) = Ctrl.cu_stor s).
    { unfold Ctrl.cu_drive.
      destruct (Ctrl.cu_proto s) eqn:Hpr.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn.
        set (Hpair := Ctrl.PA.pstep s0 (Ctrl.cu_alloc s)).
        change (Ctrl.PA.pstep s0 (Ctrl.cu_alloc s)) with Hpair.
        destruct Hpair as [ast2 resp2].
        cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity.
      - cbn. rewrite Hctl. cbn. reflexivity. }
    (* Expand the let-binding. *)
    simpl.
    (* Now the match is on cu_ctl (cu_drive s). *)
    rewrite Hctl_drive.
    cbn.
    (* CtlAlloc1 branch: if ctl_alloc1_done then ... else st'. *)
    (* In both sub-cases, cu_red / cu_proc / cu_stor are those of (cu_drive s). *)
    destruct (Ctrl.ctl_alloc1_done (Ctrl.cu_drive s)) eqn:Hd.
    * cbn. split.
      + rewrite <- Hred_drive. reflexivity.
      + split.
        - rewrite <- Hproc_drive. reflexivity.
        - rewrite <- Hstor_drive. reflexivity.
    * cbn. split.
      + rewrite <- Hred_drive. reflexivity.
      + split.
        - rewrite <- Hproc_drive. reflexivity.
        - rewrite <- Hstor_drive. reflexivity.
  Qed.

  (** [alloc1_red_proc_stor_invariant_lt]: [cu_red], [cu_proc] and [cu_stor]
      are preserved by [iter step n] when the controller is [CtlAlloc1] at the
      start and for every step [k < n]. The endpoint phase at step [n] is
      irrelevant to the preservation: each step taken from a [CtlAlloc1] state
      carries these parts unchanged, so the invariant holds up to and including
      step [n]. Mirrors [alloc2_red_proc_stor_invariant_lt] (two premises, no
      endpoint). *)
  Lemma alloc1_red_proc_stor_invariant_lt (s : t) (n : nat) :
    Ctrl.cu_ctl s = CtlAlloc1 ->
    (forall k, k < n -> Ctrl.cu_ctl (iter step k s) = CtlAlloc1) ->
    Ctrl.cu_red (iter step n s) = Ctrl.cu_red s /\
    Ctrl.cu_proc (iter step n s) = Ctrl.cu_proc s /\
    Ctrl.cu_stor (iter step n s) = Ctrl.cu_stor s.
  Proof.
    intros Hctl Hstay.
    induction n as [| n' IH].
    - cbn. repeat split; reflexivity.
    - (* n = S n'. *)
      assert (Hstay' : forall k, k < n' ->
        Ctrl.cu_ctl (iter step k s) = CtlAlloc1).
      { intros k Hk.
        apply Hstay. lia. }
      pose proof (IH Hstay') as Hrp'.
      destruct Hrp' as [Hred' [Hproc' Hstor']].
      (* Hred' : cu_red (iter step n' s) = cu_red s. *)
      (* Hproc' : cu_proc (iter step n' s) = cu_proc s. *)
      (* Hstor' : cu_stor (iter step n' s) = cu_stor s. *)
      assert (Hctl_n' : Ctrl.cu_ctl (iter step n' s) = CtlAlloc1).
      { apply Hstay. lia. }
      pose proof (step_preserves_red_proc_stor_in_alloc1 (iter step n' s) Hctl_n') as Hone.
      destruct Hone as [Hred_one [Hproc_one Hstor_one]].
      (* iter step (S n') s = step (iter step n' s) by iter_S + iter_comm. *)
      assert (Hiter_S : iter step (S n') s = step (iter step n' s)).
      { rewrite (iter_S _ step n' s).
        rewrite (iter_comm _ step n' s).
        reflexivity. }
      split.
      + rewrite Hiter_S. rewrite Hred_one. exact Hred'.
      + split.
        * rewrite Hiter_S. rewrite Hproc_one. exact Hproc'.
        * rewrite Hiter_S. rewrite Hstor_one. exact Hstor'.
  Qed.


  (** [unit_progress_CtlAlloc1]: from a [well_configured] [CtlAlloc1] state with
      a reducible pair, the machine completes a reduction within the global
      cycle bound. Structure: the [alloc1_progress] prefix drives the first
      allocation to completion (entering [CtlAlloc2]), then the
      [unit_progress_CtlAlloc2] suffix completes the reduction. The carry-through
      to the [CtlAlloc2] entry establishes [well_configured] (10 conjuncts). *)
  Lemma unit_progress_CtlAlloc1 (s : t) :
    well_configured s ->
    has_reducible_pair s ->
    Ctrl.cu_ctl s = CtlAlloc1 ->
    exists n, n <= global_cycle_bound s /\
              completed_reduction s (iter step n s).
  Proof.
    intros Hwc Hred Hctl.
    (* Keep a copy of Hwc for alloc1_progress. *)
    assert (Hwc_orig : well_configured s).
    { exact Hwc. }
    (* Extract the conjuncts from well_configured (CtlAlloc1 case: 12 conjuncts). *)
    unfold well_configured in Hwc.
    rewrite Hctl in Hwc.
    cbn in Hwc.
    destruct Hwc as [Hpa [Hpa2 [Hpf [Hsz [Hbusy [Hproc [Ha1ok [Ha2ok [Hdone [Hpf2 [Hpf2_2 Hproto]]]]]]]]]]].
    (* alloc1_progress: CtlAlloc1 -> CtlAlloc2 (with bound + stay + endpoint). *)
    pose proof (alloc1_progress s Hwc_orig Hctl Hproto) as Hp.
    destruct Hp as [n Hrest_p].
    destruct Hrest_p as [Hn Hrest_p2].
    destruct Hrest_p2 as [Hctl1 Hrest_p3].
    destruct Hrest_p3 as [Hstay Hendpoint].
    (* s1 = iter step n s is the CtlAlloc2 entry. *)
    set (s1 := iter step n s).
    assert (Hctl_s1 : Ctrl.cu_ctl s1 = CtlAlloc2).
    { exact Hctl1. }
    (* Endpoint: cu_proto s1 = PLAlloc ast0' /\ pa_aux ast0' = Waiting2 (a1, 1) /\
       fst (fst ast0') = CheckReady. *)
    destruct Hendpoint as [ast0' [a1 Hproto1]].
    destruct Hproto1 as [Hproto_eq Hrest_e].
    destruct Hrest_e as [Haux Hphase].
    (* No-full-cycle fact: within n steps the controller is in CtlAlloc1 (k < n) or
       CtlAlloc2 (k = n), never CtlReduce. Immediate from Hstay + Hctl1. *)
    assert (Hnofull : forall k, k <= n -> Ctrl.cu_ctl (iter step k s) <> CtlReduce).
    { intros k Hk.
      assert (Hcase : k < n \/ k = n). { lia. }
      destruct Hcase as [Hkl|Hke].
      - intro Heq. apply Hstay in Hkl. rewrite Hkl in Heq. discriminate Heq.
      - subst k. intro Heq. rewrite Hctl1 in Heq. discriminate Heq. }
    (* Range fact: within n steps the controller is in CtlAlloc1 or CtlAlloc2. *)
    pose proof (ctl_alloc12_range s n Hctl Hnofull) as Hrange.
    (* Carry-through: well_configured s1 (at the CtlAlloc2 entry, 10 conjuncts). *)
    assert (Hwc_s1 : well_configured s1).
    {
      unfold well_configured.
      rewrite Hctl_s1.
      simpl.
      (* Preservation of red/proc/stor along the CtlAlloc1 trajectory
         (the controller is CtlAlloc1 at the start and for every k < n). *)
      pose proof (alloc1_red_proc_stor_invariant_lt s n Hctl Hstay) as Hrp_s1.
      destruct Hrp_s1 as [Hred_s1 [Hproc_s1 _]].
      repeat split.
      - (* PA.Rp.in_flight (cu_alloc s1) = false. *)
        change (Ctrl.cu_alloc s1) with (Ctrl.cu_alloc (iter step n s)).
        exact (alloc2_entry_pa_quiescent s n ast0' a1 Hwc_orig Hctl Hproto Hrange Hstay Hctl1 Hproto_eq Haux Hphase).
      - (* PA.Rp.in_flight (PA.Rp.step (cu_alloc s1) None) = false. *)
        change (Ctrl.cu_alloc s1) with (Ctrl.cu_alloc (iter step n s)).
        assert (Hpa_q : Ctrl.PA.Rp.in_flight (Ctrl.cu_alloc (iter step n s)) = false).
        { exact (alloc2_entry_pa_quiescent s n ast0' a1 Hwc_orig Hctl Hproto Hrange Hstay Hctl1 Hproto_eq Haux Hphase). }
        change (Ctrl.PA.Rp.in_flight (Ctrl.PA.Rp.step (Ctrl.cu_alloc (iter step n s)) None))
          with (Alloc.in_flight_alloc (Alloc.step (Ctrl.cu_alloc (iter step n s)) None None)).
        exact (Alloc.idle_alloc_preserves_quiescence (Ctrl.cu_alloc (iter step n s)) None Hpa_q).
      - (* Alloc.in_flight_free (cu_alloc s1) = false. *)
        change (Ctrl.cu_alloc s1) with (Ctrl.cu_alloc (iter step n s)).
        exact (alloc2_entry_pf_quiescent s n ast0' a1 Hwc_orig Hctl Hproto Hrange Hstay Hctl1 Hproto_eq Haux Hphase).
      - (* snd (Alloc.alloc (cu_alloc s1) 1) <> AOom. *)
        change (Ctrl.cu_alloc s1) with (Ctrl.cu_alloc (iter step n s)).
        exact (alloc2_entry_oom_guard s n ast0' a1 Hwc_orig Hctl Hproto Hrange Hstay Hctl1 Hproto_eq Haux Hphase).
      - (* Reducer.busy (cu_red s1) = true. *)
        change (Ctrl.cu_red s1) with (Ctrl.cu_red (iter step n s)).
        rewrite Hred_s1.
        exact Hbusy.
      - (* Processor.done (cu_proc s1) = false. *)
        change (Ctrl.cu_proc s1) with (Ctrl.cu_proc (iter step n s)).
        rewrite Hproc_s1.
        exact Hproc.
      - (* Reducer.done (cu_red s1) = false. *)
        change (Ctrl.cu_red s1) with (Ctrl.cu_red (iter step n s)).
        rewrite Hred_s1.
        exact Hdone.
      - (* PF.Rp.in_flight (cu_alloc s1) = false. *)
        change (Ctrl.PF.Rp.in_flight (Ctrl.cu_alloc s1)) with (Alloc.in_flight_free (Ctrl.cu_alloc s1)).
        change (Ctrl.cu_alloc s1) with (Ctrl.cu_alloc (iter step n s)).
        exact (alloc2_entry_pf_quiescent s n ast0' a1 Hwc_orig Hctl Hproto Hrange Hstay Hctl1 Hproto_eq Haux Hphase).
      - (* PF.Rp.in_flight (PF.Rp.step (cu_alloc s1) None) = false. *)
        change (Ctrl.PF.Rp.in_flight (Ctrl.PF.Rp.step (Ctrl.cu_alloc s1) None))
          with (Alloc.in_flight_free (Alloc.step (Ctrl.cu_alloc s1) None None)).
        change (Ctrl.cu_alloc s1) with (Ctrl.cu_alloc (iter step n s)).
        assert (Hpf_q : Alloc.in_flight_free (Ctrl.cu_alloc (iter step n s)) = false).
        { exact (alloc2_entry_pf_quiescent s n ast0' a1 Hwc_orig Hctl Hproto Hrange Hstay Hctl1 Hproto_eq Haux Hphase). }
        exact (Alloc.idle_free_preserves_quiescence (Ctrl.cu_alloc (iter step n s)) None Hpf_q).
      - (* exists ast0 p, cu_proto s1 = PLAlloc ast0 /\ snd (fst ast0) = Waiting2 p /\ snd p = 1 /\ fst (fst ast0) = CheckReady. *)
        exists ast0'. exists (a1, 1).
        repeat split.
        + exact Hproto_eq.
        + change (snd (fst ast0')) with (pa_aux ast0').
          exact Haux.
        + exact Hphase.
    }
    (* TODO(S5d-4 CtlAlloc1): unit_progress_CtlAlloc2 suffix + bound + completed_reduction. *)
    admit.
  Admitted.

End MakeComputeUnit.
