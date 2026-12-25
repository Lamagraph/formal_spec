(**
 * ComputeUnitProto — the protocol + controller layer of the compute unit.
 *
 * This module holds the **role adapters** ([ResponderSig] / [RequesterSig]
 * adapters), the **protocol instantiations** ([ProtoGet] / [ProtoAlloc] /
 * [ProtoSave] / [ProtoFree]), and the **controller FSM** ([MakeController])
 * that [MakeComputeUnit] composes. It was split out of [MakeComputeUnit.v]
 * (task #71) so that the composition functor + its guardrail lemmas live in a
 * smaller file; the dependency is one-way ([MakeComputeUnit] requires this
 * module, never the reverse). See [MakeComputeUnit.v] for the composition
 * functor and the guardrail proofs.
 *
 * **The wiring map (issue #92, S29d).** [ComputeUnitProto] is the **protocol
 * layer** of the connector (the single composition point with [Core], the
 * datapath layer). The "The wiring map" section (before [MakeController])
 * presents the protocol-layer wiring top-to-bottom: the controller FSM, the
 * four protocol handshake FSMs ([PG] / [PA] / [PS] / [PF]), and the four
 * [ChannelSig] instances (S32).
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Lists.List.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Logic.Classical_Prop.
Require Import LamaGraph.Basics.
Require Import LamaGraph.Arch.ClockDomain.
Require Import LamaGraph.Arch.Util.
Require Import LamaGraph.Arch.Agent.
Require Import LamaGraph.Arch.AgentSizeSig.
Require Import LamaGraph.Arch.Allocator.
Require Import LamaGraph.Arch.ActivePairsStorage.
Require Import LamaGraph.Arch.ActivePairsLoader.
Require Import LamaGraph.Arch.Reducer.
Require Import LamaGraph.Arch.ComputeUnitContext.
Require Import LamaGraph.Arch.RhsShape.
Require Import LamaGraph.Arch.ReductionResultProcessor.
Require Import LamaGraph.Arch.Mem.
Require Import LamaGraph.Arch.Protocol.
Require Import LamaGraph.Arch.Rtl.
Require Import LamaGraph.Arch.Ltl.
Require Import LamaGraph.Arch.ChannelSig.
Require Import LamaGraph.Arch.ComputeUnit.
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
(** ** Channel width bundles (issue #92, S32) *)

(** One [ChannelWidth] bundle per channel — the compute-unit
    signature-level cost parameters. The widths are **initial cost-model
    defaults** (tunable per instance; they affect only the estimated
    [cycle_bound], never correctness). Payload [size] is the minimal
    bit-encoding length: [Nat.log2 n + 1] bits for a [nat], summed over a
    pair, 0 for [unit]. *)

(** Get channel: [unit] request (no payload), 64 bits/cycle. *)
Module WidthGet : ChannelWidth p_get.
  Definition width := 64.
  Lemma width_pos : 0 < width. Proof. unfold width. lia. Qed.
  Definition size (_ : p_get.R) := 0.
End WidthGet.

(** Alloc channel: [nat] size request, 32 bits/cycle. *)
Module WidthAlloc : ChannelWidth p_alloc.
  Definition width := 32.
  Lemma width_pos : 0 < width. Proof. unfold width. lia. Qed.
  Definition size (n : p_alloc.R) := Nat.log2 n + 1.
End WidthAlloc.

(** Save channel: [(nat * nat)] pair request, 32 bits/cycle. *)
Module WidthSave : ChannelWidth p_save.
  Definition width := 32.
  Lemma width_pos : 0 < width. Proof. unfold width. lia. Qed.
  Definition size (pr : p_save.R) := Nat.log2 (fst pr) + 1 + (Nat.log2 (snd pr) + 1).
End WidthSave.

(** Free channel: [(nat * nat)] (base, size) request, 64 bits/cycle. *)
Module WidthFree : ChannelWidth p_free.
  Definition width := 64.
  Lemma width_pos : 0 < width. Proof. unfold width. lia. Qed.
  Definition size (pr : p_free.R) := Nat.log2 (fst pr) + 1 + (Nat.log2 (snd pr) + 1).
End WidthFree.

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
(** ** The seam adapters (the [Mem]-backed reader / writer) *)

(** The [MakeReaderSeam] / [MakeWriterSeam] functors adapt the **clocked
    memory** ([MemSig]) to the **loader / processor memory seams**
    ([MemoryReaderSig] / [MemoryWriterSig]) — the [Mem]-backed seams. They
    mirror [MakeReadResponder] / [MakeWriteResponder] (which adapt the [Mem]
    to a [ResponderSig] for the protocol) but target the **seams** the loader
    and processor drive, not the protocol's [ResponderSig].

    **The word type is unified by construction.** The seam's word type
    ([LoaderParams.D] / [ProcessorParams.D]) is the memory's word type
    ([mem_cfg.D]): each functor **constructs** its [LoaderParams] /
    [ProcessorParams] with [D := mem_cfg.D], so the [Mem] is the **single
    concrete memory** for the loader's reads and the processor's writes. A
    functor body cannot rely on a caller-side definitional equality, so the
    unification is done here, not left to the caller.

    **The clocked port is derived from the [Mem].** The reader drives the
    read port and holds the write port idle ([Mem.step s r None]); the writer
    drives the write port and holds the read port idle ([Mem.step s None r]).
    The [progress] law transfers directly from [Mem.progress_read] /
    [Mem.progress_write] (the other port idle), and [cycle_bound] is the
    configured latency ([mem_cfg.read_lat] / [mem_cfg.write_lat]).

    **The pure op.** The reader's pure [read] is **derived** from the [Mem]'s
    [mem] window + the swappable [decode] (a pure read changes no state:
    [read s a = (s, decode (mem s a))]), so [read_correct] / [read_mem_stable]
    are immediate. The writer's pure [write] **cannot** be derived from the
    [Mem] (the [Mem] is a clocked machine with no pure set op), so it is taken
    as a parameter together with its [write_correct] / [write_local] laws —
    the [Mem] implementation supplies it. *)

(** [ReaderSeamData ctx mem_cfg] bundles the **term** parameters the reader
    seam needs beyond the [Mem] and the shared context [ctx]: the orientation
    order [le] (on [ctx.A]) and the swappable [decode] (over the memory's word
    type [mem_cfg.D], decoding to [PreparedAgent ctx.A ctx.P]). The label type
    [A] and the encoding [P] come from the **shared compute-unit context**
    [ctx] (Option C, task #92). A [Module] functor cannot take term
    parameters, so they are bundled in a module the functor receives. *)
Module Type ReaderSeamData (ctx : ComputeUnitContext) (mem_cfg : MemCfg).
  Parameter le : ctx.A -> ctx.A -> bool.
  Parameter decode : mem_cfg.D -> option (PreparedAgent ctx.A ctx.P).
End ReaderSeamData.

Module MakeReaderSeam (clk : ClockCfg) (ctx : ComputeUnitContext)
    (mem_cfg : MemCfg) (Mem : MemSig clk mem_cfg)
    (Data : ReaderSeamData ctx mem_cfg).

  (** The loader configuration, with the word type [D] unified to the memory's
      word type [mem_cfg.D]. **Unfiltered** (no [: LoaderParams ctx]
      constraint) so that [Lcfg.D] stays **transparent** (definitionally
      [mem_cfg.D]); a filtered module would make [Lcfg.D] opaque and break the
      conversion with [Mem.mem]. Rocq checks [Lcfg] satisfies [LoaderParams
      ctx] at the use site. *)
  Module Lcfg.
    Definition le := Data.le.
    Definition D := mem_cfg.D.
  End Lcfg.

  Module Rd : MemoryReaderSig clk ctx Lcfg.
    Definition t := Mem.t.
    Definition mem (s : t) (a : nat) : Lcfg.D := Mem.mem s a.
    Definition decode (w : Lcfg.D) : option (PreparedAgent ctx.A ctx.P) := Data.decode w.

    (** The pure read: read the word at [a], decode it. It changes no state. *)
    Definition read (s : t) (a : nat) : t * option (PreparedAgent ctx.A ctx.P) :=
      (s, Data.decode (Mem.mem s a)).

    (**************************************************************************)
    (** ** The clocked port (the read port driven, the write port idle) *)

    Definition step (s : t) (r : option nat) : t := Mem.step s r None.
    Definition read_out (s : t) (r : option nat) : option Lcfg.D := Mem.read_out s r None.
    Definition in_flight (s : t) : bool := Mem.in_flight_read s.
    Definition cycle_bound (s : t) (r : option nat) : nat := mem_cfg.read_lat.

    Lemma progress (s : t) (a : nat) :
        exists n, n <= cycle_bound s (Some a) /\
          read_out (iter (fun s' => step s' (Some a)) n s) (Some a) <> None.
    Proof.
      pose proof (Mem.progress_read s a None) as Hp.
      destruct Hp as [n [Hn Hro]].
      exists n.
      split.
      - (* n <= cycle_bound s (Some a) = mem_cfg.read_lat. *)
        unfold cycle_bound.
        exact Hn.
      - (* read_out ... <> None: transfer Mem.progress_read (write port idle). *)
        unfold read_out, step.
        change (Mem.read_out (iter (fun s' : Mem.t => Mem.step s' (Some a) None) n s) (Some a) None <> None).
        exact Hro.
    Qed.

    (**************************************************************************)
    (** ** The contract — the two laws *)

    Lemma read_correct (s : t) (a : nat) :
        (match read s a with
         | (_, Some pa) => decode (mem s a) = Some pa
         | (_, None)    => decode (mem s a) = None
         end).
    Proof.
      unfold read, decode, mem.
      destruct (Data.decode (Mem.mem s a)) eqn:Hd.
      - cbn. reflexivity.
      - cbn. reflexivity.
    Qed.

    Lemma read_mem_stable (s s' : t) (a : nat) :
        fst (read s a) = s' -> forall b, mem s' b = mem s b.
    Proof.
      intros Hs' b.
      unfold read in Hs'. simpl in Hs'.
      subst s'.
      reflexivity.
    Qed.

    (** ** The [sig] waveform and the folded progress law (issue #92, S23).
        Restated from [MemoryReaderSig] (a signature's derived fields must
        be provided by an annotated module). *)
    Definition sig_state (a : nat) (s : t) : Rtl.sig t :=
      unfold s (fun st _ => step st (Some a)) (sig_const tt).

    Lemma sig_state_iter : forall (a : nat) (s : t) (k : nat),
      sig_state a s k = iter (fun s' => step s' (Some a)) k s.
    Proof. intros a s k. unfold sig_state. apply sig_iter. Qed.

    Lemma progress_sig : forall (s : t) (a : nat),
      LeadsTo (cycle_bound s (Some a))
        (fun k => k = 0)
        (fun k => read_out (sig_state a s k) (Some a) <> None).
    Proof.
      intros s a. unfold LeadsTo. intros k Hk0. subst k.
      destruct (progress s a) as [n [Hn Hout]].
      exists n. split; [lia|]. rewrite sig_state_iter. exact Hout.
    Qed.
  End Rd.
End MakeReaderSeam.

(** [WriterSeamData clk ctx mem_cfg Mem] bundles the **term** parameters the
    writer seam needs beyond the [Mem] and the shared context [ctx]: the pure
    [write] op (the [Mem] implementation's set op) together with its
    [write_correct] / [write_local] laws. The label type [A] and the encoding
    [P] come from the **shared compute-unit context** [ctx] (Option C, task
    #92). A [Module] functor cannot take term parameters, so they are bundled
    in a module the functor receives. *)
Module Type WriterSeamData (clk : ClockCfg) (ctx : ComputeUnitContext)
    (mem_cfg : MemCfg) (Mem : MemSig clk mem_cfg).
  Parameter write : Mem.t -> nat -> mem_cfg.D -> Mem.t.
  Parameter decode : mem_cfg.D -> option (PreparedAgent ctx.A ctx.P).
  Parameter write_correct : forall (s : Mem.t) (a : nat) (d : mem_cfg.D),
    Mem.mem (write s a d) a = d.
  Parameter write_local : forall (s : Mem.t) (a : nat) (d : mem_cfg.D) (b : nat),
    b <> a -> Mem.mem (write s a d) b = Mem.mem s b.
End WriterSeamData.

Module MakeWriterSeam (clk : ClockCfg) (ctx : ComputeUnitContext)
    (mem_cfg : MemCfg) (Mem : MemSig clk mem_cfg)
    (Data : WriterSeamData clk ctx mem_cfg Mem).

  (** The processor configuration, with the word type [D] unified to the
      memory's word type [mem_cfg.D]. **Unfiltered** (no [: ProcessorParams
      ctx] constraint) so that [Pcfg.D] stays **transparent** (definitionally
      [mem_cfg.D]); a filtered module would make [Pcfg.D] opaque and break the
      conversion with [Mem.mem]. Rocq checks [Pcfg] satisfies [ProcessorParams
      ctx] at the use site. The label type and the encoding come from the
      shared context [ctx] (Option C, task #92). *)
  Module Pcfg.
    Definition D := mem_cfg.D.
  End Pcfg.

  Module Wr : MemoryWriterSig clk ctx Pcfg.
    Definition t := Mem.t.
    Definition mem (s : t) (a : nat) : Pcfg.D := Mem.mem s a.

    (** The pure write: the [Mem] implementation's set op (the [Mem] is a
        clocked machine with no pure set op, so it is supplied as a parameter). *)
    Definition write (s : t) (a : nat) (d : Pcfg.D) : t := Data.write s a d.
    Definition decode (w : Pcfg.D) : option (PreparedAgent ctx.A ctx.P) := Data.decode w.

    (**************************************************************************)
    (** ** The clocked port (the write port driven, the read port idle) *)

    Definition step (s : t) (r : option (nat * Pcfg.D)) : t := Mem.step s None r.
    Definition write_out (s : t) (r : option (nat * Pcfg.D)) : bool := Mem.write_out s None r.
    Definition in_flight (s : t) : bool := Mem.in_flight_write s.
    Definition cycle_bound (s : t) (r : option (nat * Pcfg.D)) : nat := mem_cfg.write_lat.

    Lemma progress (s : t) (a : nat) (d : Pcfg.D) :
        exists n, n <= cycle_bound s (Some (a, d)) /\
          write_out (iter (fun s' => step s' (Some (a, d))) n s) (Some (a, d)) = true.
    Proof.
      pose proof (Mem.progress_write s a d None) as Hp.
      destruct Hp as [n [Hn Hwo]].
      exists n.
      split.
      - (* n <= cycle_bound s (Some (a, d)) = mem_cfg.write_lat. *)
        unfold cycle_bound.
        exact Hn.
      - (* write_out ... = true: transfer Mem.progress_write (read port idle). *)
        unfold write_out, step.
        change (Mem.write_out (iter (fun s' : Mem.t => Mem.step s' None (Some (a, d))) n s) None (Some (a, d)) = true).
        exact Hwo.
    Qed.

    (**************************************************************************)
    (** ** The contract — the two laws (the supplied pure-write laws) *)

    Lemma write_correct (s : t) (a : nat) (d : Pcfg.D) :
        mem (write s a d) a = d.
    Proof.
      unfold mem, write.
      exact (Data.write_correct s a d).
    Qed.

    Lemma write_local (s : t) (a : nat) (d : Pcfg.D) :
        forall b, b <> a -> mem (write s a d) b = mem s b.
    Proof.
      intros b Hb.
      unfold mem, write.
      exact (Data.write_local s a d b Hb).
    Qed.

    (** ** The [sig] waveform and the folded progress law (issue #92, S24).
        Restated from [MemoryWriterSig] (a signature's derived fields must
        be provided by an annotated module). *)
    Definition sig_state (a : nat) (d : Pcfg.D) (s : t) : Rtl.sig t :=
      unfold s (fun st _ => step st (Some (a, d))) (sig_const tt).

    Lemma sig_state_iter : forall (a : nat) (d : Pcfg.D) (s : t) (k : nat),
      sig_state a d s k = iter (fun s' => step s' (Some (a, d))) k s.
    Proof. intros a d s k. unfold sig_state. apply sig_iter. Qed.

    Lemma progress_sig : forall (s : t) (a : nat) (d : Pcfg.D),
      LeadsTo (cycle_bound s (Some (a, d)))
        (fun k => k = 0)
        (fun k => write_out (sig_state a d s k) (Some (a, d)) = true).
    Proof.
      intros s a d. unfold LeadsTo. intros k Hk0. subst k.
      destruct (progress s a d) as [n [Hn Hout]].
      exists n. split; [lia|]. rewrite sig_state_iter. exact Hout.
    Qed.
  End Wr.
End MakeWriterSeam.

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

(** The **reducer** requester's auxiliary state (issue #76, generalized from
    the two-alloc [Waiting1]/[Waiting2]/[Ready] to a variable count):
    [Allocating (n, sizes, first)] — [n] is the number of agents allocated so
    far (the progress counter), [sizes] the list of per-agent sizes still to
    allocate (one per RHS agent, in order), and [first] the base of the first
    allocation so far ([None] before any [AOk]); [AllocDone (n, b)] — all
    agents allocated, [n] the total count and [b] the first base ([0] when
    [sizes] was initially empty, so no allocation ever happened). The request
    pops the head of [sizes]; on [AOk] the count is incremented and the size
    list shortened; when [sizes] is empty the state is [AllocDone], carrying
    the retained first base. The first base is retained because [CtlReduce]
    seeds [Reducer.init] with it (65-T3); later bases remain untracked
    (the allocator clause is count/trajectory-form). *)
Inductive reducer_rq_aux :=
  Allocating of nat * list nat * option nat | AllocDone of nat * nat.

(** [keep_first first b] retains the first base: an already-retained [first]
    is kept, otherwise the new base [b] becomes the first base. *)
Definition keep_first (first : option nat) (b : nat) : option nat :=
  match first with
  | Some _ => first
  | None => Some b
  end.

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
Module MakeLoaderRequester (clk : ClockCfg) (ctx : ComputeUnitContext)
    (loader_cfg : LoaderParams ctx).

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

  (** [progress_loaded]: a [progress] of at least 1 means the requester
      has loaded a pair (consumer: 65-T3 [ctl_get_done_loaded], [seed_load]). *)
  Lemma progress_loaded (a : t) :
    1 <=? progress a = true -> exists p, a = Loaded p.
  Proof. destruct a; simpl; discriminate || eauto. Qed.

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
    protocol. The auxiliary state tracks the variable-count allocation loop
    (issue #76, A7b): [Allocating (n, sizes, first)] carries the number [n]
    of agents allocated so far, the per-agent sizes [sizes] still to
    allocate (one per RHS agent, in order), and the retained first base
    [first]; [AllocDone (n, b)] carries the total count [n] and the first
    base [b]. On the first [AOk base], [first] becomes [Some base] and is
    never replaced by later [AOk]s; [AOom] leaves the state unchanged
    (retry). The reducer's machine state is carried externally (by the
    controller / composite machine), not here. The retained first base is
    exposed through the [allocated_base] window. *)
Module MakeReducerRequester (clk : ClockCfg).

  (** The auxiliary state (issue #76, generalized from the two-alloc
      [Waiting1]/[Waiting2]/[Ready] to a variable count): [Allocating (n,
      sizes, first)] — [n] is the number of agents allocated so far (the
      progress counter), [sizes] the list of per-agent sizes still to
      allocate (one per RHS agent, in order), and [first] the retained first
      base ([None] before any [AOk]); [AllocDone (n, b)] — all agents
      allocated, [n] the total count and [b] the retained first base. The
      reducer's machine state is carried externally (by the controller /
      composite machine), not here. [t] is the top-level [reducer_rq_aux]
      inductive (defined outside the module so its constructors are
      accessible to the composite machine, S4). *)
  Definition t := reducer_rq_aux.

  (** [step] is the Moore per-cycle advance. It is the identity except that it
      **finalizes** the transaction: when the size list is exhausted
      ([Allocating (n, nil, first)]) the state moves to [AllocDone (n, b)]
      where [b] is the retained first base, or [0] when no allocation
      happened ([first = None]) (the [ctl_alloc_done] exit condition). This
      is needed because [consume] (which also finalizes) is only invoked on a
      protocol [Done], which requires a pending request; with an empty size
      list there is no request, so the finalize must happen here.
      [req_stable] still holds: the finalizing state has [req = None]. *)
  Definition step (s : t) : t :=
    match s with
    | Allocating (n, nil, first) =>
        AllocDone (n, match first with Some b => b | None => 0 end)
    | _ => s
    end.

  Definition req (s : t) : option nat :=
    match s with
    | Allocating (_, size :: _, _) => Some size
    | Allocating (_, nil, _) => None
    | AllocDone _ => None
    end.

  Definition consume (s : t) (resp : AllocRes) : t :=
    match s, resp with
    | Allocating (n, size :: sizes, first), Allocator.AOk base =>
        Allocating (S n, sizes, keep_first first base)
    | Allocating (n, size :: sizes, first), Allocator.AOom =>
        Allocating (n, size :: sizes, first)
    | Allocating (n, nil, first), _ =>
        AllocDone (n, match first with Some b => b | None => 0 end)
    | AllocDone (n, b), _ => AllocDone (n, b)
    end.

  Definition progress (s : t) : nat :=
    match s with
    | Allocating (n, _, _) => n
    | AllocDone (n, _) => n
    end.

  Lemma req_stable (s : t) : req s <> None -> req (step s) = req s.
  Proof.
    intros H.
    destruct s as [[[n l] first] | [n b]].
    - destruct l as [sz |]; cbn.
      + reflexivity.
      + reflexivity.
    - cbn in *. exfalso; apply H; reflexivity.
  Qed.

  (** First-base retention by [consume] / [step]: the first [AOk] base is
      retained, later [AOk]s never replace it, and finalization carries the
      retained base (or [0] when none was ever allocated). *)
  Lemma consume_first_base_none (n : nat) (size : nat) (sizes : list nat)
      (base : nat) :
    consume (Allocating (n, size :: sizes, None)) (Allocator.AOk base) =
    Allocating (S n, sizes, Some base).
  Proof. cbn. reflexivity. Qed.

  Lemma consume_first_base_some (n : nat) (size : nat) (sizes : list nat)
      (b base : nat) :
    consume (Allocating (n, size :: sizes, Some b)) (Allocator.AOk base) =
    Allocating (S n, sizes, Some b).
  Proof. cbn. reflexivity. Qed.

  Lemma step_first_base_some (n : nat) (b : nat) :
    step (Allocating (n, nil, Some b)) = AllocDone (n, b).
  Proof. cbn. reflexivity. Qed.

  Lemma step_first_base_none (n : nat) :
    step (Allocating (n, nil, None)) = AllocDone (n, 0).
  Proof. cbn. reflexivity. Qed.

  Lemma consume_allocdone_stable (n b : nat) (resp : AllocRes) :
    consume (AllocDone (n, b)) resp = AllocDone (n, b).
  Proof. destruct resp; reflexivity. Qed.

  (** Window: the allocated (first) base, exposed for the composite machine.
      While allocating, the retained first base ([None] before the first
      [AOk]); once done, the final first base. *)
  Definition allocated_base (s : t) : option nat :=
    match s with
    | Allocating (_, _, first) => first
    | AllocDone (_, b) => Some b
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
    * The **joint state** [state] is [ChannelPhase * Rq.t * Stor.t * Rd.t]: the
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
    (ctx : ComputeUnitContext)
    (ap_alloc_cfg : RegionCfg) (ap_alloc : AllocatorSig clk ap_alloc_cfg)
    (ap_mem_cfg : MemCfg) (ap_mem : MemSig clk ap_mem_cfg)
    (Stor : ActivePairsStorageSig clk ap_alloc_cfg ap_alloc ap_mem_cfg ap_mem)
    (loader_cfg : LoaderParams ctx) (Rd : MemoryReaderSig clk ctx loader_cfg).
  Module Rq := MakeLoaderRequester clk ctx loader_cfg.
  Module Rp := MakeGetResponder clk ap_alloc_cfg ap_alloc ap_mem_cfg ap_mem Stor.

  Definition state : Type := ChannelPhase * Rq.t * Stor.t * Rd.t.

  Definition phase_of (st : state) : ChannelPhase :=
    match st with (ph, _, _, _) => ph end.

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


  (** ** The [ChannelBody] / [ChannelSig] view (issue #92, S32). *)
  Module Body : ChannelBody p_get WidthGet Rq Rp.
    Definition Snap : Type := Stor.t * Rd.t.
    Definition state := state.
    Definition phase_of := phase_of.
    Definition pstep := pstep.
    Definition PQ (rq : Rq.t) (snap : Snap) (live : Rp.t) (k : nat) :=
      PQ rq (fst snap) (snd snap) live k.
    Definition resp_valid := Rp.resp_valid.
    Lemma PQ_step : forall (rq : Rq.t) (snap : Snap) (live : Rp.t) (k : nat),
      PQ rq snap live (S k)
        = (fst (pstep (fst (PQ rq snap live k)) (snd (PQ rq snap live k))),
           Rp.step (snd (PQ rq snap live k))
             (snd (pstep (fst (PQ rq snap live k)) (snd (PQ rq snap live k))))).
    Proof.
      intros rq snap live k. destruct snap as [stor0 rd0].
      unfold PQ, pstep. simpl.
      destruct (ProtoGet.PQ rq stor0 rd0 live k) as [st resp] eqn:E.
      cbn [fst snd]. destruct (ProtoGet.pstep st resp) as [st' rin]. reflexivity.
    Qed.
    Lemma pprogress : forall (rq : Rq.t) (snap : Snap) (live : Rp.t)
        (r : p_get.R),
      Rq.req rq = Some r -> Rp.in_flight live = false ->
      exists c, c <= Rp.cycle_bound live (Some r) + 1 /\
        phase_of (fst (PQ rq snap live c)) = Done /\ c > 0 /\
        snd (PQ rq snap live (c - 1))
          = iter (fun s' => Rp.step s' (Some r)) (c - 1) live.
    Proof.
      intros rq snap live r Hreq Hidle. destruct snap as [stor0 rd0].
      destruct (pprogress rq stor0 rd0 live r Hreq Hidle)
        as [c [Hc [Hdone [Hpos [Hsnd _]]]]].
      exists c. split; [exact Hc|]. split.
      - unfold is_done_at in Hdone. simpl in Hdone.
        unfold PQ. simpl.
        destruct (ProtoGet.PQ rq stor0 rd0 live c) as [st resp] eqn:E.
        unfold ProtoGet.state in *. destruct st as [a b].
        destruct a as [a1 b1]. destruct a1 as [ph rq'].
        simpl in Hdone. simpl.
        destruct ph; try (exfalso; exact Hdone). reflexivity.
      - split; [exact Hpos|]. exact Hsnd.
    Qed.
    Definition correct (base live : Rp.t) (r : p_get.R) (s : p_get.S)
        (n : nat)
        (Hout : Rp.out (iter (fun s' => Rp.step s' (Some r)) n live)
          (Some r) = Some s) :
      resp_valid base (iter (fun s' => Rp.step s' (Some r)) n live)
        (Some r) s :=
      Rp.correct base (iter (fun s' => Rp.step s' (Some r)) n live)
        (Some r) s Hout.
  End Body.

  Module Sig := MakeChannelSig clk p_get WidthGet Rq Rp Body.

End ProtoGet.

(**************************************************************************)

(** [ProtoAlloc] is the **alloc** protocol, **generalized** (D1): the reducer
    (requester) drives the allocator's alloc port (responder). The reducer
    requests one block per RHS agent (in order); the allocator responds with
    [AOk base] or [AOom]; the first base is retained by the requester and
    exposed through its [allocated_base] window (the reducer's machine state
    is carried externally).
    * The **joint state** [state] is [ChannelPhase * Rq.t * Alloc.t]: the protocol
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

  Definition state : Type := ChannelPhase * Rq.t * Alloc.t.

  Definition phase_of (st : state) : ChannelPhase :=
    match st with (ph, _, _) => ph end.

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


  (** ** The [ChannelBody] / [ChannelSig] view (issue #92, S32). *)
  Module Body : ChannelBody p_alloc WidthAlloc Rq Rp.
    Definition Snap : Type := Alloc.t.
    Definition state := state.
    Definition phase_of := phase_of.
    Definition pstep := pstep.
    Definition PQ (rq : Rq.t) (snap : Snap) (live : Rp.t) (k : nat) :=
      PQ rq snap live k.
    Definition resp_valid := Rp.resp_valid.
    Lemma PQ_step : forall (rq : Rq.t) (snap : Snap) (live : Rp.t) (k : nat),
      PQ rq snap live (S k)
        = (fst (pstep (fst (PQ rq snap live k)) (snd (PQ rq snap live k))),
           Rp.step (snd (PQ rq snap live k))
             (snd (pstep (fst (PQ rq snap live k)) (snd (PQ rq snap live k))))).
    Proof.
      intros rq snap live k.
      unfold PQ, pstep. simpl.
      destruct (ProtoAlloc.PQ rq snap live k) as [st resp] eqn:E.
      cbn [fst snd]. destruct (ProtoAlloc.pstep st resp) as [st' rin]. reflexivity.
    Qed.
    Lemma pprogress : forall (rq : Rq.t) (snap : Snap) (live : Rp.t)
        (r : p_alloc.R),
      Rq.req rq = Some r -> Rp.in_flight live = false ->
      exists c, c <= Rp.cycle_bound live (Some r) + 1 /\
        phase_of (fst (PQ rq snap live c)) = Done /\ c > 0 /\
        snd (PQ rq snap live (c - 1))
          = iter (fun s' => Rp.step s' (Some r)) (c - 1) live.
    Proof.
      intros rq snap live r Hreq Hidle.
      destruct (pprogress rq snap live r Hreq Hidle)
        as [c [Hc [Hdone [Hpos [Hsnd [_ _]]]]]].
      exists c. split; [exact Hc|]. split.
      - unfold is_done_at in Hdone. simpl in Hdone.
        unfold PQ. simpl.
        destruct (ProtoAlloc.PQ rq snap live c) as [st resp] eqn:E.
        unfold ProtoAlloc.state in *. destruct st as [a b].
        destruct a as [ph rq'].
        simpl in Hdone. simpl.
        destruct ph; try (exfalso; exact Hdone). reflexivity.
      - split; [exact Hpos|]. exact Hsnd.
    Qed.
    Definition correct (base live : Rp.t) (r : p_alloc.R) (s : p_alloc.S)
        (n : nat)
        (Hout : Rp.out (iter (fun s' => Rp.step s' (Some r)) n live)
          (Some r) = Some s) :
      resp_valid base (iter (fun s' => Rp.step s' (Some r)) n live)
        (Some r) s :=
      Rp.correct base (iter (fun s' => Rp.step s' (Some r)) n live)
        (Some r) s Hout.
  End Body.

  Module Sig := MakeChannelSig clk p_alloc WidthAlloc Rq Rp Body.

End ProtoAlloc.

(**************************************************************************)

(** [ProtoSave] is the **save** protocol, **generalized** (D1): the processor
    (requester) drives the storage's save port (responder). The processor saves
    the boundary pair [(a1, a2)]; the storage responds with an ack ([SaveRes]).
    The processor's state is carried externally (by the composite machine).
    * The **joint state** [state] is [ChannelPhase * Rq.t * Stor.t]: the protocol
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

  Definition state : Type := ChannelPhase * Rq.t * Stor.t.

  Definition phase_of (st : state) : ChannelPhase :=
    match st with (ph, _, _) => ph end.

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
        phase_of (fst (PQ rq stor0 live_stor c)) = Done /\ c > 0 /\
        snd (PQ rq stor0 live_stor (c - 1))
          = iter (fun s' : Stor.t => Rp.step s' (Some r)) (c - 1) live_stor.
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
    assert (PREFIX : forall c, (forall c', c' < c -> ~ is_done c') ->
             is_done c \/ in_hw c).
    { intros c Hprem. induction c as [|k IH].
      - right.
        exists rq.
        split.
        { left. simpl. reflexivity. }
        { split.
          { assumption. }
          { simpl. reflexivity. } }
      - assert (Hnotdone : ~ is_done k).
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
          { left.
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
          { right.
            exists (Rq.step reqc).
            split.
            { right.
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
              { rewrite <- Hreqc.
                apply (Rq.req_stable reqc).
                intro Hn.
                rewrite Hreqc in Hn.
                discriminate Hn. }
              { destruct (PQ rq stor0 live_stor k) as [st_k resp_k] eqn:Hdestr.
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
    (* MIN: if there is a Done below n, there is a FIRST Done below n. *)
    assert (MIN : forall n, (exists c, c < n /\ is_done c) ->
             exists c, c < n /\ is_done c /\ forall c', c' < c -> ~ is_done c').
    { intros n Hn.
      revert Hn.
      induction n as [|n IHn].
      - intros Hn0.
        destruct Hn0 as [c Hc].
        destruct Hc as [Hclt _].
        exfalso. lia.
      - intros Hn.
        destruct (classic (is_done n)) as [Hdn | Hndn].
        + destruct (classic (exists c, c < n /\ is_done c)) as [Hearlier | Hno_earlier].
          { apply IHn in Hearlier.
            destruct Hearlier as [c Hc].
            destruct Hc as [Hclt [Hcdone Hcfirst]].
            exists c.
            split. { lia. }
            split. { exact Hcdone. }
            { exact Hcfirst. } }
          { exists n.
            split. { lia. }
            split. { exact Hdn. }
            { intros c' Hclt.
              intro Hd.
              apply Hno_earlier.
              exists c'.
              split; assumption. } }
        + assert (Hn' : exists c, c < n /\ is_done c).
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
    (* is_done -> phase_of = Done, and is_done -> c > 0. *)
    assert (Hdone_phase : forall c, is_done c ->
             phase_of (fst (PQ rq stor0 live_stor c)) = Done).
    { intros c Hcdone.
      unfold is_done in Hcdone.
      destruct (PQ rq stor0 live_stor c) as [st resp] eqn:E.
      unfold state in *. destruct st as [a b].
      destruct a as [ph rq'].
      simpl in Hcdone. simpl.
      destruct ph; try (exfalso; exact Hcdone). reflexivity. }
    assert (Hdone_pos : forall c, is_done c -> c > 0).
    { intros c Hcdone. destruct c as [|c].
      - exfalso. unfold is_done in Hcdone. simpl in Hcdone. exact Hcdone.
      - lia. }
    set (B := Rp.cycle_bound live_stor (Some r)).
    assert (Hprog : exists n0, n0 <= B /\ Rp.out (iter f n0 live_stor) (Some r) <> None).
    { apply Rp.progress. discriminate. }
    destruct Hprog as [n0 Hn0].
    destruct Hn0 as [Hn0b Hn0out].
    destruct (classic (exists c, c < n0 /\ is_done c)) as [Hearly | Hnoearly].
    - apply MIN in Hearly.
      destruct Hearly as [c Hc].
      destruct Hc as [Hclt [Hcdone Hcfirst]].
      assert (Hcpos : c > 0) by (apply Hdone_pos; exact Hcdone).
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
      split. { lia. }
      split. { apply Hdone_phase. exact Hcdone. }
      split. { apply Hdone_pos. exact Hcdone. }
      exact Hrespc.
    - assert (Hnoearly' : forall c, c < n0 -> ~ is_done c).
      { intros c Hc.
        intro Hd.
        apply Hnoearly.
        exists c.
        split; assumption. }
      assert (HPREFIX : is_done n0 \/ in_hw n0).
      { apply PREFIX. assumption. }
      destruct HPREFIX as [Hdone | Hinhw].
      + exists n0.
        split. { lia. }
        split. { apply Hdone_phase. exact Hdone. }
        split. { apply Hdone_pos. exact Hdone. }
        assert (Hn0pos : n0 > 0) by (apply Hdone_pos; exact Hdone).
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
        exact Hrespc.
      + destruct Hinhw as [reqn0 Hrest1].
        destruct Hrest1 as [Hpn0 Hrest2].
        destruct Hrest2 as [Hreqn0 Hrespn0].
        exists (S n0).
        assert (Hsub : S n0 - 1 = n0).
        { cbn. rewrite Nat.sub_0_r. reflexivity. }
        rewrite Hsub.
        split. { lia. }
        split.
        { destruct (PQ rq stor0 live_stor n0) as [st_n0 resp_n0] eqn:Hdestr.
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
            { simpl. reflexivity. }
            { exfalso. apply Hn0out. reflexivity. } }
          { rewrite Hpn0wait. simpl.
            rewrite Hrespn0. simpl.
            rewrite Hreqn0. simpl.
            destruct (Rp.out (iter f n0 live_stor) (Some r)) eqn:Hout.
            { simpl. reflexivity. }
            { exfalso. apply Hn0out. reflexivity. } } }
        split. { lia. }
        exact Hrespn0.
  Qed.



  (** ** The [ChannelBody] / [ChannelSig] view (issue #92, S32). *)
  Module Body : ChannelBody p_save WidthSave Rq Rp.
    Definition Snap : Type := Stor.t.
    Definition state := state.
    Definition phase_of := phase_of.
    Definition pstep := pstep.
    Definition PQ (rq : Rq.t) (snap : Snap) (live : Rp.t) (k : nat) :=
      PQ rq snap live k.
    Definition resp_valid := Rp.resp_valid.
    Lemma PQ_step : forall (rq : Rq.t) (snap : Snap) (live : Rp.t) (k : nat),
      PQ rq snap live (S k)
        = (fst (pstep (fst (PQ rq snap live k)) (snd (PQ rq snap live k))),
           Rp.step (snd (PQ rq snap live k))
             (snd (pstep (fst (PQ rq snap live k)) (snd (PQ rq snap live k))))).
    Proof.
      intros rq snap live k.
      unfold PQ, pstep. simpl.
      destruct (ProtoSave.PQ rq snap live k) as [st resp] eqn:E.
      cbn [fst snd]. destruct (ProtoSave.pstep st resp) as [st' rin]. reflexivity.
    Qed.
    Lemma pprogress : forall (rq : Rq.t) (snap : Snap) (live : Rp.t)
        (r : p_save.R),
      Rq.req rq = Some r -> Rp.in_flight live = false ->
      exists c, c <= Rp.cycle_bound live (Some r) + 1 /\
        phase_of (fst (PQ rq snap live c)) = Done /\ c > 0 /\
        snd (PQ rq snap live (c - 1))
          = iter (fun s' => Rp.step s' (Some r)) (c - 1) live.
    Proof.
      intros rq snap live r Hreq Hidle.
      destruct (pprogress rq snap live r Hreq Hidle)
        as [c [Hc [Hdone [Hpos Hsnd]]]].
      exists c. split; [exact Hc|]. split.
      - exact Hdone.
      - split; [exact Hpos|]. exact Hsnd.
    Qed.
    Definition correct (base live : Rp.t) (r : p_save.R) (s : p_save.S)
        (n : nat)
        (Hout : Rp.out (iter (fun s' => Rp.step s' (Some r)) n live)
          (Some r) = Some s) :
      resp_valid base (iter (fun s' => Rp.step s' (Some r)) n live)
        (Some r) s :=
      Rp.correct base (iter (fun s' => Rp.step s' (Some r)) n live)
        (Some r) s Hout.
  End Body.

  Module Sig := MakeChannelSig clk p_save WidthSave Rq Rp Body.

End ProtoSave.

(**************************************************************************)

(** [ProtoFree] is the **free** protocol, **generalized** (D1): the free
    requester (a small auxiliary-state machine, NOT a part) drives the
    allocator's free port (responder). The requester presents [Some (base,
    size)] on the free port **twice** (once for Free1, once for Free2); the
    allocator responds with an ack ([unit]) each time.
    * The **joint state** [state] is [ChannelPhase * Rq.t * Alloc.t]: the protocol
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

  Definition state : Type := ChannelPhase * Rq.t * Alloc.t.

  Definition phase_of (st : state) : ChannelPhase :=
    match st with (ph, _, _) => ph end.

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


  (** ** The [ChannelBody] / [ChannelSig] view (issue #92, S32). *)
  Module Body : ChannelBody p_free WidthFree Rq Rp.
    Definition Snap : Type := Alloc.t.
    Definition state := state.
    Definition phase_of := phase_of.
    Definition pstep := pstep.
    Definition PQ (rq : Rq.t) (snap : Snap) (live : Rp.t) (k : nat) :=
      PQ rq snap live k.
    Definition resp_valid := Rp.resp_valid.
    Lemma PQ_step : forall (rq : Rq.t) (snap : Snap) (live : Rp.t) (k : nat),
      PQ rq snap live (S k)
        = (fst (pstep (fst (PQ rq snap live k)) (snd (PQ rq snap live k))),
           Rp.step (snd (PQ rq snap live k))
             (snd (pstep (fst (PQ rq snap live k)) (snd (PQ rq snap live k))))).
    Proof.
      intros rq snap live k.
      unfold PQ, pstep. simpl.
      destruct (ProtoFree.PQ rq snap live k) as [st resp] eqn:E.
      cbn [fst snd]. destruct (ProtoFree.pstep st resp) as [st' rin]. reflexivity.
    Qed.
    Lemma pprogress : forall (rq : Rq.t) (snap : Snap) (live : Rp.t)
        (r : p_free.R),
      Rq.req rq = Some r -> Rp.in_flight live = false ->
      exists c, c <= Rp.cycle_bound live (Some r) + 1 /\
        phase_of (fst (PQ rq snap live c)) = Done /\ c > 0 /\
        snd (PQ rq snap live (c - 1))
          = iter (fun s' => Rp.step s' (Some r)) (c - 1) live.
    Proof.
      intros rq snap live r Hreq Hidle.
      destruct (pprogress rq snap live r Hreq Hidle)
        as [c [Hc [Hdone [Hpos [Hsnd [_ _]]]]]].
      exists c. split; [exact Hc|]. split.
      - unfold is_done_at in Hdone. simpl in Hdone.
        unfold PQ. simpl.
        destruct (ProtoFree.PQ rq snap live c) as [st resp] eqn:E.
        unfold ProtoFree.state in *. destruct st as [a b].
        destruct a as [ph rq'].
        simpl in Hdone. simpl.
        destruct ph; try (exfalso; exact Hdone). reflexivity.
      - split; [exact Hpos|]. exact Hsnd.
    Qed.
    Definition correct (base live : Rp.t) (r : p_free.R) (s : p_free.S)
        (n : nat)
        (Hout : Rp.out (iter (fun s' => Rp.step s' (Some r)) n live)
          (Some r) = Some s) :
      resp_valid base (iter (fun s' => Rp.step s' (Some r)) n live)
        (Some r) s :=
      Rp.correct base (iter (fun s' => Rp.step s' (Some r)) n live)
        (Some r) s Hout.
  End Body.

  Module Sig := MakeChannelSig clk p_free WidthFree Rq Rp Body.

End ProtoFree.

(**************************************************************************)
(** ** The wiring map (issue #92, S29d) *)

(** [ComputeUnitProto] is the **protocol layer** of the connector — the single
    composition point together with [Core] (the datapath layer). This section
    presents the protocol-layer wiring **top-to-bottom** so the composition
    reads as one unit; the datapath-layer wiring (the [reg_en] enables and the
    part data-flow edges) is presented symmetrically in [Core].

    **Top — the controller FSM ([MakeController]).** The controller is the
    central sequencer (DECIDE-16): it owns the phase ([cu_ctl]) and the
    protocol-local state ([cu_proto]), ticks the **active** part every cycle
    ([cu_drive]) until the transaction completes, then advances the phase
    ([cu_step]). The transaction sequence is [get → prepare → alloc×2 → reduce
    → apply → free×2 → save]. The controller and the four protocol handshake
    FSMs **stay in this module** (issue #92 decision 2): they are the
    composition point, not a per-phase concern.

    **Middle — the four protocol handshake FSMs.** The controller instantiates
    the four protocols as sub-modules: [PG] (get, [ProtoGet]), [PA] (alloc,
    [ProtoAlloc]), [PS] (save, [ProtoSave]), [PF] (free, [ProtoFree]). Each is
    a **requester/responder handshake**: the requester's auxiliary state drives
    the responder part via the protocol's [pstep] (which takes the joint state
    **and** the live responder state, per D2). The controller's [cu_drive]
    applies the active protocol's [pstep] and steps the responder part with the
    resulting port input (the other port held idle).

    **The four [ChannelSig] instances (S32).** Each protocol carries a
    [ChannelSig] instance — [ProtoGet.Sig] / [ProtoAlloc.Sig] / [ProtoSave.Sig]
    / [ProtoFree.Sig] — that packages the protocol's [ChannelBody] (the joint
    [PQ] trajectory + the [pprogress] law) under the channel abstraction
    (direction, data width, [width_pos]). These are the **folded** view of the
    protocol handshakes: each [progress_sig] is the LTL form consumed by the
    global law (S30).

    **Bottom — the datapath layer ([Core]).** The controller drives the
    datapath parts (storage, allocator, loader, reducer, processor) through the
    [reg_en] enables and the part data-flow edges; the [wiring_*] laws relate
    the gated part waveforms to the part-step trajectories. See [Core] for the
    symmetric datapath-layer wiring map.
*)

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
    [CtlIdle → CtlGet → CtlPrepare → CtlAlloc → CtlReduce →
     CtlApply → CtlFree1 → CtlFree2 → CtlSave → CtlIdle]. The [CtlAlloc]
    phase (issue #76) is a **variable-count loop**: the alloc protocol runs
    once per RHS agent (the protocol's [Done] phase auto-resets to
    [CheckReady]), and the phase is exited when the requester's auxiliary
    state reaches [AllocDone]. The [CtlFree1]/[CtlFree2] phases remain a fixed
    two-step (the LHS is exactly the active pair). *)
Inductive ctl_phase :=
  | CtlIdle | CtlGet | CtlPrepare | CtlAlloc
  | CtlReduce | CtlApply | CtlFree1 | CtlFree2 | CtlSave.

(**************************************************************************)

(** [MemoryBridge] is the [Wr]-to-[Rd] memory bridge (issue #65, T6): the
    Loader reads through [Rd] while the Processor writes through [Wr], and
    the two memory signatures carry independent data types ([loader_cfg.D]
    vs [proc_cfg.D]). A bridge instance states that the two data types are
    equal ([D_eq]), maps a writer state to a reader state ([rd_of_wr]), and
    that the reader's memory view of the mapped state agrees with the
    writer's memory view, transported along [D_eq] ([rd_of_wr_mem]). The
    bridge is threaded through the controller / core / infra / [CU*] functors
    (accepted, currently unused inside [MakeController]); commit 2 of T6
    seeds the Loader from it. *)
Module Type MemoryBridge (clk : ClockCfg) (ctx : ComputeUnitContext)
    (loader_cfg : LoaderParams ctx) (proc_cfg : ProcessorParams ctx)
    (Rd : MemoryReaderSig clk ctx loader_cfg)
    (Wr : MemoryWriterSig clk ctx proc_cfg).
  Parameter D_eq : proc_cfg.D = loader_cfg.D.
  Parameter rd_of_wr : Wr.t -> Rd.t.
  Definition transport_wr (d : proc_cfg.D) : loader_cfg.D :=
    match D_eq in _ = X return X with eq_refl => d end.
  Parameter rd_of_wr_mem : forall (w : Wr.t) (a : nat),
    Rd.mem (rd_of_wr w) a = transport_wr (Wr.mem w a).
  (** Decoding is preserved by the transport (65-S1b). *)
  Parameter decode_transport : forall (d : proc_cfg.D),
    Rd.decode (transport_wr d) = Wr.decode d.
End MemoryBridge.

(** [MakeController] packages the controller FSM over the six parts + the two
    active-pairs components (the active-pairs allocator + memory). The parts'
    state types are **opaque** (from the part Sigs), so the composite
    state [cu_state] is defined in a module that carries the parts as
    parameters. The FSM components ([cu_state], [cu_init], the completion
    predicates, [ctl_next_phase], [cu_step]) and the phase-transition
    invariants live here. *)
Module MakeController (clk : ClockCfg)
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
    (agent_size : AgentSizeSig) (agent_tag : AgentTag ctx agent_size).

  (**************************************************************************)
  (** ** The protocol instantiations (D1 / D2) *)

  (** The four [Proto*] functors are instantiated over the controller's parts:
      [PG] (get), [PA] (alloc), [PS] (save), [PF] (free). Each carries the
      protocol's **joint state** (the protocol phase + the requester's auxiliary
      state + the per-transaction snapshot) and its [pstep] (which takes the
      joint state **and** the live responder state, per D2). The composite
      machine (S4) drives the active part via these [pstep]s. *)
  Module PG := ProtoGet clk ctx ap_alloc_cfg ApAlloc ap_mem_cfg ApMem Stor loader_cfg Rd.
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
    cu_rhs   : Rhs.state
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
      (pa1 pa2 : PreparedAgent ctx.A ctx.P) : cu_state :=
    mkCuState
      CtlIdle
      PLNone
      Alloc.init
      Stor.init
      (Loader.init (0, 0) rs0)
      (Reducer.init pa1 pa2 0)
      (Processor.init (mkApplyDesc nil nil) wr0 Stor.init)
      Rhs.init.

  (** [proto_consistent st] is the **consistency invariant** tying the
      controller phase [cu_ctl st] to the protocol-local state [cu_proto st]:
      the active protocol's joint state is present exactly when the controller
      is in that protocol's phase.
        * [cu_ctl = CtlGet] → [cu_proto = PLGet _]
        * [cu_ctl] in {CtlIdle, CtlPrepare, CtlReduce, CtlApply} → [cu_proto = PLNone]
        * [cu_ctl] in {CtlAlloc, CtlAlloc} → [cu_proto = PLAlloc _]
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
    | CtlAlloc,   PLAlloc _ => True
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
      reducer's [Allocating] / [AllocDone] state), if the alloc protocol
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
      populated **and** the [Rhs] part has emitted the RHS sizes (the
      [CtlPrepare → CtlAlloc] transition condition, issue #76, A7b). *)
  Definition ctl_prepare_done (st : cu_state) : bool :=
    match Loader.out (cu_load st) with
    | None => false
    | Some _ =>
      match Rhs.out (cu_rhs st) with
      | None => false
      | Some _ => true
      end
    end.

  (** [ctl_alloc_done st] is [true] when the [alloc] protocol has allocated
      every RHS agent: the alloc protocol's requester auxiliary state is
      [AllocDone] (the [CtlAlloc → CtlReduce] transition condition, issue #76).
      While the state is [Allocating _] the protocol keeps looping (its [Done]
      phase auto-resets to [CheckReady] for the next agent). *)
  Definition ctl_alloc_done (st : cu_state) : bool :=
    match alloc_aux st with
    | Some (AllocDone _) => true
    | _ => false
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
    | CtlPrepare => if ctl_prepare_done st then CtlAlloc else CtlPrepare
    | CtlAlloc   => if ctl_alloc_done st then CtlReduce else CtlAlloc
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

  (** [rhs_input st] is the [Rhs] part's input this cycle: the LHS label
      pair [(pa_label pa1, pa_label pa2)] when the loader has handled the
      pair successfully ([PPair]), else [None] (no input — the loader has
      not handled the pair yet, or handled it as a failure). Defined here
      (issue #76, A7b); consumed by [cu_drive]'s [CtlPrepare] arm. *)
  Definition rhs_input (st : cu_state) : option (ctx.A * ctx.A) :=
    match Loader.out (cu_load st) with
    | Some (PPair _ _ pa1 pa2) => Some (pa_label pa1, pa_label pa2)
    | _ => None
    end.

  (** [alloc_sizes st] is the per-agent size list for the alloc protocol,
      derived from the [Rhs] part's [out] window (the previous phase's
      result, [CtlPrepare]): the [rsi_per_agent] list of the emitted
      [RhsSizesInfo], or [nil] when [Rhs] has not emitted yet. [init_alloc_proto]
      reads this list (one size per RHS agent, issue #76, A7b). *)
  Definition alloc_sizes (st : cu_state) : list nat :=
    match Rhs.out (cu_rhs st) with
    | Some info => rsi_per_agent info
    | None => nil
    end.

  (** [free_target st] is the [(base, size)] for the free protocol, derived
      from the loader's fetched pair (65-T7): if the loader has produced a
      [PPair], the base is the first **LHS** agent [a1] of the fetched pair
      (retained via [Loader.fetched_pair]) and the size is the
      **agent-size oracle**'s size of that agent,
      [agent_size.size (agent_tag.tag (pa_label pa1))], for the first
      prepared agent [pa1] of the pair; otherwise, the target is [(0, 0)].
      Freeing only the LHS agent (not a live RHS agent) keeps the freed
      block reusable without stale decode; the second LHS agent leaks,
      as before. The oracle's [size_bounded] guardrail bounds the freed
      size by [agent_size.size_bound] (see [free_target_size_bounded]).
      Guard (65-T8): free only when [Reducer.result (cu_red st)] is
      [Some _]; when it is [None] (no rule fired) the LHS pair is still
      live, so free nothing: [(0, 0)]. *)
  Definition free_target (st : cu_state) : nat * nat :=
    match Reducer.result (cu_red st),
          Loader.out (cu_load st), Loader.fetched_pair (cu_load st) with
    | Some _, Some (PPair _ _ pa1 _), (a1, _) =>
        (a1, agent_size.size (agent_tag.tag (pa_label pa1)))
    | _, _, _ => (0, 0)
    end.

  (** [free_target_size_bounded]: when a rule has fired (the reducer
      has produced a result) and the loader has produced a [PPair],
      the freed size is bounded by the oracle's [size_bound]. *)
  Lemma free_target_size_bounded (st : cu_state) (rr : ReductionResult ctx.A ctx.P)
      (pa1 pa2 : PreparedAgent ctx.A ctx.P) :
    Reducer.result (cu_red st) = Some rr ->
    Loader.out (cu_load st) = Some (PPair ctx.A ctx.P pa1 pa2) ->
    snd (free_target st) <= agent_size.size_bound.
  Proof.
    intros Hres Hout. unfold free_target. rewrite Hres, Hout.
    destruct (Loader.fetched_pair (cu_load st)) as [a1 a2]. simpl.
    apply agent_size.size_bounded.
  Qed.

  (** [free_target_size_positive]: when a rule has fired (the reducer
      has produced a result) and the loader has produced a [PPair],
      the freed size is positive (the oracle's [size_positive] guardrail). *)
  Lemma free_target_size_positive (st : cu_state) (rr : ReductionResult ctx.A ctx.P)
      (pa1 pa2 : PreparedAgent ctx.A ctx.P) :
    Reducer.result (cu_red st) = Some rr ->
    Loader.out (cu_load st) = Some (PPair ctx.A ctx.P pa1 pa2) ->
    0 < snd (free_target st).
  Proof.
    intros Hres Hout. unfold free_target. rewrite Hres, Hout.
    destruct (Loader.fetched_pair (cu_load st)) as [a1 a2]. simpl.
    apply agent_size.size_positive.
  Qed.

  (** [result_to_apply_desc rr] is the [ApplyDesc] of a reduction result
      [rr]: its new nodes and rewiring. Defined here (before [save_pair],
      which uses it) rather than with the dependent-part seeding below. *)
  Definition result_to_apply_desc (rr : ReductionResult ctx.A ctx.P) : ApplyDesc ctx.A ctx.P :=
    mkApplyDesc (rr_nodes rr) (rr_rewire rr).

  (** [save_pair st] is the first boundary pair [(a1, a2)] of the delta for
      the save protocol, derived from the reducer's [result] window (the
      previous phase's result, [CtlFree2]): when the reducer has produced a
      result, it is the first pair of
      [Processor.new_boundary_pairs (result_to_apply_desc rr)] for that
      result; when the delta has no boundary pairs (or there is no result),
      the pair is [(0, 0)] — the one junk pair tolerated by the [CtlIdle]
      storage clause (see 65-S1). *)
  Definition save_pair (st : cu_state) : nat * nat :=
    match Reducer.result (cu_red st) with
    | Some rr => match Processor.new_boundary_pairs (result_to_apply_desc rr) with
                 | (a1, a2) :: _ => (a1, a2)
                 | nil => (0, 0)
                 end
    | None => (0, 0)
    end.

  Lemma save_pair_boundary (st : cu_state) (rr : ReductionResult ctx.A ctx.P) :
    Reducer.result (cu_red st) = Some rr ->
    Processor.new_boundary_pairs (result_to_apply_desc rr) <> nil ->
    In (save_pair st) (Processor.new_boundary_pairs (result_to_apply_desc rr)).
  Proof.
    intros Hres Hne. unfold save_pair. rewrite Hres.
    destruct (Processor.new_boundary_pairs (result_to_apply_desc rr))
      as [|[a1 a2] rest] eqn:E.
    - contradiction.
    - simpl. left. reflexivity.
  Qed.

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
    (CheckReady, NotLoaded, cu_stor st, Loader.rd_state (cu_load st)).

  (** [init_alloc_proto st] is the initial joint state of the alloc protocol
      (entered from [CtlPrepare]): phase [CheckReady], aux state
      [Allocating (0, alloc_sizes st, None)] (issue #76, A7b: one size per RHS
      agent, from the [Rhs] part's [out] window; no base allocated yet),
      snapshot = the allocator state. *)
  Definition init_alloc_proto (st : cu_state) : PA.state :=
    (CheckReady, Allocating (0, alloc_sizes st, None), cu_alloc st).

  (** [init_free_proto st] is the initial joint state of the free protocol
      (entered from [CtlApply]): phase [CheckReady], aux state
      [FreePending (free_target st)], snapshot = the allocator state. *)
  Definition init_free_proto (st : cu_state) : PF.state :=
    (CheckReady, FreePending (free_target st), cu_alloc st).

  (** [init_save_proto st] is the initial joint state of the save protocol
      (entered from [CtlFree2]): phase [CheckReady], aux state
      [NotSaved (save_pair st)], snapshot = the storage state. *)
  Definition init_save_proto (st : cu_state) : PS.state :=
    (CheckReady, NotSaved (save_pair st), cu_stor st).

  (**************************************************************************)
  (** ** The drive step (S4) *)

  (** [cu_drive st] drives the **active** part for one cycle: for a protocol
      phase ([CtlGet] / [CtlAlloc] / [CtlAlloc] / [CtlFree1] / [CtlFree2] /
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
          (cu_load st) (cu_red st) (cu_proc st) (cu_rhs st)
    | CtlPrepare, PLNone =>
        mkCuState CtlPrepare PLNone (cu_alloc st) (cu_stor st)
          (Loader.step (cu_load st)) (cu_red st) (cu_proc st)
          (Rhs.step (cu_rhs st) (rhs_input st))
    | CtlAlloc, (PLAlloc ast) =>
        let (ast', resp_in) := PA.pstep ast (cu_alloc st) in
        let alloc' := Alloc.step (cu_alloc st) resp_in None in
        mkCuState CtlAlloc (PLAlloc ast') alloc' (cu_stor st)
          (cu_load st) (cu_red st) (cu_proc st) (cu_rhs st)
    | CtlReduce, PLNone =>
        mkCuState CtlReduce PLNone (cu_alloc st) (cu_stor st) (cu_load st)
          (Reducer.step (cu_red st)) (cu_proc st) (cu_rhs st)
    | CtlApply, PLNone =>
        mkCuState CtlApply PLNone (cu_alloc st) (cu_stor st) (cu_load st)
          (cu_red st) (Processor.step (cu_proc st)) (cu_rhs st)
    | CtlFree1, (PLFree frst) =>
        let (frst', resp_in) := PF.pstep frst (cu_alloc st) in
        let alloc' := Alloc.step (cu_alloc st) None resp_in in
        mkCuState CtlFree1 (PLFree frst') alloc' (cu_stor st)
          (cu_load st) (cu_red st) (cu_proc st) (cu_rhs st)
    | CtlFree2, (PLFree frst) =>
        let (frst', resp_in) := PF.pstep frst (cu_alloc st) in
        let alloc' := Alloc.step (cu_alloc st) None resp_in in
        mkCuState CtlFree2 (PLFree frst') alloc' (cu_stor st)
          (cu_load st) (cu_red st) (cu_proc st) (cu_rhs st)
    | CtlSave, (PLSave sst) =>
        let (sst', resp_in) := PS.pstep sst (cu_stor st) in
        let stor' := Stor.step (cu_stor st) None resp_in in
        mkCuState CtlSave (PLSave sst') (cu_alloc st) stor'
          (cu_load st) (cu_red st) (cu_proc st) (cu_rhs st)
    | _, _ => st
    end.

  (** ** Dependent-part seeding (65-T3) *)

  (** [seed_load st] seeds the loader from the driven get protocol: when
      the protocol has loaded a pair [(p)], the loader is (re-)initialized
      on that pair with the reader state derived from the **current**
      processor writer state ([Bridge.rd_of_wr (Processor.wr_state
      (cu_proc st))]) — not from the frozen snapshot [rd0] in the [PLGet]
      joint state; otherwise the loader state is carried unchanged. *)
  Definition seed_load (st : cu_state) : Loader.state :=
    match cu_proto st with
    | PLGet (_, Loaded p, _, _) =>
        Loader.init p (Bridge.rd_of_wr (Processor.wr_state (cu_proc st)))
    | _ => cu_load st end.

  (** [cu_drive_cu_proc_get]: in [CtlGet], [cu_drive] carries [cu_proc]
      unchanged (only the get protocol and the storage are stepped). *)
  Lemma cu_drive_cu_proc_get (st : cu_state) :
    cu_ctl st = CtlGet ->
    Processor.wr_state (cu_proc (cu_drive st)) =
    Processor.wr_state (cu_proc st).
  Proof.
    intros H. unfold cu_drive. rewrite H.
    destruct (cu_proto st) as [| gst | | |]; cbn [cu_proc];
      try reflexivity.
    destruct (PG.pstep gst (cu_stor st)) as [gst' resp_in]; reflexivity.
  Qed.

  (** [cu_drive_cu_proc_carry]: in every phase except [CtlApply], [cu_drive]
      carries [cu_proc] unchanged (only [CtlApply] steps the processor), so
      the writer state is carried too. *)
  Lemma cu_drive_cu_proc_carry (st : cu_state) :
    cu_ctl st <> CtlApply ->
    Processor.wr_state (cu_proc (cu_drive st)) =
    Processor.wr_state (cu_proc st).
  Proof.
    intros Hne. unfold cu_drive.
    destruct (cu_ctl st) eqn:Hctl.
    all: destruct (cu_proto st) as [| gst | ast | frst | sst]; try reflexivity.
    all: cbn [cu_proc].
    all: try (destruct (PG.pstep gst (cu_stor st)); reflexivity).
    all: try (destruct (PA.pstep ast (cu_alloc st)); reflexivity).
    all: try (destruct (PF.pstep frst (cu_alloc st)); reflexivity).
    all: try (destruct (PS.pstep sst (cu_stor st)); reflexivity).
    exfalso. apply Hne. reflexivity.
  Qed.

  (** [seed_red st] seeds the reducer from the driven loader / alloc
      protocol: when the loader produced a [PPair] and the alloc protocol
      finished with first base [ba], the reducer is (re-)initialized on
      that pair and base; otherwise the reducer state is carried. *)
  Definition seed_red (st : cu_state) : Reducer.state :=
    match Loader.out (cu_load st), alloc_aux st with
    | Some (PPair _ _ pa1 pa2), Some (AllocDone (_, ba)) => Reducer.init pa1 pa2 ba
    | _, _ => cu_red st end.

  (** [seed_proc st] always (re-)initializes the processor on the driven
      state: on a reducer [result] it applies the result's delta, on
      [None] an empty delta; in both cases the writer state is threaded
      from the current processor and the storage is the driven one. *)
  Definition seed_proc (st : cu_state) : Processor.state :=
    match Reducer.result (cu_red st) with
    | Some rr => Processor.init (result_to_apply_desc rr) (Processor.wr_state (cu_proc st)) (cu_stor st)
    | None => Processor.init (mkApplyDesc nil nil) (Processor.wr_state (cu_proc st)) (cu_stor st) end.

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
      existing protocol ([CtlAlloc → CtlAlloc], [CtlFree1 → CtlFree2]), the
      joint state is carried unchanged. If the phase does not advance (the
      completion condition is not met), the driven state is returned unchanged.
      On a phase advance, the dependent part is seeded from the previous
      phase's result (65-T3): [CtlGet → CtlPrepare] seeds the loader via
      [seed_load] (fetched pair + reader state), [CtlAlloc → CtlReduce]
      seeds the reducer via [seed_red] (loaded pair + first allocation
      base), and [CtlReduce → CtlApply] seeds the processor via [seed_proc]
      (reduction result, or an empty delta on [None]); all other arms carry
      the part states unchanged. *)
  Definition cu_step (st : cu_state) : cu_state :=
    let st' := cu_drive st in
    match cu_ctl st' with
    | CtlIdle =>
        if ctl_has_reducible_pair st'
        then mkCuState CtlGet (PLGet (init_get_proto st'))
               (cu_alloc st') (cu_stor st') (cu_load st') (cu_red st')
               (cu_proc st') (cu_rhs st')
        else st'
    | CtlGet =>
        if ctl_get_done st'
        then mkCuState CtlPrepare PLNone
               (cu_alloc st') (cu_stor st') (seed_load st') (cu_red st')
               (cu_proc st') (cu_rhs st')
        else st'
    | CtlPrepare =>
        if ctl_prepare_done st'
        then mkCuState CtlAlloc (PLAlloc (init_alloc_proto st'))
               (cu_alloc st') (cu_stor st') (cu_load st') (cu_red st')
               (cu_proc st') (cu_rhs st')
        else st'
    | CtlAlloc =>
        if ctl_alloc_done st'
        then mkCuState CtlReduce PLNone
               (cu_alloc st') (cu_stor st') (cu_load st') (seed_red st')
               (cu_proc st') (cu_rhs st')
        else st'
    | CtlReduce =>
        if ctl_reduce_done st'
        then mkCuState CtlApply PLNone
               (cu_alloc st') (cu_stor st') (cu_load st') (cu_red st')
               (seed_proc st') (cu_rhs st')
        else st'
    | CtlApply =>
        if ctl_apply_done st'
        then mkCuState CtlFree1 (PLFree (init_free_proto st'))
               (cu_alloc st') (cu_stor st') (cu_load st') (cu_red st')
               (cu_proc st') (cu_rhs st')
        else st'
    | CtlFree1 =>
        if ctl_free1_done st'
        then mkCuState CtlFree2 (cu_proto st')
               (cu_alloc st') (cu_stor st') (cu_load st') (cu_red st')
               (cu_proc st') (cu_rhs st')
        else st'
    | CtlFree2 =>
        if ctl_free2_done st'
        then mkCuState CtlSave (PLSave (init_save_proto st'))
               (cu_alloc st') (cu_stor st') (cu_load st') (cu_red st')
               (cu_proc st') (cu_rhs st')
        else st'
    | CtlSave =>
        mkCuState CtlIdle PLNone
          (cu_alloc st') (cu_stor st') (cu_load st') (cu_red st')
          (cu_proc st') (cu_rhs st')
    end.

  (**************************************************************************)
  (** ** Seed extraction and [cu_step] initialization lemmas (65-T3) *)

  (** [ctl_get_done_loaded]: a done get protocol has loaded a pair in
      its joint state. *)
  Lemma ctl_get_done_loaded (st : cu_state) :
    ctl_get_done st = true ->
    exists (phase : ChannelPhase) (stor : Stor.t) (rd : Rd.t) (p : nat * nat),
      cu_proto st = PLGet (phase, Loaded p, stor, rd).
  Proof.
    intros Hdone. unfold ctl_get_done, get_aux in Hdone.
    destruct (cu_proto st) as [| [[[phase rq] stor] rd] | | |] eqn:E;
      simpl in Hdone; try discriminate.
    destruct (PG.Rq.progress_loaded rq Hdone) as [p Hp]. subst rq.
    exists phase, stor, rd, p. reflexivity.
  Qed.

  (** [ctl_alloc_done_allocdone]: a done alloc protocol has finished
      with an [AllocDone] auxiliary state. *)
  Lemma ctl_alloc_done_allocdone (st : cu_state) :
    ctl_alloc_done st = true ->
    exists (n : nat) (ba : nat), alloc_aux st = Some (AllocDone (n, ba)).
  Proof.
    intros Hdone. unfold ctl_alloc_done, alloc_aux in Hdone.
    destruct (cu_proto st) as [| | [[phase rq] alloc] | |] eqn:E;
      simpl in Hdone; try discriminate.
    destruct rq as [[[n sizes] first] | [n ba]]; simpl in Hdone;
      try discriminate.
    exists n, ba. unfold alloc_aux. rewrite E. reflexivity.
  Qed.

  (** [seed_load_loaded]: on a loaded get joint state, [seed_load]
      re-initializes the loader on the fetched pair. *)
  Lemma seed_load_loaded (st : cu_state) (phase : ChannelPhase) (stor : Stor.t)
      (p : nat * nat) :
    forall rd : Rd.t, cu_proto st = PLGet (phase, Loaded p, stor, rd) ->
    seed_load st = Loader.init p
      (Bridge.rd_of_wr (Processor.wr_state (cu_proc st))).
  Proof. intros rd H. unfold seed_load. rewrite H. reflexivity. Qed.

  (** [seed_load_carry]: without a loaded get joint state, [seed_load]
      carries the loader state unchanged. *)
  Lemma seed_load_carry (st : cu_state) :
    (forall (phase : ChannelPhase) (stor : Stor.t) (rd : Rd.t) (p : nat * nat),
       cu_proto st <> PLGet (phase, Loaded p, stor, rd)) ->
    seed_load st = cu_load st.
  Proof.
    intros H. unfold seed_load.
    destruct (cu_proto st) as [| [[[phase rq] stor] rd] | | |] eqn:E;
      [reflexivity | | reflexivity | reflexivity | reflexivity].
    destruct rq as [| p].
    - reflexivity.
    - exfalso. apply (H phase stor rd p). reflexivity.
  Qed.

  (** [seed_red_ppair_allocdone]: on a loader [PPair] with an
      [AllocDone] auxiliary state, [seed_red] re-initializes the reducer
      on the pair and the first allocation base. *)
  Lemma seed_red_ppair_allocdone (st : cu_state)
      (pa1 pa2 : PreparedAgent ctx.A ctx.P) (n ba : nat) :
    Loader.out (cu_load st) = Some (PPair ctx.A ctx.P pa1 pa2) ->
    alloc_aux st = Some (AllocDone (n, ba)) ->
    seed_red st = Reducer.init pa1 pa2 ba.
  Proof.
    intros Ho Ha. unfold seed_red. rewrite Ho, Ha. reflexivity.
  Qed.

  (** [seed_red_carry]: without a loader [PPair] together with an
      [AllocDone] auxiliary state, [seed_red] carries the reducer state
      unchanged. *)
  Lemma seed_red_carry (st : cu_state) :
    ~ (exists (pa1 pa2 : PreparedAgent ctx.A ctx.P) (n ba : nat),
         Loader.out (cu_load st) = Some (PPair ctx.A ctx.P pa1 pa2) /\
         alloc_aux st = Some (AllocDone (n, ba))) ->
    seed_red st = cu_red st.
  Proof.
    intros H. unfold seed_red.
    destruct (Loader.out (cu_load st)) as [r |] eqn:Ho; [| reflexivity].
    destruct r as [pa1 pa2 |]; [| reflexivity].
    destruct (alloc_aux st) as [a |] eqn:Ha; [| reflexivity].
    destruct a as [[[n sizes] first] | [n ba]]; [reflexivity |].
    exfalso. apply H. exists pa1, pa2, n, ba. split; reflexivity.
  Qed.

  (** [seed_proc_result]: on a reducer result, [seed_proc]
      re-initializes the processor on the result's delta. *)
  Lemma seed_proc_result (st : cu_state) (rr : ReductionResult ctx.A ctx.P) :
    Reducer.result (cu_red st) = Some rr ->
    seed_proc st = Processor.init (result_to_apply_desc rr)
                                  (Processor.wr_state (cu_proc st)) (cu_stor st).
  Proof. intros H. unfold seed_proc. rewrite H. reflexivity. Qed.

  (** [seed_proc_none]: on no reducer result, [seed_proc]
      re-initializes the processor on an empty delta. *)
  Lemma seed_proc_none (st : cu_state) :
    Reducer.result (cu_red st) = None ->
    seed_proc st = Processor.init (mkApplyDesc nil nil)
                                  (Processor.wr_state (cu_proc st)) (cu_stor st).
  Proof. intros H. unfold seed_proc. rewrite H. reflexivity. Qed.

  (** [cu_step_loader_init]: a [CtlGet → CtlPrepare] step with a loaded
      get joint state seeds the loader on the fetched pair. *)
  Lemma cu_step_loader_init (st : cu_state) (phase : ChannelPhase) (stor : Stor.t)
      (p : nat * nat) :
    forall rd : Rd.t,
    cu_ctl (cu_drive st) = CtlGet ->
    ctl_get_done (cu_drive st) = true ->
    cu_proto (cu_drive st) = PLGet (phase, Loaded p, stor, rd) ->
    cu_load (cu_step st) = Loader.init p
      (Bridge.rd_of_wr (Processor.wr_state (cu_proc (cu_drive st)))).
  Proof.
    intros rd Hph Hdone Hproto.
    unfold cu_step. cbv zeta. rewrite Hph, Hdone.
    cbn [cu_load].
    rewrite (seed_load_loaded (cu_drive st) phase stor p rd Hproto).
    reflexivity.
  Qed.

  (** [cu_step_reducer_init]: a [CtlAlloc → CtlReduce] step with a loader
      [PPair] and an [AllocDone] auxiliary state seeds the reducer on
      the pair and the first allocation base. *)
  Lemma cu_step_reducer_init (st : cu_state)
      (pa1 pa2 : PreparedAgent ctx.A ctx.P) (n ba : nat) :
    cu_ctl (cu_drive st) = CtlAlloc ->
    ctl_alloc_done (cu_drive st) = true ->
    Loader.out (cu_load (cu_drive st)) = Some (PPair ctx.A ctx.P pa1 pa2) ->
    alloc_aux (cu_drive st) = Some (AllocDone (n, ba)) ->
    cu_red (cu_step st) = Reducer.init pa1 pa2 ba.
  Proof.
    intros Hph Hdone Ho Ha.
    unfold cu_step. cbv zeta. rewrite Hph, Hdone.
    cbn [cu_red].
    rewrite (seed_red_ppair_allocdone (cu_drive st) pa1 pa2 n ba Ho Ha).
    reflexivity.
  Qed.

  (** [cu_step_processor_init]: a [CtlReduce → CtlApply] step with a
      reducer result seeds the processor on the result's delta. *)
  Lemma cu_step_processor_init (st : cu_state) (rr : ReductionResult ctx.A ctx.P) :
    cu_ctl (cu_drive st) = CtlReduce ->
    ctl_reduce_done (cu_drive st) = true ->
    Reducer.result (cu_red (cu_drive st)) = Some rr ->
    cu_proc (cu_step st) = Processor.init (result_to_apply_desc rr)
                                          (Processor.wr_state (cu_proc (cu_drive st)))
                                          (cu_stor (cu_drive st)).
  Proof.
    intros Hph Hdone Hres.
    unfold cu_step. cbv zeta. rewrite Hph, Hdone.
    cbn [cu_proc].
    rewrite (seed_proc_result (cu_drive st) rr Hres).
    reflexivity.
  Qed.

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
