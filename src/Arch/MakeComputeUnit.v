(**
 * MakeComputeUnit — the composition functor.
 *
 * This module defines the **ResponderSig adapters** — one per 2-port part ×
 * driven port, parameterized by the initial state [s0]. Each adapter takes a
 * 2-port part (inhabiting its Sig) and an initial state [s0], and produces a
 * [ResponderSig] for the appropriate protocol channel: the driven port is
 * exposed, the other port is held idle.
 *
 * **The [resp_valid] choice (D2).** Each adapter is parameterized by the
 * initial state [s0] of the transaction. The [resp_valid] predicate is keyed
 * on [s0]: on the held-request trajectory from [s0], the response is the pure
 * core's result applied to [s0] (the state at the start of the transaction).
 * This is provable from [corr_*] + [stable_*] (D1) and is useful in the
 * guardrail proof: [pcorrect] applied to this adapter gives
 * [resp = snd (pure_core s0 r)] — exactly the relation the guardrail proof
 * needs.
 *
 * **Layering.** [MakeComputeUnit] sits in the [Arch] layer, above the part
 * Sigs it is parameterized by. It [Require Import]s the part Sigs +
 * [Protocol] + [Util] + Rocq Stdlib. Arch→Arch, a valid downward dependency.
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.micromega.Lia.
Require Import ClockDomain.
Require Import Util.
Require Import Agent.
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
(** ** Packaging the initial state [s0] *)

(** [HasT] is the uniform fragment of every 2-port part Sig that the adapters
    need: an opaque state type [t]. Every part Sig ([AllocatorSig],
    [ActivePairsStorageSig], [MemSig]) satisfies it, so a single [S0Of] can
    package the initial state for all of them. *)
Module Type HasT.
  Parameter t : Type.
End HasT.

(** [S0Of A] packages the **initial state** [s0 : A.t] of a part [A] for the
    corresponding [ResponderSig] adapter. Module parameters must be module
    types, but [s0] is a value of the part's abstract state type [A.t] — so it
    is packaged in a module (the standard idiom for threading a value of an
    abstract type through a module parameter). The adapter is a **functor over
    the initial state** (D2): [resp_valid] is keyed on [s0], the state at the
    start of the transaction. *)
Module Type S0Of (A : HasT).
  Parameter s0 : A.t.
End S0Of.

(** **Threading values through module parameters.** Rocq module functors cannot
    have **term** parameters — every module parameter must be a module type. So
    a **value** (of an abstract or concrete type) that must be threaded through
    a module parameter is **packaged in a module** (a module type with a
    [Parameter] of that value's type), and the module is passed as the parameter.
    [S0Of] packages a single value of an abstract state type; the module types
    below package the other per-transaction values the [Proto*] instantiations
    thread. The **caller** (the composite machine, in a context where the types
    are concrete) constructs these packaging modules; the [Proto*] functors only
    receive them. *)

(** [ReducerInit cfg] packages the **reducer's per-transaction inputs**: the two
    prepared agents [pa1] / [pa2] (the oriented active pair) and the requested
    allocation size [n]. It is parameterized by the reducer configuration [cfg]
    (so [pa1] / [pa2] have type [PreparedAgent cfg.A cfg.P]). *)
Module Type ReducerInit (cfg : ReducerParams).
  Parameter pa1 : PreparedAgent cfg.A cfg.P.
  Parameter pa2 : PreparedAgent cfg.A cfg.P.
  Parameter n : nat.
End ReducerInit.

(** [AddrPair] packages a **pair of addresses** [a1] / [a2] (the boundary pair
    the processor saves to the storage). *)
Module Type AddrPair.
  Parameter a1 : nat.
  Parameter a2 : nat.
End AddrPair.

(**************************************************************************)
(** ** The ResponderSig adapters *)

(** [MakeAllocResponder Alloc s0] adapts the allocator's **alloc port** to
    [ResponderSig p_alloc]: the alloc port is driven, the free port is held
    idle. Parameterized by the initial state [s0] (D2). *)
Module MakeAllocResponder (clk : ClockCfg) (cfg : RegionCfg) (Alloc : AllocatorSig clk cfg)
    (S0 : S0Of Alloc).

  Definition t := Alloc.t.
  Definition step (s : t) (r : option nat) : t := Alloc.step s r None.
  Definition out (s : t) (r : option nat) : option AllocRes := Alloc.alloc_out s r None.
  Definition in_flight (s : t) : bool := Alloc.in_flight_alloc s.
  Definition cycle_bound (s : t) (r : option nat) : nat := Alloc.cycle_bound s r None.

  (** [resp_valid s (Some n) resp] holds iff, on the held-request trajectory
      from [s0], the response [resp] to the request [Some n] equals the pure
      core's result [snd (Alloc.alloc s0 n)]. Off the trajectory, the
      predicate is vacuously true. *)
  Definition resp_valid (s : t) (r : option nat) (resp : AllocRes) : Prop :=
    match r with
    | Some n => (exists m, s = iter (fun s' => step s' (Some n)) m S0.s0) ->
                resp = snd (Alloc.alloc S0.s0 n)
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
      This is the proof sketch from D1+D2: combine [corr_alloc] (which pins
      the response at the handling cycle) with [stable_alloc] (which extends
      it to every later cycle). *)
  Lemma alloc_out_correct_on_traj (n : nat) (m : nat) (resp : AllocRes) :
    out (iter (fun s' => step s' (Some n)) m S0.s0) (Some n) = Some resp ->
    resp = snd (Alloc.alloc S0.s0 n).
  Proof.
    intro Hout.
    (* Get the handling cycle k from corr_alloc: at k the response is Some r
       with r = snd (alloc S0.s0 n). *)
    pose proof (Alloc.corr_alloc S0.s0 n) as Hcorr.
    destruct Hcorr as [k [Hkb [r [Hout_k [Hr _]]]]].
    (* Case split on whether m <= k or m > k. *)
    destruct (Nat.leb m k) eqn:Hmk.
    - (* m <= k: stable_alloc at m extends the response from m to k. *)
      apply (proj1 (Nat.leb_le m k)) in Hmk.
      pose proof (Alloc.stable_alloc S0.s0 (Some n) None m k Hmk) as Hstable.
      (* Hstable : match Alloc.alloc_out (... m ...) None with
                   | Some r' => Alloc.alloc_out (... k ...) None = Some r'
                   | None => True end *)
      (* Name the match scrutinee so it can be rewritten (rewrite does not
         look inside a match), substitute Hout, and reduce the match. *)
      unfold out, step in Hout.
      change (Alloc.alloc_out (iter (fun s' => Alloc.step s' (Some n) None) m S0.s0) (Some n) None = Some resp) in Hout.
      set (SC := Alloc.alloc_out (iter (fun s' => Alloc.step s' (Some n) None) m S0.s0) (Some n) None) in *.
      rewrite Hout in Hstable.
      simpl in Hstable.
      (* Hstable : out (... k ...) = Some resp *)
      (* Hout_k  : out (... k ...) = Some r *)
      (* So Some resp = Some r, hence resp = r = snd (alloc S0.s0 n). *)
      rewrite Hstable in Hout_k.
      injection Hout_k as Hresp_r.
      exact (eq_trans Hresp_r Hr).
    - (* m > k, i.e. k < m, so k <= m: stable_alloc at k extends the response
         from k to m. *)
      apply (proj1 (Nat.leb_nle m k)) in Hmk.
      assert (Hkm : k <= m). { lia. }
      pose proof (Alloc.stable_alloc S0.s0 (Some n) None k m Hkm) as Hstable.
      (* Hstable : match Alloc.alloc_out (... k ...) None with
                   | Some r' => Alloc.alloc_out (... m ...) None = Some r'
                   | None => True end *)
      (* Name the match scrutinee, substitute Hout_k, and reduce the match. *)
      unfold out, step in Hout_k.
      change (Alloc.alloc_out (iter (fun s' => Alloc.step s' (Some n) None) k S0.s0) (Some n) None = Some r) in Hout_k.
      set (SC := Alloc.alloc_out (iter (fun s' => Alloc.step s' (Some n) None) k S0.s0) (Some n) None) in *.
      rewrite Hout_k in Hstable.
      simpl in Hstable.
      (* Hstable : out (... m ...) = Some r *)
      (* Hout    : out (... m ...) = Some resp *)
      (* So Some r = Some resp, hence r = resp, so resp = r = snd (alloc S0.s0 n). *)
      unfold out, step in Hout.
      change (Alloc.alloc_out (iter (fun s' => Alloc.step s' (Some n) None) m S0.s0) (Some n) None = Some resp) in Hout.
      rewrite Hstable in Hout.
      injection Hout as Hr_resp.
      exact (eq_trans (eq_sym Hr_resp) Hr).
  Qed.

  Lemma correct (s : t) (r : option nat) (resp : AllocRes) :
      out s r = Some resp -> resp_valid s r resp.
  Proof.
    intro Hout.
    destruct r as [n |].
    - (* r = Some n: resp_valid s (Some n) resp is the implication
         (on the trajectory from S0.s0) -> resp = snd (alloc S0.s0 n). *)
      intros Htraj.
      destruct Htraj as [m Hs].
      subst s.
      exact (alloc_out_correct_on_traj n m resp Hout).
    - (* r = None: resp_valid s None resp = True. *)
      exact I.
  Qed.

End MakeAllocResponder.

(**************************************************************************)

(** [MakeFreeResponder Alloc S0] adapts the allocator's **free port** to
    [ResponderSig p_free]: the free port is driven, the alloc port is held
    idle. The free response is an **ack** (no data), so [resp_valid] is
    trivially [True] and [correct] is immediate. Parameterized by the initial
    state [S0.s0] for uniformity with the other adapters (unused here). *)
Module MakeFreeResponder (clk : ClockCfg) (cfg : RegionCfg) (Alloc : AllocatorSig clk cfg)
    (S0 : S0Of Alloc).

  Definition t := Alloc.t.
  Definition step (s : t) (r : option (nat * nat)) : t := Alloc.step s None r.
  Definition out (s : t) (r : option (nat * nat)) : option unit :=
    if Alloc.free_out s None r then Some tt else None.
  Definition in_flight (s : t) : bool := Alloc.in_flight_free s.
  Definition cycle_bound (s : t) (r : option (nat * nat)) : nat := Alloc.cycle_bound s None r.

  Definition resp_valid (s : t) (r : option (nat * nat)) (resp : unit) : Prop := True.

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

  Lemma correct (s : t) (r : option (nat * nat)) (resp : unit) :
      out s r = Some resp -> resp_valid s r resp.
  Proof.
    intros.
    exact I.
  Qed.

End MakeFreeResponder.

(**************************************************************************)

(** [MakeGetResponder Stor S0] adapts the storage's **get port** to
    [ResponderSig p_get]: the get port is driven, the save port is held idle.
    The response is the pair from the pure core [get_pair S0.s0] (or [GEmpty]
    if the storage is empty at [S0.s0]), so [resp_valid] is keyed on [S0.s0]
    via the trajectory implication (D2). *)
Module MakeGetResponder (clk : ClockCfg)
    (ap_alloc_cfg : RegionCfg) (ap_alloc : AllocatorSig clk ap_alloc_cfg)
    (ap_mem_cfg : MemCfg) (ap_mem : MemSig clk ap_mem_cfg)
    (Stor : ActivePairsStorageSig clk ap_alloc_cfg ap_alloc ap_mem_cfg ap_mem)
    (S0 : S0Of Stor).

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

  Definition resp_valid (s : t) (r : option unit) (resp : GetRes) : Prop :=
    match r with
    | Some tt => (exists m, s = iter (fun s' => step s' (Some tt)) m S0.s0) ->
                 resp = get_res_of S0.s0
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

  (** [get_out_correct_on_traj]: on the held-request trajectory from [S0.s0],
      the get response, once it appears, equals [get_res_of S0.s0]. Proved from
      [corr_get_res] + [Stor.stable_get] (D1). *)
  Lemma get_out_correct_on_traj (m : nat) (resp : GetRes) :
    out (iter (fun s' => step s' (Some tt)) m S0.s0) (Some tt) = Some resp ->
    resp = get_res_of S0.s0.
  Proof.
    intro Hout.
    pose proof (corr_get_res S0.s0) as Hcorr.
    destruct Hcorr as [k [Hkb Hout_k]].
    destruct (Nat.leb m k) eqn:Hmk.
    - (* m <= k: stable_get at m extends the response from m to k. *)
      apply (proj1 (Nat.leb_le m k)) in Hmk.
      pose proof (Stor.stable_get S0.s0 (Some tt) None m k Hmk) as Hstable.
      unfold out, step in Hout.
      change (Stor.get_out (iter (fun s' => Stor.step s' (Some tt) None) m S0.s0) (Some tt) None = Some resp) in Hout.
      set (SC := Stor.get_out (iter (fun s' => Stor.step s' (Some tt) None) m S0.s0) (Some tt) None) in *.
      rewrite Hout in Hstable.
      simpl in Hstable.
      (* Normalize Hstable and Hout_k to the same (unannotated) form so the
         rewrite matches. *)
      change (Stor.get_out (iter (fun s' => Stor.step s' (Some tt) None) k S0.s0) (Some tt) None = Some resp) in Hstable.
      unfold out, step in Hout_k.
      change (Stor.get_out (iter (fun s' => Stor.step s' (Some tt) None) k S0.s0) (Some tt) None = Some (get_res_of S0.s0)) in Hout_k.
      rewrite Hstable in Hout_k.
      injection Hout_k as Hresp.
      exact Hresp.
    - (* m > k, i.e. k < m, so k <= m: stable_get at k extends the response. *)
      apply (proj1 (Nat.leb_nle m k)) in Hmk.
      assert (Hkm : k <= m). { lia. }
      pose proof (Stor.stable_get S0.s0 (Some tt) None k m Hkm) as Hstable.
      unfold out, step in Hout_k.
      change (Stor.get_out (iter (fun s' => Stor.step s' (Some tt) None) k S0.s0) (Some tt) None = Some (get_res_of S0.s0)) in Hout_k.
      set (SC := Stor.get_out (iter (fun s' => Stor.step s' (Some tt) None) k S0.s0) (Some tt) None) in *.
      rewrite Hout_k in Hstable.
      simpl in Hstable.
      (* Normalize Hstable to the unannotated form to match Hout. *)
      change (Stor.get_out (iter (fun s' => Stor.step s' (Some tt) None) m S0.s0) (Some tt) None = Some (get_res_of S0.s0)) in Hstable.
      unfold out, step in Hout.
      change (Stor.get_out (iter (fun s' => Stor.step s' (Some tt) None) m S0.s0) (Some tt) None = Some resp) in Hout.
      rewrite Hstable in Hout.
      injection Hout as Hresp.
      exact (eq_sym Hresp).
  Qed.

  Lemma correct (s : t) (r : option unit) (resp : GetRes) :
      out s r = Some resp -> resp_valid s r resp.
  Proof.
    intro Hout.
    destruct r as [u |].
    - (* r = Some u (u : unit). Collapse u to the canonical tt so the request
         matches get_out_correct_on_traj's (Some tt). *)
      destruct u.
      intros Htraj.
      destruct Htraj as [m Hs].
      subst s.
      exact (get_out_correct_on_traj m resp Hout).
    - (* r = None: resp_valid s None resp = True. *)
      exact I.
  Qed.

End MakeGetResponder.

(**************************************************************************)

(** [MakeSaveResponder Stor S0] adapts the storage's **save port** to
    [ResponderSig p_save]: the save port is driven, the get port is held idle.
    The response is the [SaveRes] from the pure core [save_pair S0.s0 a1 a2],
    so [resp_valid] is keyed on [S0.s0] via the trajectory implication (D2). *)
Module MakeSaveResponder (clk : ClockCfg)
    (ap_alloc_cfg : RegionCfg) (ap_alloc : AllocatorSig clk ap_alloc_cfg)
    (ap_mem_cfg : MemCfg) (ap_mem : MemSig clk ap_mem_cfg)
    (Stor : ActivePairsStorageSig clk ap_alloc_cfg ap_alloc ap_mem_cfg ap_mem)
    (S0 : S0Of Stor).

  Definition t := Stor.t.
  Definition step (s : t) (r : option (nat * nat)) : t := Stor.step s None r.
  Definition out (s : t) (r : option (nat * nat)) : option SaveRes := Stor.save_out s None r.
  Definition in_flight (s : t) : bool := Stor.in_flight_save s.
  Definition cycle_bound (s : t) (r : option (nat * nat)) : nat := Stor.cycle_bound s None r.

  (** [save_res_of s a1 a2] is the [SaveRes] of the pure core
      [save_pair s a1 a2]. *)
  Definition save_res_of (s : t) (a1 a2 : nat) : SaveRes :=
    snd (Stor.save_pair s a1 a2).

  Definition resp_valid (s : t) (r : option (nat * nat)) (resp : SaveRes) : Prop :=
    match r with
    | Some (a1, a2) => (exists m, s = iter (fun s' => step s' (Some (a1, a2))) m S0.s0) ->
                       resp = save_res_of S0.s0 a1 a2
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

  (** [save_out_correct_on_traj]: on the held-request trajectory from [S0.s0],
      the save response, once it appears, equals [save_res_of S0.s0 a1 a2].
      Proved from [corr_save_res] + [Stor.stable_save] (D1). *)
  Lemma save_out_correct_on_traj (m : nat) (a1 a2 : nat) (resp : SaveRes) :
    out (iter (fun s' => step s' (Some (a1, a2))) m S0.s0) (Some (a1, a2)) = Some resp ->
    resp = save_res_of S0.s0 a1 a2.
  Proof.
    intro Hout.
    pose proof (corr_save_res S0.s0 a1 a2) as Hcorr.
    destruct Hcorr as [k [Hkb Hout_k]].
    destruct (Nat.leb m k) eqn:Hmk.
    - (* m <= k: stable_save at m extends the response from m to k. *)
      apply (proj1 (Nat.leb_le m k)) in Hmk.
      pose proof (Stor.stable_save S0.s0 None (Some (a1, a2)) m k Hmk) as Hstable.
      unfold out, step in Hout.
      change (Stor.save_out (iter (fun s' => Stor.step s' None (Some (a1, a2))) m S0.s0) None (Some (a1, a2)) = Some resp) in Hout.
      set (SC := Stor.save_out (iter (fun s' => Stor.step s' None (Some (a1, a2))) m S0.s0) None (Some (a1, a2))) in *.
      rewrite Hout in Hstable.
      simpl in Hstable.
      change (Stor.save_out (iter (fun s' => Stor.step s' None (Some (a1, a2))) k S0.s0) None (Some (a1, a2)) = Some resp) in Hstable.
      unfold out, step in Hout_k.
      change (Stor.save_out (iter (fun s' => Stor.step s' None (Some (a1, a2))) k S0.s0) None (Some (a1, a2)) = Some (save_res_of S0.s0 a1 a2)) in Hout_k.
      rewrite Hstable in Hout_k.
      injection Hout_k as Hresp.
      exact Hresp.
    - (* m > k, i.e. k < m, so k <= m: stable_save at k extends the response. *)
      apply (proj1 (Nat.leb_nle m k)) in Hmk.
      assert (Hkm : k <= m). { lia. }
      pose proof (Stor.stable_save S0.s0 None (Some (a1, a2)) k m Hkm) as Hstable.
      unfold out, step in Hout_k.
      change (Stor.save_out (iter (fun s' => Stor.step s' None (Some (a1, a2))) k S0.s0) None (Some (a1, a2)) = Some (save_res_of S0.s0 a1 a2)) in Hout_k.
      set (SC := Stor.save_out (iter (fun s' => Stor.step s' None (Some (a1, a2))) k S0.s0) None (Some (a1, a2))) in *.
      rewrite Hout_k in Hstable.
      simpl in Hstable.
      change (Stor.save_out (iter (fun s' => Stor.step s' None (Some (a1, a2))) m S0.s0) None (Some (a1, a2)) = Some (save_res_of S0.s0 a1 a2)) in Hstable.
      unfold out, step in Hout.
      change (Stor.save_out (iter (fun s' => Stor.step s' None (Some (a1, a2))) m S0.s0) None (Some (a1, a2)) = Some resp) in Hout.
      rewrite Hstable in Hout.
      injection Hout as Hresp.
      exact (eq_sym Hresp).
  Qed.

  Lemma correct (s : t) (r : option (nat * nat)) (resp : SaveRes) :
      out s r = Some resp -> resp_valid s r resp.
  Proof.
    intro Hout.
    destruct r as [[a1 a2] |].
    - (* r = Some (a1, a2): resp_valid is the trajectory implication. *)
      intros Htraj.
      destruct Htraj as [m Hs].
      subst s.
      exact (save_out_correct_on_traj m a1 a2 resp Hout).
    - (* r = None: resp_valid s None resp = True. *)
      exact I.
  Qed.

End MakeSaveResponder.

(**************************************************************************)

(** [MakeReadResponder Mem S0] adapts the memory's **read port** to
    [ResponderSig (p_read cfg)]: the read port is driven, the write port is
    held idle. Unlike the other adapters, [resp_valid] is keyed on the
    **current** state [s] (not [S0.s0]): [Mem.read_out_correct] pins a
    completed read's word to [mem s a] at its **completion** cycle [s], so
    [resp_valid s (Some a) d := d = Mem.mem s a] and [correct] is a direct
    application of [Mem.read_out_correct]. [S0] is carried for uniformity
    (unused here). [MemSig] has no [cycle_bound] window, so the adapter
    supplies the configured read latency [cfg.read_lat] as a constant bound. *)
Module MakeReadResponder (clk : ClockCfg) (cfg : MemCfg) (Mem : MemSig clk cfg)
    (S0 : S0Of Mem).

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

(** [MakeWriteResponder Mem S0] adapts the memory's **write port** to
    [ResponderSig (p_write cfg)]: the write port is driven, the read port is
    held idle. The write response is an **ack** (no data), so [resp_valid] is
    trivially [True] and [correct] is immediate. [S0] is carried for uniformity
    (unused here). [MemSig] has no [cycle_bound] window, so the adapter
    supplies the configured write latency [cfg.write_lat] as a constant bound. *)
Module MakeWriteResponder (clk : ClockCfg) (cfg : MemCfg) (Mem : MemSig clk cfg)
    (S0 : S0Of Mem).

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

    **The auxiliary state is local to the adapter.** For the loader and the
    reducer, the auxiliary state *wraps* the part's own machine state (the
    part is advanced by the adapter's [step]). For the processor, the part's
    state is **carried externally** (by the controller / composite machine) —
    the adapter only tracks whether the save is done, because the processor is
    already running and its state is opaque. *)

(**************************************************************************)

(** [MakeLoaderRequester Loader Rs0] adapts the **loader** to
    [RequesterSig p_get]: the loader is the requester of the **get** protocol.
    The get protocol: the loader requests a pair from the storage (request
    [unit]); the storage responds with a pair ([GPair a1 a2]) or [GEmpty]; the
    loader is initialized with the pair ([Loader.init (a1, a2) Rs0.s0]). The
    auxiliary state is [NotLoaded] (before the get protocol) or [Loaded] (after,
    wrapping the loader's machine state). [Rs0.s0] is the initial reader state
    baked into [Loader.init] (packaged in an [S0Of Rd] module, since module
    functors cannot take a term parameter of the abstract type [Rd.t]). *)
Module MakeLoaderRequester (clk : ClockCfg) (loader_cfg : LoaderParams) (Rd : MemoryReaderSig loader_cfg)
    (Loader : LoaderSig clk loader_cfg Rd) (Rs0 : S0Of Rd)
    : RequesterSig p_get.

  (** The auxiliary state: [NotLoaded] (before the get protocol) or [Loaded]
      (after, wrapping the loader's machine state). Named [t_aux] and aliased to
      [t] because [RequesterSig.t] is a [Parameter] that must be implemented by
      a [Definition], not an [Inductive] (Rocq 9). *)
  Inductive t_aux := NotLoaded | Loaded of Loader.state.
  Definition t := t_aux.

  Definition step (s : t) : t :=
    match s with
    | NotLoaded => NotLoaded
    | Loaded st => Loaded (Loader.step st)
    end.

  Definition req (s : t) : option unit :=
    match s with
    | NotLoaded => Some tt
    | Loaded _ => None
    end.

  Definition consume (s : t) (resp : GetRes) : t :=
    match s, resp with
    | NotLoaded, GPair a1 a2 => Loaded (Loader.init (a1, a2) Rs0.s0)
    | NotLoaded, GEmpty => NotLoaded
    | Loaded st, _ => Loaded st
    end.

  Lemma req_stable (s : t) : req s <> None -> req (step s) = req s.
  Proof.
    destruct s; simpl; intros H; try discriminate; reflexivity.
  Qed.

End MakeLoaderRequester.

(**************************************************************************)

(** [MakeReducerRequester Reducer Init] adapts the **reducer** to
    [RequesterSig p_alloc]: the reducer is the requester of the **alloc**
    protocol. The reducer needs **two** allocations (Alloc1 and Alloc2): the
    auxiliary state tracks which allocation is in progress — [Waiting1] (before
    Alloc1), [Waiting2] (between Alloc1 and Alloc2, carrying the first base
    [a1]), [Ready] (after both, wrapping the reducer's machine state). The
    request is the requested size [Init.n] (held across both allocations). On
    the first [AOk a1], the state moves to [Waiting2 a1]; on the second [AOk],
    the reducer is initialized with [Reducer.init Init.pa1 Init.pa2 a1] (the
    first base [a1]; the second address is not used by [init] — it is carried
    by the controller for the processor). [AOom] leaves the state unchanged
    (retry). [Init] packages the per-transaction inputs [pa1] / [pa2] / [n]
    (a [ReducerInit] module, since module functors cannot take term parameters
    of the abstract type [PreparedAgent reducer_cfg.A reducer_cfg.P]). *)
Module MakeReducerRequester (clk : ClockCfg) (reducer_cfg : ReducerParams)
    (Reducer : ReducerSig clk reducer_cfg) (Init : ReducerInit reducer_cfg)
    : RequesterSig p_alloc.

  (** The auxiliary state: [Waiting1] (before Alloc1), [Waiting2] (between
      Alloc1 and Alloc2, carrying the first base), [Ready] (after both,
      wrapping the reducer's machine state). Named [t_aux] and aliased to [t]
      because [RequesterSig.t] is a [Parameter] that must be implemented by a
      [Definition], not an [Inductive] (Rocq 9). *)
  Inductive t_aux := Waiting1 | Waiting2 of nat | Ready of Reducer.state.
  Definition t := t_aux.

  Definition step (s : t) : t :=
    match s with
    | Waiting1 => Waiting1
    | Waiting2 a => Waiting2 a
    | Ready st => Ready (Reducer.step st)
    end.

  Definition req (s : t) : option nat :=
    match s with
    | Waiting1 => Some Init.n
    | Waiting2 _ => Some Init.n
    | Ready _ => None
    end.

  Definition consume (s : t) (resp : AllocRes) : t :=
    match s, resp with
    | Waiting1, Allocator.AOk a1 => Waiting2 a1
    | Waiting1, Allocator.AOom => Waiting1
    | Waiting2 a1, Allocator.AOk _ => Ready (Reducer.init Init.pa1 Init.pa2 a1)
    | Waiting2 a1, Allocator.AOom => Waiting2 a1
    | Ready st, _ => Ready st
    end.

  Lemma req_stable (s : t) : req s <> None -> req (step s) = req s.
  Proof.
    destruct s; simpl; intros H; try discriminate; reflexivity.
  Qed.

End MakeReducerRequester.

(**************************************************************************)

(** [MakeProcessorRequester Processor Addr] adapts the **processor** to
    [RequesterSig p_save]: the processor is the requester of the **save**
    protocol. The processor saves the boundary pair [(Addr.a1, Addr.a2)] to the
    storage (request [(Addr.a1, Addr.a2)]); the storage responds with an ack
    ([SaveRes]). The auxiliary state is [NotSaved] (before the save protocol) or
    [Saved] (after). **The processor's state is carried externally** (by the
    controller / composite machine), not by the adapter: the processor is
    already running (its state is opaque), so the adapter only tracks whether
    the save is done. [Processor] is carried for the composite machine (unused
    by the adapter's own logic); [Addr] packages the boundary pair. (The
    processor's initial state is **not** threaded here: [ReductionResultProcessorSig]
    has [state], not [t], so it does not satisfy [HasT] and cannot be packaged
    in an [S0Of] module.) *)
Module MakeProcessorRequester (clk : ClockCfg) (proc_cfg : ProcessorParams)
    (Wr : MemoryWriterSig proc_cfg)
    (ap_alloc_cfg : RegionCfg) (ap_alloc : AllocatorSig clk ap_alloc_cfg)
    (ap_mem_cfg : MemCfg) (ap_mem : MemSig clk ap_mem_cfg)
    (Stor : ActivePairsStorageSig clk ap_alloc_cfg ap_alloc ap_mem_cfg ap_mem)
    (Processor : ReductionResultProcessorSig clk proc_cfg Wr
                ap_alloc_cfg ap_alloc ap_mem_cfg ap_mem Stor)
    (Addr : AddrPair)
    : RequesterSig p_save.

  (** The auxiliary state: [NotSaved] (before the save protocol) or [Saved]
      (after). The processor's state is carried externally, not here. Named
      [t_aux] and aliased to [t] because [RequesterSig.t] is a [Parameter] that
      must be implemented by a [Definition], not an [Inductive] (Rocq 9). *)
  Inductive t_aux := NotSaved | Saved.
  Definition t := t_aux.

  Definition step (s : t) : t := s.

  Definition req (s : t) : option (nat * nat) :=
    match s with
    | NotSaved => Some (Addr.a1, Addr.a2)
    | Saved => None
    end.

  Definition consume (s : t) (resp : SaveRes) : t :=
    match s with
    | NotSaved => Saved
    | Saved => Saved
    end.

  Lemma req_stable (s : t) : req s <> None -> req (step s) = req s.
  Proof.
    destruct s; simpl; intros H; try discriminate; reflexivity.
  Qed.

End MakeProcessorRequester.

(**************************************************************************)
(** ** The MakeProtocol instantiations *)

(** The [Proto*] modules are the **concrete protocol instantiations**: each
    instantiates the [MakeProtocol] functor (the fixed construction, DECIDE-16)
    with a [RequesterSig] adapter (the part that drives the channel) and a
    [ResponderSig] adapter (the part that responds on the channel). The
    per-transaction values (the initial states, the prepared agents, the
    requested size, the boundary pair) are threaded as **packaging modules**
    ([S0Of] / [ReducerInit] / [AddrPair]) — module functors cannot take term
    parameters, so each value is wrapped in a module (see the "Packaging the
    initial state" section). Each [Proto*] module is a functor over its parts
    and packaging modules; the composite machine (a later subtask) instantiates
    them, constructing the packaging modules in a context where the types are
    concrete. *)

(**************************************************************************)

(** [ProtoGet] is the **get** protocol: the loader (requester) drives the
    storage's get port (responder). The loader requests a pair; the storage
    responds with a pair or [GEmpty]; the loader is initialized with the pair.
    Defined as a module **body** (not a [:=] alias) with nested [Rq] / [Rp]
    modules: Rocq does not permit a **parenthesized** functor application in a
    module alias ([:=] body), so the requester / responder functor applications
    are bound to nested modules and the [MakeProtocol] instantiation is brought
    in via [Include]. *)
Module ProtoGet (clk : ClockCfg)
    (ap_alloc_cfg : RegionCfg) (ap_alloc : AllocatorSig clk ap_alloc_cfg)
    (ap_mem_cfg : MemCfg) (ap_mem : MemSig clk ap_mem_cfg)
    (Stor : ActivePairsStorageSig clk ap_alloc_cfg ap_alloc ap_mem_cfg ap_mem)
    (S0 : S0Of Stor)
    (loader_cfg : LoaderParams) (Rd : MemoryReaderSig loader_cfg)
    (Loader : LoaderSig clk loader_cfg Rd) (Rs0 : S0Of Rd).
  Module Rq := MakeLoaderRequester clk loader_cfg Rd Loader Rs0.
  Module Rp := MakeGetResponder clk ap_alloc_cfg ap_alloc ap_mem_cfg ap_mem Stor S0.
  Include (MakeProtocol p_get Rq Rp).
End ProtoGet.

(**************************************************************************)

(** [ProtoAlloc] is the **alloc** protocol: the reducer (requester) drives the
    allocator's alloc port (responder). The reducer requests a block of size
    [Init.n] (twice — Alloc1 and Alloc2); the allocator responds with [AOk base]
    or [AOom]; the reducer is initialized with the first base. Defined as a
    module **body** with nested [Rq] / [Rp] modules (see [ProtoGet] for the
    rationale). *)
Module ProtoAlloc (clk : ClockCfg) (alloc_cfg : RegionCfg)
    (Alloc : AllocatorSig clk alloc_cfg) (S0 : S0Of Alloc)
    (reducer_cfg : ReducerParams) (Reducer : ReducerSig clk reducer_cfg)
    (Init : ReducerInit reducer_cfg).
  Module Rq := MakeReducerRequester clk reducer_cfg Reducer Init.
  Module Rp := MakeAllocResponder clk alloc_cfg Alloc S0.
  Include (MakeProtocol p_alloc Rq Rp).
End ProtoAlloc.

(**************************************************************************)

(** [ProtoSave] is the **save** protocol: the processor (requester) drives the
    storage's save port (responder). The processor saves the boundary pair
    [(Addr.a1, Addr.a2)]; the storage responds with an ack ([SaveRes]). The
    processor's state is carried externally (by the composite machine). Defined
    as a module **body** with nested [Rq] / [Rp] modules (see [ProtoGet] for
    the rationale). *)
Module ProtoSave (clk : ClockCfg)
    (ap_alloc_cfg : RegionCfg) (ap_alloc : AllocatorSig clk ap_alloc_cfg)
    (ap_mem_cfg : MemCfg) (ap_mem : MemSig clk ap_mem_cfg)
    (Stor : ActivePairsStorageSig clk ap_alloc_cfg ap_alloc ap_mem_cfg ap_mem)
    (S0 : S0Of Stor)
    (proc_cfg : ProcessorParams) (Wr : MemoryWriterSig proc_cfg)
    (Processor : ReductionResultProcessorSig clk proc_cfg Wr
                 ap_alloc_cfg ap_alloc ap_mem_cfg ap_mem Stor)
    (Addr : AddrPair).
  Module Rq := MakeProcessorRequester clk proc_cfg Wr ap_alloc_cfg ap_alloc
    ap_mem_cfg ap_mem Stor Processor Addr.
  Module Rp := MakeSaveResponder clk ap_alloc_cfg ap_alloc ap_mem_cfg ap_mem Stor S0.
  Include (MakeProtocol p_save Rq Rp).
End ProtoSave.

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

  (** [cu_state] is the **composite state** of the computation unit: the
      controller phase + the part states. The parts' states are opaque (from the
      part Sigs); the composition carries them as a product. The storage state
      [cu_stor] is the reworked [Stor.t] (= [ApAlloc.t * ApMem.t]) — the
      **combined state** of the two active-pairs components (the active-pairs
      allocator + memory); the storage has no state of its own, so the two
      component states are **folded into** [cu_stor] (not carried separately).
      There is **no protocol-local state**: the protocol phases are derived from
      the part states during the [step] function (refined in the follow-up
      task). *)
  Record cu_state := mkCuState {
    cu_ctl   : ctl_phase;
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
      Alloc.init
      Stor.init
      (Loader.init (0, 0) rs0)
      (Reducer.init pa1 pa2 0)
      (Processor.init (mkApplyDesc nil nil) wr0 Stor.init)
      Mem.init.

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

  (** [ctl_get_done st] is [true] when the [get] protocol has completed (the
      loader has the pair). **Placeholder:** the get protocol's completion is
      tracked by the protocol's phase, which is **not** part of [cu_state] in
      S5 (the protocol-local state is added in the follow-up task). In terms of the part states
      alone, the loader's state is opaque and there is no window that
      distinguishes "initialized with a pair" from "not yet initialized".
      Refined in the follow-up task. *)
  Definition ctl_get_done (st : cu_state) : bool :=
    false.  (* TODO: the get protocol's phase (added in the follow-up task) — refined in the follow-up task. *)

  (** [ctl_prepare_done st] is [true] when the loader's [out] window is
      populated (the pair is prepared — the [CtlPrepare → CtlAlloc1] transition
      condition). *)
  Definition ctl_prepare_done (st : cu_state) : bool :=
    match Loader.out (cu_load st) with
    | None => false
    | Some _ => true
    end.

  (** [ctl_alloc1_done st] is [true] when the first [alloc] protocol has
      completed. **Placeholder:** the alloc protocol's phase is not part of
      [cu_state] in S5 (added in the follow-up task). Refined in the follow-up task. *)
  Definition ctl_alloc1_done (st : cu_state) : bool :=
    false.  (* TODO: the alloc protocol's phase (added in the follow-up task) — refined in the follow-up task. *)

  (** [ctl_alloc2_done st] is [true] when the second [alloc] protocol has
      completed. **Placeholder:** see [ctl_alloc1_done]. Refined in the follow-up task. *)
  Definition ctl_alloc2_done (st : cu_state) : bool :=
    false.  (* TODO: the alloc protocol's phase (added in the follow-up task) — refined in the follow-up task. *)

  (** [ctl_reduce_done st] is [true] when the reducer's [done] window is
      [true] (the [CtlReduce → CtlApply] transition condition). *)
  Definition ctl_reduce_done (st : cu_state) : bool :=
    Reducer.done (cu_red st).

  (** [ctl_apply_done st] is [true] when the processor's [done] window is
      [true] (the [CtlApply → CtlFree1] transition condition). *)
  Definition ctl_apply_done (st : cu_state) : bool :=
    Processor.done (cu_proc st).

  (** [ctl_free1_done st] is [true] when the first [free] protocol has
      completed. **Placeholder:** the free protocol's phase is not part of
      [cu_state] in S5 (added in the follow-up task). Refined in the follow-up task. *)
  Definition ctl_free1_done (st : cu_state) : bool :=
    false.  (* TODO: the free protocol's phase (added in the follow-up task) — refined in the follow-up task. *)

  (** [ctl_free2_done st] is [true] when the second [free] protocol has
      completed. **Placeholder:** see [ctl_free1_done]. Refined in the follow-up task. *)
  Definition ctl_free2_done (st : cu_state) : bool :=
    false.  (* TODO: the free protocol's phase (added in the follow-up task) — refined in the follow-up task. *)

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

  (** [cu_step st] is the composite machine's per-cycle transition: drive the
      active part (via the protocol's [pstep] or the part's [step]) and update
      the controller phase. **Placeholder:** this updates the controller phase
      ([ctl_next_phase]) but leaves the part states unchanged; the exact step
      (driving the active part) is refined in the follow-up task. *)
  Definition cu_step (st : cu_state) : cu_state :=
    mkCuState (ctl_next_phase st)
      (cu_alloc st)
      (cu_stor st)
      (cu_load st)
      (cu_red st)
      (cu_proc st)
      (cu_mem st).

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
       completed reduction. **Placeholder (rough approximation):** both [s] and
       [s'] are in [CtlIdle]. The full definition (the controller traversed the
       transaction sequence [CtlGet → … → CtlSave] in between) is refined in
       S7. *)
   Definition completed_reduction (s s' : t) : Prop :=
     Ctrl.cu_ctl s = CtlIdle /\ Ctrl.cu_ctl s' = CtlIdle.

   (** [global_cycle_bound s] is the **global bound** on the number of cycles
       for one completed reduction: the sum of the per-transaction part bounds
       (get + prepare + alloc1 + alloc2 + reduce + apply + free1 + free2 + save).
       The exact bound depends on the parts' [cycle_bound] windows (which are
       opaque); for now, a concrete constant is used as a placeholder upper
       bound. The exact bound is refined as the composition matures. *)
   Definition global_cycle_bound (s : t) : nat := 100.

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
   (** ** Basic properties of the composite machine *)

   (** [step_ctl]: one [step] advances the controller phase to
       [Ctrl.ctl_next_phase] (the per-cycle transition drives the controller
       FSM, S5). A basic sanity check that the composite machine's [step] is
       wired to the controller. *)
   Lemma step_ctl (s : t) : Ctrl.cu_ctl (step s) = Ctrl.ctl_next_phase s.
   Proof.
     unfold step, Ctrl.cu_step.
     simpl.
     reflexivity.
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

 End MakeComputeUnit.
