(**
 * MakeComputeUnit — the composition functor (S4a: the ResponderSig adapters).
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
Require Import Allocator.
Require Import ActivePairsStorage.
Require Import Mem.
Require Import Protocol.

Open Scope nat_scope.

(**************************************************************************)
(** ** Channel parameter modules *)

(** [p_alloc] is the protocol channel for the alloc port: request [nat]
    (a requested size), response [AllocRes]. *)
Module p_alloc : Protocol.ProtocolParams.
  Definition R := nat.
  Definition S := AllocRes.
End p_alloc.

(** [p_free] is the protocol channel for the free port: request [nat * nat]
    (a [(base, size)]), response [unit] (an ack). *)
Module p_free : Protocol.ProtocolParams.
  Definition R := prod nat nat.
  Definition S := unit.
End p_free.

(** [p_get] is the protocol channel for the get port: request [unit],
    response [GetRes]. *)
Module p_get : Protocol.ProtocolParams.
  Definition R := unit.
  Definition S := GetRes.
End p_get.

(** [p_save] is the protocol channel for the save port: request [nat * nat]
    (a pair to save), response [SaveRes]. *)
Module p_save : Protocol.ProtocolParams.
  Definition R := prod nat nat.
  Definition S := SaveRes.
End p_save.

(** [p_read] is the protocol channel for the read port: request [nat]
    (a requested address), response [cfg.D] (the returned word). *)
Module p_read (cfg : MemCfg) : Protocol.ProtocolParams.
  Definition R := nat.
  Definition S := cfg.D.
End p_read.

(** [p_write] is the protocol channel for the write port: request
    [nat * cfg.D] (a [(address, word)]), response [unit] (an ack). *)
Module p_write (cfg : MemCfg) : Protocol.ProtocolParams.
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
Module MakeGetResponder (clk : ClockCfg) (cap : CapCfg) (Stor : ActivePairsStorageSig clk cap)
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
Module MakeSaveResponder (clk : ClockCfg) (cap : CapCfg) (Stor : ActivePairsStorageSig clk cap)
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
