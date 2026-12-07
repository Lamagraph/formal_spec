(**
 * Protocol — the generic peer-to-peer protocol template (role interfaces).
 *
 * This module defines the **generic peer-to-peer protocol template** — the
 * communication abstraction between components of the computation unit. All
 * communications are **peer-to-peer**: a **requester** module drives a
 * **responder** module over a single request/response channel, and each
 * communicating pair gets a **local protocol** — a state machine over the
 * **joint state** of the two modules (requester + responder) plus a small
 * phase that sequences the request/response handshake.
 *
 * **The fixed construction (DECIDE-16).** The protocol is a **fixed
 * construction**, not a swappable interface. It is a **functor** over the two
 * role Sigs declared here ([ResponderSig] and [RequesterSig]), and its two
 * laws ([pprogress], [pcorrect]) are **proved from the modules' contracts** —
 * the responder's [progress] and [correct] laws. This mirrors DECIDE-16 (the
 * scheduler is the fixed combinator, not a swappable policy): the
 * *construction* is fixed and proved; only the *modules* plugged into it vary.
 * Developers implement the *modules*; the architect builds the *protocols* +
 * *controller*. Because the protocol is a functor over abstract role Sigs, it
 * is implementation-detail-free: it reads only the roles' windows and assumes
 * only their laws, so it transfers to any conforming module.
 *
 * **The role interfaces.** This module declares the two **abstract** role
 * module types the protocol functor is parameterized by, both parameterized by
 * the shared channel type parameters [ProtocolParams] (the request type [R]
 * and the response type [S]):
 * * [ResponderSig (p)] — the **responder** role: a single request/response
 *   port (request type [p.R], response type [p.S]), a Mealy [step], the [out]
 *   response window, the **per-port** [in_flight] window, the [cycle_bound],
 *   the [progress] law (the held-request handshake), and the
 *   [resp_valid] / [correct] contract (the response is valid).
 * * [RequesterSig (p)] — the **requester** role: a Moore [step] (no
 *   per-cycle input — the incoming datum is baked in at init, like the
 *   Loader), the [req] window (the request to send when ready), the [consume]
 *   operation (folds the response in), and the [req_stable] law (the request
 *   is held while present).
 *
 * **Per-port [in_flight] (D2).** The concrete responders (Allocator, Storage,
 * Mem) each have **two** differently-typed ports, but the protocol drives
 * **one** port and holds the other idle. The protocol's readiness-check needs
 * to know the **driven** port is free, so the [in_flight] window is
 * **per-port**: the abstract [ResponderSig] carries a single [in_flight : t ->
 * bool] for its single port, and a concrete 2-port module adapts by exposing
 * the driven port's predicate (the other port held idle). The concrete
 * adapters are the composition task (#57).
 *
 * **Layering.** [Protocol] sits in the **[Arch] layer**, above the part Sigs
 * it is parameterized by. It [Require Import]s [Util] (for [iter]) in addition
 * to Rocq Stdlib ([PeanoNat]) — Arch→Arch, a valid downward dependency. It is
 * **clock-agnostic** at this level: the role interfaces carry no clock
 * parameter (the protocol sequences the handshake over the modules' own
 * per-cycle [step]s; the clock domain is pinned on the concrete modules).
 *
 * **Deferred scope (out of this module).** The **protocol functor**
 * ([MakeProtocol] — the [phase] machine, [pstep], and the [pprogress] /
 * [pcorrect] laws) is added in S4. The **concrete adapters** (adapting the
 * 2-port modules to [ResponderSig], choosing the driven port and holding the
 * other idle) are the composition task (#57). The **pipelined extension**
 * (multiple requests in flight at once) is left open — the serialized-for-v1
 * scope is one request at a time. The **discharge of the laws** ([progress] /
 * [correct] / [req_stable]) is with the concrete machines; the signature's
 * satisfiability is established when an implementation is built.
 *)

Require Import Stdlib.Arith.PeanoNat.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Logic.Classical_Prop.
Require Import Util.

Open Scope nat_scope.

 (**************************************************************************)
 (** ** The protocol parameters *)

 (** [ProtocolParams] packages the two **type parameters** of the peer-to-peer
     protocol: the **request type** [R] and the **response type** [S] of the
     single request/response channel. It is a **module type** (rather than a
     record) because Rocq module types cannot be parameterized directly by
     term types — the role interfaces ([ResponderSig] / [RequesterSig]) are
     parameterized by this module type instead (mirroring the [LoaderParams] /
     [MemCfg] / [RegionCfg] idiom). A concrete protocol instantiates it with
     the channel's request and response types, e.g. [Module MyP :
     ProtocolParams. Definition R := nat. Definition S := nat. End MyP.].
     Sharing **one** [ProtocolParams] across both roles is what ties the
     requester's request type to the responder's request type (and likewise for
     the response type) — the two roles communicate over the **same** channel. *)
 Module Type ProtocolParams.
   (** The **request type** of the channel. *)
   Parameter R : Type.

   (** The **response type** of the channel. *)
   Parameter S : Type.
 End ProtocolParams.

 (**************************************************************************)
 (** ** The responder role interface *)

 (** [ResponderSig (p)] is the **responder** role of the peer-to-peer protocol:
     a single request/response port (request type [p.R], response type [p.S]).
     An implementation provides an opaque state [t], the per-cycle transition
     [step], the response window [out], the **per-port** [in_flight] window,
     the [cycle_bound], and proofs of the [progress] law (the held-request
     handshake) and the [resp_valid] / [correct] contract (the response is
     valid). The concrete 2-port responders (Allocator, Storage, Mem) adapt to
     this single-port interface in the composition task (#57), exposing the
     driven port's predicate and holding the other port idle.
     * The declarations are [Parameter]s: in Rocq 9 a module type's abstract
       declarations (types, operations, and the law statements) are all
       [Parameter]s — an implementing module supplies the definitions and the
       proofs. *)
 Module Type ResponderSig (p : ProtocolParams).

   (** [t] is the responder's **opaque state**. Its layout is an
       implementation detail; the only windows into it are [out] / [in_flight]
       / [cycle_bound]. (Mirrors the opaque-state pattern of the part Sigs.) *)
   Parameter t : Type.

   (** [step s r] advances the responder by **one cycle**: the next state after
       consuming the request [r] on the port. It is **Mealy** (A1: a pure
       [state, input -> next-state, output]): the request [r] is the per-cycle
       input ([None] = no request this cycle). *)
   Parameter step : t -> option p.R -> t.

   (** [out s r] is the **response** this cycle: [Some resp] when the in-flight
       request is **handled**, [None] otherwise. It is the response window of
       the single request/response port. *)
   Parameter out : t -> option p.R -> option p.S.

   (** [in_flight s] is [true] iff a request is **in flight** in the state [s]
       (presented on the port and not yet handled). It is the A10 quiescence
       predicate for the **driven port**: the protocol's readiness-check
       consults it before presenting a new request. It is **per-port** (D2):
       the abstract [ResponderSig] carries one [in_flight] for its single port,
       and a concrete 2-port module adapts by exposing the driven port's
       predicate (the other port held idle). *)
   Parameter in_flight : t -> bool.

   (** [cycle_bound s r] is the **uniform bound** on the number of cycles to
       handle the in-flight request [r], computable from the state [s] and the
       port input. *)
   Parameter cycle_bound : t -> option p.R -> nat.

   (**************************************************************************)
   (** ** The progress law (the held-request handshake) *)

   (** **progress.** From any state [s] with a **request** presented on the
       port ([r <> None]), the request is **handled** — a response is produced
       ([out <> None]) — within [cycle_bound s r] cycles. It is **per-request**
       and **uniformly bounded** (the bound is computable from the state and
       the port). The request is **held** on the port across the [n] cycles
       (the held-request handshake); the implementation guarantees it is
       handled (and not double-processed) within the bound. A [Parameter] every
       implementation must prove (A10: progress is a predicate on the state +
       port). The protocol's [pprogress] law is derived from it. *)
   Parameter progress : forall (s : t) (r : option p.R),
     r <> None -> exists n, n <= cycle_bound s r /\
       out (iter (fun s' => step s' r) n s) r <> None.

   (**************************************************************************)
   (** ** The correctness contract (the response is valid) *)

   (** [resp_valid s r resp] is the **validity predicate** on the response:
       [resp] is a **valid** response to the request [r] from the state [s]. It
       is the contract the responder's [correct] law discharges — the protocol
       derives its [pcorrect] law from it. *)
   Parameter resp_valid : t -> option p.R -> p.S -> Prop.

   (** **correct (the response is valid).** If [out s r] produces a response
       [resp], then [resp] is **valid** for the request [r] from the state [s]:
       [resp_valid s r resp]. This is the responder's correctness contract; the
       protocol's [pcorrect] law is a direct application of it. *)
   Parameter correct : forall (s : t) (r : option p.R) (resp : p.S),
     out s r = Some resp -> resp_valid s r resp.
 End ResponderSig.

 (**************************************************************************)
 (** ** The requester role interface *)

 (** [RequesterSig (p)] is the **requester** role of the peer-to-peer protocol:
     a Moore machine that produces a request and consumes a response over a
     single request/response port (request type [p.R], response type [p.S]).
     An implementation provides an opaque state [t], the per-cycle transition
     [step] (Moore — no per-cycle input), the request window [req], the
     [consume] operation (folds the response in), and the proof of the
     [req_stable] law (the request is held while present). The concrete
     requester (e.g. the Loader) is Moore: the incoming datum is baked in at
     init, so [step] takes no per-cycle input.
     * The declarations are [Parameter]s: in Rocq 9 a module type's abstract
       declarations (types, operations, and the law statements) are all
       [Parameter]s — an implementing module supplies the definitions and the
       proofs. *)
 Module Type RequesterSig (p : ProtocolParams).

   (** [t] is the requester's **opaque state**. Its layout is an
       implementation detail; the windows into it are [req] and [progress]. (Mirrors the
       opaque-state pattern of the part Sigs.) *)
   Parameter t : Type.

   (** [step s] advances the requester by **one cycle**: the next state after
       [s]. It is **Moore** (no per-cycle input): the incoming datum is
       **baked in at init** (like the Loader, DECIDE-L5), so the transition
       needs no input. It is the per-cycle transition (A2: state changes only
       by an explicit step; there is no implicit "the step takes N cycles"). *)
   Parameter step : t -> t.

   (** [req s] is the **request to send** in the state [s], when ready: [Some r]
       when the requester has a request to present on the port, [None]
       otherwise. It is the request window of the single request/response port. *)
   Parameter req : t -> option p.R.

   (** [consume s resp] **folds the response in**: the next requester state
       after consuming the responder's response [resp]. It is applied at the
       protocol's Done phase, when the response has appeared. *)
   Parameter consume : t -> p.S -> t.

    (** [progress s] is the **monotonic progress counter** of the requester:
        a [nat] that rises as the requester's transaction advances ([0] at
        start, increasing through the intermediate states, reaching its
        maximum when the transaction is complete). It is a **window** into the
        opaque state [t] (alongside [req]) that lets the composite machine
        detect transaction completion without exposing [t]'s structure. It is
        a [Parameter] with **no law**: its monotonicity is a property of the
        concrete adapter, not a signature obligation. *)
    Parameter progress : t -> nat.

   (**************************************************************************)
   (** ** The stability law (the request is held while present) *)

   (** **req_stable (the request is held while present).** While the requester
       has a request ([req s <> None]), the request is **stable** under a step:
       [req (step s) = req s]. This pins the request while it is present, so
       the protocol's held-request handshake holds the **same** request across
       the Request/Wait phases (the responder's [progress] law then applies to
       the protocol's responder trajectory). *)
   Parameter req_stable : forall (s : t),
     req s <> None -> req (step s) = req s.
 End RequesterSig.

 (**************************************************************************)
 (** ** The protocol functor (the fixed construction) *)

 (** [MakeProtocol (p) (Req) (Resp)] is the **protocol functor** — the
     **fixed construction** (DECIDE-16) that sequences the request/response
     handshake between a [RequesterSig] module [Req] and a [ResponderSig]
     module [Resp] over the shared channel [p]. It is a functor over the two
     role Sigs: it reads only the roles' windows and assumes only their laws,
     so it transfers to any conforming module. The two laws ([pprogress],
     [pcorrect]) are **proved from the modules' contracts** — the responder's
     [progress] and [correct] laws — not re-assumed. *)
 Module MakeProtocol (p : ProtocolParams) (Req : RequesterSig p) (Resp : ResponderSig p).

   (** [phase] is the **handshake phase** of the protocol: the small state
       machine that sequences the request/response exchange.
       * [CheckReady] — the readiness-check: the requester is advanced and the
         responder is idle; the protocol moves to [Request] iff the requester
         has a request ([Req.req <> None]) **and** the responder's driven port
         is free ([Resp.in_flight = false]).
       * [Request] — the request is **presented** on the responder's port; the
         protocol observes the **immediate** (cycle-0) response and moves to
         [Done] iff [Resp.out <> None], else [Wait].
       * [Wait] — the request is **held** on the responder's port; the protocol
         moves to [Done] iff the response has appeared ([Resp.out <> None]).
       * [Done] — the response is **folded in** to the requester ([Req.consume])
         and the request is dropped (responder idle); the protocol moves back
         to [CheckReady]. *)
   Inductive phase := CheckReady | Request | Wait | Done.

   (** [state] is the **joint state** of the protocol: the requester state, the
       responder state, and the current [phase]. The protocol is a state machine
       over this joint state (A3: a pure core lifted by a thin unfolding). *)
   Definition state : Type := Req.t * Resp.t * phase.

   (** [pstep st] advances the protocol by **one cycle**: it advances **both**
       modules (calling each module's [step] with the inputs the [phase] decides)
       and updates the [phase]. There is **no central driver** — the phase
       decides the responder's port input. Per phase (let [req] / [resp] be the
       current module states):
       * [CheckReady]: [req' = Req.step req], [resp' = Resp.step resp None]
         (responder idle); next phase = [Request] iff [Req.req req <> None] and
         [Resp.in_flight resp = false] (the readiness-check), else [CheckReady].
       * [Request]: [req' = Req.step req], [resp' = Resp.step resp (Req.req req)]
         (present the request); next phase = [Done] iff [Resp.out resp
         (Req.req req) <> None] (the immediate cycle-0 response), else [Wait].
       * [Wait]: [req' = Req.step req], [resp' = Resp.step resp (Req.req req)]
         (hold the request); next phase = [Done] iff [Resp.out resp (Req.req req)
         <> None] (the response appeared), else [Wait].
       * [Done]: match [Resp.out resp (Req.req req)]: on [Some s],
         [req' = Req.consume req s] (fold the response in), [resp' = Resp.step
         resp None] (drop the request), next phase = [CheckReady]; on [None]
         (unreachable — the phase is entered only when the response appeared),
         keep [req] / [resp] and go to [CheckReady]. *)
   Definition pstep (st : state) : state :=
     match st with
     | (req, resp, CheckReady) =>
         let req' := Req.step req in
         let resp' := Resp.step resp None in
         if (match Req.req req with
             | None => false
             | Some _ => true end)
            && negb (Resp.in_flight resp)
         then (req', resp', Request)
         else (req', resp', CheckReady)
     | (req, resp, Request) =>
         let req' := Req.step req in
         let resp' := Resp.step resp (Req.req req) in
         if (match Resp.out resp (Req.req req) with
             | None => false
             | Some _ => true end)
         then (req', resp', Done)
         else (req', resp', Wait)
     | (req, resp, Wait) =>
         let req' := Req.step req in
         let resp' := Resp.step resp (Req.req req) in
         if (match Resp.out resp (Req.req req) with
             | None => false
             | Some _ => true end)
         then (req', resp', Done)
         else (req', resp', Wait)
     | (req, resp, Done) =>
         match Resp.out resp (Req.req req) with
         | Some s =>
             let req' := Req.consume req s in
             let resp' := Resp.step resp None in
             (req', resp', CheckReady)
         | None =>
             (req, resp, CheckReady)
         end
     end.

   (** **pprogress (the handshake reaches [Done] within the bound).** From a
       state where the requester has a request [r] ([Req.req req = Some r]) and
       the responder's driven port is free ([Resp.in_flight resp = false]), the
       handshake reaches the [Done] phase within [Resp.cycle_bound resp (Some r)
       + 1] cycles of the [Request] phase. The **+ 1** accounts for the cycle in
       which the [Wait] phase observes the response and moves to [Done]. It is
       **derived from the responder's [progress] law**: while the protocol is in
       the [Request] / [Wait] phases, the request is **held** on the responder's
       port (pinned by [Req.req_stable] via [Req.req req = Some r]), so the
       protocol's responder trajectory is [iter (fun s' => Resp.step s' (Some r))
       c resp], and the responder's [progress] law bounds the cycle at which the
       response appears. *)
   Lemma pprogress (req : Req.t) (resp : Resp.t) (r : p.R)
       (Hreq : Req.req req = Some r) (Hidle : Resp.in_flight resp = false) :
     exists n, n <= Resp.cycle_bound resp (Some r) + 1 /\
       match iter (fun st => pstep st) n (req, resp, Request) with
       | (_, _, Done) => True
       | _ => False
       end.
    Proof.
      set (f := fun s' : Resp.t => Resp.step s' (Some r)).
      set (P := fun c : nat => iter (fun st => pstep st) c (req, resp, Request)).
      set (is_done := fun c : nat => match P c with (_, _, Done) => True | _ => False end).
      set (in_hw := fun c : nat =>
        exists reqc respc, (P c = (reqc, respc, Request) \/ P c = (reqc, respc, Wait)) /\
          Req.req reqc = Some r /\ respc = iter f c resp).

      (* iter_comm: iter g k (g a) = g (iter g k a), for any endofunction g. *)
      assert (iter_comm : forall (A : Type) (g : A -> A) (k : nat) (a : A),
        iter g k (g a) = g (iter g k a)).
      { intros A g k. induction k as [| k' IH].
        - intros a. simpl. reflexivity.
        - intros a. simpl. now rewrite (IH (g a)). }

      (* P_succ: P (S k) = pstep (P k). *)
      assert (P_succ : forall k : nat, P (S k) = pstep (P k)).
      { intros k.
        unfold P. simpl.
        now exact (iter_comm _ (fun st : state => pstep st) k (req, resp, Request)). }

      (* PREFIX c: if no earlier c' < c is Done, then P_c is Done or in the handshake. *)
      assert (PREFIX : forall c,
        (forall c', c' < c -> ~is_done c') -> is_done c \/ in_hw c).
      { intro c. induction c as [| k IH].
        - (* c = 0 *)
          intros Hprem.
          right.
          exists req, resp.
          split.
          { left. reflexivity. }
          { split.
            { assumption. }
            { reflexivity. } }
        - (* c = S k *)
          intros Hprem.
          assert (Hnotdone : ~is_done k).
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
            destruct Hrest1 as [respc Hrest2].
            destruct Hrest2 as [Hpk Hrest3].
            destruct Hrest3 as [Hreqc Hrespc].
            case_eq (Resp.out respc (Some r)); intro Hout.
            * (* Some s: Hout : Resp.out respc (Some r) = Some s *)
              left.
              unfold is_done.
              rewrite (P_succ k).
              destruct Hpk as [Hpkreq | Hpkwait].
              -- rewrite Hpkreq. unfold pstep. simpl. rewrite Hreqc. rewrite H. simpl. exact I.
              -- rewrite Hpkwait. unfold pstep. simpl. rewrite Hreqc. rewrite H. simpl. exact I.
            * (* None *)
              right.
              exists (Req.step reqc), (Resp.step respc (Some r)).
              split.
              { right.
                rewrite (P_succ k).
                destruct Hpk as [Hpkreq | Hpkwait].
                -- rewrite Hpkreq. unfold pstep. simpl. rewrite Hreqc. rewrite Hout. simpl. reflexivity.
                -- rewrite Hpkwait. unfold pstep. simpl. rewrite Hreqc. rewrite Hout. simpl. reflexivity. }
              { split.
                { rewrite <- Hreqc.
                  apply (Req.req_stable reqc).
                  intro Hn. rewrite Hreqc in Hn. discriminate Hn. }
                { subst respc.
                  change (iter f (S k) resp) with (iter f k (f resp)).
                  now rewrite (iter_comm _ f k resp). } } }

      (* Get n0 from Resp.progress. *)
      set (B := Resp.cycle_bound resp (Some r)).
      assert (Hprog : exists n0, n0 <= B /\ Resp.out (iter f n0 resp) (Some r) <> None).
      { apply Resp.progress. discriminate. }
      destruct Hprog as [n0 Hn0].
      destruct Hn0 as [Hn0b Hn0out].

      (* Show: exists n, n <= B + 1 /\ is_done n. *)
      (* Case split: exists c, c < n0 /\ is_done c ? *)
      destruct (classic (exists c, c < n0 /\ is_done c)) as [Hearly | Hnoearly].
      - (* Hearly : exists c, c < n0 /\ is_done c *)
        destruct Hearly as [c Hc].
        destruct Hc as [Hclt Hcdone].
        exists c.
        split.
        { lia. }
        { exact Hcdone. }
      - (* Hnoearly : ~ (exists c, c < n0 /\ is_done c) *)
        assert (Hnoearly' : forall c, c < n0 -> ~is_done c).
        { intros c Hc.
          intro Hd.
          apply Hnoearly.
          exists c.
          split; assumption. }
        (* Apply PREFIX n0. *)
        assert (HPREFIX : is_done n0 \/ in_hw n0).
        { apply PREFIX. assumption. }
        destruct HPREFIX as [Hdone | Hinhw].
        + (* is_done n0 *)
          exists n0.
          split.
          { lia. }
          { exact Hdone. }
        + (* in_hw n0 *)
          destruct Hinhw as [reqn0 [respn0 [Hpn0 [Hreqn0 Hrespn0]]]].
          destruct Hpn0 as [Hpn0req | Hpn0wait].
          * (* P n0 = (reqn0, respn0, Request) *)
            exists (S n0).
            split.
            { lia. }
            { change (iter (fun st : state => pstep st) (S n0) (req, resp, Request))
                   with (iter (fun st : state => pstep st) n0
                            (pstep (req, resp, Request))).
              rewrite (iter_comm _ (fun st : state => pstep st) n0 (req, resp, Request)).
              assert (Hpn0iter : iter (fun st : state => pstep st) n0 (req, resp, Request)
                                 = (reqn0, respn0, Request)).
              { exact Hpn0req. }
              rewrite Hpn0iter.
              unfold pstep. simpl.
              rewrite Hreqn0. simpl.
              case_eq (Resp.out respn0 (Some r)); intro Hout.
              * intro Heq. simpl. exact I.
              * exfalso. subst respn0. contradiction. }
          * (* P n0 = (reqn0, respn0, Wait) *)
            exists (S n0).
            split.
            { lia. }
            { change (iter (fun st : state => pstep st) (S n0) (req, resp, Request))
                   with (iter (fun st : state => pstep st) n0
                            (pstep (req, resp, Request))).
              rewrite (iter_comm _ (fun st : state => pstep st) n0 (req, resp, Request)).
              assert (Hpn0iter : iter (fun st : state => pstep st) n0 (req, resp, Request)
                                 = (reqn0, respn0, Wait)).
              { exact Hpn0wait. }
              rewrite Hpn0iter.
              unfold pstep. simpl.
              rewrite Hreqn0. simpl.
              case_eq (Resp.out respn0 (Some r)); intro Hout.
              * intro Heq. simpl. exact I.
              * exfalso. subst respn0. contradiction. }
    Qed.

   (** **pcorrect (the response is valid).** The response that appears on the
       responder's port is **valid**: if [Resp.out] produces [s] after [n] cycles
       of the held-request trajectory, then [Resp.resp_valid] holds for [s]. It
       is a **direct application of the responder's [correct] law**. *)
   Lemma pcorrect (req : Req.t) (resp : Resp.t) (r : p.R) (s : p.S) (n : nat)
       (Hreq : Req.req req = Some r)
       (Hout : Resp.out (iter (fun s' => Resp.step s' (Some r)) n resp) (Some r) = Some s) :
     Resp.resp_valid (iter (fun s' => Resp.step s' (Some r)) n resp) (Some r) s.
   Proof.
     apply Resp.correct.
     assumption.
   Qed.

 End MakeProtocol.
