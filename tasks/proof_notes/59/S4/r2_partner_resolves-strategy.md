# Proof strategy for `r2_partner_resolves`

Target (file `src/INet/Rewrite.v`, line 15892, currently `Proof. admit. Admitted.`):

```coq
Local Lemma r2_partner_resolves (a1 a2 : nat) (r : Rule A)
      (Hneq : a1 <> a2)
      (Hconn : conn_valid A Ar (ru_lhs r) (ru_rhs r) (ru_conn r))
      (f fp bi bj qi qj : port_ref)
      (Hwpf : wire_partner_of A Ar a1 a2 r f  = Some fp)
      (Hwpbi: wire_partner_of A Ar a1 a2 r bi = Some bj)
      (Hwbf : is_wire_bound_pos A Ar a1 a2 r f  = true)
      (Hwbbi: is_wire_bound_pos A Ar a1 a2 r bi = true)
      (Hresf : resolve_wire_endpoint_ho A Ar N a1 a2 r (Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))) f  = Some qi)
      (Hresbi: resolve_wire_endpoint_ho A Ar N a1 a2 r (Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))) bi = Some qi)
      (Hresbj: resolve_wire_endpoint_ho A Ar N a1 a2 r (Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))) bj = Some qj)
      (Hnot_fresh : ~ is_fresh_handoff_target A Ar N r qi) :
  resolve_wire_endpoint_ho A Ar N a1 a2 r (Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))) fp = Some qj.
```

## 0. Context and available ambient facts

`r2_partner_resolves` is a **section-level `Local Lemma`** inside the `Commutation`
section (opened at line 11047). The section carries these hypotheses, which the
proof body may use **even though they are not in the lemma statement** (exactly like
the sibling local lemmas `sc_step_rev` (line 15744) and `sc_walk_head` (line 15783),
which freely use `Hwf`, `Hap_cd`, `Hc2`):

- `Hwf : well_formed A Ar N`            (section hypothesis, line 11049)
- `Hr2 : well_formed A Ar (ru_rhs r2)`   (section hypothesis, line 11062) — **NOT usable**
  here, because the lemma is generic over `r : Rule A`, not tied to `r2`.
- `Hc2 : conn_valid A Ar (ru_lhs r2) (ru_rhs r2) (ru_conn r2)` (line 11064) — likewise
  not usable for the generic `r`.

**Consequence:** the proof may use `Hwf : well_formed A Ar N` freely. It may **not**
assume `well_formed A Ar (ru_rhs r)` for the generic `r`. This is fine: the only
sub-case we ever reach (both terminals plain) needs just `Hwf`, never the RHS
well-formedness (see §2, step 4 — the hand-off sub-cases of
`mirror_other_ends_equal_ho` are the only ones that use `Hrhs`, and `Hnot_fresh`
eliminates them here).

The step bound used throughout is `n := Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))`,
i.e. `aa + ab` with `aa := Ar (fst (ru_lhs r))`, `ab := Ar (snd (ru_lhs r))`. Under
`conn_valid` every resolution walk from a boundary port has length `<= aa + ab`, so
`n` is large enough for every walk we meet (this is the invariant the existing
lemmas `t_chain_on_resolves_ho` / `t_chain_terminating_resolves_ho` rely on).

## 1. High-level strategy (verified and refined)

The task hint's mechanism ("fp is the first step of the chain from f") is **not
correct** and should be discarded: `t_step f = wire_partner_of (far_endpoint f)`,
so `fp` (the partner of `f` itself) is on the walk from `f` only in degenerate
situations. In the actual use site (`sc_far_endpoint`, line 16513+) the walk from
`f` is the singleton `[f]` (its far endpoint `p` is external), so `fp` is *not* on
it.

The correct argument is the **mirror argument**, the same one used by
`mirror_other_ends_equal_ho` (line 8373), adapted to the one-sided goal:

1. `f` and `bi` both resolve (ho) to the **same** endpoint `qi`.
2. `Hnot_fresh` rules out the hand-off terminal disjunct for **both** walks (both
   end in `qi`), so both walks end in a **plain** terminal: a port `bterm` with
   `far_endpoint bterm = Some qi` and `qi` non-bound.
3. By `far_endpoint_same_far_eq` (needs `Hwf`) the two terminals are equal:
   `bterm_f = bterm_bi =: bterm`.
4. By `t_chain_common_terminal` (needs `Hwf`, `Hconn`) one start lies on the other's
   walk:
   - **Case FWD** — `bi` is on a `t_chain` from `f`. Mirroring that chain
     (`t_step_mirror_reach`) yields a `t_chain` **from `bj` containing `fp`**.
     Forward propagation (`t_chain_on_resolves_ho`, `y := bj`, `x := fp`,
     `q := qj`) gives `resolve_ho fp = Some qj`. Done.
   - **Case REV** — `f` is on a `t_chain` from `bi`. Mirroring yields a `t_chain`
     **from `fp` containing `bj`**. We need the *reverse* propagation: `bj` (on the
     walk from `fp`) resolves to `qj`, therefore `fp` resolves to `qj`. This is done
     by the **shared-terminal** argument (§3): the walk from `fp` reaches `bj` and
     then follows `bj`'s terminating walk, so both end at the **same terminal**
     `btb`; a terminating walk from a wire-bound port within `n` steps computes to
     the terminal value of `btb` (existing `t_chain_terminating_resolves_ho` for the
     plain terminal, new `t_chain_terminating_resolves_ho_handoff` for the hand-off
     terminal), hence `resolve n fp = resolve n bj = Some qj`. Done.

Why the reverse propagation is sound: the walk is deterministic (`t_step` is a
function). If `x` lies on the walk from `y`, the walk from `y` is
`(prefix up to x) ++ (walk from x)`, so both walks end at the **same terminal** and
hence have the **same** resolution. The forward lemma `t_chain_on_resolves_ho`
propagates start→point; the reverse propagates point→start. Both are valid because
membership in a `t_chain` means "lies on the deterministic walk".

Note the mirror **reverses** walk direction (a mirror of a step `p -> q` is a step
`partner(q) -> partner(p)`, by `t_step_mirror`, line 7523). That is exactly why
`FWD` gives a chain *from* `bj` (usable with the forward lemma) while `REV` gives a
chain *from* `fp` (requiring the shared-terminal argument, §3). Do **not** try to
force `REV` through the forward lemma — the direction is wrong.

## 2. Exact tactic script for `r2_partner_resolves`

Replace `Proof. admit. Admitted.` with the following. Every lemma name and argument
order is copied from the file. `Hwf` is the section hypothesis (do **not** add it to
the statement).

```coq
Proof.
  set (aa := Ar (fst (ru_lhs r))).
  set (ab := Ar (snd (ru_lhs r))).
  set (n  := aa + ab).
  (* Rewrite the three resolution hypotheses to the local alias [n]. *)
  change (resolve_wire_endpoint_ho A Ar N a1 a2 r n f  = Some qi) in Hresf.
  change (resolve_wire_endpoint_ho A Ar N a1 a2 r n bi = Some qi) in Hresbi.
  change (resolve_wire_endpoint_ho A Ar N a1 a2 r n bj = Some qj) in Hresbj.
  change (resolve_wire_endpoint_ho A Ar N a1 a2 r n fp = Some qj).

  (* Step 1: extract the two resolution walks. *)
  destruct (resolve_ho_gives_t_chain A Ar N a1 a2 r Hconn n f qi Hresf)
    as [tl1 [bterm1 [Hc1 [Hlast1 Hfe1_or]]]].
  destruct (resolve_ho_gives_t_chain A Ar N a1 a2 r Hconn n bi qi Hresbi)
    as [tl2 [bterm2 [Hc2 [Hlast2 Hfe2_or]]]].
  (* Hc1 : t_chain ... f (f :: tl1);  Hlast1 : t_last (f :: tl1) = Some bterm1
     Hc2 : t_chain ... bi (bi :: tl2); Hlast2 : t_last (bi :: tl2) = Some bterm2
     Hfe1_or / Hfe2_or : plain \/ handoff terminal disjunctions (q := qi). *)

  (* Step 2: Hnot_fresh kills the hand-off disjunct for BOTH walks.
     The hand-off disjunct is literally is_fresh_handoff_target (witness p, c). *)
  assert (Hfe1p : far_endpoint A N bterm1 = Some qi
             /\ is_bound_port aa ab a1 a2 qi = false).
  { destruct Hfe1_or as [Hpl|Hho].
    - exact Hpl.
    - destruct Hho as [f1 [i1 [c1 [p1 [Hfe1f [Hib1 [Hwp1 [Hbp1 [Hcb1 [Hcin1 [Hho1p Hq1]]]]]]]]]]]].
      exfalso. apply Hnot_fresh.
      exists p1. split.
      { exists c1. split. { exact Hcin1. } { exact Hho1p. } }
      { exact Hq1. } } }
  assert (Hfe2p : far_endpoint A N bterm2 = Some qi
             /\ is_bound_port aa ab a1 a2 qi = false).
  { destruct Hfe2_or as [Hpl|Hho].
    - exact Hpl.
    - destruct Hho as [f2 [i2 [c2 [p2 [Hfe2f [Hib2 [Hwp2 [Hbp2 [Hcb2 [Hcin2 [Hho2p Hq2]]]]]]]]]]]].
      exfalso. apply Hnot_fresh.
      exists p2. split.
      { exists c2. split. { exact Hcin2. } { exact Hho2p. } }
      { exact Hq2. } } }

  (* Step 3: same far endpoint qi => same terminal port. *)
  assert (Hterm : bterm1 = bterm2).
  { apply (far_endpoint_same_far_eq A Ar N Hwf bterm1 bterm2 qi
           (proj1 Hfe1p) (proj1 Hfe2p)). }
  subst bterm2.

  (* Step 4: one start lies on the other's walk. *)
  destruct (t_chain_common_terminal A Ar N a1 a2 r aa ab Hneq Hwf Hconn
           f bi (f :: tl1) (bi :: tl2) Hc1 Hc2 bterm1 Hlast1 Hlast2)
    as [Hfwd|Hrev].
  { (* ---- Case FWD: bi lies on a t_chain from f ---- *)
    destruct Hfwd as [l [Hcl Hbiin]].
    assert (Hwb_all : forall x, In x l -> is_wire_bound_pos A Ar a1 a2 r x = true).
    { apply (t_chain_elems_wire_bound A Ar N a1 a2 r aa ab Hneq Hconn f l Hcl Hwbf). }
    assert (Hbound : forall x, In x l -> is_bound_port aa ab a1 a2 x = true).
    { intros x Hx. apply (wire_bound_implies_bound A Ar a1 a2 r x).
      apply Hwb_all. exact Hx. }
    assert (Hwire : forall x, In x l -> wire_partner_of A Ar a1 a2 r x <> None).
    { intros x Hx. apply (wire_bound_pos_has_partner A Ar a1 a2 r x).
      apply Hwb_all. exact Hx. }
    destruct (t_step_mirror_reach A Ar N a1 a2 r aa ab Hneq Hwf Hconn
               f bi l Hcl Hbiin Hbound Hwire)
      as [pu [pv [l' [Hwpu [Hwpv [Hcl' Hpuin]]]]]].
    (* Hwpu : wire_partner f = Some pu ; Hwpv : wire_partner bi = Some pv
       Hcl' : t_chain ... pv l' ; Hpuin : In pu l' *)
    rewrite Hwpf in Hwpu. injection Hwpu as Hfpu. subst pu.
    rewrite Hwpbi in Hwpv. injection Hwpv as Hbiv. subst pv.
    (* Now Hcl' : t_chain ... bj l' ; Hpuin : In fp l' *)
    apply (t_chain_on_resolves_ho A Ar N a1 a2 r n bj fp qj l' Hcl' Hpuin Hresbj).
  }
  { (* ---- Case REV: f lies on a t_chain from bi ---- *)
    destruct Hrev as [l [Hcl Hfin]].
    assert (Hwb_all : forall x, In x l -> is_wire_bound_pos A Ar a1 a2 r x = true).
    { apply (t_chain_elems_wire_bound A Ar N a1 a2 r aa ab Hneq Hconn bi l Hcl Hwbbi). }
    assert (Hbound : forall x, In x l -> is_bound_port aa ab a1 a2 x = true).
    { intros x Hx. apply (wire_bound_implies_bound A Ar a1 a2 r x).
      apply Hwb_all. exact Hx. }
    assert (Hwire : forall x, In x l -> wire_partner_of A Ar a1 a2 r x <> None).
    { intros x Hx. apply (wire_bound_pos_has_partner A Ar a1 a2 r x).
      apply Hwb_all. exact Hx. }
    destruct (t_step_mirror_reach A Ar N a1 a2 r aa ab Hneq Hwf Hconn
               bi f l Hcl Hfin Hbound Hwire)
      as [pu [pv [l' [Hwpu [Hwpv [Hcl' Hpuin]]]]]].
    (* Hwpu : wire_partner bi = Some pu ; Hwpv : wire_partner f = Some pv
       Hcl' : t_chain ... pv l' ; Hpuin : In pu l' *)
    rewrite Hwpbi in Hwpu. injection Hwpu as Hbipu. subst pu.
    rewrite Hwpf in Hwpv. injection Hwpv as Hfpv. subst pv.
    (* Now Hcl' : t_chain ... fp l' ; Hpuin : In bj l'  (bj lies on a walk from fp) *)
    (* --- Reverse propagation via shared terminal (full detail in §3) --- *)
    (* (a) fp and bj are wire-bound (partners of wire-bound f and bi). *)
    assert (Hwbf' : is_wire_bound_pos A Ar a1 a2 r fp = true).
    { exact (wire_partner_preserves_wire_bound A Ar a1 a2 r Hneq Hconn f fp Hwbf Hwpf). }
    assert (Hwbbj : is_wire_bound_pos A Ar a1 a2 r bj = true).
    { exact (wire_partner_preserves_wire_bound A Ar a1 a2 r Hneq Hconn bi bj Hwbbi Hwpbi). }
    (* (b) The walk from bj terminates: extract its terminating t_chain + terminal. *)
    destruct (resolve_ho_gives_t_chain A Ar N a1 a2 r Hconn n bj qj Hresbj)
      as [tlb [btb [Hcbj [Hlastbj Hfebj_or]]]].
    (* Hcbj : t_chain ... bj (bj :: tlb); Hlastbj : t_last (bj :: tlb) = Some btb *)
    (* (c) The terminal btb has t_step = None (from the terminal disjunction). *)
    assert (Hstepbtb : t_step A Ar N a1 a2 r aa ab btb = None).
    { destruct Hfebj_or as [Hpl|Hho].
      - (* plain: far_endpoint btb = Some qj, qj non-bound *)
        unfold t_step. rewrite (proj1 Hpl). simpl. rewrite (proj2 Hpl). reflexivity. }
      - (* hand-off: far endpoint f is bound with no wire partner *)
        destruct Hho as [fh [ih [ch [ph [Hfef [Hibh [Hwph [Hbph [Hcbh [Hcinh [Hhoph Hqh]]]]]]]]]]]].
        unfold t_step. rewrite Hfef. simpl. rewrite Hibh, Hwph. reflexivity. } }
    (* (d) The walk from fp reaches bj, so it terminates at the SAME terminal btb. *)
    destruct (t_chain_reach_terminating A Ar N a1 a2 r aa ab
               fp bj l' (bj :: tlb) btb
               Hcl' Hpuin Hcbj Hlastbj Hstepbtb)
      as [lfp [Hclfp [Hlastfp Hstepfp]]].
    (* Hclfp : t_chain ... fp lfp; Hlastfp : t_last lfp = Some btb; Hstepfp : t_step btb = None *)
    (* (e) Both terminating walks fit in n steps (conn_valid bound). *)
    assert (Hlenfp : length lfp <= n).
    { apply (t_chain_terminating_len_bound A Ar N a1 a2 r aa ab Hneq Hconn
             fp lfp btb Hclfp Hlastfp Hstepfp Hwbf'). }
    assert (Hlenbj : length (bj :: tlb) <= n).
    { apply (t_chain_terminating_len_bound A Ar N a1 a2 r aa ab Hneq Hconn
             bj (bj :: tlb) btb Hcbj Hlastbj Hstepbtb Hwbbj). }
    (* (f) Case split on the terminal kind of btb; both walks compute to btb's value. *)
    destruct Hfebj_or as [Hpl|Hho].
    - (* plain: far_endpoint btb = Some qj, qj non-bound *)
      apply (t_chain_terminating_resolves_ho A Ar N a1 a2 r n fp btb lfp qj
             Hclfp Hlastfp Hstepfp (proj1 Hpl) (proj2 Hpl) Hlenfp).
    - (* hand-off: far_endpoint btb = Some f, f bound, no partner, handoff p, qj = freshen_pr p *)
      destruct Hho as [fh [ih [ch [ph [Hfef [Hibh [Hwph [Hbph [Hcbh [Hcinh [Hhoph Hqh]]]]]]]]]]]].
      assert (Hresfp : resolve_wire_endpoint_ho A Ar N a1 a2 r n fp = Some (freshen_pr A N ph)).
      { apply (t_chain_terminating_resolves_ho_handoff A Ar N a1 a2 r n fp btb lfp
               fh ih ch ph Hclfp Hlastfp Hstepfp Hfef Hibh Hwph Hbph Hcbh Hcinh Hhoph Hlenfp). }
      rewrite <- Hqh in Hresfp.
      exact Hresfp.
  }
Qed.
```

### Signature reference (copied from the file)

- `resolve_ho_gives_t_chain` (6632):
  `(A Ar N a1 a2 r) (Hconn) (n) (b q) (Hres : resolve_wire_endpoint_ho A Ar N a1 a2 r n b = Some q) :
   exists tl bterm, t_chain A Ar N a1 a2 r aa ab b (b :: tl) /\ t_last (b :: tl) = Some bterm
     /\ ((far_endpoint A N bterm = Some q /\ is_bound_port aa ab a1 a2 q = false)
        \/ (exists f i c p, far_endpoint A N bterm = Some f /\ is_bound_port aa ab a1 a2 f = true
            /\ wire_partner_of A Ar a1 a2 r f = None /\ bound_pos_of aa ab a1 a2 f = Some i
            /\ conn_of_bound A (ru_conn r) i = Some c /\ In c (ru_conn r)
            /\ handoff_port A c = Some p /\ q = freshen_pr A N p)).`
  where `aa := Ar (fst (ru_lhs r))`, `ab := Ar (snd (ru_lhs r))`.
- `far_endpoint_same_far_eq` (6390):
  `(A Ar N) (Hwf : well_formed A Ar N) (a b q) :
   far_endpoint A N a = Some q -> far_endpoint A N b = Some q -> a = b.`
- `t_chain_common_terminal` (7560):
  `(A Ar N a1 a2 r aa ab) (Hneq) (Hwf) (Hconn) (b1 b2) (l1 l2)
   (Hc1 : t_chain ... b1 l1) (Hc2 : t_chain ... b2 l2) (t)
   (Ht1 : t_last l1 = Some t) (Ht2 : t_last l2 = Some t) :
   (exists l, t_chain ... b1 l /\ In b2 l) \/ (exists l, t_chain ... b2 l /\ In b1 l).`
- `t_chain_elems_wire_bound` (8068):
  `(A Ar N a1 a2 r aa ab) (Hneq) (Hconn) (b) (l) (Hchain : t_chain ... b l)
   (Hwb : is_wire_bound_pos A Ar a1 a2 r b = true) :
   forall x, In x l -> is_wire_bound_pos A Ar a1 a2 r x = true.`
- `wire_bound_implies_bound` (8092):
  `(A Ar a1 a2 r) (e) : is_wire_bound_pos A Ar a1 a2 r e = true ->
   is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 e = true.`
- `wire_bound_pos_has_partner` (8041):
  `(A Ar a1 a2 r) (e) : is_wire_bound_pos A Ar a1 a2 r e = true ->
   wire_partner_of A Ar a1 a2 r e <> None.`
- `t_step_mirror_reach` (7726):
  `(A Ar N a1 a2 r aa ab) (Hneq) (Hwf) (Hconn) (u v) (l)
   (Hchain : t_chain ... u l) (Hvin : In v l)
   (Hbound : forall x, In x l -> is_bound_port aa ab a1 a2 x = true)
   (Hwire : forall x, In x l -> wire_partner_of A Ar a1 a2 r x <> None) :
   exists pu pv l', wire_partner_of A Ar a1 a2 r u = Some pu
     /\ wire_partner_of A Ar a1 a2 r v = Some pv
     /\ t_chain ... pv l' /\ In pu l'.`
- `t_chain_on_resolves_ho` (8297):
  `(A Ar N a1 a2 r n) (y x q) (l)
   (Hchain : t_chain ... y l) (Hvin : In x l)
   (Hres : resolve_wire_endpoint_ho A Ar N a1 a2 r n y = Some q) :
   resolve_wire_endpoint_ho A Ar N a1 a2 r n x = Some q.`

## 3. The one new helper lemma, and why the rest is existing machinery

The `REV` case (f on the walk from bi) needs to push the resolution **up** the walk
from `bj` (known: `resolve n bj = Some qj`) to `fp` (the goal). The forward lemma
`t_chain_on_resolves_ho` only pushes **down** the walk, so it cannot be used
directly. The clean way to do the upward push is the **shared-terminal** argument:

> The walk is deterministic. `bj` lies on a walk from `fp`, so the walk from `fp`
> reaches `bj` and then follows the (terminating) walk from `bj`. Hence the walk
> from `fp` and the walk from `bj` end at the **same terminal** `t`. A terminating
> walk from a wire-bound port, within `n` steps, computes to the **terminal value**
> of `t`. Therefore `resolve n fp` and `resolve n bj` both equal the terminal value
> of `t`, so `resolve n fp = resolve n bj = Some qj`.

Every ingredient of this argument **already exists** in the file except one small
hand-off lemma:

| Ingredient | Lemma (line) | Status |
|---|---|---|
| walk from `bj` terminates, with terminal + disjunction | `resolve_ho_gives_t_chain` (6632) | existing |
| `t_step t = None` at a resolving terminal | derived inline from the disjunction (§3.1) | inline |
| walk from `fp` reaches `bj` ⇒ terminating walk from `fp` to same `t` | `t_chain_reach_terminating` (9187) | existing |
| terminating walk from a wire-bound port has length `<= aa+ab` | `t_chain_terminating_len_bound` (9028) | existing |
| terminating walk to a **plain** terminal computes to `Some q` | `t_chain_terminating_resolves_ho` (9139) | existing |
| terminating walk to a **hand-off** terminal computes to `Some (freshen_pr p)` | `t_chain_terminating_resolves_ho_handoff` | **NEW** |

So exactly **one** new lemma is required: `t_chain_terminating_resolves_ho_handoff`.
Place it immediately after `t_chain_terminating_resolves_ho` (after line 9181) so it
is in scope for `r2_partner_resolves` (line 15892). It is a top-level `Lemma` (not
`Local`), mirroring its plain-case twin.

```coq
(** A hand-off-aware resolution walk from a port [b] that terminates at a
    HAND-OFF terminal [t] (far endpoint [f] bound, no wire partner, hand-off
    port [p]) and fits in [n] steps computes to [Some (freshen_pr A N p)].
    Mirror of [t_chain_terminating_resolves_ho] (line 9139) for the hand-off
    terminal kind. *)
Lemma t_chain_terminating_resolves_ho_handoff (A : Type) (Ar : A -> nat) (N : Net A)
      (a1 a2 : nat) (r : Rule A) (n : nat)
      (b t : port_ref) (l : list port_ref)
      (f : port_ref) (i : nat) (c : connection A) (p : port_ref)
      (Hc : t_chain A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) b l)
      (Hlast : t_last l = Some t)
      (Hstep : t_step A Ar N a1 a2 r (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) t = None)
      (Hfe : far_endpoint A N t = Some f)
      (Hib : is_bound_port (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 f = true)
      (Hwp : wire_partner_of A Ar a1 a2 r f = None)
      (Hbp : bound_pos_of (Ar (fst (ru_lhs r))) (Ar (snd (ru_lhs r))) a1 a2 f = Some i)
      (Hcb : conn_of_bound A (ru_conn r) i = Some c)
      (Hcin : In c (ru_conn r))
      (Hho : handoff_port A c = Some p)
      (Hlen : length l <= n) :
  resolve_wire_endpoint_ho A Ar N a1 a2 r n b = Some (freshen_pr A N p).
```

### 3.1 Deriving `t_step t = None` at a resolving terminal (inline)

`resolve_ho_gives_t_chain` gives the terminal as a bare disjunction
`Hfe_or : (far_endpoint t = Some q /\ is_bound_port q = false)
          \/ (exists f i c p, far_endpoint t = Some f /\ is_bound_port f = true
              /\ wire_partner_of f = None /\ ... )`.
In **both** disjuncts `t_step t = None`:
- plain: `far_endpoint t = Some q` with `q` non-bound ⇒ `t_step t = None`.
- hand-off: `far_endpoint t = Some f` with `f` bound and `wire_partner f = None`
  ⇒ `t_step t = None`.

So after `destruct (resolve_ho_gives_t_chain ...) as [... Hfe_or]`, assert:
```
assert (Hstep : t_step A Ar N a1 a2 r aa ab t = None).
{ destruct Hfe_or as [Hpl|Hho].
  - unfold t_step. rewrite (proj1 Hpl). simpl. rewrite (proj2 Hpl). reflexivity. }
  - destruct Hho as [fh [ih [ch [ph [Hfef [Hibh [Hwph [Hbph [Hcbh [Hcinh [Hhoph Hqh]]]]]]]]]]]].
    unfold t_step. rewrite Hfef. simpl. rewrite Hibh, Hwph. reflexivity. } }
```
(This is exactly step (c) of the `REV` case in §2.)

### 3.2 Proof sketch for `t_chain_terminating_resolves_ho_handoff`

Mirror the structure of `t_chain_terminating_resolves_ho` (line 9139) **exactly**,
with the hand-off terminal computation in the base case. Induct on `Hc` with
`generalize dependent Hlast / Hlen / n` first. The terminal-describing hypotheses
(`Hstep`, `Hfe`, `Hib`, `Hwp`, `Hbp`, `Hcb`, `Hcin`, `Hho`) are **fixed** — they
describe the terminal `t`, which is the same in both cases, so they are NOT
generalized. `aa := Ar (fst (ru_lhs r))`, `ab := Ar (snd (ru_lhs r))`.

- **`tc_base`** (`l = b :: nil`, `t = b`):
  ```
  assert (Hn : n <> 0). { intro Hn0. subst n. simpl in Hlen. lia. }
  destruct n as [|n0].
  { exfalso. apply Hn. reflexivity. }
  simpl.
  rewrite Hfe. simpl.
  rewrite Hib. simpl.
  rewrite Hwp. simpl.
  rewrite Hho. simpl.
  reflexivity.
  ```
  (After `simpl` and the rewrites, `resolve (S n0) b` reduces to
  `Some (freshen_pr A N p)`, matching the goal.)

- **`tc_cons`** (`l = b1 :: l1 :: Hs`, `Hs : t_step b1 = Some l1`,
  `Hc1 : t_chain l1 (l1 :: Hs)`): **byte-for-byte** the cons case of
  `t_chain_terminating_resolves_ho` (lines 9165–9180), with the goal
  `resolve n0 l1 = Some (freshen_pr A N p)` supplied by the IH:
  ```
  assert (Hlast' : t_last (l1 :: Hs) = Some t).
  { rewrite (t_last_cons b1 (l1 :: Hs) (cons_ne_nil l1 Hs)) in Hlast. exact Hlast. }
  assert (HnS : exists n0, n = S n0 /\ length (l1 :: Hs) <= n0).
  { destruct n as [|n0].
    { exfalso. simpl in Hlen. lia. }
    { exists n0. split. { reflexivity. } { simpl. simpl in Hlen. lia. } } }
  destruct HnS as [n0 [Hn Hlen']]. subst n.
  simpl.
  pose proof (t_step_Some_char A Ar N a1 a2 r aa ab b1 l1 Hc1) as Hchar.
  destruct Hchar as [e [Hfeb [Hib' Hwp']]].
  rewrite Hfeb. simpl.
  rewrite Hib'. simpl.
  rewrite Hwp'. simpl.
  exact (IHIH1 n0 Hlen' Hlast').
  ```

**Why this is low-risk:** the cons case is a verbatim copy of a known-good proof
(lines 9165–9180); only the base case differs, and it is a direct computation
(`simpl` + four rewrites + `reflexivity`). No case split on the terminal kind is
needed *inside* the lemma — the terminal kind is fixed by the hypotheses.

### 3.3 Why no separate length-bound lemma is needed

The `REV` case discharges both `Hlenfp`/`Hlenbj` with the **existing**
`t_chain_terminating_len_bound` (line 9028), applied to the two **terminating**
chains produced by `t_chain_reach_terminating` (the `fp` chain) and
`resolve_ho_gives_t_chain` (the `bj` chain). Both starts (`fp`, `bj`) are
wire-bound (partners of the wire-bound `f`, `bi`, via
`wire_partner_preserves_wire_bound`), which is exactly the `Hwb` hypothesis
`t_chain_terminating_len_bound` requires. So no new length-bound lemma is needed.

### 3.4 Reuse check (do this first)

Before writing anything, grep for an existing hand-off / same-terminal lemma:
```
grep -n "resolves_ho_handoff\|same_terminal\|reach_terminating\|terminating_len_bound" src/INet/Rewrite.v
```
Confirm these existing lemmas have the signatures quoted in §2/§3 (all are used by
existing lemmas, so they are in scope): `t_chain_reach_terminating` (9187),
`t_chain_terminating_len_bound` (9028), `t_chain_terminating_resolves_ho` (9139),
`resolve_ho_gives_t_chain` (6632), `t_step_Some_char` (6868),
`wire_partner_preserves_wire_bound` (5542), `t_last_cons` / `cons_ne_nil`
(standard library).

## 4. Pitfalls

- **Do NOT add `Hwf` / `Hr2` to the lemma statement.** They are section hypotheses;
  the statement is fixed and the use sites (lines 16555, 16604, 21326, 21375) call it
  with exactly the current argument list. Use `Hwf` from the section in the body only.
- **`change` after `set (n := aa + ab)`.** The hypotheses `Hresf/Hresbi/Hresbj` and
  the goal are written with the expanded `Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r))`.
  After `set (n := aa + ab)` (with `aa`/`ab` the same arities) the terms are
  definitionally equal, so `change (... n ...) in Hresf` etc. work. If `change`
  resists (it can be finicky about `let`-bound `aa`/`ab`), fall back to
  `rewrite <- Nat.add_comm`-free normalization: simply `simpl in Hresf, Hresbi, Hresbj`
  is NOT enough; instead avoid the alias entirely and pass the long term
  `(Ar (fst (ru_lhs r)) + Ar (snd (ru_lhs r)))` to every lemma call. The alias is only
  cosmetic — the proof is correct without it.
- **`simpl` vs `unfold` on the fixpoint.** `resolve_wire_endpoint_ho` is a fixpoint on
  `n`. The existing lemmas use `unfold resolve_wire_endpoint_ho in H. simpl in H.` to
  peel one `S` step. Do the same in the helper; do not `cbn` the whole fixpoint.
- **Bullet nesting.** The main script has a 2-level `destruct ... as [Hfwd|Hrev]`,
  and the `REV` branch ends in a 2-level `destruct Hfebj_or as [Hpl|Hho]`. Match the
  file's style: one bullet per case, comments in `(* ... *)`. The new helper's
  `tc_base`/`tc_cons` sub-cases are separate bullets (the cons case has no
  `In`-decomposition — it is a verbatim copy of the plain-case twin's cons case).
- **The hand-off disjunct destruct pattern.** `Hfe1_or` is a *bare* `\/` whose right
  side is a 7-deep `exists`. The pattern
  `[f1 [i1 [c1 [p1 [Hfe1f [Hib1 [Hwp1 [Hbp1 [Hcb1 [Hcin1 [Hho1p Hq1]]]]]]]]]]]`
  matches the conjunct order in `resolve_ho_gives_t_chain` (line 6640–6647):
  `far_endpoint bterm = Some f`, `is_bound_port f = true`, `wire_partner f = None`,
  `bound_pos_of f = Some i`, `conn_of_bound i = Some c`, `In c (ru_conn r)`,
  `handoff_port c = Some p`, `q = freshen_pr A N p`. Only `Hcin1`, `Hho1p`, `Hq1` are
  needed to rebuild `is_fresh_handoff_target`; the rest are unused (name them anyway).
- **`is_fresh_handoff_target` witness order.** It is
  `exists pr, (exists c, In c (ru_conn r) /\ handoff_port A c = Some pr) /\ e = freshen_pr A N pr`
  (line 3771–3773). The hand-off disjunct gives `Hq1 : qi = freshen_pr A N p1`, which is
  exactly the required `e = freshen_pr A N pr` with `e := qi`, `pr := p1` — so the last
  conjunct is `exact Hq1` (**no** `symmetry`). The full witness is
  `exists p1. split. { exists c1. split. { exact Hcin1. } { exact Hho1p. } } { exact Hq1. }`.
- **Direction of the mirror.** `t_step_mirror_reach` returns a chain **from `pv`
  (v's partner) containing `pu` (u's partner)**. In `FWD` (`u=f, v=bi`) that is
  "from `bj` containing `fp`" → forward lemma. In `REV` (`u=bi, v=f`) that is "from
  `fp` containing `bj`" → reverse lemma. Swapping `u`/`v` accidentally flips which
  partner is the chain start and will produce an unsolvable goal.
- **Do not use `mirror_other_ends_equal_ho` directly.** It requires knowing *both*
  partners' resolutions (`Hresxp`, `Hresyp`) and concludes `qxp = qyp`; here the
  resolution of `fp` is precisely the unknown, so it cannot be applied. The
  one-sided proof above is the correct adaptation.
- **`Hnot_fresh` only rules out hand-off for `qi`, not `qj`.** That is fine: `Hnot_fresh`
  is used only to force the `f`/`bi` terminals to be plain (step 2). The `REV` case's
  shared terminal `btb` (the terminal of the `bj` walk) may be a hand-off terminal,
  and the shared-terminal argument handles both kinds (plain via
  `t_chain_terminating_resolves_ho`, hand-off via the new
  `t_chain_terminating_resolves_ho_handoff`). Do not try to prove `qj` non-bound —
  it is not needed and may be false.
- **`t_chain_common_terminal` needs the two chains to share the SAME terminal.**
  Pass `bterm1` for both `Ht1` and `Ht2` *after* `subst bterm2` (so `Hlast2` is
  `t_last (bi :: tl2) = Some bterm1`). Order matters: do `assert Hterm`, `subst
  bterm2`, *then* call `t_chain_common_terminal`.

## 5. Execution checklist

1. Grep to confirm no existing hand-off / same-terminal lemma:
   `grep -n "resolves_ho_handoff\|same_terminal\|reach_terminating\|terminating_len_bound" src/INet/Rewrite.v`.
2. Confirm the signatures used by the new lemma: `t_step_Some_char` (6868),
   `t_last_cons` / `cons_ne_nil` (standard library), and the plain-case twin
   `t_chain_terminating_resolves_ho` (9139) whose cons case (lines 9165–9180) is
   copied verbatim.
3. Insert `t_chain_terminating_resolves_ho_handoff` after line 9181 (immediately
   after `t_chain_terminating_resolves_ho`); prove it per §3.2.
4. Replace `Proof. admit. Admitted.` at line 15905 with the §2 script.
5. `dune build` (the gate). If the `change` lines resist, drop the `n` alias and use
   the long term everywhere.
6. Re-run the two use sites' surrounding proofs (`sc_far_endpoint`) to confirm no
   regression — they already `pose proof (r2_partner_resolves ...)` and will now get
   a real term.
