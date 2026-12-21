# Proof Structure Analysis — S4: sc_wl_block (lens: Infrastructure)

## Statement

```coq
Local Lemma sc_wl_block :
  Permutation (map canon_rename (cwl1s ++ wl2p)) (cwl2s ++ wl1p).
```
(lines 19364–19366, inside `Section Commutation`, 9952–19423.)

Block meanings (defs at 10778–10845, 19305–19335):
- `cwl1s = map crw2 (filter P_cd wl1)` — r1 wire links of N surviving the c-d splice, rewired by `rw2` (rel. sc_N1), canonicalized. (LHS, under `canon_rename`.)
- `wl2p = wire_links A Ar sc_N1 c d r2` — r2 wire links materialized in sc_N1. (LHS, under `canon_rename`.)
- `cwl2s = map crw1' (filter P_ab wl2)` — r2 wire links of N surviving the a-b splice, rewired by `rw1'` (rel. sc_N2), canonicalized. (RHS.)
- `wl1p = wire_links A Ar sc_N2 a b r1` — r1 wire links materialized in sc_N2. (RHS.)
- `cwl_comb = cwl1_comb ++ cwl2_comb` (19323–19335) — order-independent combined wire links, each endpoint resolved by `comb_resolve sc_cb` (sc_cb = sc_bb1 + sc_bb2, 10882–10884).

## Landscape

### A. Resolution bridges (the core tools — ALL ALREADY PROVEN)

1. **`sc_wl_char`** (18427) — the full r1-side resolution bridge:
   ```coq
   Local Lemma sc_wl_char (n : nat) (p : port_ref) (t : port_ref)
           (Hp : has_agent A N (fst p)) (Hpc : fst p <> c) (Hpd : fst p <> d) :
     resolve_wire_endpoint A Ar sc_N2 a b r1 n p = Some t ->
     exists t', comb_resolve (n + sc_bb2) p = Some t' /\ t = rw2'e t'.
   ```
   **How it helps:** instantiating `n = sc_bb1` gives `t = rw2'e t'` with `t' = comb_resolve sc_cb p` — exactly the endpoint correspondence between `wl1p` (RHS) and `cwl1_comb`. This is the single most important reusable lemma for subclaim (2b).

2. **`sc_far_endpoint`** (14612) — the step-level bridge (the "crux" of the in-source proof plan, already proved):
   ```coq
   Local Lemma sc_far_endpoint (p : port_ref) (Hp : has_agent A N (fst p))
           (Hpc : fst p <> c) (Hpd : fst p <> d) :
     far_endpoint A sc_N2 p
       = match far_endpoint A N p with
         | None => None
         | Some f => if is_wire_bound_pos A Ar c d r2 f then r2_jump f else Some (rw2'e f)
         end.
   ```
   **How it helps:** the engine inside `sc_wl_char`. If the cwl1s/cwl2s side (which involves rewires relative to sc_N1, not sc_N2) needs a step-level argument, this is the primitive. **Note:** the symmetric version for sc_N1 (`far_endpoint A sc_N1 p = ... rw1'e ...`) does NOT exist and may be needed for (1b)/(2a).

### B. canon_rename machinery (ALL ALREADY PROVEN)

3. **`canon_rename_mk_link`** (19050):
   ```coq
   Local Lemma canon_rename_mk_link (e1 e2 : port_ref) :
     canon_rename (mk_link e1 e2)
       = mk_link (comm_map sc_M sc_M1 sc_M2 (fst e1), snd e1)
                 (comm_map sc_M sc_M1 sc_M2 (fst e2), snd e2).
   ```
   **How it helps:** lets `canon_rename` be pushed through `mk_link` so endpoint-level arguments can be done one endpoint at a time.

4. **`bridge_ep`** (19217) — the endpoint bridge between `rw2e` (rel. sc_N1) and `rw2'e` (rel. N):
   ```coq
   Local Lemma bridge_ep (e : port_ref) (He : has_agent A N (fst e))
           (Hea : fst e <> a) (Heb : fst e <> b) :
     (comm_map sc_M sc_M1 sc_M2 (fst (rw2e e)), snd (rw2e e)) = rw2'e e.
   ```
   **How it helps:** `canon_rename_endpoint ∘ rw2e = rw2'e` on ports of N outside a/b. This is the key tool for (1a): it converts the LHS endpoint `canon_rename (rw2e t)` into `rw2'e t`, reducing (1a) to an endpoint-level claim about `rw2'e ∘ resolve_N`.
   **Gap:** the r1-symmetric version (`canon_rename_endpoint ∘ rw1e = rw1'e`, for ports outside c/d) does NOT exist. Needed for (1b).

5. **`canon_kept`** (19074): `canon_rename (crw2 (rw1 l)) = crw1' (rw2' l)` for `l ∈ Lk12`.
   **How it helps:** shows the exact pattern for proving a `canon_rename`-block permutation (decompose via `canon_rename_mk_link`, then endpoint-level equalities). The wire-block lemmas (1a)/(1b) follow the same pattern.

6. **`canon_cfl1`** (19096) / **`canon_cfl2p`** (19131): `map canon_rename cfl1 = cfl1p` / `map canon_rename cfl2p = cfl2`.
   **How it helps:** same pattern, for the fresh-link blocks. Confirms the `map_ptw_link` + `canon_rename_mk_link` recipe works for whole blocks.

### C. Map / filter / permutation utilities (ALL ALREADY PROVEN)

7. **`map_ptw_link`** (11918):
   ```coq
   Local Lemma map_ptw_link (f g : port_ref * port_ref -> port_ref * port_ref)
           (l : list (port_ref * port_ref)) :
     (forall x, In x l -> f x = g x) -> map f l = map g l.
   ```
   **How it helps:** the standard way to prove `map f L = map g L` pointwise. Used in every `canon_*` lemma.

8. **`rw2'e_inj`** (13941):
   ```coq
   Local Lemma rw2'e_inj (x : port_ref) (p : port_ref)
           (Hpe : rw2'e x = p) (Hpf : fst p <= max_agent_id A N) : x = p.
   ```
   **How it helps:** `rw2'e` is the identity on non-fresh ports. Needed to argue that deduplication commutes with the `rw2'e` mapping (for the permutation claims involving `remove_dup_links`).

9. **`rewire_endpoint_char`** (13903): `rewire_endpoint M a1 a2 r e = e \/ exists pr, rewire_endpoint M a1 a2 r e = freshen_pr M pr`.
   **How it helps:** the dichotomy (fixed vs. freshened) used throughout the endpoint-level arguments.

10. **`perm_interleave`** (19373):
    ```coq
    Local Lemma perm_interleave (x y l1 l2 l1' l2' : list (port_ref * port_ref)) :
      Permutation (l1 ++ l2) (l1' ++ l2') ->
      Permutation (x ++ l1 ++ y ++ l2) (y ++ l1' ++ x ++ l2').
    ```
    **How it helps:** the "passenger swap" lemma. Used by `sc_ni_links` (19392) to combine the kept/fresh/wire blocks. The same shape is needed to combine the four wire subclaims into `sc_wl_block` (though the exact instantiation may differ — see Risks).

### D. Link-decomposition lemmas (ALL ALREADY PROVEN)

11. **`sc_links_N2`** (12792): `nt_links sc_N2 = map crw2' Lk2 ++ cfl2 ++ wl2`.
12. **`sc_links_N1`** (12779): `nt_links sc_N1 = map crw1 Lk1 ++ cfl1 ++ wl1`.
13. **`sc_links_N12`** (12809) / **`sc_links_N21`** (12855): the full two-splice decompositions.
    **How they help:** the three-way decomposition (kept / fresh / wire) is the basis for the "crux" case-split in the proof plan. If the endpoint-level lemmas need to decompose a link of sc_N2 (or sc_N1) against its three blocks, these are the entry points.

### E. Wire-boundary preservation (ALL ALREADY PROVEN)

14. **`rw1_pres_wb2`** (11415) / **`rw2'_pres_wb1`** (11423): rewiring by one rule preserves the other rule's wire-boundary test.
15. **`rewire_endpoint_pres_wb_ab_cd`** (11241) / **`rewire_endpoint_pres_wb_cd_ab`** (11327): endpoint-level versions.
16. **`rw1_fixes_c0`** (11435) / **`rw1_fixes_d0`** (11442) / **`rw2'_fixes_a0`** (11512) / **`rw2'_fixes_b0`** (11519): rewires fix the other rule's main ports.
17. **`r1wb_not_r2wb`** (17476): a port cannot be both r1-wire-bound and r2-wire-bound.
    **How they help:** the disjointness facts that let the combined walk be decomposed into r1 and r2 segments, and that let the filter predicates (`P_cd`, `P_ab`) be manipulated.

### F. sc_wl_char helpers (ALL ALREADY PROVEN, 17204–18147)

18. **`t_chain_not_last_step`** (17204), **`nodup_to_tnodup`** (17232), **`tnodup_to_nodup`** (17244), **`r2wb_nodup_len_bound`** (17256), **`comb_walk_wb_ports`** (17314), **`filter_cover_len`** (17379), **`sc2_r1_walk_len`** (17441), **`r2seg_tc_cons`** (17504), **`r2seg_terminating`** (17526), **`filter_comb_walk_head_is_start`** (17657), **`sc_bound_r1_not_r2bound`** (17697), **`resolve_tchain_len`** (17724), **`t_chain_prefix_bound`** (17789), **`comb_walk_S_nonnil`** (17837), **`comb_walk_short_terminates`** (17857), **`comb_walk_stable_reduce`** (17947), **`r2seg_terminating_r1`** (17995), **`comb_walk_r1_tchain`** (18147).
    **How they help:** the t-chain / walk / budget machinery that `sc_wl_char` uses. If the new endpoint-level lemmas (L1/L2 below) follow the same induction-on-steps structure, these are the reusable components. In particular:
    - `resolve_tchain_len` (17724): bounds the length of a resolution t-chain by the step budget.
    - `t_chain_prefix_bound` (17789): a t-chain is a prefix of a longer t-chain.
    - `comb_walk_stable_reduce` (17947): the walk is stable under budget reduction (used in the "CRUX" step of `sc_wl_char`).
    - `r2seg_terminating` (17526) / `r2seg_terminating_r1` (17995): r2-segment termination properties.

### G. Stdlib Permutation lemmas (imported via `Stdlib.Sorting.Permutation`, line 18)

Confirmed available (from `/home/gsv/.opam/default/lib/coq/user-contrib/Stdlib/Sorting/Permutation.v`):
- **Constructors:** `perm_nil`, `perm_skip`, `perm_swap`, `perm_trans` (inductive `Permutation`, line 27).
- **Core:** `Permutation_refl` (54), `Permutation_sym` (64), `Permutation_trans` (71), `Permutation_in` (126).
- **Append:** `Permutation_app` (152): `Permutation l l' -> Permutation m m' -> Permutation (l++m) (l'++m')`. **This is the key lemma for combining the four subclaims.**
- **Append-comm:** `Permutation_app_comm` (182): `Permutation (l++l') (l'++l)`. **Needed to swap the cwl1_comb/cwl2_comb blocks.**
- **Append-head:** `Permutation_app_head` (145): `Permutation tl tl' -> Permutation (l++tl) (l++tl')`.
- **Cons-app:** `Permutation_cons_app` (217): `Permutation l (l1++l2) -> Permutation (a::l) (l1++a::l2)`.
- **App-middle:** `Permutation_app_middle` (209): `Permutation (l1++l2) (l3++l4) -> Permutation (l1++l++l2) (l3++l++l4)`.
- **Map:** `Permutation_map` (627): `Permutation l l' -> Permutation (map f l) (map f l')`. **Needed to push `canon_rename` through the permutation.**
- **NoDup:** `NoDup_Permutation` (484), `Permutation_NoDup` (515). **May be needed for the deduplication argument.**
- **Length:** `Permutation_length` (268).

All of these are already used in the file (e.g., `perm_interleave` at 19373 uses `Permutation_trans`, `Permutation_app_comm`, `Permutation_app_head`, `Permutation_cons_app`, `Permutation_refl`).

### H. Tactic patterns from `sc_wl_char` that transfer

1. **Induction on the step bound `n`** (18433): `revert p t Hp Hpc Hpd. induction n as [|n' IHn']; intros ...`. Transfers directly to the new endpoint-level lemmas (L1/L2), which also reason about resolution chains bounded by a step count.
2. **Case-split on `far_endpoint`** (18438): `destruct (far_endpoint A sc_N2 p) as [e|] eqn:Hfe_sc`. Transfers to L1/L2 (split on `far_endpoint A N p`).
3. **Case-split on the wire-boundary test** (18446): `destruct (is_wire_bound_pos A Ar c d r2 f) eqn:Hwb2`. Transfers to L1/L2 (split on `is_wire_bound_pos` for the other rule).
4. **Apply the IH to the wire partner** (18485): `pose proof (IHn' esc t Hage Hec Hed H) as HIH`. Transfers to L1/L2 (apply the IH to the wire partner of the current port).
5. **Budget accounting via t-chain length bounds** (18511–18519): `t_chain_terminating_len_bound` + `Nat.sub_add` + `lia`. Transfers to L1/L2 (the combined budget `sc_cb = sc_bb1 + sc_bb2` must be split between the r1 and r2 segments).
6. **NoDup-based contradiction for overlapping walks** (18549–18691): `comb_walk_nodup_term` + `in_split_at'` + `NoDup_cons_iff`. Transfers if L1/L2 need to argue that the r1 and r2 segments of the combined walk are disjoint.
7. **`cbn` + `rewrite` to normalize the `comb_resolve` unfold** (18492): `unfold comb_resolve. cbn. rewrite HfeN_destr. cbn.`. Transfers directly (the same normalization is needed in L1/L2).

## Proposed proof structure

### Lemma decomposition

Following the in-source proof plan (19341–19363), the top-level strategy is:
- **(1)** `map canon_rename (cwl1s ++ wl2p) ~ cwl_comb`
- **(2)** `cwl2s ++ wl1p ~ cwl_comb`
- `sc_wl_block` by `Permutation_trans (Permutation_sym (1)) (2)`.

Each of (1) and (2) splits into two subclaims (one per rule), giving four subclaims:

| # | Subclaim | Side | Tool | Status |
|---|----------|------|------|--------|
| (1a) | `Permutation (map canon_rename cwl1s) cwl1_comb` | LHS | `bridge_ep` + **L1** (new) | **NEW** |
| (1b) | `Permutation (map canon_rename wl2p) cwl2_comb` | LHS | **L3** (new, r2-side `sc_wl_char`) + **L4** (new, r1-side `bridge_ep`) | **NEW** |
| (2a) | `Permutation cwl2s cwl2_comb` | RHS | **L2** (new) | **NEW** |
| (2b) | `Permutation wl1p cwl1_comb` | RHS | `sc_wl_char` (exists) | **REUSE** |

### New lemmas (minimal set)

**L1** (endpoint-level, r1-side, for (1a)):
```coq
(* For an r1 boundary port p of N (outside c/d): the r1 resolution in N,
   rewired by rw2'e, equals the combined resolution. *)
Local Lemma L1 (p : port_ref) (Hp : has_agent A N (fst p))
        (Hpc : fst p <> c) (Hpd : fst p <> d)
        (Hr1 : is_bound_port (Ar (fst (ru_lhs r1))) (Ar (snd (ru_lhs r1))) a b p = true) :
  resolve_wire_endpoint A Ar N a b r1 sc_bb1 p = Some t ->
  exists t', comb_resolve sc_cb p = Some t' /\ t = rw2'e t' \/ t' = rw2'e t.
```
*(Exact statement TBD — see Risks. The direction of the `rw2'e` relation and the handling of the "t is a c/d handoff port" case need to be pinned down.)*
**Strategy:** induction on the r1 resolution chain (pattern 1–4 from §H). At each step, use `rewire_endpoint_pres_wb_cd_ab` (11327) to show that `rw2'e` preserves the r1 wire-boundary test, so the r1 chain in N is unchanged by `rw2'e`. The r2 "diversions" in the combined walk are absorbed by the `sc_bb2` budget (pattern 5).

**L2** (endpoint-level, r2-side, for (2a)):
```coq
(* For an r2 boundary port p of N (outside a/b): the r2 resolution in N,
   rewired by rw1'e, equals the combined resolution. *)
Local Lemma L2 (p : port_ref) (Hp : has_agent A N (fst p))
        (Hpa : fst p <> a) (Hpb : fst p <> b)
        (Hr2 : is_bound_port (Ar (fst (ru_lhs r2))) (Ar (snd (ru_lhs r2))) c d p = true) :
  resolve_wire_endpoint A Ar N c d r2 sc_bb2 p = Some t ->
  exists t', comb_resolve sc_cb p = Some t' /\ t = rw1'e t' \/ t' = rw1'e t.
```
**Strategy:** symmetric to L1.

**L3** (r2-side `sc_wl_char`, for (1b)):
```coq
(* The r2 resolution in sc_N1 equals the combined resolution, terminal related by rw1'e. *)
Local Lemma L3 (n : nat) (p : port_ref) (t : port_ref)
        (Hp : has_agent A N (fst p)) (Hpa : fst p <> a) (Hpb : fst p <> b) :
  resolve_wire_endpoint A Ar sc_N1 c d r2 n p = Some t ->
  exists t', comb_resolve (n + sc_bb1) p = Some t' /\ t = rw1'e t'.
```
**Strategy:** mirror of `sc_wl_char` (18427). The step-level bridge is the r1-symmetric version of `sc_far_endpoint` (14612), which does NOT exist and must be proved as a sub-lemma:
```coq
Local Lemma sc_far_endpoint_r1 (p : port_ref) (Hp : has_agent A N (fst p))
        (Hpa : fst p <> a) (Hpb : fst p <> b) :
  far_endpoint A sc_N1 p
    = match far_endpoint A N p with
      | None => None
      | Some f => if is_wire_bound_pos A Ar a b r1 f then r1_jump f else Some (rw1'e f)
      end.
```
(where `r1_jump` is the r1-symmetric of `r2_jump` at 13833.)

**L4** (r1-side `bridge_ep`, for (1b)):
```coq
(* canon_rename_endpoint ∘ rw1e = rw1'e, for ports of N outside c/d. *)
Local Lemma bridge_ep_r1 (e : port_ref) (He : has_agent A N (fst e))
        (Hec : fst e <> c) (Hed : fst e <> d) :
  (comm_map sc_M sc_M1 sc_M2 (fst (rw1e e)), snd (rw1e e)) = rw1'e e.
```
**Strategy:** mirror of `bridge_ep` (19217). The hand-off case uses `cm_fresh1` (12904) instead of `cm_fresh2p` (12962); the off-c/d case uses `cm_fixes_agent` (19199) / `cm_fixes_cd` (19175).

### Dependency graph

```
sc_far_endpoint_r1 (new sub-lemma)
        |
        v
L3 (r2-side sc_wl_char) -----> (1b)
L4 (r1-side bridge_ep) ------+
L1 (r1 endpoint) ---------> (1a)
L2 (r2 endpoint) ---------> (2a)
sc_wl_char (exists) ------> (2b)
        |
        v
(1) = (1a) ++ (1b)  via Permutation_app
(2) = (2a) ++ (2b)  via Permutation_app + Permutation_app_comm
        |
        v
sc_wl_block via Permutation_trans (Permutation_sym (1)) (2)
```

### Independence marking

- **L1, L2, L3 (+ sc_far_endpoint_r1), L4** are mutually independent (no shared sub-lemmas beyond the existing infrastructure). They can be proved in **parallel** by up to 4 workers.
- **(1a), (1b), (2a), (2b)** each depend on exactly one of L1–L4 (plus existing lemmas) and are independent of each other. They can also be proved in parallel, after their respective L-lemma is done.
- The final assembly (`sc_wl_block`) depends on all four subclaims.

### Strategy per lemma

| Lemma | Strategy | Tactic family |
|-------|----------|---------------|
| `sc_far_endpoint_r1` | Case-split on `far_endpoint A N p`, then on `is_wire_bound_pos r1 f`; decompose the sc_N1 link against `sc_links_N1` (kept / fresh / wl1). Mirror of `sc_far_endpoint` (14612). | `destruct`, `cbn`, `rewrite`, `lia` (id-range for the fresh case) |
| L3 | Induction on `n`; case-split on `far_endpoint A sc_N1 p`, then on `is_wire_bound_pos r1 f`; apply IH to the r1 wire partner; budget accounting via `sc_bb1`. Mirror of `sc_wl_char` (18427). | `induction`, `destruct`, `pose proof`, `lia` |
| L4 | Case-split on `Nat.eqb x c` / `Nat.eqb x d`; hand-off case via `cm_fresh1`; off-c/d case via `cm_fixes_agent`. Mirror of `bridge_ep` (19217). | `destruct`, `simpl`, `f_equal`, `exact` |
| L1 | Induction on the r1 resolution chain; use `rewire_endpoint_pres_wb_cd_ab` to show `rw2'e` preserves the r1 wire-boundary test; absorb r2 diversions via the `sc_bb2` budget. | `induction`, `destruct`, `pose proof`, `lia` |
| L2 | Symmetric to L1. | Same |
| (1a) | `map_ptw_link` + `canon_rename_mk_link` + `bridge_ep` + L1; then `Permutation_map` or a direct `In`-based argument. | `apply map_ptw_link`, `rewrite`, `exact` |
| (1b) | `map_ptw_link` + `canon_rename_mk_link` + L4 + L3; then `Permutation_map`. | Same |
| (2a) | `map_ptw_link` + L2; then `Permutation_map`. | Same |
| (2b) | `sc_wl_char` with `n = sc_bb1`; then `Permutation_map` (or a direct `In`-based argument using `rw2'e_inj` for the deduplication). | `pose proof sc_wl_char`, `apply Permutation_map` |
| `sc_wl_block` | `Permutation_app` to combine (1a)+(1b) into (1) and (2a)+(2b) into (2); `Permutation_app_comm` to swap the cwl1_comb/cwl2_comb blocks in (2); `Permutation_trans (Permutation_sym (1)) (2)`. | `apply Permutation_app`, `apply Permutation_app_comm`, `apply Permutation_trans` |

## Risks and open questions

1. **Exact statement of L1/L2 (direction of `rw2'e`).** The combined-resolution terminal `t'` may be a c/d handoff port (not r2-wire-bound), in which case `rw2'e t' ≠ t'` (it is freshened). The r1-resolution-in-N terminal `t` may also be a c/d port. The exact relationship between `t` and `t'` (which one is `rw2'e` of the other) depends on the direction of the walk. **This must be pinned down before writing L1/L2.** A `Compute` probe on a concrete two-rule splice with a c/d handoff port would settle it.

2. **Deduplication (`remove_dup_links`).** Both `wl1p`/`wl2p` and `cwl1_comb`/`cwl2_comb` are deduplicated. The permutation claims require that the `rw2'e`/`rw1'e` mappings commute with deduplication. `rw2'e_inj` (13941) gives partial injectivity (on non-fresh ports), but a full injectivity lemma for `rw2'e`/`rw1'e` on the relevant domain may be needed. Alternatively, the permutation can be proved at the level of the pre-dedup lists (via `Permutation_map` + `Permutation_NoDup`), avoiding the deduplication issue entirely.

3. **`perm_interleave` may not fit.** The `perm_interleave` lemma (19373) swaps two "passenger" blocks while permuting two "active" blocks. The wire-block combination in `sc_wl_block` has a different shape (four blocks, two per side). A small new "block-swap" lemma (or a direct `Permutation_app` + `Permutation_app_comm` sequence) may be needed. This is low-risk (pure Stdlib Permutation manipulation).

4. **Budget splitting in L1/L2.** The combined budget `sc_cb = sc_bb1 + sc_bb2` must be split between the r1 and r2 segments of the combined walk. The exact split depends on the length of the r1 (or r2) chain, which is bounded by `sc_bb1` (or `sc_bb2`). The `t_chain_terminating_len_bound` / `resolve_tchain_len` machinery (17724) should handle this, but the exact instantiation needs care.

5. **`sc_far_endpoint_r1` may be non-trivial.** The r1-symmetric version of `sc_far_endpoint` (14612) requires decomposing a link of sc_N1 against `sc_links_N1` (kept / cfl1 / wl1). The "crossing" case (wl1, the r1 wire link) is analogous to the "crossing" case in the proof plan (wl2), which was described as "the remaining work." However, since `sc_far_endpoint` (the r2-side version) is already proved, the r1-side version should be a straightforward mirror.

## Recommendation

1. **Pin down the exact statement of L1/L2** by running a `Compute` probe on a concrete two-rule splice with a c/d handoff port (to determine the direction of the `rw2'e` relation). This is the highest-risk item and should be resolved before any worker is dispatched.
2. **Dispatch 4 parallel workers** for L1, L2, L3 (+ `sc_far_endpoint_r1`), and L4. They are mutually independent and each is a mirror of an existing proved lemma (`sc_wl_char`, `bridge_ep`, `sc_far_endpoint`), so the risk is low.
3. **After the L-lemmas are proved**, the four subclaims (1a)–(2b) and the final assembly are routine (`map_ptw_link` + `Permutation_app` + `Permutation_app_comm` + `Permutation_trans`). A single worker (or the parent) can finish them in one session.
