# Proof Structure Analysis — S15: sc_wl_block (lens: Infrastructure)

## Statement

```coq
Local Lemma sc_wl_block :
  Permutation (map canon_rename (cwl1s ++ wl2p)) (cwl2s ++ wl1p).
```
(lines 11206–11208, `Admitted.`, inside `Section Commutation`.)

Block meanings (defs at 877–968):
- `cwl1s = map crw2 (filter P_cd wl1)` — r1 wire links of `N` surviving the `c d` splice, rewired by `rw2` (rel. `sc_N1`), canonicalized. (LHS, under `canon_rename`.)
- `wl2p = wire_links A Ar sc_N1 c d r2` — r2 wire links materialized in `sc_N1`. (LHS, under `canon_rename`.)
- `cwl2s = map crw1' (filter P_ab wl2)` — r2 wire links of `N` surviving the `a b` splice, rewired by `rw1'` (rel. `sc_N2`), canonicalized. (RHS.)
- `wl1p = wire_links A Ar sc_N2 a b r1` — r1 wire links materialized in `sc_N2`. (RHS.)
- `P_cd l := negb (is_main_main_link c d l) && negb (link_incident_wire_bound A Ar c d r2 l)`; `P_ab` symmetric.

**Plan in force** (in-source, 11163–11205 — the REFINED plan, NOT the superseded `cwl_comb` plan):
- (A) `map canon_rename cwl1s ~ (non-crossing part of wl1p)`  [r1 wires]
- (B) `map canon_rename wl2p  ~ cwl2s ++ (crossing part of wl1p)`  [r2 wires]
- then `sc_wl_block` by `Permutation_app` / `Permutation_app_comm`, since `wl1p = (non-crossing wl1p) ++ (crossing wl1p)`.
- Key tool: `bridge_ep` (11033) — `canon_rename` commutes with the rewire, undoing the freshening-base shift. The per-connection wire-link bridge lemmas are proved from `bridge_ep` + the I3 mirrors (`sc_far_endpoint_sym`, the `sc_N1` mirror of `sc_far_endpoint`).

> **Delta vs. the prior S4 analysis** (`tasks/proof_notes/59/S4/analysis-1.md`): that report analyzed the SUPERSEDED `cwl_comb` plan. Two of the gaps it flagged are now CLOSED in-tree:
> - `sc_far_endpoint_sym` (10081) — the `sc_N1` mirror of `sc_far_endpoint` — **now EXISTS** (was "does NOT exist" in S4).
> - `sc_wl_char_sym` was **removed as dead code** (comment at 11181) — the refined plan does not route through `cwl_comb`, so it is not needed.
> Still missing (unchanged): an r1-symmetric `bridge_ep` (`rw1e` rel. `sc_N2` vs `rw1'e` rel. `N`) and any "crossing" predicate/partition.

## Landscape

### A. canon_rename / rewire bridges (the core tools — ALL ALREADY PROVEN)

1. **`bridge_ep`** (11033) — the endpoint bridge between `rw2e` (rel. `sc_N1`) and `rw2'e` (rel. `N`):
   ```coq
   Local Lemma bridge_ep (e : port_ref) (He : has_agent A N (fst e))
           (Hea : fst e <> a) (Heb : fst e <> b) :
     (comm_map sc_M sc_M1 sc_M2 (fst (rw2e e)), snd (rw2e e)) = rw2'e e.
   ```
   **How it helps:** the single most important reusable fact. Combined with `canon_rename_mk_link` it gives the pointwise reduction **`canon_rename (crw2 l) = crw2' l`** (i.e. `canon_rename ∘ crw2 = crw2'`) for links whose endpoints are ports of `N` outside `a b`. This collapses subclaim (A)'s LHS `map canon_rename cwl1s` to `map crw2' (filter P_cd wl1)` — a pure N-coordinate object. **Gap:** the r1-symmetric version (`(comm_map (fst (rw1e e)), snd (rw1e e)) = rw1'e e`, for ports outside `c d`) does **NOT** exist. Needed only if (B) is attacked from the `cwl2s` side in N-coordinates; see Risks.

2. **`canon_rename_mk_link`** (9950):
   ```coq
   Local Lemma canon_rename_mk_link (e1 e2 : port_ref) :
     canon_rename (mk_link e1 e2)
       = mk_link (comm_map sc_M sc_M1 sc_M2 (fst e1), snd e1)
                 (comm_map sc_M sc_M1 sc_M2 (fst e2), snd e2).
   ```
   **How it helps:** pushes `canon_rename` through `mk_link` so endpoint-level arguments are done one endpoint at a time. Together with `bridge_ep` it is the entire proof of the `canon_rename ∘ crw2 = crw2'` reduction.

3. **`canon_kept`** (9974): `canon_rename (crw2 (rw1 l)) = crw1' (rw2' l)` for `l ∈ Lk12`.
   **How it helps:** the worked PATTERN for a `canon_rename`-block equality (decompose via `canon_rename_mk_link`, then endpoint-level equalities, then `map_ptw_link`). The wire-block reductions follow the identical pattern.

4. **`canon_cfl1`** (9996) / **`canon_cfl2p`** (10031): `map canon_rename cfl1 = cfl1p` / `map canon_rename cfl2p = cfl2`.
   **How it helps:** confirms the `map_ptw_link` + `canon_rename_mk_link` recipe works for whole blocks (already used by `sc_ni_links` at 11244–11245).

5. **`crw2_crw1_eq`** (2619) / **`crw1'_crw2'_eq`** (2632): `crw2 (crw1 l) = crw2 (rw1 l)` / `crw1' (crw2' l) = crw1' (rw2' l)`.
   **How it helps:** canonicalizing commutes with the rewire maps (via `mk_link_endpoint_map`); available if a rewire composition needs to be normalized.

### B. Far-endpoint characterizations (the "I3 mirrors" — BOTH NOW EXIST)

6. **`sc_far_endpoint`** (5080) — the `sc_N2`-side step bridge:
   ```coq
   Local Lemma sc_far_endpoint (p : port_ref) (Hp : has_agent A N (fst p))
           (Hpc : fst p <> c) (Hpd : fst p <> d) :
     far_endpoint A sc_N2 p
       = match far_endpoint A N p with
         | None => None
         | Some f => if is_wire_bound_pos A Ar c d r2 f then r2_jump f else Some (rw2'e f)
         end.
   ```
7. **`sc_far_endpoint_sym`** (10081) — the `sc_N1`-side mirror (swap `sc_N2→sc_N1`, `c d r2→a b r1`, `r2_jump→r1_jump`, `rw2'e→rw1e`):
   ```coq
   Local Lemma sc_far_endpoint_sym (p : port_ref) (Hp : has_agent A N (fst p))
           (Hpa : fst p <> a) (Hpb : fst p <> b) :
     far_endpoint A sc_N1 p
       = match far_endpoint A N p with
         | None => None
         | Some f => if is_wire_bound_pos A Ar a b r1 f then r1_jump f else Some (rw1e f)
         end.
   ```
   **How they help:** the engine for the per-connection wire-link bridges. They say: walking one step in the spliced net either (i) jumps across the *other* rule's wire (`r2_jump`/`r1_jump`) — the "crossing" case — or (ii) is just the N-far-endpoint rewired (`rw2'e`/`rw1e`) — the "non-crossing" case. This dichotomy is exactly the non-crossing/crossing split the plan needs. **Both exist** — the S4-flagged gap is closed.

8. **`sc_wl_char`** (9115) — the full r1-side resolution bridge (sc_N2 → combined):
   ```coq
   Local Lemma sc_wl_char (n : nat) (p : port_ref) (t : port_ref)
           (Hp : has_agent A N (fst p)) (Hpc : fst p <> c) (Hpd : fst p <> d) :
     resolve_wire_endpoint A Ar sc_N2 a b r1 n p = Some t ->
     exists t', comb_resolve (n + sc_bb2) p = Some t' /\ t = rw2'e t'.
   ```
   **How it helps:** a ready-made per-connection bridge for the `sc_N2`/r1 side (instantiating `n = sc_bb1`). It is the template for the new per-connection bridges; the refined plan builds them directly from `bridge_ep` + `sc_far_endpoint_sym` rather than via `comb_resolve`, but `sc_wl_char` is the closest existing analogue and its proof (induction on `n`, case-split on `far_endpoint`, then on `is_wire_bound_pos`) is the tactic template. **Note:** its `sc_N1`/r2 mirror (`sc_wl_char_sym`) was removed as dead code (11181) and is not required by the refined plan.

### C. Wire-link endpoint / structure lemmas (ALL ALREADY PROVEN)

9. **`wl1_ends_in_N`** (4400) / **`wl2_ends_in_N`** (4355): an end of a materialized wire link of `N` is a link-end of `N` (or a fresh hand-off target).
   **How it helps:** pins the endpoints of `wl1`/`wl2` links to ports of `N` — the hypothesis shape `bridge_ep` needs (`has_agent A N (fst e)`, `fst e <> a/b`).
10. **`sc_p_not_in_wl1`** (4467) / **`sc_p_not_in_wl2`** (4446): a dangling port of `N` is an end of no materialized wire link.
    **How it helps:** the `None` branch of the far-endpoint cases (a wire link cannot terminate at a dangling port).
11. **`wire_link_Some_char`** (`WireResolveProps.v:824`): `wire_link … c = Some l -> exists i j qi qj, wire_positions c = Some (i,j) ∧ resolve… bi = Some qi ∧ resolve… bj = Some qj ∧ l = mk_link qi qj`.
    **How it helps:** the structural characterization of a materialized wire link (endpoints = resolved external endpoints of the two boundary positions). Entry point for any per-connection argument.
12. **`wire_link_canonical`** (`WireResolve.v:170`): every materialized wire link is in `mk_link` orientation.
    **How it helps:** lets `crw*`/`canon_rename` be applied without re-canonicalization bookkeeping on the wire blocks.
13. **`wire_link_ends_distinct`** (`ResolveWalk.v:1075`) / **`wire_links_disjoint_ends`** (`ResolveWalk.v:2929`): distinct wire links have disjoint ends.
    **How it helps:** injectivity/multiplicity control for the deduplication argument (each component contributes one copy).
14. **`r1_jump_Some_char`** (6040) / **`r2_jump_Some_char`** (6026): `r*_jump f = Some e -> exists f', wire_partner_of … f = Some f' ∧ r*res f' = Some e`.
    **How it helps:** unpacks the "crossing" jump in `sc_far_endpoint(_sym)` to the wire partner + resolution.

### D. Disjointness / wire-boundary facts (ALL ALREADY PROVEN)

15. **`sc_f_not_r1wb`** (5997): an r2-wire-bound port is not r1-wire-bound (and the symmetric `r1wb_not_r2wb`).
    **How it helps:** the two rules' wire-boundary sets are disjoint — this is what makes the non-crossing/crossing partition of `wl1p` clean (a `wl1p` link is either incident to a `c d` wire-bound port or it is not, and the "both" case is impossible).
16. **`rewire_endpoint_pres_wb_ab_cd`** (1364) / **`rewire_endpoint_pres_wb_cd_ab`** (1450) and the link-level `rw1_pres_wb2` / `rw2'_pres_wb1` (≈2647/2673): rewiring by one rule preserves the other rule's wire-boundary test.
    **How it helps:** lets the `P_cd`/`P_ab` filters be pushed past the rewire maps (the `filter_map_*` lemmas at 2409–2774 are built on these).
17. **`mm_mk_link`** (2525) / `wb_mk_link` (nearby): the main–main and wire-boundary tests are invariant under `mk_link` orientation.
    **How it helps:** the filters commute with canonicalization.

### E. Map / filter / dedup utilities (ALL ALREADY PROVEN)

18. **`map_ptw_link`** (2041): `(∀ x, In x l → f x = g x) → map f l = map g l`.
    **How it helps:** the standard pointwise `map`-equality driver (used by every `canon_*` lemma and by the `canon_rename ∘ crw2 = crw2'` reduction).
19. **`filter_fusion_link`** (2387) / **`filter_comm_link`** (2502): `filter g (filter f l) = filter (f∧g) l` / commutativity of two filters.
    **How it helps:** manipulate the `P_cd`/`P_ab` filters and build the partition `filter (negb cross) ++ filter cross`.
20. **`In_remove_dup_links`** (`WireResolve.v:137`): `In x (remove_dup_links ls) → In x ls`.
21. **`remove_dup_links_permutation`** (`HalfSwap.v:1548`): `Permutation l1 l2 → Permutation (remove_dup_links l1) (remove_dup_links l2)`.
22. **`remove_dup_links_map_perm`** (`Rewrite.v:2421`): dedup commutes with a `map` up to permutation.
    **How they help (20–22):** `wl1p`/`wl2p`/`cwl1s`/`cwl2s` are all deduplicated (`wire_links` = `remove_dup_links (flat_map …)`). The permutation claims must be stated/proved at the deduplicated level; these lemmas let a pre-dedup `Permutation` be lifted through `remove_dup_links`.
23. **`rw2'e_inj`** (4153): `rw2'e x = p ∧ fst p ≤ max_agent_id N → x = p`.
    **How it helps:** `rw2'e` is the identity on non-fresh ports — used to argue the rewire is injective on the relevant domain (multiplicity control for dedup).
24. **`rewire_endpoint_char`** (4115): `rewire_endpoint … e = e ∨ ∃ pr, … = freshen_pr … pr`.
    **How it helps:** the fixed-vs-freshened dichotomy used throughout endpoint-level arguments.

### F. Link-block decompositions (ALL ALREADY PROVEN)

25. **`sc_links_N1`** (2902): `nt_links sc_N1 = map crw1 Lk1 ++ cfl1 ++ wl1`.
26. **`sc_links_N2`** (2915): `nt_links sc_N2 = map crw2' Lk2 ++ cfl2 ++ wl2`.
27. **`sc_links_N12`** (2932) / **`sc_links_N21`** (2978): the full two-splice decompositions (these are where `cwl1s`/`cwl2s`/`wl2p`/`wl1p` enter).
    **How they help:** if a per-connection bridge must decompose a link of `sc_N1`/`sc_N2` against its three blocks (kept / fresh / wire), these are the entry points (exactly how `sc_far_endpoint(_sym)` is proved).

### G. comm_map facts (ALL ALREADY PROVEN)

28. **`cm_id`** (159), **`cm_fresh1`** (3027), **`cm_fresh2p`** (3085), **`cm_fixes_cd`** (10991), **`cm_fixes_agent`** (11015).
    **How they help:** the ingredients of `bridge_ep` (and of any r1-symmetric `bridge_ep_r1` if it becomes needed): `comm_map` is the identity on surviving ids and shifts fresh ids by the freshening-base difference.

### H. Stdlib Permutation lemmas (imported via `Stdlib.Sorting.Permutation`, line 23)

Confirmed present in `/home/gsv/.opam/default/lib/coq/user-contrib/Stdlib/Sorting/Permutation.v`:
- **Core:** `Permutation_refl` (54), `Permutation_sym` (64), `Permutation_trans` (71), `Permutation_in` (126).
- **Append:** `Permutation_app` (152): `Permutation l l' → Permutation m m' → Permutation (l++m) (l'++m')`. **Key for combining (A)+(B).**
- **Append-comm:** `Permutation_app_comm` (182): `Permutation (l++l') (l'++l)`. **Key for the final block shuffle.**
- **Append-middle:** `Permutation_app_middle` (209): `Permutation (l1++l2) (l3++l4) → Permutation (l1++l++l2) (l3++l++l4)`. **Key for moving the `cwl2s` block past the `wl1p` partition.**
- **Append-head/tail:** `Permutation_app_head` (145), `Permutation_app_tail` (138), `Permutation_cons_app` (217).
- **Map:** `Permutation_map` (627): `Permutation l l' → Permutation (map f l) (map f l')`. **Lets `canon_rename` be pushed through a permutation if a subclaim is proved pre-rename.**
- **NoDup:** `Permutation_NoDup` (515). **For the deduplication argument.**
All already exercised in-file (e.g. `perm_interleave` at 11215 uses `Permutation_trans`/`Permutation_app_comm`/`Permutation_app_head`/`Permutation_cons_app`/`Permutation_refl`).

### I. Tactic patterns that transfer (from `sc_far_endpoint_sym` / `sc_wl_char`)

1. **Case-split on `far_endpoint A N p`** then on `is_wire_bound_pos` (5090, 10091): the non-crossing vs crossing dichotomy.
2. **Decompose the spliced-net link against `sc_links_N*`** (kept / fresh / wire) to locate the unique incident link (5131–5179, 10132–10179).
3. **Id-range discharge for the fresh case** (a fresh port has id `> sc_M`, contradicting a bound-port id `≤ sc_M`).
4. **`cbn` + `rewrite` to normalize the `resolve_wire_endpoint`/`comb_resolve` unfold** (9128, 9180).
5. **`map_ptw_link` + `canon_rename_mk_link` + endpoint equality** for whole-block `canon_rename` reductions (9974–10055).

## Proposed proof structure

### Definitions to add (infrastructure, not proofs)

- **`cross`** (the "crossing" predicate — does NOT exist yet):
  ```coq
  Local Definition cross (l : port_ref * port_ref) : bool :=
    link_incident_wire_bound A Ar c d r2 l.
  ```
  A `wl1p` link (an r1 wire link of `sc_N2`) "crosses" iff it is incident to a `c d` wire-bound port (i.e. its external endpoint landed on an r2 wire). `link_incident_wire_bound` (`Boundary.v:175`) already exists; only the named predicate + the partition are new.
- **`wl1p_nc := filter (negb cross) wl1p`** (non-crossing part), **`wl1p_x := filter cross wl1p`** (crossing part).

### Lemma decomposition

| # | Lemma | Statement | Justification | Status |
|---|-------|-----------|---------------|--------|
| PL | partition | `Permutation wl1p (wl1p_nc ++ wl1p_x)` | `filter` splits a list by a predicate; `sc_f_not_r1wb` makes the two parts disjoint | **NEW** (trivial, Stdlib `filter`) |
| R  | rename-reduce | `map canon_rename cwl1s = map crw2' (filter P_cd wl1)` | `canon_rename_mk_link` + `bridge_ep` + `map_ptw_link` (the `canon_rename ∘ crw2 = crw2'` reduction) | **NEW** (mechanical) |
| A  | r1-wire bridge | `Permutation (map crw2' (filter P_cd wl1)) wl1p_nc` | per-connection: a non-crossing r1 wire of `N`, rewired by `rw2'e`, is exactly the corresponding non-crossing r1 wire of `sc_N2`; from `sc_far_endpoint` (non-crossing branch) + `wire_link_Some_char` | **NEW** (hard) |
| B  | r2-wire bridge | `Permutation (map canon_rename wl2p) (cwl2s ++ wl1p_x)` | per-connection: an r2 wire of `sc_N1`, renamed, is either a surviving r2 wire of `N` (→ `cwl2s`) or a crossing r1 wire of `sc_N2` (→ `wl1p_x`); from `sc_far_endpoint_sym` (crossing branch) + `bridge_ep` + `wire_link_Some_char` | **NEW** (hard) |
| —  | `sc_wl_block` | `Permutation (map canon_rename (cwl1s ++ wl2p)) (cwl2s ++ wl1p)` | assemble A + B + PL | **target** |

### Assembly (the `sc_wl_block` body, once A/B/PL/R exist)

```
map canon_rename (cwl1s ++ wl2p)
  = map canon_rename cwl1s ++ map canon_rename wl2p            (map_app)
  ~ wl1p_nc ++ (cwl2s ++ wl1p_x)                               (Permutation_app A B)
  ~ cwl2s ++ (wl1p_nc ++ wl1p_x)                               (Permutation_app_middle / Permutation_app_comm)
  ~ cwl2s ++ wl1p                                              (Permutation_trans (Permutation_sym PL))
```
(Optionally fold `R` into `A` first so `A` is stated directly as `Permutation (map canon_rename cwl1s) wl1p_nc`.)

### Dependency graph

```
bridge_ep, canon_rename_mk_link, map_ptw_link  (exist)
        |
        v
R (rename-reduce)  ──────────────┐
sc_far_endpoint, wire_link_Some_char (exist)
        |                         v
        +------------------> A (r1-wire bridge)
sc_far_endpoint_sym, bridge_ep, wire_link_Some_char (exist)
        |
        v
        B (r2-wire bridge)
filter (Stdlib) --> PL (partition)
        |
        v
   sc_wl_block  (Permutation_app A B; Permutation_app_middle; Permutation_sym PL)
```

### Independence marking

- **R, A, B, PL are mutually independent** (no shared new sub-lemma; each rests only on existing infrastructure). They can be proved in **parallel** by up to 4 workers.
- **A and B are the two hard lemmas**; R and PL are trivial/mechanical and can be folded into the A/B workers or done by the parent.
- `sc_wl_block` depends on all four and is a short assembly.

### Strategy per lemma

| Lemma | Strategy | Tactic family |
|-------|----------|---------------|
| PL | `filter` partition: `Permutation l (filter P l ++ filter (negb P) l)`. Prove by induction on `l` or via `Permutation_app` + `Permutation_in`. | `induction`, `simpl`, `Permutation_app`, `Permutation_in` |
| R | `map_ptw_link`; per link `l ∈ filter P_cd wl1`, `canon_rename (crw2 l) = crw2' l` via `canon_rename_mk_link` + `bridge_ep` (endpoints are ports of `N` outside `a b` by `wl1_ends_in_N`). | `apply map_ptw_link`, `rewrite canon_rename_mk_link`, `exact bridge_ep` |
| A | Per-connection on `ru_conn r1`: for each non-crossing r1 wire connection, the `sc_N2` materialized link equals the `N` materialized link rewired by `rw2'e`. Use `wire_link_Some_char` on both sides + `sc_far_endpoint` (non-crossing branch: `rw2'e` case). Lift to the deduplicated lists via `remove_dup_links_permutation` / `Permutation_map`. | `destruct` on connections, `pose proof wire_link_Some_char`, `rewrite sc_far_endpoint`, `Permutation_map` |
| B | Per-connection on `ru_conn r2` (in `sc_N1`): an r2 wire of `sc_N1`, renamed by `canon_rename`, lands on either a surviving r2 wire of `N` (→ `cwl2s`) or a crossing r1 wire of `sc_N2` (→ `wl1p_x`). Use `wire_link_Some_char` + `sc_far_endpoint_sym` (crossing branch: `r1_jump` case) + `bridge_ep`. Split the image into the two parts and show each permutes to the corresponding block. | `destruct`, `pose proof wire_link_Some_char`, `rewrite sc_far_endpoint_sym`, `case` on crossing, `Permutation_app` |
| `sc_wl_block` | Assemble per the body above. | `rewrite map_app`, `apply Permutation_app`, `apply Permutation_app_middle`, `apply Permutation_trans`, `apply Permutation_sym` |

## Risks and open questions

1. **`bridge_ep_r1` may be needed for (B).** `bridge_ep` covers `rw2e` (rel. `sc_N1`) vs `rw2'e` (rel. `N`). Subclaim (B)'s LHS `map canon_rename wl2p` is r2 wires in `sc_N1`, so `bridge_ep` applies directly. But if the proof of (B) is organized to first move the RHS `cwl2s` (which uses `rw1'` rel. `sc_N2`) into N-coordinates, an r1-symmetric bridge `(comm_map (fst (rw1e e)), snd (rw1e e)) = rw1'e e` (ports outside `c d`) is needed and does **NOT** exist. **Mitigation:** keep (B) entirely in the `sc_N1`/`sc_N2` coordinates and bridge only through `sc_far_endpoint_sym` (which already exists) — then `bridge_ep_r1` is unnecessary. Decide the coordinate convention before dispatching the (B) worker.

2. **Deduplication (`remove_dup_links`).** All four blocks are deduplicated. The per-connection bridges (A/B) are naturally proved at the pre-dedup (`flat_map`) level and must be lifted through `remove_dup_links`. `remove_dup_links_permutation` (HalfSwap.v:1548) + `Permutation_NoDup` (515) + `In_remove_dup_links` (WireResolve.v:137) support this; `wire_links_disjoint_ends` (ResolveWalk.v:2929) gives the multiplicity control (one copy per component). **Open:** confirm the lift composes cleanly when the two sides dedup *different* pre-images (the crossing component contributes to both `cwl2s`-side and `wl1p_x`-side reasoning).

3. **Endpoint-domain hypotheses for `bridge_ep`.** `bridge_ep` requires `has_agent A N (fst e)`, `fst e <> a`, `fst e <> b`. For (A) the endpoints come from `wl1` (ports of `N` by `wl1_ends_in_N`) — fine. For (B) the endpoints come from `wl2p` (resolved in `sc_N1`); they must be shown to be ports of `N` outside `a b` before `bridge_ep` applies. This is exactly what `sc_far_endpoint_sym` provides (it expresses `sc_N1` far-endpoints in terms of `N`). **Open:** the precise "endpoint of a `wl2p` link is a port of `N`" lemma may need a small helper (mirror of `wl2_ends_in_N` but for the `sc_N1`-materialized links).

4. **The "crossing" predicate's exact form.** `cross l := link_incident_wire_bound A Ar c d r2 l` is the natural choice, but the plan's prose ("incident to a wire-bound port of the other rule") must be checked against the actual endpoint encoding: a `wl1p` link's endpoints are *resolved external endpoints* (ports of `sc_N2`), and the crossing test must fire exactly when that external endpoint is a `c d` wire-bound port. `sc_f_not_r1wb` (5997) guarantees the partition is a true dichotomy. **Open:** verify by a `Compute`/`Search` probe that `link_incident_wire_bound A Ar c d r2` on a `wl1p` link captures precisely the crossing components (and not, e.g., a `c d` *hand-off* port, which is not a wire).

5. **`sc_wl_char` vs. direct `sc_far_endpoint_sym`.** The plan says the bridges are "proved from `bridge_ep` + the I3 mirrors (`sc_far_endpoint_sym`)". `sc_wl_char` (9115) is a stronger, already-proved per-connection bridge but is stated in terms of `comb_resolve` (the superseded plan's currency). It is unclear whether (A)/(B) can *reuse* `sc_wl_char` directly or must re-derive the per-connection fact from `sc_far_endpoint_sym`. **Recommendation:** attempt reuse of `sc_wl_char` for (A) first (it is the r1/`sc_N2` side, matching (A)); fall back to a fresh `sc_far_endpoint_sym`-based bridge if the `comb_resolve` currency does not line up with the `rw2'e`/`rw1e` currency the refined plan needs.

## Recommendation

1. **Add the two trivial infrastructure pieces first** (parent or a single worker, one session): the `cross` predicate + `wl1p_nc`/`wl1p_x` definitions, the partition lemma **PL**, and the rename-reduction **R** (`map canon_rename cwl1s = map crw2' (filter P_cd wl1)` via `canon_rename_mk_link` + `bridge_ep` + `map_ptw_link`). These de-risk the hard lemmas by fixing the exact currency each must produce.

2. **Probe the crossing predicate and the (B) coordinate convention** with rocq-mcp (`Compute`/`Search`/`Check`) before dispatching the hard workers: (a) confirm `link_incident_wire_bound A Ar c d r2` on a `wl1p` link is the right crossing test (Risk 4); (b) decide whether (B) needs `bridge_ep_r1` (Risk 1) or can stay in `sc_N1`/`sc_N2` coordinates via `sc_far_endpoint_sym`. These two decisions determine the exact statements of A and B.

3. **Dispatch the two hard bridges (A and B) in parallel** (independent worktrees), each a per-connection argument built from `wire_link_Some_char` + `sc_far_endpoint(_sym)` + `bridge_ep`, lifted through `remove_dup_links_permutation`. After A and B land, `sc_wl_block` is a short `Permutation_app` / `Permutation_app_middle` / `Permutation_sym` assembly (parent or one worker).
