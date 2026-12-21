# sc_wl_block proof progress (wire-link bridge)

Status: IN PROGRESS (blocked on MCP tooling quirk, not on the math).

## What's done
- `wl_bridge_r1` drafted in `src/INet/Rewrite.v` (after `bridge_ep`, before the
  wire-block comment), currently `Admitted`:
  ```
  Local Lemma wl_bridge_r1 (l : port_ref * port_ref) (Hl : In l wl1)
        (Hnc : negb (is_main_main_link c d l) = true)
        (Hnw : negb (link_incident_wire_bound A Ar c d r2 l) = true) :
    In (canon_rename (crw2 l)) wl1p.
  ```
- Proof skeleton (verified up to the `cc` extraction via MCP):
  ```
  Proof.
    unfold wl1, wire_links in Hl.
    apply (In_remove_dup_links _ _) in Hl.
    apply (proj1 (in_flat_map _ _ _)) in Hl.
    destruct Hl as [cc [Hcc Hlin]].
    (* Hcc : In cc (ru_conn r1); Hlin : In l (match wire_link N a b r1 cc with
       | Some l => l :: nil | None => nil end) *)
    (* NEXT: extract lw from Hlin, subst l, then show
       canon_rename (crw2 lw) = wire_link sc_N2 a b r1 cc. *)
  ```

## Blocker (MCP tooling, not math)
`destruct (wire_link A Ar N a b r1 cc) as [lw|]` and `inversion Hlin` both fail
with "This proof is focused, but cannot be unfocused this way" / "The type of
Hlin is not inductive." — a pyrocq state bug on `In`-elimination over a
`Definition`-produced `match` term. Workarounds to try:
- `case (wire_link A Ar N a b r1 cc) of ... end` (case analysis, not destruct).
- `set (wl_cc := wire_link A Ar N a b r1 cc). destruct wl_cc as [lw|].`
- `pose proof (wire_link A Ar N a b r1 cc) as wl_cc. destruct wl_cc as [lw|].`
- Fall back to `rocq compile` on a scratch file (as with the probes) if MCP stays stuck.

## Math (the actual bridge, once lw is extracted)
With `l = lw = wire_link N a b r1 cc`, need
`canon_rename (crw2 lw) = wire_link sc_N2 a b r1 cc`. Both sides are
`mk_link (resolve ...) (resolve ...)`; reduce to the per-endpoint statement:
`canon_rename (crw2 (resolve N a b r1 bi)) = resolve sc_N2 a b r1 bi` for each
boundary port `bi` of `cc`. This is the endpoint bridge, discharged by
`bridge_ep` (handles the hand-off freshening) + the I3 mirrors
(`sc_far_endpoint_sym` / `sc_wl_char_sym`) for the wire-jump steps.

## Remaining after wl_bridge_r1
- `wl_bridge_r2` (mirror: `In (canon_rename (crw1' l)) wl2p` for surviving r2
  wire links) — or the direct `map canon_rename wl2p ~ cwl2s ++ (crossing wl1p)`.
- Assemble `sc_wl_block` from the two bridges + `Permutation_app` /
  `Permutation_app_comm` + the crossing-component identification.
