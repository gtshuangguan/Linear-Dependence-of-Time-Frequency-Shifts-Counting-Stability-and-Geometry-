# Seal audit: Corollary 3.8 and Proposition 3.9

- Manifest ids: `ceil_sqrt_le_finrank_gaborSpan_v1` (`HRT.ceil_sqrt_le_finrank_gaborSpan`) and
  `countingFn_superadditive_v1` (`HRT.countingFn_superadditive`). Seal commit: 9ed3251 (parent 398ff7e).
- Auditor: independent reviewer agent (refute-first brief; did not see the prover's verdict).
- Date: 2026-12-19.
- Verdict: **PASS**. The source nodes `cor:rank` and `prop:superadd` are credited PROVED.

## Evidence the auditor checked

1. Seal diff: in `HRTLean/Frozen/Cor38.lean` and `HRTLean/Frozen/Prop39.lean` only the line between
   the proof markers changed (`by sorry` → `by exact HRT.Provider.ceil_sqrt_le_finrank_gaborSpan hd f hf Λ hΛ`
   and `by exact HRT.Provider.countingFn_superadditive hd f hf`, explicit binders in order); in the
   manifest only the two `state` fields changed. No change under `HRTLean/Frozen/Defs/`, to the
   other frozen files, the earlier sealed closures, `lakefile.toml`, `lake-manifest.json`,
   `lean-toolchain` or `scripts/`. All `definition_closure` hashes recomputed: 0 mismatches. Both
   statements equal the approved draft character for character.
2. Guards: GUARD OK; `check_lean_modules` PASS; `check_duplicate_names` PASSED; graph linter exit 0
   with the FROZEN_MANIFEST pin equal to the manifest sha256.
3. ABI: all 19 manifest hashes reproduced (Cor 3.8 `a80fd03c…`, Prop 3.9 `7d251fe0…`).
4. Axioms: `propext`, `Classical.choice`, `Quot.sound` only, for both exports, both providers and
   13 helpers. No forbidden constructs, defs or instances in the new modules.
5. Kernel replay (`leanchecker`) exit 0 for `Infra.Gabor`, `Provider.Cor38`, `Provider.Prop39`,
   `Frozen.Cor38`, `Frozen.Prop39` (per module, not `--fresh`).
6. Statement fidelity: MATCH against source L633–L635 (Cor 3.8) and L641–L660 (definition of
   N_{d,f} and Prop 3.9, both assertions) under D-2, D-3, D-4, D-6. Non-vacuity probe: for every m,
   `countingFn f m < ⊤`, `1 ≤ countingFn f m` for m ≥ 1, `countingFn f m ≤ m² − 1` for m ≥ 2, and a
   nonzero f exists. Provider types are `Expr.==` to the frozen types.
7. Route fidelity: both providers consume the sealed export `HRT.exceptionalSet_encard_le`; neither
   imports Cor 3.6. PR-6 and PR-7 describe the code and are sound.
8. Definition closure: no new defs or instances; ABI hashes unchanged.

| `name` | module | source lines | MATCH or DIFF | axioms | result |
|---|---|---|---|---|---|
| `HRT.ceil_sqrt_le_finrank_gaborSpan` | HRTLean.Frozen.Cor38 | 633–635 | MATCH (D-2, D-4) | standard | PASS: PROVED |
| `HRT.countingFn_superadditive` | HRTLean.Frozen.Prop39 | 641–647, 654–660 | MATCH (D-2, D-3, D-6) | standard | PASS: PROVED |
| `HRT.Provider.ceil_sqrt_le_finrank_gaborSpan` | HRTLean.Provider.Cor38 | 637–639 | MATCH (type identical) | standard | PASS |
| `HRT.Provider.countingFn_superadditive` | HRTLean.Provider.Prop39 | 662–704 | MATCH type; routes PR-6, PR-7 | standard | PASS |
| `HRT.two_le_finrank_of_mem` | HRTLean.Infra.Gabor | 638, 610 | MATCH | standard | PASS as helper |
| `HRT.norm_inner_tfShift_tfShift_eq` | HRTLean.Infra.Gabor | 288–291 | MATCH (same modulus) | standard | PASS as helper |
| `HRT.gaborSpan_union_image` | HRTLean.Infra.Gabor | 673–677 | MATCH | standard | PASS as helper |
| `HRT.eventually_inf_map_tfShift_eq_bot` | HRTLean.Infra.Gabor | 679–688 | DIFF (route PR-6) | standard | PASS as helper |
| `HRT.norm_inner_le_sum_orthonormalBasis` | HRTLean.Infra.Gabor | PR-6 bound | DIFF (route PR-6) | standard | PASS as helper |
| `HRT.exceptionalSet_subsingleton` | HRTLean.Infra.Gabor | 649, 610 | MATCH | standard | PASS as helper |
| `HRT.Provider.finite_exceptionalSet` | HRTLean.Provider.Prop39 | 663, 698 | MATCH | standard | PASS as helper |
| `HRT.Provider.exists_glue` | HRTLean.Provider.Prop39 | 673–698 | DIFF (route PR-7) | standard | PASS as helper |
| `HRT.Provider.exists_finrank_eq` | HRTLean.Provider.Prop39 | 649 | DIFF (route PR-7) | standard | PASS as helper |
| `HRT.Provider.encard_le_countingFn` | HRTLean.Provider.Prop39 | 643 | MATCH | standard | PASS as helper |

## Findings and resolutions

1. LOW. `HRT.exp_ne_zero_aux` in `Infra/Gabor.lean` was unused. **Fixed:** removed.
2. LOW. The `sec3#N1` note said N(m) ≥ m needs Cor 3.6; it follows by induction from the sealed
   second assertion of Prop 3.9 and N(1) ≥ 1. **Fixed:** new non-frozen module
   `HRTLean/Infra/CountingFn.lean` proves `HRT.countingFn_one` (N(1) = 1) and
   `HRT.natCast_le_countingFn` (N(m) ≥ m), consuming the sealed export; node upgraded to
   PROVED_HELPER_BY_ROUTE (no cycle: Prop 3.9 uses only N(1) ≥ 1).
3. INFO. The Prop 3.9 provider docstring line ranges were off by one. **Fixed:** L654–L660, L662–L704.
4. INFO. Kernel replay was per module, not `--fresh` (a full Mathlib replay exceeds this container's
   memory). No change.
5. INFO. Two `prop:superadd` edge labels described only the printed proof. **Fixed:** they now note
   the Lean route PR-7.
6. INFO. `hd : 1 ≤ d` is automatic in Cor 3.8 (at d = 0, `2 ≤ Λ.card` is impossible) and needed in
   Prop 3.9 (D-2). No change.

After the fixes (non-frozen modules and documentation only): `lake build`, the three guards, the
graph linter, `leanchecker` on `Infra.Gabor`, `Infra.CountingFn`, `Provider.Prop39`, and the axiom
probe for the two new lemmas pass. No frozen file changed.
