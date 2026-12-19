# Seal audit: Proposition 3.1 (`HRT.projTF_linearIndependent`)

- Manifest id: `projTF_linearIndependent_v1`. Seal commit: 2c490e1 (parent 7da3bdb).
- Auditor: independent reviewer agent (refute-first brief; did not see the prover's verdict).
- Date: 2026-12-19.
- Verdict: **PASS**. The source node `prop:indep` is credited PROVED.

## Evidence the auditor checked

1. Only the proof body (`by sorry` → `by exact HRT.Provider.projTF_linearIndependent hd f hf z hz`)
   and the manifest `state` (`DRAFT_SORRY` → `SEALED`) changed for this anchor. No file under
   `HRTLean/Frozen/Defs/` changed; `lakefile.toml`, `lake-manifest.json` and the Mathlib checkout
   (v4.37.1) are unchanged.
2. The body passes exactly the explicit binders `hd f hf z hz`, in order.
3. `check_frozen_anchors.py`: GUARD OK. `check_lean_modules.py`: PASS. `check_duplicate_names.py`:
   PASSED. `lake build` succeeds; the only `sorry` warnings are the four DRAFT anchors.
4. Statement fidelity: MATCH against source L349–351 and the approved draft. The draft statement,
   elaborated with only Mathlib and `Frozen.Defs.ProjTF`, has ABI hash `57e7d18d…bd480`, equal to the
   manifest. The provider's type is `Expr.==` to the frozen type; nothing is smuggled.
5. No `sorry`, `admit`, `axiom`, `implemented_by`, `extern`, `opaque`, `unsafe`, `set_option`,
   macros or notation in the provider or infrastructure.
6. Axioms: `propext`, `Classical.choice`, `Quot.sound` only (frozen export and every helper).
7. Kernel replay (`leanchecker`) exit 0 for `HRTLean.Frozen.Prop31`, `HRTLean.Provider.Prop31`,
   `HRTLean.Infra.TFShift`, `HRTLean.Provider.TfShiftApplyAe` and the definition modules.
8. Route fidelity: the proof follows `docs/DEVIATIONS.md` PR-1 and PR-2.

| `name` | module | source lines | MATCH or DIFF | axioms | result |
|---|---|---|---|---|---|
| `HRT.projTF_linearIndependent` | HRTLean.Frozen.Prop31 | 349–351 (proof 353–383) | MATCH | standard | PASS: PROVED |
| `HRT.Provider.projTF_linearIndependent` | HRTLean.Provider.Prop31 | 353–383 | MATCH | standard | PASS as helper |
| `HRT.Provider.sum_mul_inner_apply_eq_zero` | HRTLean.Provider.Prop31 | 358–368 | DIFF (route PR-2) | standard | PASS as helper |
| `HRT.Provider.coeffs_eq_zero_of_sum_sympChar` | HRTLean.Provider.Prop31 | 370–382 | DIFF (route PR-1) | standard | PASS as helper |
| `HRT.tfShift_comm` | HRTLean.Infra.TFShift | 262–282 | MATCH | standard | PASS as helper |
| `HRT.continuous_tfShift_apply` | HRTLean.Infra.TFShift | external | MATCH | standard | PASS as helper |
| `HRT.stft_self_zero` | HRTLean.Infra.TFShift | 297 | MATCH | standard | PASS as helper |
| `HRT.continuous_stft` | HRTLean.Infra.TFShift | 300 | DIFF (continuity only) | standard | PASS as helper |

## Findings and resolutions

1. MEDIUM. `graph/DEPGRAPH.md` still pinned the pre-seal manifest hash, so the graph linter failed.
   **Fixed:** re-pinned; `proof_depgraph.py --check --require-all-reachable` exits 0.
2. LOW. The `prop:indep#trace` node described an orthonormal-basis route. **Fixed:** the node now
   records route PR-2 and notes that `thm:count#pq` reuses it.
3. LOW. `prop:indep#expsum` did not record PR-1; `lem:chi.4` is only half formalized; the provider
   docstring said "Lemma 2.1 (1) and (4)". **Fixed:** node fields record PR-1 and that the Lean lemma
   is credited only through that route; `lem:chi.4` is PARTIAL; the docstring now says "the
   continuity part of (4)".
4. LOW (pre-existing since the freeze). The body of the frozen definition `HRT.modulation` takes its
   function from the statement of `HRT.memLp_character_mul` in the non-frozen
   `HRTLean/Infra/Character.lean`, which no definition-closure hash covers. **Mitigation:** the
   sealed characterization `HRT.tfShift_apply_ae` pins `π(a,b) f (t) = e^{2πi b·t} f(t − a)` a.e.,
   so any change to that statement that altered the meaning of `modulation` would break that sealed
   proof and the build. The guard only accepts definition anchors in a closure, so covering the file
   directly would need it frozen as an anchor; left OPEN as a process item.
5. INFO. The public instance `Fact ((2 : ℝ≥0∞) ≠ ∞)` could enter later elaborated statements.
   **Fixed:** now a `local instance`.
6. INFO. Status "ROUTE" was not in the ledger's vocabulary. **Fixed:** vocabulary extended.

After the fixes: `lake build`, the three guards, `leanchecker` on the changed modules and the axiom
probe were re-run and pass. The fixes touched no frozen file.
