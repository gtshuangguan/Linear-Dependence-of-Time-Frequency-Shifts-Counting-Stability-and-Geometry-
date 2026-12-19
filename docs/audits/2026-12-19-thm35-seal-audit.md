# Seal audit: Theorem 3.5 / Theorem A (`HRT.exceptionalSet_encard_le`)

- Manifest id: `exceptionalSet_encard_le_v1`. Seal commit: 49e87b5 (parent 5e8dedf).
- Auditor: independent reviewer agent (refute-first brief; did not see the prover's verdict).
- Date: 2026-12-19.
- Verdict: **PASS**. The source node `thm:count` is credited PROVED.

## Evidence the auditor checked

1. Seal diff: in `HRTLean/Frozen/Thm35.lean` only the proof body changed (`by sorry` →
   `by exact HRT.Provider.exceptionalSet_encard_le hd f hf V hm hV`, the explicit binders in
   order); in the manifest only this anchor's `state` changed (`DRAFT_SORRY` → `SEALED`). No file
   under `HRTLean/Frozen/Defs/`, no other frozen file, `lakefile.toml`, `lake-manifest.json`, or any
   earlier sealed closure file (`Infra/TFShift`, `Provider/Prop31`, `Frozen/Prop31`,
   `Infra/Character`, `Provider/TfShiftApplyAe`) changed.
2. Guards: `check_frozen_anchors.py` GUARD OK; `check_lean_modules.py` PASS (30 files);
   `check_duplicate_names.py` PASSED (29 files); `proof_depgraph.py --check --require-all-reachable`
   exit 0, and the graph's FROZEN_MANIFEST pin equals the manifest sha256 (a wrong pin is rejected).
3. ABI: `compute_abi.py` matches the manifest for all 19 exports; `HRT.exceptionalSet_encard_le` is
   `0fbed798…0508`, also equal to the graph's FROZEN_ABI_SHA256.
4. Axioms: `propext`, `Classical.choice`, `Quot.sound` only, for the frozen export, the provider and
   20 helpers. No axiom/opaque/unsafe/partial constants, `implemented_by`, `extern`, `sorry`,
   `admit`, `set_option`, macros, notation, instances or attributes in the new modules.
5. Kernel replay (`leanchecker`) exit 0 for `HRTLean.Frozen.Thm35`, `HRTLean.Provider.Thm35`,
   `HRTLean.Infra.StftDecay`, `HRTLean.Infra.ExpPoly`.
6. Statement fidelity: MATCH against source L514–L523 (Theorem A, L150–L154) and the approved draft
   under rulings D-2..D-5. The bound is `((m ^ 2 - 1 : ℕ) : ℕ∞)`, exact for m ≥ 2; `encard` makes it
   assert finiteness. The provider's type is `Expr.==` to the frozen type. Non-vacuity probe: for
   d = 1, f₁ = indicator of the unit ball, f₂ = its translate by 3, V = span{f₁, f₂} has finrank 2,
   the theorem applies (encard ≤ 3) and 0 ∈ E(f₁, V).
7. Route fidelity: the proof follows `docs/DEVIATIONS.md` PR-2..PR-5, and each route is sound.
8. Definition closure: no frozen name is redefined or shadowed; no `HRTLean` module declares a
   public instance (the `Module ℚ (Freq d)` in `ExpPoly` is a `let` inside one proof).

| `name` | module | source lines | MATCH or DIFF | axioms | result |
|---|---|---|---|---|---|
| `HRT.exceptionalSet_encard_le` | HRTLean.Frozen.Thm35 | 514–523 (Thm A 150–154) | MATCH (D-2..D-5) | standard | PASS: PROVED |
| `HRT.Provider.exceptionalSet_encard_le` | HRTLean.Provider.Thm35 | 525–590 | MATCH (type identical) | standard | PASS |
| `HRT.Provider.false_of_card_eq_finrank` | HRTLean.Provider.Thm35 | 529–589 | DIFF (routes PR-3, PR-4) | standard | PASS as helper |
| `HRT.Provider.sum_mul_inner_apply_eq` | HRTLean.Provider.Thm35 | 545–558 | DIFF (routes PR-2, PR-3) | standard | PASS as helper |
| `HRT.Provider.projTF_linearIndependent_subtype` | HRTLean.Provider.Thm35 | 527; Prop 3.1 349–351 | MATCH (from the sealed export) | standard | PASS as helper |
| `HRT.tendsto_stft_cocompact` | HRTLean.Infra.StftDecay | 300 (Lemma 2.1(4)) | MATCH statement; proof DIFF (route PR-5) | standard | PASS as helper |
| `HRT.eq_zero_of_norm_inner_tfShift_eq` | HRTLean.Infra.StftDecay | 298, 303 (Lemma 2.1(2)) | MATCH (conj V_ff, unnormalized f) | standard | PASS as helper |
| `HRT.inner_tfShift_tfShift_eq_shift` | HRTLean.Infra.StftDecay | 546–549; §2.1 262–282 | DIFF (route PR-3) | standard | PASS as helper |
| `HRT.eq_zero_of_evalExp_eventually_zero` | HRTLean.Infra.ExpPoly | 577–581 | DIFF (route PR-4) | standard | PASS as helper |
| `HRT.exists_single_of_mul_eq_one` | HRTLean.Infra.ExpPoly | 581–585 (Fornasiero–Terzo p.302) | MATCH; proof DIFF (route PR-4) | standard | PASS as helper |

## Findings and resolutions

1. LOW. `README.md` still listed Thm 3.5 as FROZEN_UNPROVED. **Fixed:** "PROVED (sealed,
   independent seal audit PASS)".
2. LOW. The `lem:chi.4` NOTE still described a Mathlib density gap that route PR-5 avoids.
   **Fixed:** the NOTE now records PR-5.
3. LOW. The provider docstring cited "L519–L591". **Fixed:** statement L514–L523, proof L525–L590.
4. INFO. The `thm:count` LEAN_NOTE said the audit was pending. **Fixed:** it now cites this file.
5. INFO. `sec2.1#weyl` is PARTIAL inside the closure of `thm:count`; the parts used
   (`tfShift_comm`, `tfShift_tfShift`) are proved, the unformalized ρ relation is never used.
   No change.
6. INFO. `thm:count` DEPS still list `thm:count#translate` (REPLACED_BY_ROUTE), the same convention
   as `prop:indep#expsum`. No change.
7. INFO. `ExpPoly` builds `Module ℚ (Freq d)` with a local `let` in one proof; not an instance.
   No change.

After the fixes (documentation and one docstring in a non-frozen provider file): the provider was
rebuilt, and the three guards and the graph linter were re-run and pass. No frozen file changed.
