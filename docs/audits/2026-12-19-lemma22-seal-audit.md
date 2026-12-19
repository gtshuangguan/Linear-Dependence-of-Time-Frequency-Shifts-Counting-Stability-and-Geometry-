# Seal audit: Lemma 2.2 (Ky Fan bound)

- Manifest id: `gramEig_le_sum_infDist_sq_v1` (`HRT.gramEig_le_sum_infDist_sq`). Seal commit: d5c4fb1
  (parent d22e1ac).
- Auditor: independent reviewer agent (refute-first brief; did not see the prover's verdict).
- Date: 2026-12-19.
- Verdict: **PASS**. The source node `lem:kyfan` is credited PROVED; `ext:kyfan` is credited
  PROVED_HELPER_BY_ROUTE (special form, route PR-9).

## Evidence the auditor checked

1. Seal diff: in `HRTLean/Frozen/Lemma22.lean` only the line between the proof markers changed
   (`by sorry` → `by exact HRT.Provider.gramEig_le_sum_infDist_sq v m hm V hV`, explicit binders in
   order); in the manifest only this anchor's `state` changed. No change under
   `HRTLean/Frozen/Defs/`, to other frozen files, `lakefile.toml`, `lake-manifest.json`,
   `lean-toolchain` or `scripts/`. Prefix, suffix and `definition_closure` hashes recomputed: all
   match. The frozen type is `Expr.==` to the approved draft re-declared verbatim.
2. Guards: GUARD OK; `check_lean_modules` PASS; `check_duplicate_names` PASSED; graph linter exit 0
   with the FROZEN_MANIFEST pin equal to the manifest sha256.
3. Build: `lake build` succeeds; no warning from the Lemma 2.2 modules (also rebuilt from a fresh
   clone at d5c4fb1).
4. ABI: all 36 manifest hashes reproduced (Lemma 2.2 `78af0ca8…`).
5. Axioms: `propext`, `Classical.choice`, `Quot.sound` only, for the export, the provider and its 5
   helpers; confirmed by an independent term walk that does not read stored axiom data (negative
   control: the DRAFT anchor `Thm33` is flagged for `sorryAx`). No new defs, instances, axioms or
   opaques; no forbidden constructs.
6. Kernel replay (`leanchecker`) exit 0 for `Provider.Lemma22` and `Frozen.Lemma22` (per module, not
   `--fresh`), in the repository and in the fresh clone.
7. Statement fidelity: MATCH against source L322–L330 under R7 (0-indexed nonincreasing `gramEig`)
   and R9 (`FiniteDimensional`). Binder bins: SOURCE 6, TYPING 4, RULED 1, EXCESS 0. The auditor
   proved the frozen statement equivalent to an independently written 1-indexed source form.
   Non-vacuity probes: `v = (e₀, e₀)` in `ℂ²` with `V = span{e₀}` forces `λ₂ = 0` (correct for
   `[[1,1],[1,1]]`); the edge case `m = 0`, `V = ⊥`; instantiation at `H = L²(ℝ^d)`. Provider type
   is `Expr.==` to the frozen type.
8. Route fidelity: the provider consumes the sealed export `HRT.gramEig_spec`; PR-9 describes the
   code; the graph Lean fields of `lem:kyfan` and `ext:kyfan` are accurate.

| `name` | module | source lines | MATCH or DIFF | axioms | result |
|---|---|---|---|---|---|
| `HRT.gramEig_le_sum_infDist_sq` | HRTLean.Frozen.Lemma22 | 325–330 | MATCH (R7, R9) | standard | PASS: PROVED |
| `HRT.Provider.gramEig_le_sum_infDist_sq` | HRTLean.Provider.Lemma22 | 332–342 | MATCH type; route PR-9 | standard | PASS |
| `HRT.Provider.sum_conj_mul_eq_ite` | HRTLean.Provider.Lemma22 | PR-9 (unitary change) | helper | standard | PASS as helper |
| `HRT.Provider.sum_norm_sq_sum_smul` | HRTLean.Provider.Lemma22 | 335 (PR-9) | helper | standard | PASS as helper |
| `HRT.Provider.inner_sum_eigenvectorBasis_smul` | HRTLean.Provider.Lemma22 | 333 (PR-9) | helper | standard | PASS as helper |
| `HRT.Provider.sum_norm_inner_sq_div_le` | HRTLean.Provider.Lemma22 | 337–341 (Bessel step) | helper | standard | PASS as helper |
| `HRT.Provider.sum_norm_starProjection_sq_le` | HRTLean.Provider.Lemma22 | 337–341 (Ky Fan, special form) | DIFF (route PR-9) | standard | PASS as helper |

## Findings and resolutions

1. LOW. The README row said `PROVED (sealed)` before the audit, without the usual pending note.
   **Fixed:** now `PROVED (sealed, independent seal audit PASS)`.
2. INFO. `[CompleteSpace H]` is unused by the proof (a copy without it compiles). It is the source's
   "Hilbert space" premise and part of the approved statement; downstream uses (Cor 4.9 in a
   finite-dimensional Hilbert–Schmidt model) supply it. No change.
3. INFO. `ext:kyfan` is discharged only in the special form used (orthogonal family with
   `‖gₖ‖² = λₖ`), as its graph LEAN_NOTE says. A future direct citation of Ky Fan needs its own proof.
   No change.
4. INFO. The provider unfolds the literal body of `gramEig` to match sorted and unsorted
   eigenvalues, besides consuming `HRT.gramEig_spec`. Legitimate for an audited definition. No change.
5. INFO. The fresh-clone rebuild reused Mathlib `.olean` files from the main checkout (verified up to
   date). The Lemma 2.2 files contain no meta code. No change.
6. INFO. The skill's isolated axiom driver (`StmtCheckDriver.lean`) does not compile on Lean 4.37.1
   (`ImportedConsts` has no `toList`), and 4.37's `#print axioms` reads stored axiom lists. The
   auditor's independent term walk covered this. Open item: port the driver before the next seal.
7. INFO. Style: two code lines over 100 characters and a docstring that said "rows" for a
   convention-dependent statement. **Fixed** after the audit (line breaks and docstring wording only;
   rebuilt, guards, axioms and `leanchecker` re-run clean).
8. INFO. Graph nodes are all `TOPOLOGY_STATUS: PROPOSED`, and ROUTE rows need no author ruling under
   this project's ledger policy, as for PR-1 to PR-8. No change.
