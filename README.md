# HRTLean

Lean 4 / Mathlib formalization of *Linear Dependence of Time-Frequency Shifts: Counting,
Stability, and Geometry* (Guan, Okoudjou, Ren), following the frozen-anchor workflow of
Scott Armstrong's LeanAutoformalizationSkills (`lean-orchestrator`, `lean-statement-audit`).

- Pinned source: `source/arxiv_version.tex` (hash in `source/SHA256SUMS`).
- Toolchain: Lean 4.37.1, Mathlib v4.37.1. Every Lean file is a module.

## Status (2026-12-19)

| Paper | Lean export | State |
|---|---|---|
| π(z) characterization | `HRT.tfShift_apply_ae` | PROVED (sealed) |
| Prop 3.1 | `HRT.projTF_linearIndependent` | PROVED (sealed, independent seal audit PASS) |
| Thm 3.5 (Theorem A) | `HRT.exceptionalSet_encard_le` | PROVED (sealed, independent seal audit PASS) |
| Cor 3.6 | `HRT.dependentTuples_isClosed_measure_zero` | PROVED (sealed, independent seal audit PASS) |
| Cor 3.8 | `HRT.ceil_sqrt_le_finrank_gaborSpan` | PROVED (sealed, independent seal audit PASS) |
| Prop 3.9 | `HRT.countingFn_superadditive` | PROVED (sealed, independent seal audit PASS) |

Cor 3.7 is the same statement as Thm 3.5 (ruling R5, finding E-1).

Phase 1 is closed: every frozen anchor is sealed, the library has no `sorry`, and the
whole-phase closure audit passed (`docs/audits/2026-12-19-cor36-phase1-seal-audit.md`).
Phase 1 scope is the anchor set above (ledger entry S-1). Theorem 3.3, Remarks 3.2 and 3.4,
Lemma 2.1(3) and Lemma 2.2 are in §2–3 but are used only in §4–5 and are deferred to Phase 2.

## Layout

- `HRTLean/Frozen/` — author-approved anchors, one declaration per file. Do not edit; only
  a theorem's proof body may change, and only to `by exact <provider export>`.
- `HRTLean/Provider/` — proofs, below the anchors in the import graph.
- `HRTLean/Infra/` — supporting lemmas.
- `manifest/frozen-anchors.json` — hashes, source ranges, approvals.
- `docs/` — rulings and deviations, findings ledger, approvals, audits.
- `scripts/` — guards from LeanAutoformalizationSkills (CC BY 4.0, see
  `scripts/THIRD_PARTY_NOTICES.md`) and `compute_abi.py`.

## Checks

```
lake build
python3 scripts/check_frozen_anchors.py --root . --manifest manifest/frozen-anchors.json
python3 scripts/check_lean_modules.py --root .
python3 scripts/check_duplicate_names.py --root .
```
