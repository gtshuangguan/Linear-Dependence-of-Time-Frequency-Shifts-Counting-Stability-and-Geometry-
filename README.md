# HRTLean

Lean 4 / Mathlib formalization of *Linear Dependence of Time-Frequency Shifts: Counting,
Stability, and Geometry* (Guan, Okoudjou, Ren), following the frozen-anchor workflow of
Scott Armstrong's LeanAutoformalizationSkills (`lean-orchestrator`, `lean-statement-audit`).

- Pinned source: `source/arxiv_version.tex` (hash in `source/SHA256SUMS`).
- Toolchain: Lean 4.37.1, Mathlib v4.37.1, and TauCeti v4.37.0 for the vendored Łojasiewicz
  proof (`vendor/PaperLib/`, route PR-23). Every Lean file is a module.

## Status (2026-12-20)

### Phase 1 (counting): closed

| Paper | Lean export | State |
|---|---|---|
| π(z) characterization | `HRT.tfShift_apply_ae` | PROVED (sealed) |
| Prop 3.1 | `HRT.projTF_linearIndependent` | PROVED (sealed, independent seal audit PASS) |
| Thm 3.5 (Theorem A) | `HRT.exceptionalSet_encard_le` | PROVED (sealed, independent seal audit PASS) |
| Cor 3.6 | `HRT.dependentTuples_isClosed_measure_zero` | PROVED (sealed, independent seal audit PASS) |
| Cor 3.8 | `HRT.ceil_sqrt_le_finrank_gaborSpan` | PROVED (sealed, independent seal audit PASS) |
| Prop 3.9 | `HRT.countingFn_superadditive` | PROVED (sealed, independent seal audit PASS) |

Cor 3.7 is the same statement as Thm 3.5 (ruling R5, finding E-1).

Phase 1 is closed: every Phase 1 anchor is sealed and the whole-phase closure audit passed
(`docs/audits/2026-12-19-cor36-phase1-seal-audit.md`). Phase 1 scope is the anchor set above
(ledger entry S-1).

### Phase 2 (stability, Theorem B): frozen 2026-12-19, complete 2026-12-19

| Paper | Lean export | State |
|---|---|---|
| λ_k of a Gram matrix: characterization | `HRT.gramEig_spec`, `HRT.gramEig_unique` | PROVED (sealed, independent seal audit PASS) |
| R_f(t) < ∞ | `HRT.decayRadius_lt_top` | PROVED (sealed, independent seal audit PASS) |
| Lemma 2.2 | `HRT.gramEig_le_sum_infDist_sq` | PROVED (sealed, independent seal audit PASS) |
| Thm 3.3 | `HRT.posSemidef_projGram_sub_gramBeta` | PROVED (sealed, independent seal audit PASS) |
| Prop 4.1 | `HRT.effExceptionalSet_subset_iUnion_closedEBall` | PROVED (sealed, independent seal audit PASS) |
| Prop 4.6 | `HRT.tfae_linearIndependent_sigmaSep_cover` | PROVED (sealed, independent seal audit PASS) |
| Thm 4.7 | `HRT.effExceptionalSet_cover_volume_of_sigmaSep` | PROVED (sealed, independent seal audit PASS) |
| Prop 4.8 | `HRT.countingFn_eq_least_cover` | PROVED (sealed, independent seal audit PASS) |
| Cor 4.9 | `HRT.sum_infDist_sq_ge_gramBeta`, `HRT.card_le_of_separated_subset_effExceptionalSet` | PROVED (sealed, independent seal audit PASS) |
| Thm 4.10 (Theorem B) | `HRT.effExceptionalSet_cover_volume` | PROVED (sealed, independent seal audit PASS) |

Theorem B is Thm 4.10 at κ = 1/2. Lemma 4.5 is not frozen (ledger S-2); Props 4.6 and 4.8 are
proved without it (routes PR-11 and PR-12), so it is not formalized. Rulings R7–R12:
`docs/approvals/2026-12-19-phase2.md`, `docs/DEVIATIONS.md`. Proof routes PR-1 to PR-14 are
author-approved (`docs/approvals/2026-12-19-routes.md`).

Phase 2 is closed: every Phase 2 anchor is sealed and the whole-phase closure audit passed
(`docs/audits/2026-12-19-thm410-phase2-closure-audit.md`, which also records the seal checks of
the three anchors sealed at freeze). Every Phase 1 and Phase 2 export uses only the axioms
`propext`, `Classical.choice` and `Quot.sound`.

### Phase 3 (Gaussian windows, Theorem C, Prop 5.5): frozen 2026-12-19, complete 2026-12-19

| Paper | Lean export | State |
|---|---|---|
| g_d, Θ_k(δ), M_{z₀} (definitions) | `HRT.gaussWin`, `HRT.thetaGauss`, `HRT.nondegMatrix` | FROZEN |
| ‖g_d‖ = 1 | `HRT.norm_gaussWin` | PROVED (sealed at freeze, independent seal audit PASS) |
| Prop 4.2, (eq:gauss-k) | `HRT.inv_le_gramEig_gaussWin` | PROVED (sealed, independent seal audit PASS) |
| Prop 4.2, (eq:gauss-order) | `HRT.exists_gramEig_gaussWin_le` | PROVED (sealed, independent seal audit PASS) |
| Thm 4.3 (Theorem C) | `HRT.effExceptionalSet_gaussWin_cover_volume` | PROVED (sealed, independent seal audit PASS) |
| Thm 4.3, sharpness for d = 1 | `HRT.exists_le_volume_effExceptionalSet_gaussWin` | PROVED (sealed, independent seal audit PASS) |
| Prop 5.5 | `HRT.exceptionalSet_gaborSpan_gaussWin` | PROVED (sealed, independent seal audit PASS) |

Rulings R13–R18: `docs/approvals/2026-12-19-phase3.md`, `docs/DEVIATIONS.md` (D-12 to D-16,
S-3). Proposition 5.2 moves to Phase 4 (R18). Proof routes PR-15 to PR-18 are author-approved
(`docs/approvals/2026-12-19-routes.md`). All Phase 3 anchors are sealed; the project has no
`sorry`, and every export uses only `propext`, `Classical.choice` and `Quot.sound`.

Phase 3 is closed: every Phase 3 anchor is sealed, both independent seal audits passed
(`docs/audits/2026-12-19-prop42-thm43-seal-audit.md`,
`docs/audits/2026-12-19-prop55-phase3-closure-audit.md`, which also covers `norm_gaussWin` and
the whole-phase closure check), and their findings are resolved.

### Phase 4 (§5, Theorem D): frozen and proved 2026-12-19/20

| Paper | Lean export | State |
|---|---|---|
| H¹, K_M, V_m (definitions) | `HRT.memH1`, `HRT.ellipsoid`, `HRT.hermiteSpan` | FROZEN |
| Łojasiewicz gradient inequality (external input, l.1234) | `HRT.LojasiewiczGradientInequality` | FROZEN proposition (R24); PROVED as `HRT.Loj.lojasiewiczGradientInequality` from DeepMind's PaperLib (route PR-23) |
| H¹ by weak derivatives (companion) | `HRT.memH1_iff_lineDeriv` | PROVED (sealed, independent seal audit PASS) |
| dim V_m = m (companion) | `HRT.finrank_hermiteSpan` | PROVED (sealed at freeze) |
| Thm 5.1 (Theorem D (1), general window) | `HRT.hausdorffEDist_effExceptionalSet_le` | PROVED (sealed, route PR-23; independent seal audit PASS) |
| Thm 5.1 assuming Łojasiewicz | `HRT.hausdorffEDist_effExceptionalSet_le_of_lojasiewicz` | PROVED relative to Łojasiewicz (hypothesis `hL`, R24; sealed, independent seal audit PASS) |
| Prop 5.2, rate ε^{1/m} | `HRT.hausdorffEDist_effExceptionalSet_gaussWin_le` | PROVED (sealed, route PR-23; independent seal audit PASS) |
| Prop 5.2, rate assuming Łojasiewicz | `HRT.hausdorffEDist_effExceptionalSet_gaussWin_le_of_lojasiewicz` | PROVED relative to Łojasiewicz (hypothesis `hL`, R24; sealed, independent seal audit PASS) |
| Prop 5.2, 1/m is sharp | `HRT.exists_le_hausdorffEDist_effExceptionalSet_gaussWin` | PROVED (sealed, independent seal audit PASS) |
| Prop 5.3 (Theorem D (2)) | `HRT.tendsto_hausdorffEDist_ellipsoid` | PROVED (sealed, independent seal audit PASS) |
| Cor 5.4 (Theorem D (3)) | `HRT.volume_effExceptionalSet_isEquivalent` | PROVED (sealed, independent seal audit PASS) |
| Gaussian-shift spans: d_H of order ε, volume asymptotics | `HRT.hausdorffEDist_volume_effExceptionalSet_gaborSpan_gaussWin` | PROVED (sealed, independent seal audit PASS) |
| M_0 = 0 for V_m | `HRT.nondegMatrix_hermiteSpan_eq_zero` | PROVED (sealed, independent seal audit PASS) |

Rulings R19–R29: `docs/approvals/2026-12-19-phase4.md`, `docs/DEVIATIONS.md` (D-17 to D-26,
S-4). The author chose to prove all of Theorem D except the Łojasiewicz step: Theorem 5.1 and
the rate in Proposition 5.2 stay open as printed, and their `_of_lojasiewicz` forms, which take
`LojasiewiczGradientInequality` as a hypothesis, are the ones Phase 4 proved first.

On 2026-12-20 the author approved route PR-23 (`docs/approvals/2026-12-19-routes.md`, fifth
approval): the Łojasiewicz gradient inequality is proved in Lean by Google DeepMind's PaperLib
(`Real.exists_lojasiewicz_gradient_of_analyticAt`, Apache-2.0, vendored with 6 port fixes under
`vendor/PaperLib/`, see its `NOTICE.md`), and Theorem 5.1 and the Prop 5.2 rate are the
`_of_lojasiewicz` anchors applied to that proof. Every Phase 4 anchor is now sealed and the
project has no `sorry`. The trust base now includes the 672 TauCeti v4.37.0 modules in the import
closure (140 of them supply constants to the two theorems) and the 41 vendored PaperLib files;
both use only `propext`, `Classical.choice` and `Quot.sound`. The independent seal audit of
route PR-23 (`docs/audits/2026-12-20-pr23-seal-audit.md`) passed.

Proof routes PR-19 to PR-22 are author-approved (`docs/approvals/2026-12-19-routes.md`, fourth
approval), and every export uses only `propext`, `Classical.choice` and `Quot.sound`. The
independent seal audit of the first eight Phase 4 seals
(`docs/audits/2026-12-20-phase4-seal-audit.md`) passed; its three low findings are resolved.

## Layout

- `HRTLean/Frozen/` — author-approved anchors, one declaration per file. Do not edit; only
  a theorem's proof body may change, and only to `by exact <provider export>`.
- `HRTLean/Provider/` — proofs, below the anchors in the import graph.
- `HRTLean/Infra/` — supporting lemmas.
- `vendor/PaperLib/` — third-party Łojasiewicz proof from google-deepmind/formal-papers
  (Apache-2.0, `LICENSE` and `NOTICE.md` there); only `HRTLean/Infra/LojasiewiczProof.lean`
  imports it.
- `manifest/frozen-anchors.json` — hashes, source ranges, approvals.
- `docs/` — rulings and deviations, findings ledger, approvals, audits.
- `scripts/` — guards from LeanAutoformalizationSkills (CC BY 4.0, see
  `scripts/THIRD_PARTY_NOTICES.md`) and `compute_abi.py`.

## Checks

```
lake build
python3 scripts/check_frozen_anchors.py --root . --manifest manifest/frozen-anchors.json
python3 scripts/check_lean_modules.py --root .
python3 scripts/check_duplicate_names.py --root . --library HRTLean
python3 scripts/proof_depgraph.py --db graph/DEPGRAPH.md --manifest graph/DEPGRAPH_COVERAGE.md \
  --source-root . --require-reviewed --require-complete-coverage --require-all-reachable --check
python3 scripts/compute_abi.py manifest/frozen-anchors.json   # compare with abi_sha256
python3 scripts/check_trust_base.py --replay
```

The dependency graph (`graph/DEPGRAPH.md`, 132 nodes) and its coverage manifest
(`graph/DEPGRAPH_COVERAGE.md`, 172 source items) passed an independent topology review on
2026-12-20: three slice reviews, two global root-closure reviews, a confirmation review and a
final check (record: `docs/audits/2026-12-20-graph-topology-review.md`). The graph's Lean
fields are planning notes; proof status comes from the manifest, the guards and the audits.

`check_trust_base.py` scans `HRTLean/` and `vendor/` for `native_decide`, `debug.` options,
`implemented_by`, `@[extern]`, `unsafe` and reduction axioms; walks the constant closure of every
manifest export (`scripts/TrustBase.lean`) and fails on any axiom other than `propext`,
`Classical.choice`, `Quot.sound`; and with `--replay` runs `lake env leanchecker` on each module
outside Lean core and Mathlib that supplies a constant (HRTLean, PaperLib, TauCeti).

## Code cleanup (2026-12-20)

After the formalization was complete: a dead code sweep (record:
`docs/audits/2026-12-20-dead-code-sweep.md`), an elaboration test
(`ELABORATION_REPORT_2026-12-20-before.md`), a performance-only cleanup pass of seven measured
changes, and a second elaboration test with the before/after comparison
(`ELABORATION_REPORT_2026-12-20-after.md`). No frozen file or manifest entry changed; the ABI
matches 60/60.
