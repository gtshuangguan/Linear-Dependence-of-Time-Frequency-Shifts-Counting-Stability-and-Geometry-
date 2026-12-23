# Status of every frozen declaration

This page holds the per-result status that used to be in the README: each phase's frozen
declarations, their state, the author rulings behind them, and the audit records. Paths are
relative to the repository root. The README gives the overview.

## Status by phase (2026-12-23)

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

### Phase 5 (update of 23 December 2026): frozen and complete 2026-12-23

The authors' draft of 23 December 2026 (sha256 `b62d729daccbd4a58a713795a115bc911c846c2bb7c8dd5df4cb2de920d62328`,
not in this repository) adds the definition of essential exceptional points and the second half of
Section 3, from Lemma 3.8 on. Its Sections 4 and 5 state the results of the pinned version. All new
statements are proved, without `sorry` and with the standard axioms only. The author
approved their exact wording on 23 December 2026, and they are frozen and sealed like the others.

| Draft | Lean export | State |
|---|---|---|
| E_ess, N^ess, ω, points of ℝ² (definitions) | `HRT.essExceptionalSet`, `HRT.essCountingFn`, `HRT.sympForm`, `HRT.phasePt` | SEALED |
| Section 1.1, equivalent description of E_ess | `HRT.mem_essExceptionalSet_iff` | PROVED (sealed, independent seal audit PASS) |
| Linnell's theorem for lattices, cited as [27] | `HRT.linearIndepOn_tfShift_of_lattice` | PROVED (sealed, independent seal audit PASS) |
| Shifts at collinear points | `HRT.linearIndepOn_tfShift_of_collinear` | PROVED (sealed, independent seal audit PASS) |
| Three distinct shifts, cited as [20] | `HRT.linearIndepOn_tfShift_of_card_le_three` | PROVED (sealed, independent seal audit PASS) |
| Lemma 3.8 | `HRT.exists_int_sympForm_eq` | PROVED (sealed, independent seal audit PASS) |
| Theorem 3.9, five shifts | `HRT.four_le_finrank_gaborSpan` | PROVED (sealed, independent seal audit PASS) |
| Theorem 3.9, value of N_{1,f}(3) | `HRT.countingFn_three` | PROVED (sealed, independent seal audit PASS) |
| Theorem 3.9, sup over f (relative to [36, 7]) | `HRT.iSup_countingFn_three` | PROVED (sealed, independent seal audit PASS) |
| After Theorem 3.9: spans of three and four shifts | `HRT.exceptionalSet_diff_of_card_eq_three`, `HRT.exceptionalSet_of_four_dependent` | PROVED (sealed, independent seal audit PASS) |
| N_{1,f}(2) = 2 and N_{1,f}(m) ≥ m + ⌊m/3⌋ | `HRT.countingFn_two_and_lower_bound` | PROVED (sealed, independent seal audit PASS) |
| lim N_{d,f}(m)/m is 1 or ∞ | `HRT.tendsto_countingFn_div` | PROVED (sealed, independent seal audit PASS) |
| Proposition 3.10 | `HRT.essExceptionalSet_eq_singleton` | PROVED (sealed, independent seal audit PASS) |
| Twelve-point example (relative to [13]) | `HRT.essExceptionalSet_twelvePoint` | PROVED (sealed, independent seal audit PASS) |
| Maximum N^ess_{d,f}(m); N^ess_{1,f}(3) | `HRT.essCountingFn_attained`, `HRT.essCountingFn_three` | PROVED (sealed, independent seal audit PASS) |
| Example 6.2 (relative to [36]) | `HRT.exceptionalSet_fourPoint` | PROVED (sealed, independent seal audit PASS) |

Approval record, rulings R30–R36 (ledger D-27 to D-33) and routes PR-24 to PR-26:
`docs/approvals/2026-12-23-update.md`. Independent audits: `docs/audits/2026-12-23-update-audit.md`
(statements and proofs) and `docs/audits/2026-12-23-update-seal-audit.md` (freeze). The dependency
graph covers the pinned version only and has no nodes for these results.

#### Numbering

The frozen files keep the numbers of the pinned version. In the draft of 23 December the same
results are renumbered as follows; Theorems 4.1 to 4.8, Section 5 and Theorems A–D keep their
numbers.

| Pinned version (used in file names and docstrings) | Draft of 23 December 2026 |
|---|---|
| Theorem 3.3 | Theorem 4.9 |
| Remark 3.4 | Remark 4.10 |
| Theorem 3.5 (Theorem A) and Corollary 3.7 | Theorem 3.3 |
| Corollary 3.6 | Corollary 3.4 |
| Corollary 3.8 | Corollary 3.5 |
| Proposition 3.9 | Proposition 3.6 |
| Remark 3.10 | Remark 3.7 |
| Corollary 4.9 | Corollary 4.11 |
| Theorem 4.10 (Theorem B) | Theorem 4.12 |
| Remark 4.11 | Remark 4.13 |

## Code cleanup (2026-12-20)

After the formalization was complete: a dead code sweep (record:
`docs/audits/2026-12-20-dead-code-sweep.md`), an elaboration test
(`ELABORATION_REPORT_2026-12-20-before.md`), a performance-only cleanup pass of seven measured
changes, and a second elaboration test with the before/after comparison
(`ELABORATION_REPORT_2026-12-20-after.md`). No frozen file or manifest entry changed; the ABI
matches 60/60.
