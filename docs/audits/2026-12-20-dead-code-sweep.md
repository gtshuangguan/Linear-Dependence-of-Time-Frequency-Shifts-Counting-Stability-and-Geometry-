# Dead code sweep (2026-12-20)

Requested by the author on 2026-12-20 as the first step of the code cleanup. Commits
`79c80ff` (code) and `ce45593` (module check) on `main`, from `551cf7f`.

## Method

1. **Closure walk.** A throwaway Lean script (same walk as `scripts/TrustBase.lean`: types,
   values, constructors, recursors) loaded `HRTLean` with theorem bodies, took every constant
   declared in an `HRTLean.Frozen.*` module as a root (174 roots), and listed every constant of
   `HRTLean.Infra.*` and `HRTLean.Provider.*` that the closure does not reach.
2. **Source check of each candidate.** A constant that no proof term mentions can still be live:
   an `rfl` simp lemma used by `simp only [...]` or `dsimp` leaves no trace in the term. Every
   candidate was grepped in the source before removal.
3. **Unused arguments.** Batteries' `unusedArguments` and `unusedHavesSuffices` linters over all
   562 HRTLean declarations (`#lint only unusedArguments unusedHavesSuffices in HRTLean`),
   repeated after each round until nothing removable was left (removing one unused instance
   argument exposed the next one up the chain).
4. **Build warnings.** The replayed `lake build` log: unused variables, unused simp arguments,
   deprecated names.
5. **Vendored PaperLib.** Same closure walk, counted per module.

## Findings and actions

| Finding | Where | Action |
|---|---|---|
| Unused lemma `HRT.Gauss.Krem_nonneg` | `Infra/GaussProp55.lean` | deleted |
| `phaseFst_apply`, `phaseSnd_apply` unreached in terms | `Infra/TFShift.lean` | kept: `rfl` simp lemmas used by name in `simp only` (TFShiftDeriv, GaussProp55) |
| 141 other unreached constants | Infra, Provider | none: all compiler-generated (`.eq_1`, `_simp_1_n`, `.congr_simp`) |
| Unused hypothesis `0 ≤ c` | `GaussSharp.integrable_dom` | dropped, 7 callers updated |
| Unused hypothesis `0 ≤ c` (exposed by the above) | `Prop52RateLoj.memLp_gfun_mul_exp` | dropped, 1 caller updated |
| Unused `[Fintype ι]` | `rankOneCoord`, `rankOneCoord_sum`, `rankOneCoord_mem_span` (Cor49Ineq); `exists_riesz_bounded` (Prop46); `exists_riesz_of_li`, `eventually_riesz`, `exists_spanning_riesz_bounded` (Prop48) | dropped |
| Unused `[CompleteSpace H]` | Lemma 2.2 provider | dropped from the provider; the frozen statement keeps it (see below) |
| Unused hypothesis `hd : 1 ≤ d` | Prop42Lower and Prop55 providers | kept and renamed `_hd`: the frozen bodies pass it positionally |
| Unused simp argument `Fin.sum_univ_one` | `Infra/GaussSharp.lean` | dropped |
| 7 deprecated names (`if_pos`, `if_neg`, `Set.mem_setOf_eq`, `Real.exp_nat_mul`) | GaussGram, GaussSharp, GaussProp55 | replaced by `ite_eq_left`, `ite_eq_right`, `Set.mem_ofPred_eq`, `Real.exp_natCast_mul` (same statements) |
| `check_lean_modules.py --root .` failing since `bcad1e4` | `scripts/TrustBase.lean` was not a module | made it a module (`module`, `public import Lean`, `public section`); the walk gives the same result |
| `[CompleteSpace H]` unused in the frozen Lemma 2.2 statement | `Frozen/Lemma22.lean` | not changed: frozen, author-approved, harmless (the paper's setting is a Hilbert space) |
| 18 of 41 vendored PaperLib modules supply no constant to the closure (10,700 lines, about 47 s of build CPU) | `vendor/PaperLib` | not changed, see below |

After the sweep, `lake build` prints no warning from `HRTLean/` (it printed 11 before), and the
closure walk and the linter find nothing else removable.

## Vendored PaperLib: left as is

The 18 modules that supply nothing are `LojasiewiczExponent`, both `GradientFlow.KurdykaLojasiewicz`
files, `OMinimalStructure.Semialgebraic`, `Geometric.OMinimal.DenseLinearOrder`,
`Interpretation.PrenexHierarchy`, `LinearOrder.EffectiveQE`, `OMinimality.Closure.CurveSelection`,
the three `OMinimality.Monotonicity` files, `OMinimality.RealClosedField`, the three `Saturation`
files, both `Semantics.Lindenbaum` files and `Stability.Pregeometry`. They are still imported,
for re-exports and instances, by the files that are used. Dropping the cheapest one
(`LojasiewiczExponent`, with the two `KurdykaLojasiewicz` files behind it) from
`LojasiewiczGradient.lean` broke that file: its statements need `AnalyticAt` and real powers,
which arrive through that import. Removing these files would mean rewriting the import headers
of upstream files, so the vendored copy would no longer be the upstream import closure that
`vendor/PaperLib/NOTICE.md` and the PR-23 seal audit describe. The test edit was reverted; the
vendored tree is unchanged.

## Checks after the sweep

`lake build` (0 errors), `check_frozen_anchors.py` (FROZEN-ANCHOR GUARD OK),
`check_lean_modules.py` (PASS, 159 files), `check_duplicate_names.py` (PASSED), graph gate
(exit 0). ABI and the trust-base replay were rerun after the elaboration pass, on the final commit.
