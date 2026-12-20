# Vendored PaperLib files

These 41 Lean files are the import closure, inside PaperLib, of
`PaperLib.Analysis.AnalyticOMinimality.LojasiewiczGradient`, which proves the multivariable
real-analytic Łojasiewicz gradient inequality
`Real.exists_lojasiewicz_gradient_of_analyticAt`. HRTLean uses it only to prove the frozen
proposition `HRT.LojasiewiczGradientInequality` (`HRTLean/Infra/LojasiewiczProof.lean`, route
PR-23 in `docs/DEVIATIONS.md`).

- Source: https://github.com/google-deepmind/formal-papers, directory `PaperLib/`, commit
  `6fbdced1` (2026-12-11), built there with Lean 4.36.0.
- Licence: Apache License 2.0 (`LICENSE` in this directory, copied from that repository).
  Copyright (c) 2026 The PaperLib contributors.
- Upstream warns that the formalizations are AI-generated and that statements can be wrong.
  HRTLean relies on one statement only, `Real.exists_lojasiewicz_gradient_of_analyticAt`, whose
  text is checked in the route row; Lean's kernel rechecks every proof here.
- Dependencies: Mathlib v4.37.1 and TauCeti at tag v4.37.0 (pinned in `lake-manifest.json`).
- Axioms: `#print axioms Real.exists_lojasiewicz_gradient_of_analyticAt` gives
  `[propext, Classical.choice, Quot.sound]`.

## Changes made for HRTLean

Each changed file says so in its header. The changes port the files from Lean 4.36.0 and TauCeti
v4.36.0 to Lean 4.37.1 and TauCeti v4.37.0; no statement used by HRTLean changes.

1. `Analysis/AnalyticOMinimality/PolynomialRootTerms.lean`, `UniformWeierstrass.lean`: import
   `TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Basic` (the module moved in TauCeti).
2. `Analysis/AnalyticOMinimality/UniformWeierstrass.lean`, `AnalyticCubeSkolem.lean`: import
   `TauCeti.Analysis.Analytic.SingularDirection`, the new home of
   `AnalyticAt.exists_continuousLinearEquiv_analyticOrderAt_ne_top` (same statement).
3. `Analysis/AnalyticOMinimality/OMinimalStructure/PowerValuation.lean`: import
   `Mathlib.Analysis.SpecialFunctions.Log.Deriv`, and write `HasDerivAt.log (…)` instead of the
   dot notation `(…).log`, which no longer resolves.
4. `ModelTheory/LinearOrder/QuantifierElimination.lean`: delete `Theory.Iff.mono`, now declared
   with the same statement in `TauCeti.ModelTheory.Equivalence`.
5. `ModelTheory/Stability/DefinableClosure.lean`: state `dcl_le_acl` with `.toOrderHom` instead of
   a type ascription to `Set M →o Set M` (same proposition).
6. `ModelTheory/Stability/Pregeometry.lean`: close one `simp` goal with `rfl`.

## Files

- `PaperLib/Analysis/AnalyticOMinimality/AnalyticCubeSkolem.lean`
- `PaperLib/Analysis/AnalyticOMinimality/DefinableCalculus.lean`
- `PaperLib/Analysis/AnalyticOMinimality/DefinableMap.lean`
- `PaperLib/Analysis/AnalyticOMinimality/ExpansionBridge/Basic.lean`
- `PaperLib/Analysis/AnalyticOMinimality/LocalMonotonicity.lean`
- `PaperLib/Analysis/AnalyticOMinimality/LojasiewiczExponent.lean`
- `PaperLib/Analysis/AnalyticOMinimality/LojasiewiczGradient.lean`
- `PaperLib/Analysis/AnalyticOMinimality/Monotonicity.lean`
- `PaperLib/Analysis/AnalyticOMinimality/NoetherianFactor.lean`
- `PaperLib/Analysis/AnalyticOMinimality/OMinimalStructure/Basic.lean`
- `PaperLib/Analysis/AnalyticOMinimality/OMinimalStructure/PowerValuation.lean`
- `PaperLib/Analysis/AnalyticOMinimality/OMinimalStructure/Semialgebraic.lean`
- `PaperLib/Analysis/AnalyticOMinimality/PolynomialRootTerms.lean`
- `PaperLib/Analysis/AnalyticOMinimality/PuiseuxTerms.lean`
- `PaperLib/Analysis/AnalyticOMinimality/RealExpansion.lean`
- `PaperLib/Analysis/AnalyticOMinimality/StrongOMinimality.lean`
- `PaperLib/Analysis/AnalyticOMinimality/SubanalyticQE.lean`
- `PaperLib/Analysis/AnalyticOMinimality/UniformWeierstrass.lean`
- `PaperLib/Analysis/GradientFlow/KurdykaLojasiewicz/Basic.lean`
- `PaperLib/Analysis/GradientFlow/KurdykaLojasiewicz/Convergence.lean`
- `PaperLib/ModelTheory/Geometric/OMinimal/Basic.lean`
- `PaperLib/ModelTheory/Geometric/OMinimal/DenseLinearOrder.lean`
- `PaperLib/ModelTheory/Geometric/OMinimal/IntervalAlgebra.lean`
- `PaperLib/ModelTheory/Interpretation/PrenexHierarchy.lean`
- `PaperLib/ModelTheory/LinearOrder/EffectiveQE.lean`
- `PaperLib/ModelTheory/LinearOrder/QuantifierElimination.lean`
- `PaperLib/ModelTheory/OMinimality/Basic.lean`
- `PaperLib/ModelTheory/OMinimality/Closure/CurveSelection.lean`
- `PaperLib/ModelTheory/OMinimality/Closure/Pregeometry.lean`
- `PaperLib/ModelTheory/OMinimality/Closure/Selector.lean`
- `PaperLib/ModelTheory/OMinimality/Monotonicity/Defs.lean`
- `PaperLib/ModelTheory/OMinimality/Monotonicity/Global.lean`
- `PaperLib/ModelTheory/OMinimality/Monotonicity/Local.lean`
- `PaperLib/ModelTheory/OMinimality/RealClosedField.lean`
- `PaperLib/ModelTheory/Saturation/Defs.lean`
- `PaperLib/ModelTheory/Saturation/GeneratedSubstructure.lean`
- `PaperLib/ModelTheory/Saturation/TupleEquivalence.lean`
- `PaperLib/ModelTheory/Semantics/Lindenbaum/Basic.lean`
- `PaperLib/ModelTheory/Semantics/Lindenbaum/StoneDuality.lean`
- `PaperLib/ModelTheory/Stability/DefinableClosure.lean`
- `PaperLib/ModelTheory/Stability/Pregeometry.lean`
