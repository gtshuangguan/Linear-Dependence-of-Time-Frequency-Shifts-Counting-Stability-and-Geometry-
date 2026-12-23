-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTLean.Frozen.Defs.CountingFn
public import HRTLean.Frozen.Defs.EssExceptionalSet
public import HRTLean.Frozen.Defs.PhasePt
import HRTLean.Provider.CubeRootConfigurations

/-!
# Example 6.2, exceptional set of the four-point configuration

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
-/

public section

noncomputable section

open MeasureTheory Filter Topology

namespace HRT

/-- Example 6.2: let `ζ = (ϑ - 1, (ϑ² - 1)/2)` with `ϑ = 2^{1/3}`, `p₁ = ζ`, `p₂ = ζ + (1,0)`,
`p₃ = ζ + (0,1/2)` and `V = span {π(p₁)g, π(p₂)g, π(p₃)g}`. If `0 ∈ E(g,V)`, which holds for the
window of [36], then `dim V = 3`, `E(g,V) = {0, p₁, p₂, p₃}`, the origin is the only essential
exceptional point relative to `{p₁, p₂, p₃}`, and `N_{1,g}(3) = 4`. -/
theorem exceptionalSet_fourPoint (g : L2 1) (hg : g ≠ 0) (p₁ p₂ p₃ : Phase 1)
    (hp₁ : p₁ = phasePt ((2 : ℝ) ^ (1 / 3 : ℝ) - 1) ((((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 2 - 1) / 2))
    (hp₂ : p₂ = p₁ + phasePt 1 0) (hp₃ : p₃ = p₁ + phasePt 0 (1 / 2)) (Λ : Finset (Phase 1))
    (hΛ : (Λ : Set (Phase 1)) = {p₁, p₂, p₃}) (h0 : 0 ∈ exceptionalSet g (gaborSpan g Λ)) :
    Module.finrank ℂ (gaborSpan g Λ) = 3 ∧ exceptionalSet g (gaborSpan g Λ) = {0, p₁, p₂, p₃} ∧
      essExceptionalSet g Λ = {0} ∧ countingFn g 3 = 4 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRT.Provider.exceptionalSet_fourPoint g hg p₁ p₂ p₃ hp₁ hp₂ hp₃ Λ hΛ h0
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRT

end

end
-- FROZEN_ANCHOR_SUFFIX_END
