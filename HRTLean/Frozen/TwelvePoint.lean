-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTLean.Frozen.Defs.EssExceptionalSet
public import HRTLean.Frozen.Defs.PhasePt
import HRTLean.Provider.CubeRootConfigurations

/-!
# The twelve-point configuration (after Proposition 3.10)

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
-/

public section

noncomputable section

open MeasureTheory Filter Topology

namespace HRT

/-- The application of Proposition 3.10 to the twelve-point configuration of [13]. With
`ϑ = 2^{1/3}` and `ζ = (ϑ - 1, (ϑ² - 1)/2)`, let `Λ = {ζ + (m, n/2) : (m,n) ∈ I}`, where `I` is the
eleven-point set of [13, Eq. (8.2)]. If the origin is an essential exceptional point relative to
`Λ`, as for the function `f*` of [13], then it is the only one. -/
theorem essExceptionalSet_twelvePoint (f : L2 1) (hf : f ≠ 0) (Λ : Finset (Phase 1))
    (hΛ : (Λ : Set (Phase 1)) = (fun p : ℤ × ℤ =>
      phasePt ((2 : ℝ) ^ (1 / 3 : ℝ) - 1 + p.1)
        ((((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 2 - 1) / 2 + p.2 / 2)) ''
        {(0, -4), (0, -2), (0, -1), (0, 0), (0, 1),
          (-1, -3), (-1, -2), (-1, -1), (-1, 0), (-1, 1), (-1, 2)})
    (h0 : 0 ∈ essExceptionalSet f Λ) :
    essExceptionalSet f Λ = {0} :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRT.Provider.essExceptionalSet_twelvePoint f hf Λ hΛ h0
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRT

end

end
-- FROZEN_ANCHOR_SUFFIX_END
