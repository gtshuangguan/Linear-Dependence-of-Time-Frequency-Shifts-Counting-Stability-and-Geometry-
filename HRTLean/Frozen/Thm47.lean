-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTLean.Frozen.Defs.EffExceptionalSet
public import HRTLean.Frozen.Defs.SigmaSep
import HRTLean.Provider.Thm47

/-!
# Theorem 4.7

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
-/

public section

noncomputable section

open MeasureTheory Filter Metric

namespace HRT

variable {d : ℕ}

/-- Theorem 4.7 (`thm:hrt-volume`). The quantifier order records the dependence of the constants:
`ε₀ = ε₀(m,c)` and `C = C(d,m,c,q)`. -/
theorem effExceptionalSet_cover_volume_of_sigmaSep (m : ℕ) (hm : 1 ≤ m) (c : ℝ) (hc : 0 < c) :
    ∃ ε₀ > 0, ∀ d : ℕ, 1 ≤ d → ∀ q : ℝ, 0 < q → ∃ C > 0, ∀ f : L2 d, ‖f‖ = 1 →
      (∀ δ : ℝ, 0 < δ → δ ≤ 1 → ((c * δ ^ (2 * q) : ℝ) : EReal) ≤ sigmaSep f m δ) →
      ∀ V : Submodule ℂ (L2 d), FiniteDimensional ℂ V → Module.finrank ℂ V ≤ m →
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        (∃ s : Finset (Phase d), s.card ≤ m ∧
          effExceptionalSet f V ε ⊆ ⋃ x ∈ s, closedBall x ((ε / ε₀) ^ (1 / q))) ∧
        volume (effExceptionalSet f V ε) ≤ ENNReal.ofReal (C * ε ^ (2 * d / q)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRT.Provider.effExceptionalSet_cover_volume_of_sigmaSep m hm c hc
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRT

end

end
-- FROZEN_ANCHOR_SUFFIX_END
