-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTLean.Frozen.Defs.EffExceptionalSet
public import HRTLean.Frozen.Defs.Stft
import HRTLean.Provider.Thm410

/-!
# Theorem 4.10 (Theorem B)

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
-/

public section

noncomputable section

open MeasureTheory Filter Metric

namespace HRT

variable {d : ℕ}

/-- Theorem 4.10 (`cor:measure`); Theorem B of the introduction is the case `κ = 1/2`.
`ε₀ = ε₀(d,m,r,κ)` and `C = C(d,m,r,κ)` are chosen before `f` and `V`. -/
theorem effExceptionalSet_cover_volume (hd : 1 ≤ d) {m : ℕ} (hm : 2 ≤ m) {r κ : ℝ}
    (hr : 0 < r) (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ f : L2 d, ‖f‖ = 1 → (∀ w : Phase d, ‖w‖ ≤ r → κ ≤ ‖stft f f w‖) →
      ∀ V : Submodule ℂ (L2 d), FiniteDimensional ℂ V → Module.finrank ℂ V ≤ m →
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        (∃ s : Finset (Phase d), s.card ≤ m ^ 2 ∧
          effExceptionalSet f V ε ⊆ ⋃ x ∈ s, closedBall x ((ε / ε₀) ^ (1 / (m ^ 2 : ℝ)))) ∧
        volume (effExceptionalSet f V ε) ≤ ENNReal.ofReal (C * ε ^ (2 * d / (m ^ 2 : ℝ))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRT.Provider.effExceptionalSet_cover_volume hd hm hr hκ0 hκ1
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRT

end

end
-- FROZEN_ANCHOR_SUFFIX_END
