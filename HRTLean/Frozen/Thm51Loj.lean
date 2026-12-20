-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTLean.Frozen.Defs.Lojasiewicz
public import HRTLean.Frozen.Defs.Stft
public import HRTLean.Frozen.Defs.ExceptionalSet
public import HRTLean.Frozen.Defs.EffExceptionalSet
import HRTLean.Provider.Thm51Loj

/-!
# Theorem 5.1 assuming the Łojasiewicz gradient inequality

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
-/

public section

noncomputable section

open MeasureTheory Filter Metric Real Asymptotics Topology
open scoped ComplexOrder

namespace HRT

variable {d : ℕ}

/-- Theorem 5.1 assuming the Łojasiewicz gradient inequality: the same statement as
`hausdorffEDist_effExceptionalSet_le` with `LojasiewiczGradientInequality` as hypothesis. -/
theorem hausdorffEDist_effExceptionalSet_le_of_lojasiewicz
    (hL : LojasiewiczGradientInequality) (hd : 1 ≤ d) {m : ℕ} (hm : 2 ≤ m) {r κ : ℝ}
    (hr : 0 < r) (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    ∃ C > 0, ∀ f : L2 d, ‖f‖ = 1 → (∀ w : Phase d, ‖w‖ ≤ r → κ ≤ ‖stft f f w‖) →
      ∀ V : Submodule ℂ (L2 d), Module.finrank ℂ V = m → (exceptionalSet f V).Nonempty →
        ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
          hausdorffEDist (exceptionalSet f V) (effExceptionalSet f V ε) ≤
            ENNReal.ofReal (C * ε ^ (1 / (m ^ 2 : ℝ))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRT.Provider.hausdorffEDist_effExceptionalSet_le_of_lojasiewicz hL hd hm hr hκ0 hκ1
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRT

end

end
-- FROZEN_ANCHOR_SUFFIX_END
