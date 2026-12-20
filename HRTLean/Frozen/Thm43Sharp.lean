-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTLean.Frozen.Defs.EffExceptionalSet
public import HRTLean.Frozen.Defs.GaussWin
import HRTLean.Provider.Thm43Sharp

/-!
# Theorem 4.3, sharpness for d = 1 (Remark 4.4)

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
-/

public section

noncomputable section

open MeasureTheory Filter Metric Real
open scoped ComplexOrder

namespace HRT

variable {d : ℕ}

/-- Theorem 4.3, "for `d = 1` the exponent `2/m` is sharp" (Remark 4.4): some
`m`-dimensional `V ⊂ L²(ℝ)` has `|E_ε(g_1,V)| ≥ c ε^{2/m}` for all small `ε > 0`. -/
theorem exists_le_volume_effExceptionalSet_gaussWin {m : ℕ} (hm : 2 ≤ m) :
    ∃ V : Submodule ℂ (L2 1), FiniteDimensional ℂ V ∧ Module.finrank ℂ V = m ∧
      ∃ c > 0, ∃ ε₁ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ →
        ENNReal.ofReal (c * ε ^ (2 / (m : ℝ))) ≤ volume (effExceptionalSet (gaussWin 1) V ε) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRT.Provider.exists_le_volume_effExceptionalSet_gaussWin hm
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRT

end

end
-- FROZEN_ANCHOR_SUFFIX_END
