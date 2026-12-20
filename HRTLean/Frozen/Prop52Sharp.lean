-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTLean.Frozen.Defs.GaussWin
public import HRTLean.Frozen.Defs.ExceptionalSet
public import HRTLean.Frozen.Defs.EffExceptionalSet
import HRTLean.Provider.Prop52Sharp

/-!
# Proposition 5.2, sharpness of the exponent 1/m

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
-/

public section

noncomputable section

open MeasureTheory Filter Metric Real Asymptotics Topology
open scoped ComplexOrder

namespace HRT

variable {d : ℕ}

/-- Proposition 5.2, "the exponent `1/m` is sharp" (also Theorem D (1)): in every dimension
`d ≥ 1`, some `m`-dimensional `V` with `E(g_d,V) ≠ ∅` has `d_H(E,E_ε) ≥ c ε^{1/m}` for all
small `ε > 0`. -/
theorem exists_le_hausdorffEDist_effExceptionalSet_gaussWin (hd : 1 ≤ d) {m : ℕ}
    (hm : 2 ≤ m) :
    ∃ V : Submodule ℂ (L2 d), FiniteDimensional ℂ V ∧ Module.finrank ℂ V = m ∧
      (exceptionalSet (gaussWin d) V).Nonempty ∧ ∃ c > 0, ∃ ε₁ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₁ →
        ENNReal.ofReal (c * ε ^ (1 / (m : ℝ))) ≤
          hausdorffEDist (exceptionalSet (gaussWin d) V) (effExceptionalSet (gaussWin d) V ε) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRT.Provider.exists_le_hausdorffEDist_effExceptionalSet_gaussWin hd hm
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRT

end

end
-- FROZEN_ANCHOR_SUFFIX_END
