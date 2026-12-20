-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTLean.Frozen.Defs.GaussWin
public import HRTLean.Frozen.Defs.Lojasiewicz
public import HRTLean.Frozen.Defs.ExceptionalSet
public import HRTLean.Frozen.Defs.EffExceptionalSet
import HRTLean.Provider.Prop52RateLoj

/-!
# Proposition 5.2, the rate, assuming the Łojasiewicz gradient inequality

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
-/

public section

noncomputable section

open MeasureTheory Filter Metric Real Asymptotics Topology
open scoped ComplexOrder

namespace HRT

variable {d : ℕ}

/-- Proposition 5.2, the rate, assuming the Łojasiewicz gradient inequality: the same statement
as `hausdorffEDist_effExceptionalSet_gaussWin_le` with `LojasiewiczGradientInequality` as
hypothesis. -/
theorem hausdorffEDist_effExceptionalSet_gaussWin_le_of_lojasiewicz
    (hL : LojasiewiczGradientInequality) (hd : 1 ≤ d) {m : ℕ} (hm : 2 ≤ m) :
    ∃ C > 0, ∀ V : Submodule ℂ (L2 d), Module.finrank ℂ V = m →
      (exceptionalSet (gaussWin d) V).Nonempty → ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        hausdorffEDist (exceptionalSet (gaussWin d) V) (effExceptionalSet (gaussWin d) V ε) ≤
          ENNReal.ofReal (C * ε ^ (1 / (m : ℝ))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRT.Provider.hausdorffEDist_effExceptionalSet_gaussWin_le_of_lojasiewicz hL hd hm
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRT

end

end
-- FROZEN_ANCHOR_SUFFIX_END
