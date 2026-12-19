-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTLean.Frozen.Defs.GramBeta
public import HRTLean.Frozen.Defs.Stft
import HRTLean.Provider.Cor49Ineq

/-!
# Corollary 4.9, inequality (eq:dist-sum)

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
-/

public section

noncomputable section

open MeasureTheory Filter Metric

namespace HRT

variable {d : ℕ}

/-- Corollary 4.9 (`cor:quant`), inequality (eq:dist-sum). -/
theorem sum_infDist_sq_ge_gramBeta (hd : 1 ≤ d) (f : L2 d) (hf : ‖f‖ = 1) {κ r : ℝ}
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hr : 0 < r) (hfr : ∀ w : Phase d, ‖w‖ ≤ r → κ ≤ ‖stft f f w‖)
    {N : ℕ} (hN : 2 ≤ N) {δ : ℝ} (hδ : 0 < δ) (Z : Fin N → Phase d)
    (hZ : ∀ i j, i ≠ j → δ ≤ dist (Z i) (Z j)) (V : Submodule ℂ (L2 d)) [FiniteDimensional ℂ V]
    {m : ℕ} (hV : Module.finrank ℂ V ≤ m) (hmN : m ^ 2 < N) :
    ((N : ℝ) - m ^ 2) / 2 * gramBeta d N r κ δ ≤
      ∑ i, infDist (tfShift (Z i) f) (V : Set (L2 d)) ^ 2 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRT.Provider.sum_infDist_sq_ge_gramBeta hd f hf hκ0 hκ1 hr hfr hN hδ Z hZ V hV hmN
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRT

end

end
-- FROZEN_ANCHOR_SUFFIX_END
