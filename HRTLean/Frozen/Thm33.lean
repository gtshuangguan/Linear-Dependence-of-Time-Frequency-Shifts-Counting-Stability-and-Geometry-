-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTLean.Frozen.Defs.GramBeta
public import HRTLean.Frozen.Defs.Stft
import HRTLean.Provider.Thm33

/-!
# Theorem 3.3

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
-/

public section

noncomputable section

open MeasureTheory Filter Metric
open scoped ComplexOrder

namespace HRT

variable {d : ℕ}

/-- Theorem 3.3 (`thm:gram-projections`), with the explicit constant `β` of (eq:beta):
the matrix `A = (|⟨π(z_i) f, π(z_j) f⟩|²)_{i,j}` satisfies `A ≥ β I` and `β > 0`. -/
theorem posSemidef_projGram_sub_gramBeta (hd : 1 ≤ d) (f : L2 d) (hf : ‖f‖ = 1) {κ r : ℝ}
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hr : 0 < r) (hfr : ∀ w : Phase d, ‖w‖ ≤ r → κ ≤ ‖stft f f w‖)
    {N : ℕ} (hN : 2 ≤ N) {δ : ℝ} (hδ : 0 < δ) (Z : Fin N → Phase d)
    (hZ : ∀ i j, i ≠ j → δ ≤ dist (Z i) (Z j)) :
    0 < gramBeta d N r κ δ ∧
      (Matrix.of (fun i j => ((‖inner ℂ (tfShift (Z i) f) (tfShift (Z j) f)‖ ^ 2 : ℝ) : ℂ)) -
        ((gramBeta d N r κ δ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRT.Provider.posSemidef_projGram_sub_gramBeta hd f hf hκ0 hκ1 hr hfr hN hδ Z hZ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRT

end

end
-- FROZEN_ANCHOR_SUFFIX_END
