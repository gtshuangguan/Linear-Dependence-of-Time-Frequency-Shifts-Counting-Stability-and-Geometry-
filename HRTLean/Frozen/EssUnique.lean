-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTLean.Frozen.Defs.EssExceptionalSet
public import HRTLean.Frozen.Defs.SympForm
import HRTLean.Provider.EssCounting

/-!
# Proposition 3.10

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
-/

public section

noncomputable section

open MeasureTheory Filter Topology

namespace HRT

variable {d : ℕ}

/-- Proposition 3.10. The paper states it for `d = 1`; the proof works in every dimension. -/
theorem essExceptionalSet_eq_singleton (f : L2 d) (hf : f ≠ 0) (L : Submodule ℤ (Phase d))
    [DiscreteTopology L] (z₀ : Phase d) (Λ : Finset (Phase d)) (hΛ : ∀ l ∈ Λ, l - z₀ ∈ L)
    (z : Phase d) (hz : z ∈ essExceptionalSet f Λ)
    (hw : ∀ w : Phase d,
      (∀ l ∈ (convexHull ℝ (Λ : Set (Phase d))).extremePoints ℝ,
        ∃ n : ℤ, sympForm (z - l) w = n) → w = 0) :
    essExceptionalSet f Λ = {z} :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRT.Provider.essExceptionalSet_eq_singleton f hf L z₀ Λ hΛ z hz hw
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRT

end

end
-- FROZEN_ANCHOR_SUFFIX_END
