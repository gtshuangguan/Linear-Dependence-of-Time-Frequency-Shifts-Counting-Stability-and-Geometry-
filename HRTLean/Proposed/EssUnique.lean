module

public import Mathlib
public import HRTLean.Proposed.Defs.EssExceptionalSet
public import HRTLean.Proposed.Defs.SympForm
import HRTLean.Provider.EssCounting

/-!
# Proposition 3.10

Proposed theorem anchor (December 23 draft of the paper), not frozen yet.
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
  by exact HRT.Provider.essExceptionalSet_eq_singleton f hf L z₀ Λ hΛ z hz hw

end HRT

end

end
