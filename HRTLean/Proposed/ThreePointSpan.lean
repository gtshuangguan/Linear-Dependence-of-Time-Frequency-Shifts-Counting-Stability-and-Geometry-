module

public import Mathlib
public import HRTLean.Frozen.Defs.CountingFn
public import HRTLean.Proposed.Defs.EssExceptionalSet
import HRTLean.Provider.FivePoints

/-!
# Exceptional sets of three-point spans (after Theorem 3.9)

Proposed theorem anchor (December 23 draft of the paper), not frozen yet.
-/

public section

noncomputable section

open MeasureTheory Filter Topology

namespace HRT

/-- First consequence of Theorem 3.9: for three distinct points `Λ ⊂ ℝ²` and `V = span G(f,Λ)`, the
set `E(f,V) \ Λ` has at most one point, and such a point is an essential exceptional point. -/
theorem exceptionalSet_diff_of_card_eq_three (f : L2 1) (hf : f ≠ 0) (Λ : Finset (Phase 1))
    (hΛ : Λ.card = 3) :
    (exceptionalSet f (gaborSpan f Λ) \ (Λ : Set (Phase 1))).encard ≤ 1 ∧
      exceptionalSet f (gaborSpan f Λ) \ (Λ : Set (Phase 1)) = essExceptionalSet f Λ :=
  by exact HRT.Provider.exceptionalSet_diff_of_card_eq_three f hf Λ hΛ

end HRT

end

end
