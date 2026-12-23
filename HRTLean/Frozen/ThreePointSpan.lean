-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTLean.Frozen.Defs.CountingFn
public import HRTLean.Frozen.Defs.EssExceptionalSet
import HRTLean.Provider.FivePoints

/-!
# Exceptional sets of three-point spans (after Theorem 3.9)

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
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
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRT.Provider.exceptionalSet_diff_of_card_eq_three f hf Λ hΛ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRT

end

end
-- FROZEN_ANCHOR_SUFFIX_END
