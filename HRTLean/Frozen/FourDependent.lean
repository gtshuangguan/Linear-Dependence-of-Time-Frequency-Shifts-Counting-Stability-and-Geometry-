-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTLean.Frozen.Defs.CountingFn
import HRTLean.Provider.FivePoints

/-!
# Four dependent shifts (after Theorem 3.9)

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
-/

public section

noncomputable section

open MeasureTheory Filter Topology

namespace HRT

/-- Second consequence of Theorem 3.9: if four distinct time-frequency shifts of `f` are linearly
dependent, then the exceptional set of the span of any three of them consists of these four points.
-/
theorem exceptionalSet_of_four_dependent (f : L2 1) (hf : f ≠ 0) (Λ : Finset (Phase 1))
    (hΛ : Λ.card = 4) (hdep : ¬ LinearIndepOn ℂ (fun z => tfShift z f) (Λ : Set (Phase 1)))
    (Λ' : Finset (Phase 1)) (hsub : Λ' ⊆ Λ) (hΛ' : Λ'.card = 3) :
    exceptionalSet f (gaborSpan f Λ') = (Λ : Set (Phase 1)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRT.Provider.exceptionalSet_of_four_dependent f hf Λ hΛ hdep Λ' hsub hΛ'
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRT

end

end
-- FROZEN_ANCHOR_SUFFIX_END
