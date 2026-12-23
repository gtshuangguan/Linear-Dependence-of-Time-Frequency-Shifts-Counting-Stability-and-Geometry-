-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTLean.Frozen.Defs.CountingFn
import HRTLean.Provider.FivePoints

/-!
# Theorem 3.9, the value of N_{1,f}(3)

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
-/

public section

noncomputable section

open MeasureTheory Filter Topology

namespace HRT

/-- Theorem 3.9, second assertion: `N_{1,f}(3) = 4` if some four distinct time-frequency shifts of
`f` are linearly dependent, and `N_{1,f}(3) = 3` otherwise. -/
theorem countingFn_three (f : L2 1) (hf : f ≠ 0) :
    ((∃ Λ : Finset (Phase 1), Λ.card = 4 ∧
        ¬ LinearIndepOn ℂ (fun z => tfShift z f) (Λ : Set (Phase 1))) →
      countingFn f 3 = 4) ∧
    ((∀ Λ : Finset (Phase 1), Λ.card = 4 →
        LinearIndepOn ℂ (fun z => tfShift z f) (Λ : Set (Phase 1))) →
      countingFn f 3 = 3) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRT.Provider.countingFn_three f hf
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRT

end

end
-- FROZEN_ANCHOR_SUFFIX_END
