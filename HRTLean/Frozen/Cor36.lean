-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTLean.Frozen.Defs.DependentTuples
import HRTLean.Provider.Cor36

/-!
# Corollary 3.6

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
-/

public section

noncomputable section

open MeasureTheory Filter

namespace HRT

variable {d : ℕ}

/-- Corollary 3.6. -/
theorem dependentTuples_isClosed_measure_zero (hd : 1 ≤ d) (f : L2 d) (hf : f ≠ 0) {N : ℕ}
    (hN : 1 ≤ N) :
    IsClosed (dependentTuples f N) ∧ volume (dependentTuples f N) = 0 ∧
      ∀ᵐ zs ∂(volume : Measure (Fin N → Phase d)),
        LinearIndependent ℂ (fun i => tfShift (zs i) f) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRT.Provider.dependentTuples_isClosed_measure_zero hd f hf hN
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRT

end

end
-- FROZEN_ANCHOR_SUFFIX_END
