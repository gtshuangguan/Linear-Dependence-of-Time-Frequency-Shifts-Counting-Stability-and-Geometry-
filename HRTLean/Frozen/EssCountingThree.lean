-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTLean.Frozen.Defs.CountingFn
public import HRTLean.Frozen.Defs.EssCountingFn
import HRTLean.Provider.EssCounting

/-!
# The essential counting function at m = 3

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
-/

public section

noncomputable section

open MeasureTheory Filter Topology

namespace HRT

/-- In dimension one, `N^ess_{1,f}(3) = N_{1,f}(3) - 3 ∈ {0, 1}`. -/
theorem essCountingFn_three (f : L2 1) (hf : f ≠ 0) :
    essCountingFn f 3 + 3 = countingFn f 3 ∧ (essCountingFn f 3 = 0 ∨ essCountingFn f 3 = 1) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRT.Provider.essCountingFn_three f hf
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRT

end

end
-- FROZEN_ANCHOR_SUFFIX_END
