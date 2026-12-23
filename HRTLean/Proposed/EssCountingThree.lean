module

public import Mathlib
public import HRTLean.Frozen.Defs.CountingFn
public import HRTLean.Proposed.Defs.EssCountingFn
import HRTLean.Provider.EssCounting

/-!
# The essential counting function at m = 3

Proposed theorem anchor (December 23 draft of the paper), not frozen yet.
-/

public section

noncomputable section

open MeasureTheory Filter Topology

namespace HRT

/-- In dimension one, `N^ess_{1,f}(3) = N_{1,f}(3) - 3 ∈ {0, 1}`. -/
theorem essCountingFn_three (f : L2 1) (hf : f ≠ 0) :
    essCountingFn f 3 + 3 = countingFn f 3 ∧ (essCountingFn f 3 = 0 ∨ essCountingFn f 3 = 1) :=
  by exact HRT.Provider.essCountingFn_three f hf

end HRT

end

end
