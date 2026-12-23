module

public import Mathlib
public import HRTLean.Frozen.Defs.Phase

/-!
# Points of the phase space ℝ²

Proposed definition anchor (December 23 draft of the paper), not frozen yet.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace HRT

/-- The point `(x, y)` of the phase space `ℝ²` (dimension one). -/
def phasePt (x y : ℝ) : Phase 1 :=
  WithLp.toLp 2 (EuclideanSpace.single 0 x, EuclideanSpace.single 0 y)

end HRT

end

end
