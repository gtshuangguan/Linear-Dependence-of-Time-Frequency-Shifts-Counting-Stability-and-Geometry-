module

public import Mathlib
public import HRTLean.Frozen.Defs.Rd

/-!
# L²(ℝ^d)

Frozen definition anchor (see `manifest/frozen-anchors.json`). Do not edit.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace HRT

variable {d : ℕ}

/-- `L²(ℝ^d)` with complex values and Lebesgue measure. -/
abbrev L2 (d : ℕ) := Lp ℂ 2 (volume : Measure (Rd d))

end HRT

end

end
