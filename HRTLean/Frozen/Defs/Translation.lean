module

public import Mathlib
public import HRTLean.Frozen.Defs.L2

/-!
# Translation T_a

Frozen definition anchor (see `manifest/frozen-anchors.json`). Do not edit.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace HRT

variable {d : ℕ}

/-- Translation `T_a f (t) = f(t - a)` as a linear isometry of `L²(ℝ^d)`. -/
def translation (a : Rd d) : L2 d →ₗᵢ[ℂ] L2 d :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun t => t - a) (measurePreserving_sub_right volume a)

end HRT

end

end
