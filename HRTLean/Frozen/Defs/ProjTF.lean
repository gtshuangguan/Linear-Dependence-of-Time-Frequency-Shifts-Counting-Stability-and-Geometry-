module

public import Mathlib
public import HRTLean.Frozen.Defs.TfShift

/-!
# Rank-one projection P_z

Frozen definition anchor (see `manifest/frozen-anchors.json`). Do not edit.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace HRT

variable {d : ℕ}

/-- `P_z`: the orthogonal projection onto `span{π(z) f}`. -/
def projTF (f : L2 d) (z : Phase d) : L2 d →L[ℂ] L2 d :=
  (ℂ ∙ tfShift z f).starProjection

end HRT

end

end
