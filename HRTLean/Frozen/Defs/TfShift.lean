module

public import Mathlib
public import HRTLean.Frozen.Defs.Phase
public import HRTLean.Frozen.Defs.Modulation
public import HRTLean.Frozen.Defs.Translation

/-!
# Time-frequency shift π(z)

Frozen definition anchor (see `manifest/frozen-anchors.json`). Do not edit.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace HRT

variable {d : ℕ}

/-- The time-frequency shift `π(a,b) f (t) = e^{2πi b·t} f(t - a)`, a linear isometry of
`L²(ℝ^d)`; here `z = (a, b)`. -/
def tfShift (z : Phase d) : L2 d →ₗᵢ[ℂ] L2 d :=
  (modulation (WithLp.ofLp z).2).comp (translation (WithLp.ofLp z).1)

end HRT

end

end
