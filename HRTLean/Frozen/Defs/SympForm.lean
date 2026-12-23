module

public import Mathlib
public import HRTLean.Frozen.Defs.Phase

/-!
# Symplectic form ω

Frozen definition anchor (see `manifest/frozen-anchors.json`). Do not edit.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace HRT

variable {d : ℕ}

/-- The symplectic form `ω((x,y),(u,v)) = x·v - y·u` on the phase space `ℝ^{2d}`. -/
def sympForm (z w : Phase d) : ℝ :=
  inner ℝ (WithLp.ofLp z).1 (WithLp.ofLp w).2 - inner ℝ (WithLp.ofLp z).2 (WithLp.ofLp w).1

end HRT

end

end
