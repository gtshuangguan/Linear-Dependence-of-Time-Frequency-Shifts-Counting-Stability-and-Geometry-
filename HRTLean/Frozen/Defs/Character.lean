module

public import Mathlib
public import HRTLean.Frozen.Defs.Rd

/-!
# The character e^{2πi b·t}

Frozen definition anchor (see `manifest/frozen-anchors.json`). Do not edit.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace HRT

variable {d : ℕ}

/-- The character `t ↦ e^{2πi b·t}`. -/
def character (b t : Rd d) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (inner ℝ b t : ℝ))

end HRT

end

end
