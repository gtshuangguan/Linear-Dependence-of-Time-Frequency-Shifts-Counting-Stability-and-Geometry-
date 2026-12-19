module

public import Mathlib
public import HRTLean.Frozen.Defs.TfShift

/-!
# Exceptional set E(f,V)

Frozen definition anchor (see `manifest/frozen-anchors.json`). Do not edit.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace HRT

variable {d : ℕ}

/-- The exceptional set `E(f,V) = {z ∈ ℝ^{2d} : π(z) f ∈ V}`. -/
def exceptionalSet (f : L2 d) (V : Submodule ℂ (L2 d)) : Set (Phase d) :=
  {z | tfShift z f ∈ V}

end HRT

end

end
