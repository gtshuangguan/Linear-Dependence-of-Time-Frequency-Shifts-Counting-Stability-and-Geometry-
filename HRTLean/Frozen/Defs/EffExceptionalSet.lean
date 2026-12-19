module

public import Mathlib
public import HRTLean.Frozen.Defs.TfShift

/-!
# Effective exceptional set E_ε(f,V)

Frozen definition anchor (see `manifest/frozen-anchors.json`). Do not edit.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Metric

namespace HRT

variable {d : ℕ}

/-- The effective exceptional set `E_ε(f,V) = {z ∈ ℝ^{2d} : dist(π(z) f, V) ≤ ε}` (§4). -/
def effExceptionalSet (f : L2 d) (V : Submodule ℂ (L2 d)) (ε : ℝ) : Set (Phase d) :=
  {z | infDist (tfShift z f) (V : Set (L2 d)) ≤ ε}

end HRT

end

end
