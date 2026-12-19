module

public import Mathlib
public import HRTLean.Frozen.Defs.TfShift

/-!
# Dependent tuples D_N(f)

Frozen definition anchor (see `manifest/frozen-anchors.json`). Do not edit.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace HRT

variable {d : ℕ}

/-- `D_N(f)`: the `N`-tuples whose time-frequency shifts of `f` are linearly dependent. -/
def dependentTuples (f : L2 d) (N : ℕ) : Set (Fin N → Phase d) :=
  {zs | ¬ LinearIndependent ℂ (fun i => tfShift (zs i) f)}

end HRT

end

end
