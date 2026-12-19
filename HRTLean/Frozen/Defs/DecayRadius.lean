module

public import Mathlib
public import HRTLean.Frozen.Defs.Stft

/-!
# Decay radius R_f(t)

Frozen definition anchor (see `manifest/frozen-anchors.json`). Do not edit.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace HRT

variable {d : ℕ}

/-- The decay radius `R_f(t) = sup {|w| : |V_f f(w)| ≥ t}` (§4), as a supremum in `[0, ∞]`. -/
def decayRadius (f : L2 d) (t : ℝ) : ENNReal :=
  ⨆ (w : Phase d) (_ : t ≤ ‖stft f f w‖), ‖w‖ₑ

end HRT

end

end
