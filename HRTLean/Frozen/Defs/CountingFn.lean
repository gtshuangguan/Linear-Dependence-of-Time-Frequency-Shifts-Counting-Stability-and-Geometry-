module

public import Mathlib
public import HRTLean.Frozen.Defs.GaborSpan
public import HRTLean.Frozen.Defs.ExceptionalSet

/-!
# Counting function N_{d,f}(m)

Frozen definition anchor (see `manifest/frozen-anchors.json`). Do not edit.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace HRT

variable {d : ℕ}

/-- The counting function `N_{d,f}(m) = sup {#E(f,V) : Λ finite, V = span G(f,Λ), dim V = m}`,
taken in `ℕ∞`. -/
def countingFn (f : L2 d) (m : ℕ) : ℕ∞ :=
  ⨆ (Λ : Finset (Phase d)) (_ : Module.finrank ℂ (gaborSpan f Λ) = m),
    (exceptionalSet f (gaborSpan f Λ)).encard

end HRT

end

end
