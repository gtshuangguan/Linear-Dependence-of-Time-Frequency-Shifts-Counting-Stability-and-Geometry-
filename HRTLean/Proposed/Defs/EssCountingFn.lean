module

public import Mathlib
public import HRTLean.Proposed.Defs.EssExceptionalSet

/-!
# Essential counting function N^ess_{d,f}(m)

Proposed definition anchor (December 23 draft of the paper), not frozen yet.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace HRT

variable {d : ℕ}

/-- The essential counting function
`N^ess_{d,f}(m) = sup {#E_ess(f,Λ) : #Λ = m, G(f,Λ) linearly independent}`, taken in `ℕ∞`. -/
def essCountingFn (f : L2 d) (m : ℕ) : ℕ∞ :=
  ⨆ (Λ : Finset (Phase d)) (_ : Λ.card = m)
    (_ : LinearIndepOn ℂ (fun z => tfShift z f) (Λ : Set (Phase d))),
    (essExceptionalSet f Λ).encard

end HRT

end

end
