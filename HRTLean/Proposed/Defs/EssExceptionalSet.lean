module

public import Mathlib
public import HRTLean.Frozen.Defs.TfShift

/-!
# Essential exceptional points E_ess(f,Λ)

Proposed definition anchor (December 23 draft of the paper), not frozen yet.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace HRT

variable {d : ℕ}

/-- The set `E_ess(f,Λ)` of essential exceptional points relative to `Λ`: the points `z ∉ Λ` such
that `π(z) f` is a linear combination of the shifts `π(w) f`, `w ∈ Λ`, with all coefficients
nonzero. The paper defines it for linearly independent `G(f,Λ)`, where the coefficients are
unique. -/
def essExceptionalSet (f : L2 d) (Λ : Finset (Phase d)) : Set (Phase d) :=
  {z | z ∉ Λ ∧ ∃ c : Phase d → ℂ, (∀ w ∈ Λ, c w ≠ 0) ∧ tfShift z f = ∑ w ∈ Λ, c w • tfShift w f}

end HRT

end

end
