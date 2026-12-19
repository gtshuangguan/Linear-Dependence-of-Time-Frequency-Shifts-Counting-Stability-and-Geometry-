module

public import Mathlib
public import HRTLean.Frozen.Defs.TfShift

/-!
# Span of a finite Gabor system

Frozen definition anchor (see `manifest/frozen-anchors.json`). Do not edit.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace HRT

variable {d : ℕ}

/-- The span of the finite Gabor system `G(f,Λ) = {π(z) f : z ∈ Λ}`. -/
def gaborSpan (f : L2 d) (Λ : Finset (Phase d)) : Submodule ℂ (L2 d) :=
  Submodule.span ℂ ((fun z => tfShift z f) '' (Λ : Set (Phase d)))

end HRT

end

end
