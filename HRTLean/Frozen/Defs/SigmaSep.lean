module

public import Mathlib
public import HRTLean.Frozen.Defs.GramEig
public import HRTLean.Frozen.Defs.TfShift

/-!
# σ_f(m,δ)

Frozen definition anchor (see `manifest/frozen-anchors.json`). Do not edit.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace HRT

variable {d : ℕ}

/-- `σ_f(m,δ) = inf {λ_{m+1}(G_f(Z)) : Z ⊂ ℝ^{2d} δ-separated, #Z = m+1}` (§4.2), as an infimum
in the extended reals. A configuration is an indexed family `Z : Fin (m+1) → ℝ^{2d}` with
`dist(z_i, z_j) ≥ δ` for `i ≠ j`. -/
def sigmaSep (f : L2 d) (m : ℕ) (δ : ℝ) : EReal :=
  ⨅ (Z : Fin (m + 1) → Phase d) (_ : ∀ i j, i ≠ j → δ ≤ dist (Z i) (Z j)),
    ((gramEig (fun i => tfShift (Z i) f) (Fin.last m) : ℝ) : EReal)

end HRT

end

end
