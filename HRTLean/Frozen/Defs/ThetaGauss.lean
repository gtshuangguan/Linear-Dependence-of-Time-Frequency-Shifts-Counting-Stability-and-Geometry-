module

public import Mathlib

/-!
# Θ_k(δ) of §4.1

Frozen definition anchor (see `manifest/frozen-anchors.json`). Do not edit.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Metric Real
open scoped ComplexOrder

namespace HRT

variable {d : ℕ}

/-- `Θ_k(δ) = ∑_{ℓ=0}^{k} C(k,ℓ)² ℓ! / (π^ℓ δ^{2ℓ})` (§4.1). The paper uses `δ > 0`; for other
`δ` the value is Lean's (`Θ_k(0) = 1` since `x / 0 = 0`, and `Θ_k(-δ) = Θ_k(δ)`), and every
statement that applies `thetaGauss` to a variable assumes `0 < δ`. -/
def thetaGauss (k : ℕ) (δ : ℝ) : ℝ :=
  ∑ ℓ ∈ Finset.range (k + 1), (k.choose ℓ : ℝ) ^ 2 * (ℓ.factorial : ℝ) / (π ^ ℓ * δ ^ (2 * ℓ))

end HRT

end

end
