module

public import Mathlib

/-!
# The constant β(d,N,r,κ,δ) of (eq:beta)

Frozen definition anchor (see `manifest/frozen-anchors.json`). Do not edit.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace HRT

variable {d : ℕ}

/-- The constant `β(d,N,r,κ,δ)` of (eq:beta):
`κ²/N · (2r / (√(2d) (N+1)²))^{2d} · (1 + dN/(2rδ))^{-2(N-1)}`. -/
def gramBeta (d N : ℕ) (r κ δ : ℝ) : ℝ :=
  κ ^ 2 / N * (2 * r / (Real.sqrt (2 * d) * ((N : ℝ) + 1) ^ 2)) ^ (2 * d) *
    (1 + d * N / (2 * r * δ)) ^ (-(2 * ((N : ℤ) - 1)))

end HRT

end

end
