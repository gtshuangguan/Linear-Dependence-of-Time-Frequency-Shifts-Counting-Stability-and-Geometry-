module

public import Mathlib

/-!
# The Łojasiewicz gradient inequality (external input, R24)

Frozen definition anchor (see `manifest/frozen-anchors.json`). Do not edit.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Metric Real Asymptotics Topology
open scoped ComplexOrder

namespace HRT

variable {d : ℕ}

/-- The Łojasiewicz gradient inequality for real-analytic functions ([Loj63, Loj84, Kur98],
cited at l.1234): if `φ : ℝⁿ → ℝ` is real analytic and `φ(x₀) = 0`, then there are `c > 0`
and `θ ∈ (0,1)` such that `‖∇φ(x)‖ ≥ c |φ(x)|^θ` for all `x` near `x₀`. This is a statement,
not an axiom; it is not proved in this library. -/
def LojasiewiczGradientInequality : Prop :=
  ∀ (n : ℕ) (φ : EuclideanSpace ℝ (Fin n) → ℝ), AnalyticOnNhd ℝ φ Set.univ →
    ∀ x₀, φ x₀ = 0 → ∃ c > 0, ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      ∀ᶠ x in 𝓝 x₀, c * |φ x| ^ θ ≤ ‖fderiv ℝ φ x‖

end HRT

end

end
