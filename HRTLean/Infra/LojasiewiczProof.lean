module

public import Mathlib
public import HRTLean.Frozen.Defs.Lojasiewicz
import PaperLib.Analysis.AnalyticOMinimality.LojasiewiczGradient

/-!
# Proof of the Łojasiewicz gradient inequality (route PR-23)

Not a frozen anchor. The frozen proposition `HRT.LojasiewiczGradientInequality` (D-22), cited by
the source at l.1234 ([Loj63, Loj84, Kur98]), follows from
`Real.exists_lojasiewicz_gradient_of_analyticAt` in the vendored PaperLib files
(`vendor/PaperLib/NOTICE.md`): near a point `x₀` where `φ` is analytic,
`|φ x - φ x₀| ^ θ ≤ C ‖fderiv ℝ φ x‖` with `θ ∈ [1/2, 1)` and `C > 0`. Take `c = 1 / C`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace HRT.Loj

/-- The Łojasiewicz gradient inequality for real-analytic functions on `ℝⁿ`. -/
theorem lojasiewiczGradientInequality : LojasiewiczGradientInequality := by
  intro n φ hφ x₀ hx₀
  obtain ⟨θ, hθ, C, hC, δ, hδ, hbd⟩ :=
    Real.exists_lojasiewicz_gradient_of_analyticAt (hφ x₀ trivial)
  refine ⟨C⁻¹, inv_pos.2 hC, θ, by linarith [hθ.1], hθ.2, ?_⟩
  filter_upwards [Metric.ball_mem_nhds x₀ hδ] with x hx
  have h := hbd x hx
  rw [hx₀, sub_zero] at h
  calc C⁻¹ * |φ x| ^ θ ≤ C⁻¹ * (C * ‖fderiv ℝ φ x‖) := by gcongr
    _ = ‖fderiv ℝ φ x‖ := by field_simp

end HRT.Loj

end

end
