module

public import Mathlib
public import HRTLean.Frozen.Defs.EffExceptionalSet
public import HRTLean.Frozen.Defs.GaussWin
import HRTLean.Infra.GaussSharp
import HRTLean.Infra.Packing

/-!
# Provider for `HRT.exists_le_volume_effExceptionalSet_gaussWin`

Route PR-17 (`docs/DEVIATIONS.md`): the source's subspace `V_m` (here `span{t^ℓ g_1 : ℓ < m}`);
`E_ε(g_1,V_m)` contains the disk of radius `(ε/√K)^{1/m}/(2π)` by the Taylor bound
`HRT.Gauss.norm_sub_vz_sq_le`, which gives `|E_ε(g_1,V_m)| ≥ c ε^{2/m}`.
-/

public section

noncomputable section

open MeasureTheory Real Finset
open scoped ComplexConjugate
open Metric

namespace HRT.Provider

open HRT

variable {d : ℕ}

/-- Theorem 4.3, sharpness of `2/m` for `d = 1`. -/
theorem exists_le_volume_effExceptionalSet_gaussWin {m : ℕ} (hm : 2 ≤ m) :
    ∃ V : Submodule ℂ (L2 1), FiniteDimensional ℂ V ∧ Module.finrank ℂ V = m ∧
      ∃ c > 0, ∃ ε₁ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ →
        ENNReal.ofReal (c * ε ^ (2 / (m : ℝ))) ≤
          volume (effExceptionalSet (gaussWin 1) V ε) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  set s := Real.sqrt (Gauss.sharpK m) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (Gauss.sharpK_pos m)
  set B := (volume (ball (0 : Phase 1) 1)).toReal with hB
  have hB0 : 0 < B := ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne'
    measure_ball_lt_top.ne
  refine ⟨Gauss.polyV m, FiniteDimensional.span_of_finite ℂ (Set.finite_range _),
    Gauss.finrank_polyV m, B * (s ^ (2 / (m : ℝ)))⁻¹ / (4 * π ^ 2), by positivity, s, hs0,
    fun ε hε hεs => ?_⟩
  have hx : 0 < ε / s := div_pos hε hs0
  have hx1 : ε / s ≤ 1 := (div_le_one hs0).2 hεs
  set ρ := (ε / s) ^ (1 / (m : ℝ)) / (2 * π) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hr1 : (ε / s) ^ (1 / (m : ℝ)) ≤ 1 := Real.rpow_le_one hx.le hx1 (by positivity)
  have hρ1 : ρ ≤ 1 := by
    rw [hρ, div_le_one (by positivity)]
    nlinarith [Real.pi_gt_three]
  have hpow : ((ε / s) ^ (1 / (m : ℝ))) ^ m = ε / s := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, one_div_mul_cancel hm0.ne', Real.rpow_one]
  have hsub : closedBall (0 : Phase 1) ρ ⊆ effExceptionalSet (gaussWin 1) (Gauss.polyV m) ε := by
    intro z hz
    rw [mem_closedBall, dist_zero_right] at hz
    have hz1 : ‖z‖ ≤ 1 := hz.trans hρ1
    have h := Gauss.norm_sub_vz_sq_le m z hz1
    show infDist (tfShift z (gaussWin 1)) (Gauss.polyV m : Set (L2 1)) ≤ ε
    refine (infDist_le_dist_of_mem (Gauss.vz_mem m z)).trans ?_
    rw [dist_eq_norm]
    have h2 : ‖tfShift z (gaussWin 1) - Gauss.vz m z‖ ≤ (2 * π * ‖z‖) ^ m * s := by
      rw [hs, ← Real.sqrt_sq (by positivity : 0 ≤ (2 * π * ‖z‖) ^ m),
        ← Real.sqrt_mul (by positivity)]
      refine Real.le_sqrt_of_sq_le ?_
      rw [← pow_mul, mul_comm m 2]
      exact h
    refine h2.trans ?_
    calc (2 * π * ‖z‖) ^ m * s ≤ (2 * π * ρ) ^ m * s := by gcongr
      _ = ε := by
          rw [hρ, mul_div_cancel₀ _ (by positivity : (2 * π : ℝ) ≠ 0), hpow]
          field_simp
  calc ENNReal.ofReal (B * (s ^ (2 / (m : ℝ)))⁻¹ / (4 * π ^ 2) * ε ^ (2 / (m : ℝ)))
      = volume (closedBall (0 : Phase 1) ρ) := by
        rw [Measure.addHaar_closedBall volume 0 hρ0, finrank_phase,
          show volume (ball (0 : Phase 1) 1) = ENNReal.ofReal B from
            (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hρ2 : ρ ^ (2 * 1) = ε ^ (2 / (m : ℝ)) / s ^ (2 / (m : ℝ)) / (4 * π ^ 2) := by
          rw [hρ, div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hx.le,
            Real.div_rpow hε.le hs0.le]
          push_cast
          ring_nf
        rw [hρ2]
        field_simp
    _ ≤ volume (effExceptionalSet (gaussWin 1) (Gauss.polyV m) ε) := measure_mono hsub

end HRT.Provider

end

end
