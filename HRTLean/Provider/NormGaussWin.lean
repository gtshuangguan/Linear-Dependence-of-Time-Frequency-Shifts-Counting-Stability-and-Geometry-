module

public import Mathlib
public import HRTLean.Frozen.Defs.GaussWin

/-!
# Provider for `HRT.norm_gaussWin`

The proof approved with the statement (Phase 3 draft), moved here verbatim.
-/

public section

noncomputable section

open MeasureTheory Filter Metric Real
open scoped ComplexOrder

namespace HRT.Provider

open HRT

variable {d : ℕ}

/-- `‖g_d‖ = 1` (l.876). Proved in this draft. -/
theorem norm_gaussWin (d : ℕ) : ‖gaussWin d‖ = 1 := by
  have hae : (gaussWin d : Rd d → ℂ) =ᵐ[volume]
      fun x => (((2 : ℝ) ^ ((d : ℝ) / 4) * Real.exp (-π * ‖x‖ ^ 2) : ℝ) : ℂ) :=
    MemLp.coeFn_toLp _
  have pt : ∀ x : Rd d, ((2 : ℝ) ^ ((d : ℝ) / 4) * Real.exp (-π * ‖x‖ ^ 2)) ^ 2 =
      (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-(2 * π) * ‖x‖ ^ 2) := by
    intro x
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((d : ℝ) / 4)), ← Real.rpow_mul (by norm_num),
      ← Real.exp_natCast_mul]
    congr 2
    · push_cast; ring
    · push_cast; ring
  have key : ∫ a, inner ℂ (gaussWin d a) (gaussWin d a) =
      ∫ a : Rd d, (((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-(2 * π) * ‖a‖ ^ 2) : ℝ) : ℂ) := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx, inner_self_eq_norm_sq_to_K, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), ← pt x]
    norm_cast
  have h2 : ‖gaussWin d‖ ^ 2 = 1 := by
    rw [@norm_sq_eq_re_inner ℂ, L2.inner_def, key, integral_complex_ofReal]
    simp only [RCLike.re_to_complex, Complex.ofReal_re]
    rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity),
      finrank_euclideanSpace_fin]
    rw [show π / (2 * π) = 2⁻¹ by field_simp, Real.inv_rpow (by norm_num),
      mul_inv_cancel₀ (by positivity)]
  have h0 : 0 ≤ ‖gaussWin d‖ := norm_nonneg _
  nlinarith [h2]

end HRT.Provider

end

end
