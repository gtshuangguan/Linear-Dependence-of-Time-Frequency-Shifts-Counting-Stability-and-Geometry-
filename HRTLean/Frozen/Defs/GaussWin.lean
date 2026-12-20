module

public import Mathlib
public import HRTLean.Frozen.Defs.L2

/-!
# The normalized Gaussian window g_d

Frozen definition anchor (see `manifest/frozen-anchors.json`). Do not edit.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Metric Real
open scoped ComplexOrder

namespace HRT

variable {d : ℕ}

/-- The normalized Gaussian window `g_d(x) = 2^{d/4} e^{-π|x|²}` of §4.1, as an element of
`L²(ℝ^d)` (`‖g_d‖ = 1`). -/
def gaussWin (d : ℕ) : L2 d :=
  MemLp.toLp (fun x : Rd d => (((2 : ℝ) ^ ((d : ℝ) / 4) * Real.exp (-π * ‖x‖ ^ 2) : ℝ) : ℂ))
    (by
      refine (memLp_two_iff_integrable_sq_norm (by fun_prop)).2 ?_
      have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Rd d)
        (b := (2 * π : ℂ)) (by simp [Real.pi_pos]) 0 0).norm.const_mul ((2 : ℝ) ^ ((d : ℝ) / 2))
      refine h.congr (ae_of_all _ fun x => ?_)
      simp only [Complex.norm_real, Real.norm_eq_abs, zero_mul, add_zero, Complex.norm_exp]
      rw [abs_of_nonneg (by positivity), mul_pow, ← Real.rpow_mul_natCast (by norm_num),
        ← Real.exp_natCast_mul]
      congr 2
      · ring
      · simp only [neg_mul, Complex.neg_re, ← Complex.ofReal_pow]
        norm_cast
        ring)

end HRT

end

end
