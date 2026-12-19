module

public import Mathlib
public import HRTLean.Frozen.Defs.GramBeta

/-!
# Elementary facts about the constant `β` of (eq:beta)

Not a frozen anchor. Used by the providers of Theorem 3.3 and Corollary 4.9.
-/

public section

noncomputable section

namespace HRT

variable {d : ℕ}

/-- `β > 0`. -/
theorem gramBeta_pos {N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) {r κ δ : ℝ} (hκ0 : 0 < κ) (hr : 0 < r)
    (hδ : 0 < δ) : 0 < gramBeta d N r κ δ := by
  unfold gramBeta
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : 0 < Real.sqrt (2 * d) := Real.sqrt_pos.mpr (by positivity)
  have h1 : 0 < 1 + d * N / (2 * r * δ) := by positivity
  have h2 : 0 < 2 * r / (Real.sqrt (2 * d) * ((N : ℝ) + 1) ^ 2) := by positivity
  have h3 := zpow_pos h1 (-(2 * ((N : ℤ) - 1)))
  positivity

/-- `β = κ² C(2d, r/√(2d))`, with `C(n, s)` the constant of `HRT.ExpSum.expSum_lower_bound`. -/
theorem gramBeta_eq {N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) {r κ δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    gramBeta d N r κ δ = κ ^ 2 * (1 / N * (2 * (r / Real.sqrt ((d + d : ℕ) : ℝ)) /
      ((N : ℝ) + 1) ^ 2) ^ (d + d) / (1 + Real.sqrt ((d + d : ℕ) : ℝ) * N /
        (4 * (r / Real.sqrt ((d + d : ℕ) : ℝ))) / δ) ^ (2 * (N - 1))) := by
  unfold gramBeta
  have h2d : ((d + d : ℕ) : ℝ) = 2 * d := by push_cast; ring
  rw [h2d]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hq0 : 0 < Real.sqrt (2 * d) := Real.sqrt_pos.2 (by positivity)
  have e1 : 2 * (r / Real.sqrt (2 * d)) / ((N : ℝ) + 1) ^ 2 =
      2 * r / (Real.sqrt (2 * d) * ((N : ℝ) + 1) ^ 2) := by
    field_simp
  have e2 : Real.sqrt (2 * d) * N / (4 * (r / Real.sqrt (2 * d))) / δ =
      d * N / (2 * r * δ) := by
    field_simp
    rw [Real.sq_sqrt (by positivity)]
    ring
  have e3 : (1 + d * N / (2 * r * δ) : ℝ) ^ (-(2 * ((N : ℤ) - 1))) =
      1 / (1 + d * N / (2 * r * δ)) ^ (2 * (N - 1)) := by
    rw [zpow_neg, show (2 * ((N : ℤ) - 1)) = ((2 * (N - 1) : ℕ) : ℤ) by
      push_cast [Nat.cast_sub hN]; ring, zpow_natCast, one_div]
  rw [e1, e2, e3, show d + d = 2 * d by ring]
  ring

end HRT

end

end
