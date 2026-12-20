module

public import Mathlib
public import HRTLean.Frozen.Defs.ExceptionalSet
public import HRTLean.Frozen.Defs.HermiteSpan
public import HRTLean.Frozen.Defs.NondegMatrix
public import HRTLean.Infra.GaussProp55

/-!
# Provider for `HRT.nondegMatrix_hermiteSpan_eq_zero`

`0 ∈ E(g_1, V_m)` because `g_1 = t⁰ g_1 ∈ V_m`. The derivative of `z ↦ π(z) g_1` at `0` is
`D₀ h = ∑_l 2π (a_l + i b_l) t_l g_1` (`Gauss.hasFDerivAt_tfShift_gaussWin`, Phase 3), whose values
lie in `span{t g_1} ⊆ V_m` for `m ≥ 2`. Their projections onto `V_mᗮ` vanish, so `M_0 = 0`.
-/

public section

noncomputable section

open MeasureTheory Filter Metric Topology Finset

namespace HRT.Provider

open HRT

theorem hermiteM0_xg_mem {m : ℕ} (hm : 2 ≤ m) (l : Fin 1) :
    HRT.Gauss.xg l ∈ hermiteSpan m := by
  refine Submodule.subset_span ⟨1, by omega, ?_⟩
  filter_upwards [(HRT.Gauss.memLp_xfun l).coeFn_toLp, HRT.Gauss.gaussWin_ae (d := 1)] with x h1 h2
  have hl : l = 0 := Subsingleton.elim l 0
  subst hl
  rw [pow_one, h2]
  exact h1

theorem hermiteM0_D0_mem {m : ℕ} (hm : 2 ≤ m) (h : Phase 1) :
    HRT.Gauss.D0 h ∈ hermiteSpan m := by
  rw [HRT.Gauss.D0, sum_apply]
  refine Submodule.sum_mem _ fun l _ => ?_
  rw [ContinuousLinearMap.smulRight_apply]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hermiteM0_xg_mem hm l))

/-- `M_0 = 0` for the Hermite span. -/
theorem nondegMatrix_hermiteSpan_eq_zero {m : ℕ} (hm : 2 ≤ m) :
    (0 : Phase 1) ∈ exceptionalSet (gaussWin 1) (hermiteSpan m) ∧
      DifferentiableAt ℝ (fun z : Phase 1 => tfShift (0 + z) (gaussWin 1)) 0 ∧
      nondegMatrix (gaussWin 1) (hermiteSpan m) 0 = 0 := by
  have hF : (fun z : Phase 1 => tfShift (0 + z) (gaussWin 1)) =
      fun z => tfShift z (gaussWin 1) := by
    funext z; rw [zero_add]
  have : ContinuousSMul ℝ (Phase 1) := IsBoundedSMul.continuousSMul
  have hD := HRT.Gauss.hasFDerivAt_tfShift_gaussWin (d := 1)
  refine ⟨?_, ?_, ?_⟩
  · show tfShift 0 (gaussWin 1) ∈ hermiteSpan m
    rw [tfShift_zero_apply]
    refine Submodule.subset_span ⟨0, by omega, ?_⟩
    exact Filter.Eventually.of_forall fun x => by simp
  · rw [hF]; exact hD.differentiableAt
  · have hfd : fderiv ℝ (fun z : Phase 1 => tfShift (0 + z) (gaussWin 1)) 0 = HRT.Gauss.D0 := by
      rw [hF]; exact hD.fderiv
    have hz : ∀ h, (hermiteSpan m)ᗮ.starProjection (HRT.Gauss.D0 h) = 0 := fun h =>
      Submodule.starProjection_orthogonal_apply_eq_zero (hermiteM0_D0_mem hm h)
    ext i j
    simp only [nondegMatrix, Matrix.of_apply, Matrix.zero_apply, hfd, hz, inner_zero_left,
      Complex.zero_re]

end HRT.Provider
