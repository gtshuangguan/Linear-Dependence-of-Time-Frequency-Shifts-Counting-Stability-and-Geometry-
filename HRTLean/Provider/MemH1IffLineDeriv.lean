module

public import Mathlib
public import HRTLean.Frozen.Defs.MemH1
public import HRTLean.Infra.SobolevFourier

/-!
# Provider for `HRT.memH1_iff_lineDeriv`

Forward: `MemSobolev.lineDerivOp` lowers the order by one, and order `0` means `L²`. Backward: the
Fourier transform turns `∂_j T_f = T_{g_j}` into `2πi ξ_j 𝓕f = 𝓕g_j`, so each `ξ_j 𝓕f ∈ L²`, and
`|(1+|ξ|²)^{1/2} 𝓕f|² = |𝓕f|² + ∑_j |ξ_j 𝓕f|²` is integrable.
-/

public section

noncomputable section

open MeasureTheory Filter Topology TemperedDistribution
open scoped SchwartzMap FourierTransform ContDiff LineDeriv

namespace HRT.Provider

open HRT

variable {d : ℕ}

theorem memH1_iff_lineDeriv (f : L2 d) :
    memH1 f ↔ ∀ j : Fin d, ∃ g : L2 d,
      ∂_{EuclideanSpace.single j (1 : ℝ)} (MeasureTheory.Lp.toTemperedDistribution f) =
        MeasureTheory.Lp.toTemperedDistribution g := by
  constructor
  · intro hf j
    have h := TemperedDistribution.MemSobolev.lineDerivOp hf (m := EuclideanSpace.single j (1 : ℝ))
    rw [sub_self] at h
    exact memSobolev_zero_iff.1 h
  · intro hj
    unfold memH1
    rw [memSobolev_iff_exists_smulLeftCLM_fourier, Lp.fourier_toTemperedDistribution_eq]
    set F : L2 d := 𝓕 f with hFdef
    have hcoord : ∀ j : Fin d,
        MemLp (fun ξ : Rd d => ((ξ j : ℝ) : ℂ) * (F : Rd d → ℂ) ξ) 2 volume := by
      intro j
      obtain ⟨g, hg⟩ := hj j
      have h1 := congrArg (𝓕 : 𝓢'(Rd d, ℂ) → 𝓢'(Rd d, ℂ)) hg
      rw [fourier_lineDerivOp_eq, Lp.fourier_toTemperedDistribution_eq,
        Lp.fourier_toTemperedDistribution_eq] at h1
      have hgr : (fun x : Rd d =>
          ((inner ℝ x (EuclideanSpace.single j (1 : ℝ)) : ℝ) : ℂ)).HasTemperateGrowth := by
        fun_prop
      set c : ℂ := 2 * (Real.pi : ℂ) * Complex.I with hc
      have hc0 : c ≠ 0 := by simp [hc, Real.pi_ne_zero, Complex.I_ne_zero]
      have h2 : smulLeftCLM ℂ (c • fun x : Rd d =>
          ((inner ℝ x (EuclideanSpace.single j (1 : ℝ)) : ℝ) : ℂ)) (F : 𝓢'(Rd d, ℂ)) =
          ((𝓕 g : L2 d) : 𝓢'(Rd d, ℂ)) := by
        rw [smulLeftCLM_smul hgr, ← h1]
        rfl
      have hgr' : (c • fun x : Rd d =>
          ((inner ℝ x (EuclideanSpace.single j (1 : ℝ)) : ℝ) : ℂ)).HasTemperateGrowth := by
        change (fun x : Rd d =>
          c * ((inner ℝ x (EuclideanSpace.single j (1 : ℝ)) : ℝ) : ℂ)).HasTemperateGrowth
        fun_prop
      have hae := ae_eq_of_smulLeftCLM_eq hgr' _ _ h2
      have hm := ((Lp.memLp (𝓕 g : L2 d)).ae_eq hae.symm).const_mul c⁻¹
      convert hm using 1
      funext ξ
      simp only [Pi.smul_apply, smul_eq_mul, EuclideanSpace.inner_single_right, one_mul,
        conj_trivial]
      field_simp
    have hmeasF : AEStronglyMeasurable (F : Rd d → ℂ) volume := Lp.aestronglyMeasurable F
    have hgw : (fun x : Rd d => (((1 + ‖x‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
      fun_prop
    have hw : MemLp (fun ξ : Rd d => (((1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
        (F : Rd d → ℂ) ξ) 2 volume := by
      have hmeas : AEStronglyMeasurable (fun ξ : Rd d => (((1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
          (F : Rd d → ℂ) ξ) volume :=
        hgw.1.continuous.aestronglyMeasurable.mul hmeasF
      refine (memLp_two_iff_integrable_sq_norm hmeas).2 ?_
      have hF2 := (memLp_two_iff_integrable_sq_norm hmeasF).1 (Lp.memLp F)
      have hj2 : ∀ j : Fin d, Integrable (fun ξ : Rd d =>
          ‖((ξ j : ℝ) : ℂ) * (F : Rd d → ℂ) ξ‖ ^ 2) volume := fun j =>
        (memLp_two_iff_integrable_sq_norm (hcoord j).aestronglyMeasurable).1 (hcoord j)
      refine (hF2.add (integrable_finsetSum Finset.univ fun j _ => hj2 j)).congr
        (ae_of_all _ fun ξ => ?_)
      simp only [Pi.add_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity),
        EuclideanSpace.norm_sq_eq, ← Finset.sum_mul]
      simp only [Real.norm_eq_abs, sq_abs]
      ring
    exact ⟨hw.toLp, smulLeftCLM_toTemperedDistribution hgw F hw⟩

end HRT.Provider
