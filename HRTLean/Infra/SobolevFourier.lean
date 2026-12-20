module

public import Mathlib

/-!
# Sobolev functions on the Fourier side

Not a frozen anchor. Shared lemmas for the Phase 4 providers:

* `ae_eq_of_smulLeftCLM_eq`: if multiplying the tempered distribution of `u ∈ L²` by a function
  `g` of temperate growth gives the distribution of `v ∈ L²`, then `g u = v` almost everywhere.
* `smulLeftCLM_toTemperedDistribution`: conversely, if `g u ∈ L²` then the product distribution
  is the distribution of `g u`.
* `memLp_norm_mul_fourier`: `f ∈ H¹` implies `|ξ| 𝓕f(ξ) ∈ L²`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology TemperedDistribution
open scoped SchwartzMap FourierTransform ContDiff

namespace HRT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem ae_eq_of_smulLeftCLM_eq {g : E → ℂ} (hg : g.HasTemperateGrowth)
    (u v : Lp ℂ 2 (volume : Measure E))
    (h : smulLeftCLM ℂ g (u : 𝓢'(E, ℂ)) = (v : 𝓢'(E, ℂ))) :
    (fun x => g x * u x) =ᵐ[volume] v := by
  apply ae_eq_of_integral_contDiff_smul_eq
  · rw [locallyIntegrable_iff]
    intro K hK
    exact IntegrableOn.continuousOn_mul hg.1.continuous.continuousOn
      (((Lp.memLp u).locallyIntegrable (by norm_num)).integrableOn_isCompact hK) hK
  · exact (Lp.memLp v).locallyIntegrable (by norm_num)
  · intro φ hφ hφc
    have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hφc.comp_left rfl
    have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ φ) := by fun_prop
    have := congrArg (fun T : 𝓢'(E, ℂ) => T (hg₁.toSchwartzMap hg₂)) h
    simp only [smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply,
      SchwartzMap.smulLeftCLM_apply_apply hg, HasCompactSupport.toSchwartzMap_toFun] at this
    convert this using 2 with x x
    · simp [Complex.real_smul]; ext x; ring
    · simp [Complex.real_smul]

theorem smulLeftCLM_toTemperedDistribution {g : E → ℂ} (hg : g.HasTemperateGrowth)
    (u : Lp ℂ 2 (volume : Measure E)) (hw : MemLp (fun x => g x * u x) 2 volume) :
    smulLeftCLM ℂ g (u : 𝓢'(E, ℂ)) = (hw.toLp : 𝓢'(E, ℂ)) := by
  ext φ
  rw [smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [hw.coeFn_toLp] with x hx
  rw [SchwartzMap.smulLeftCLM_apply_apply hg, hx, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

theorem memLp_norm_mul_fourier (f : Lp ℂ 2 (volume : Measure E))
    (hf : MemSobolev 1 2 (f : 𝓢'(E, ℂ))) :
    MemLp (fun ξ => (‖ξ‖ : ℂ) * ((𝓕 f : Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ) 2 volume := by
  obtain ⟨f', hf'⟩ := memSobolev_iff_exists_smulLeftCLM_fourier.1 hf
  rw [Lp.fourier_toTemperedDistribution_eq] at hf'
  have hg : (fun x : E => (((1 + ‖x‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
    fun_prop
  have hae := ae_eq_of_smulLeftCLM_eq hg _ _ hf'
  have hm : MemLp (fun x : E => (((1 + ‖x‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
      ((𝓕 f : Lp ℂ 2 (volume : Measure E)) : E → ℂ) x) 2 volume :=
    (Lp.memLp f').ae_eq hae.symm
  refine hm.mono ?_ (ae_of_all _ fun ξ => ?_)
  · exact (Complex.continuous_ofReal.comp continuous_norm).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable _)
  · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_norm]
    gcongr
    rw [abs_of_nonneg (by positivity), ← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by linarith)

end HRT
