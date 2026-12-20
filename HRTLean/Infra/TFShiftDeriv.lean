module

public import Mathlib
public import HRTLean.Frozen.Defs.MemH1
public import HRTLean.Infra.Character
public import HRTLean.Infra.ExcDist
public import HRTLean.Infra.GaussProp55
public import HRTLean.Infra.GaussSharp
public import HRTLean.Infra.Moyal
public import HRTLean.Infra.SobolevFourier
public import HRTLean.Infra.TFShift

/-!
# Differentiability of `z ↦ π(z) f`

Not a frozen anchor. Route PR-19 (1): the modulation part `M_b g = g + 2πi(b·x) g + o(|b|)` by
dominated convergence with an explicit remainder bound (`hasFDerivAt_modulation`, assuming
`|x| g ∈ L²`); the translation part through the Fourier transform, `𝓕(T_a g) = M_{-a} 𝓕 g`
(`fourier_translation`), so the modulation result applies on the Fourier side
(`hasFDerivAt_translation`, assuming `|ξ| 𝓕g ∈ L²`, which `H¹` gives); then `z ↦ π(z) f` is
differentiable at `0` (`hasFDerivAt_tfShift`) and at every `w`
(`differentiableAt_tfShift_add`, `differentiableAt_tfShift_add_of_memSobolev`).
-/

@[expose] public section

noncomputable section

open HRT.ExcDist

open MeasureTheory Filter Topology Real Asymptotics

namespace HRT.Shape

variable {d : ℕ}

/-! Instance caches (elaboration only): without them each `ContinuousSMul ℝ (Rd d)` search in
this file takes about 0.9 s and each `ContinuousSMul _ (L2 d)` search about 0.4 s. -/

instance continuousSMul_real_rd : ContinuousSMul ℝ (Rd d) := inferInstance

instance continuousSMul_real_l2 : ContinuousSMul ℝ (L2 d) := inferInstance

instance continuousSMul_complex_l2 : ContinuousSMul ℂ (L2 d) := inferInstance

/-- The remainder multiplier `e^{2πi⟨b,t⟩} - 1 - 2πi⟨b,t⟩`. -/
def remM (b t : Rd d) : ℂ :=
  character b t - 1 - 2 * π * Complex.I * ((inner ℝ b t : ℝ) : ℂ)

theorem character_eq (b t : Rd d) :
    character b t = Complex.exp (Complex.I * ((2 * π * inner ℝ b t : ℝ) : ℂ)) := by
  unfold character; congr 1; push_cast; ring

theorem norm_remM_le_lin (b t : Rd d) : ‖remM b t‖ ≤ 4 * π * (‖b‖ * ‖t‖) := by
  have hθ : |2 * π * inner ℝ b t| ≤ 2 * π * (‖b‖ * ‖t‖) := by
    rw [abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm b t) (by positivity)
  have h1 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * π * inner ℝ b t)
  rw [Real.norm_eq_abs] at h1
  have h2 : ‖2 * π * Complex.I * ((inner ℝ b t : ℝ) : ℂ)‖ = |2 * π * inner ℝ b t| := by
    rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : (0:ℝ) < 2 * π)]
    simp [abs_of_pos Real.pi_pos]
  calc ‖remM b t‖ ≤ ‖character b t - 1‖ + ‖2 * π * Complex.I * ((inner ℝ b t : ℝ) : ℂ)‖ :=
        norm_sub_le _ _
    _ ≤ |2 * π * inner ℝ b t| + |2 * π * inner ℝ b t| := by
        rw [character_eq, h2]; gcongr
    _ ≤ 4 * π * (‖b‖ * ‖t‖) := by linarith

theorem norm_remM_le_sq (b t : Rd d) (h : 2 * π * (‖b‖ * ‖t‖) ≤ 1) :
    ‖remM b t‖ ≤ (2 * π * (‖b‖ * ‖t‖)) ^ 2 := by
  have hθ : ‖(Complex.I * ((2 * π * inner ℝ b t : ℝ) : ℂ))‖ ≤ 2 * π * (‖b‖ * ‖t‖) := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm b t) (by positivity)
  have := Complex.norm_exp_sub_one_sub_id_le (hθ.trans h)
  have heq : remM b t = Complex.exp (Complex.I * ((2 * π * inner ℝ b t : ℝ) : ℂ)) - 1 -
      Complex.I * ((2 * π * inner ℝ b t : ℝ) : ℂ) := by
    rw [remM, character_eq]; push_cast; ring
  rw [heq]
  exact this.trans (pow_le_pow_left₀ (norm_nonneg _) hθ 2)

/-- `m(b,t) = min(64π⁴‖b‖²‖t‖⁴, 16π²‖t‖²)`. -/
def mB (b t : Rd d) : ℝ := min (64 * π ^ 4 * ‖b‖ ^ 2 * ‖t‖ ^ 4) (16 * π ^ 2 * ‖t‖ ^ 2)

theorem norm_remM_sq_le (b t : Rd d) : ‖remM b t‖ ^ 2 ≤ ‖b‖ ^ 2 * mB b t := by
  have hlin := norm_remM_le_lin b t
  have hlin2 : ‖remM b t‖ ^ 2 ≤ ‖b‖ ^ 2 * (16 * π ^ 2 * ‖t‖ ^ 2) := by
    calc ‖remM b t‖ ^ 2 ≤ (4 * π * (‖b‖ * ‖t‖)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hlin 2
      _ = _ := by ring
  unfold mB
  rw [mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ?_ hlin2
  by_cases h : 2 * π * (‖b‖ * ‖t‖) ≤ 1
  · have hs := norm_remM_le_sq b t h
    calc ‖remM b t‖ ^ 2 ≤ ((2 * π * (‖b‖ * ‖t‖)) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hs 2
      _ ≤ ‖b‖ ^ 2 * (64 * π ^ 4 * ‖b‖ ^ 2 * ‖t‖ ^ 4) := by
          have : (0:ℝ) ≤ ‖b‖ ^ 4 * ‖t‖ ^ 4 * π ^ 4 := by positivity
          nlinarith
  · push Not at h
    have hθ : 0 ≤ 2 * π * (‖b‖ * ‖t‖) := by positivity
    calc ‖remM b t‖ ^ 2 ≤ (4 * π * (‖b‖ * ‖t‖)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hlin 2
      _ = 4 * (2 * π * (‖b‖ * ‖t‖)) ^ 2 := by ring
      _ ≤ 4 * (2 * π * (‖b‖ * ‖t‖)) ^ 4 := by
          have h1 : 1 ≤ (2 * π * (‖b‖ * ‖t‖)) ^ 2 := by nlinarith
          nlinarith
      _ = ‖b‖ ^ 2 * (64 * π ^ 4 * ‖b‖ ^ 2 * ‖t‖ ^ 4) := by ring

theorem memLp_coord_mul {g : Rd d → ℂ} (hg : AEStronglyMeasurable g volume)
    (hx : MemLp (fun t : Rd d => (‖t‖ : ℂ) * g t) 2 volume) (j : Fin d) :
    MemLp (fun t : Rd d => ((t j : ℝ) : ℂ) * g t) 2 volume := by
  refine hx.mono ((Complex.continuous_ofReal.comp
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).aestronglyMeasurable.mul hg)
    (ae_of_all _ fun t => ?_)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_norm]
  gcongr
  have := PiLp.norm_apply_le t j
  rwa [Real.norm_eq_abs] at this

section Deriv

variable (g : L2 d) (hx : MemLp (fun t : Rd d => (‖t‖ : ℂ) * (g : Rd d → ℂ) t) 2 volume)

/-- `x_j g`. -/
def xgen (j : Fin d) : L2 d :=
  (memLp_coord_mul (Lp.aestronglyMeasurable g) hx j).toLp

/-- `b ↦ 2πi⟨b,x⟩ g`. -/
def Dmod : Rd d →L[ℝ] L2 d :=
  ∑ j, (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) j)).smulRight
    ((2 * π * Complex.I) • xgen g hx j)

theorem coeFn_Dmod (b : Rd d) :
    ((Dmod g hx b : L2 d) : Rd d → ℂ) =ᵐ[volume] fun t =>
      2 * π * Complex.I * ((inner ℝ b t : ℝ) : ℂ) * g t := by
  have hD : Dmod g hx b = ∑ j, ((2 * π * Complex.I) * (b j : ℂ)) • xgen g hx j := by
    rw [Dmod, sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ContinuousLinearMap.smulRight_apply, smul_smul]
    simp [mul_comm]
  rw [hD]
  filter_upwards [Gauss.coeFn_finset_sum (d := d) Finset.univ
      (fun j => ((2 * π * Complex.I) * (b j : ℂ)) • xgen g hx j),
    ae_all_iff.2 (fun j : Fin d => Lp.coeFn_smul ((2 * π * Complex.I) * (b j : ℂ)) (xgen g hx j)),
    ae_all_iff.2 (fun j : Fin d => MemLp.coeFn_toLp
      (memLp_coord_mul (Lp.aestronglyMeasurable g) hx j))] with t h1 h2 h3
  rw [h1]
  have hin : ((inner ℝ b t : ℝ) : ℂ) = ∑ j, (b j : ℂ) * ((t j : ℝ) : ℂ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  rw [hin, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h2 j, Pi.smul_apply, smul_eq_mul, show xgen g hx j =
    (memLp_coord_mul (Lp.aestronglyMeasurable g) hx j).toLp from rfl, h3 j]
  ring

theorem continuous_mB (h : Rd d) : Continuous (mB h) := by
  unfold mB; fun_prop

include hx in
theorem integrable_mB (h : Rd d) :
    Integrable (fun t => mB h t * ‖(g : Rd d → ℂ) t‖ ^ 2) volume := by
  have hint : Integrable (fun t : Rd d => ‖t‖ ^ 2 * ‖(g : Rd d → ℂ) t‖ ^ 2) volume := by
    have := (memLp_two_iff_integrable_sq_norm hx.aestronglyMeasurable).1 hx
    refine this.congr (ae_of_all _ fun t => ?_)
    simp [mul_pow]
  refine (hint.const_mul (16 * π ^ 2)).mono'
    ((continuous_mB h).aestronglyMeasurable.mul ((Lp.aestronglyMeasurable g).norm.pow 2))
    (ae_of_all _ fun t => ?_)
  have hm : mB h t ≤ 16 * π ^ 2 * ‖t‖ ^ 2 := min_le_right _ _
  have hm0 : 0 ≤ mB h t := le_min (by positivity) (by positivity)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have := mul_le_mul_of_nonneg_right hm (by positivity : (0:ℝ) ≤ ‖(g : Rd d → ℂ) t‖ ^ 2)
  linarith

theorem modulation_zero_apply : modulation (0 : Rd d) g = g := by
  apply Lp.ext
  filter_upwards [modulation_apply_ae 0 g] with t ht
  rw [ht]; simp [character]

theorem norm_rem_sq_le (h : Rd d) :
    ‖modulation h g - g - Dmod g hx h‖ ^ 2 ≤ ‖h‖ ^ 2 * ∫ t, mB h t * ‖(g : Rd d → ℂ) t‖ ^ 2 := by
  have hae : ((modulation h g - g - Dmod g hx h : L2 d) : Rd d → ℂ) =ᵐ[volume]
      fun t => remM h t * g t := by
    filter_upwards [Lp.coeFn_sub (modulation h g - g) (Dmod g hx h),
      Lp.coeFn_sub (modulation h g) g, modulation_apply_ae h g, coeFn_Dmod g hx h]
      with t h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, h4, remM]; ring
  have hint : Integrable (fun t : Rd d => ‖t‖ ^ 2 * ‖(g : Rd d → ℂ) t‖ ^ 2) volume := by
    have := (memLp_two_iff_integrable_sq_norm hx.aestronglyMeasurable).1 hx
    refine this.congr (ae_of_all _ fun t => ?_)
    simp [mul_pow]
  rw [Gauss.norm_sq_eq_integral, ← integral_const_mul]
  calc ∫ t, ‖((modulation h g - g - Dmod g hx h : L2 d) : Rd d → ℂ) t‖ ^ 2
      = ∫ t, ‖remM h t‖ ^ 2 * ‖(g : Rd d → ℂ) t‖ ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [hae] with t ht
        rw [ht, norm_mul, mul_pow]
    _ ≤ ∫ t, ‖h‖ ^ 2 * (mB h t * ‖(g : Rd d → ℂ) t‖ ^ 2) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun t => by positivity)
          ((integrable_mB g hx h).const_mul _) (ae_of_all _ fun t => ?_)
        · have := norm_remM_sq_le h t
          calc ‖remM h t‖ ^ 2 * ‖(g : Rd d → ℂ) t‖ ^ 2
              ≤ (‖h‖ ^ 2 * mB h t) * ‖(g : Rd d → ℂ) t‖ ^ 2 := by gcongr
            _ = _ := by ring

include hx in
theorem tendsto_integral_mB :
    Tendsto (fun h : Rd d => ∫ t, mB h t * ‖(g : Rd d → ℂ) t‖ ^ 2) (𝓝 0) (𝓝 0) := by
  have hint : Integrable (fun t : Rd d => 16 * π ^ 2 * (‖t‖ ^ 2 * ‖(g : Rd d → ℂ) t‖ ^ 2))
      volume := by
    have := (memLp_two_iff_integrable_sq_norm hx.aestronglyMeasurable).1 hx
    refine (this.const_mul (16 * π ^ 2)).congr (ae_of_all _ fun t => ?_)
    simp [mul_pow]
  have h0 : (∫ t, mB (0 : Rd d) t * ‖(g : Rd d → ℂ) t‖ ^ 2) = 0 := by
    have : ∀ t : Rd d, mB 0 t = 0 := fun t => by
      simp only [mB, norm_zero]
      rw [show (64 : ℝ) * π ^ 4 * 0 ^ 2 * ‖t‖ ^ 4 = 0 by ring]
      exact min_eq_left (by positivity)
    simp [this]
  rw [← h0]
  refine continuousAt_of_dominated ?_ ?_ hint ?_
  · exact Eventually.of_forall fun h => (integrable_mB g hx h).aestronglyMeasurable
  · refine Eventually.of_forall fun h => ae_of_all _ fun t => ?_
    have hm : mB h t ≤ 16 * π ^ 2 * ‖t‖ ^ 2 := min_le_right _ _
    have hm0 : 0 ≤ mB h t := le_min (by positivity) (by positivity)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have := mul_le_mul_of_nonneg_right hm (by positivity : (0:ℝ) ≤ ‖(g : Rd d → ℂ) t‖ ^ 2)
    linarith
  · refine ae_of_all _ fun t => ?_
    have : Continuous fun h : Rd d => mB h t := by unfold mB; fun_prop
    exact (this.mul continuous_const).continuousAt

theorem hasFDerivAt_modulation :
    HasFDerivAt (fun b : Rd d => modulation b g) (Dmod g hx) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add, modulation_zero_apply]
  refine Asymptotics.IsLittleO.of_bound fun c hc => ?_
  filter_upwards [(tendsto_integral_mB g hx).eventually (gt_mem_nhds (by positivity : 0 < c ^ 2))]
    with h hh
  have h1 := norm_rem_sq_le g hx h
  have h2 : ‖modulation h g - g - Dmod g hx h‖ ^ 2 ≤ (c * ‖h‖) ^ 2 := by
    calc _ ≤ ‖h‖ ^ 2 * ∫ t, mB h t * ‖(g : Rd d → ℂ) t‖ ^ 2 ∂volume := h1
      _ ≤ ‖h‖ ^ 2 * c ^ 2 := by gcongr
      _ = (c * ‖h‖) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2

end Deriv

end HRT.Shape

open MeasureTheory Filter Topology Real
open scoped FourierTransform SchwartzMap

namespace HRT.Shape

variable {d : ℕ}

theorem fourier_comp_sub (h : Rd d → ℂ) (a ξ : Rd d) :
    𝓕 (fun t => h (t - a)) ξ = character (-a) ξ * 𝓕 h ξ := by
  have := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
    (innerₗ (Rd d)) h (-a)) ξ
  simp only [Function.comp_def, ← sub_eq_add_neg] at this
  change VectorFourier.fourierIntegral 𝐞 volume (innerₗ (Rd d)) (fun x => h (x - a)) ξ =
    character (-a) ξ * VectorFourier.fourierIntegral 𝐞 volume (innerₗ (Rd d)) h ξ
  rw [this, Circle.smul_def, smul_eq_mul]
  congr 1
  simp only [innerₗ_apply_apply, Real.fourierChar_apply, character]
  congr 1
  push_cast; ring

theorem fourier_translation (a : Rd d) (g : L2 d) :
    𝓕 (translation a g) = modulation (-a) (𝓕 g) := by
  refine DenseRange.induction_on (p := fun g : L2 d => 𝓕 (translation a g) = modulation (-a) (𝓕 g))
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) g ?_ ?_
  · exact isClosed_eq
      ((FourierTransform.fourierCLM ℂ (L2 d)).continuous.comp (translation a).continuous)
      ((modulation (-a)).continuous.comp (FourierTransform.fourierCLM ℂ (L2 d)).continuous)
  · intro φ
    set φ' : Rd d → ℂ := ⇑φ
    have hφ1 : Integrable φ' := φ.integrable
    have hφ2 : MemLp φ' 2 := φ.memLp 2 (by norm_num)
    have hψ1 : Integrable (fun t => φ' (t - a)) := hφ1.comp_sub_right a
    have hψ2 : MemLp (fun t => φ' (t - a)) 2 :=
      hφ2.comp_measurePreserving (measurePreserving_sub_right volume a)
    have hT : translation a (φ.toLp 2 volume) = hψ2.toLp _ := by
      apply Lp.ext
      filter_upwards [Moyal.translation_apply_ae a (φ.toLp 2 volume),
        hψ2.coeFn_toLp, (φ.coeFn_toLp (p := 2) (by norm_num) volume).comp_tendsto
          (measurePreserving_sub_right volume a).quasiMeasurePreserving.tendsto_ae]
        with t h1 h2 h3
      rw [h1, h2]
      exact h3
    have hS : φ.toLp 2 volume = hφ2.toLp _ := by
      apply Lp.ext
      filter_upwards [φ.coeFn_toLp (p := 2) (by norm_num) volume, hφ2.coeFn_toLp] with t h1 h2
      rw [h1, h2]
    simp only [SchwartzMap.toLpCLM_apply]
    rw [hT, hS]
    apply Lp.ext
    filter_upwards [Moyal.fourier_toLp_ae hψ1 hψ2, modulation_apply_ae (-a) (𝓕 (hφ2.toLp φ')),
      Moyal.fourier_toLp_ae hφ1 hφ2] with ξ h1 h2 h3
    rw [h1, h2, h3, fourier_comp_sub]

end HRT.Shape

namespace HRT.Shape

variable {d : ℕ}
open scoped FourierTransform

section Trans

variable (g : L2 d)
  (hξ : MemLp (fun ξ : Rd d => (‖ξ‖ : ℂ) * ((𝓕 g : L2 d) : Rd d → ℂ) ξ) 2 volume)

/-- Derivative of `a ↦ T_a g` at `0`. -/
def Dtr : Rd d →L[ℝ] L2 d :=
  ((FourierTransform.fourierInvCLM ℂ (L2 d)).restrictScalars ℝ).comp
    ((Dmod (𝓕 g) hξ).comp (-ContinuousLinearMap.id ℝ (Rd d)))

theorem translation_eq_fourierInv (a : Rd d) :
    translation a g = 𝓕⁻ (modulation (-a) (𝓕 g)) := by
  rw [← fourier_translation, FourierTransform.fourierInv_fourier_eq]

theorem hasFDerivAt_translation :
    HasFDerivAt (fun a : Rd d => translation a g) (Dtr g hξ) 0 := by
  have h1 : HasFDerivAt (fun a : Rd d => -a) (-ContinuousLinearMap.id ℝ (Rd d)) 0 :=
    (hasFDerivAt_id 0).neg
  have h3 : HasFDerivAt (fun b => modulation b (𝓕 g)) (Dmod (𝓕 g) hξ) (-(0 : Rd d)) := by
    simpa using hasFDerivAt_modulation (𝓕 g) hξ
  have h4 := h3.comp (0 : Rd d) h1
  have h5 := ((FourierTransform.fourierInvCLM ℂ (L2 d)).restrictScalars ℝ).hasFDerivAt.comp
    (0 : Rd d) h4
  refine h5.congr_of_eventuallyEq (Eventually.of_forall fun a => ?_)
  simp [translation_eq_fourierInv]

end Trans

end HRT.Shape

namespace HRT.Shape

variable {d : ℕ}
open scoped FourierTransform

section Joint

variable (f : L2 d) (hx : MemLp (fun t : Rd d => (‖t‖ : ℂ) * (f : Rd d → ℂ) t) 2 volume)
  (hξ : MemLp (fun ξ : Rd d => (‖ξ‖ : ℂ) * ((𝓕 f : L2 d) : Rd d → ℂ) ξ) 2 volume)

/-- Derivative of `z ↦ π(z) f` at `0`. -/
def Dts : Phase d →L[ℝ] L2 d := (Dtr f hξ).comp phaseFst + (Dmod f hx).comp phaseSnd

theorem norm_modulation_sub_le (b : Rd d) (L : Rd d →L[ℝ] L2 d) (a : Rd d) :
    ‖modulation b (L a) - L a‖ ≤
      ‖a‖ * ∑ j, ‖modulation b (L (EuclideanSpace.single j 1)) -
        L (EuclideanSpace.single j 1)‖ := by
  have ha : a = ∑ j, a j • EuclideanSpace.single j (1 : ℝ) := by
    ext i; simp [Pi.single_apply]
  have hL : L a = ∑ j, (a j : ℂ) • L (EuclideanSpace.single j 1) := by
    conv_lhs => rw [ha]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]; rfl
  rw [hL, map_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [map_smul, ← smul_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  gcongr
  have := PiLp.norm_apply_le a j
  rwa [Real.norm_eq_abs] at this

theorem translation_zero_apply' (g : L2 d) : translation (0 : Rd d) g = g := by
  apply Lp.ext
  filter_upwards [Moyal.translation_apply_ae 0 g] with t ht
  rw [ht, sub_zero]

theorem hasFDerivAt_tfShift :
    HasFDerivAt (fun z : Phase d => tfShift z f) (Dts f hx hξ) 0 := by
  have : ContinuousSMul ℝ (Phase d) := IsBoundedSMul.continuousSMul
  have hT0 : HasFDerivAt (fun z : Phase d => translation (phaseFst z) f)
      ((Dtr f hξ).comp phaseFst) 0 :=
    HasFDerivAt.comp (g := fun a : Rd d => translation a f) (0 : Phase d)
      (by rw [map_zero]; exact hasFDerivAt_translation f hξ) phaseFst.hasFDerivAt
  have hM0 : HasFDerivAt (fun z : Phase d => modulation (phaseSnd z) f)
      ((Dmod f hx).comp phaseSnd) 0 :=
    HasFDerivAt.comp (g := fun b : Rd d => modulation b f) (0 : Phase d)
      (by rw [map_zero]; exact hasFDerivAt_modulation f hx) phaseSnd.hasFDerivAt
  have hT := hasFDerivAt_iff_isLittleO_nhds_zero.1 hT0
  have hM := hasFDerivAt_iff_isLittleO_nhds_zero.1 hM0
  simp only [zero_add, map_zero, ContinuousLinearMap.comp_apply] at hT hM
  rw [translation_zero_apply'] at hT
  rw [modulation_zero_apply] at hM
  have hcont : Tendsto (fun z : Phase d => ∑ j, ‖modulation (phaseSnd z)
      (Dtr f hξ (EuclideanSpace.single j 1)) - Dtr f hξ (EuclideanSpace.single j 1)‖)
      (𝓝 0) (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ j : Fin d, ‖modulation (phaseSnd (0 : Phase d))
        (Dtr f hξ (EuclideanSpace.single j 1)) - Dtr f hξ (EuclideanSpace.single j 1)‖ := by
      simp [modulation_zero_apply]
    rw [h0]
    refine Continuous.tendsto ?_ _
    refine continuous_finsetSum _ fun j _ => ?_
    exact (((continuous_modulation_apply _).comp phaseSnd.continuous).sub continuous_const).norm
  have hmid : (fun z : Phase d => modulation (phaseSnd z) (Dtr f hξ (phaseFst z)) -
      Dtr f hξ (phaseFst z)) =o[𝓝 0] fun z => z := by
    refine Asymptotics.IsLittleO.of_bound fun c hc => ?_
    filter_upwards [hcont.eventually (ge_mem_nhds hc)] with z hz
    refine (norm_modulation_sub_le _ _ _).trans ?_
    calc ‖phaseFst z‖ * _ ≤ ‖z‖ * c :=
          mul_le_mul (norm_fst_le z) hz (Finset.sum_nonneg fun _ _ => norm_nonneg _)
            (norm_nonneg _)
      _ = c * ‖z‖ := mul_comm _ _
  have hfirst : (fun z : Phase d => modulation (phaseSnd z)
      (translation (phaseFst z) f - f - Dtr f hξ (phaseFst z))) =o[𝓝 0] fun z => z := by
    refine Asymptotics.isLittleO_norm_left.1 ?_
    refine (Asymptotics.isLittleO_norm_left.2 hT).congr_left fun z => ?_
    exact (LinearIsometry.norm_map _ _).symm
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine ((hfirst.add hmid).add hM).congr_left fun z => ?_
  have e1 : tfShift (0 + z) f = modulation (phaseSnd z) (translation (phaseFst z) f) := by
    rw [zero_add]; rfl
  have e2 : Dts f hx hξ z = Dtr f hξ (phaseFst z) + Dmod f hx (phaseSnd z) := rfl
  rw [e1, e2, tfShift_zero_apply, map_sub, map_sub]
  abel

include hx hξ in
theorem differentiableAt_tfShift_add (w : Phase d) :
    DifferentiableAt ℝ (fun z : Phase d => tfShift (w + z) f) 0 := by
  have h0 := (hasFDerivAt_tfShift f hx hξ).differentiableAt
  have heq : (fun z : Phase d => tfShift (w + z) f) = fun z =>
      Complex.exp (2 * π * Complex.I * ((inner ℝ (WithLp.ofLp z).2 (WithLp.ofLp w).1 : ℝ) : ℂ)) •
        tfShift w (tfShift z f) := by
    funext z; exact Gauss.tfShift_add_eq w z _
  rw [heq]
  have hc : DifferentiableAt ℝ (fun z : Phase d => Complex.exp (2 * π * Complex.I *
      ((inner ℝ (WithLp.ofLp z).2 (WithLp.ofLp w).1 : ℝ) : ℂ))) 0 := by
    have hl : DifferentiableAt ℝ (fun z : Phase d =>
        ((inner ℝ (WithLp.ofLp z).2 (WithLp.ofLp w).1 : ℝ) : ℂ)) 0 := by
      have : (fun z : Phase d => ((inner ℝ (WithLp.ofLp z).2 (WithLp.ofLp w).1 : ℝ) : ℂ)) =
          fun z => Complex.ofRealCLM (((innerSL ℝ (WithLp.ofLp w).1).comp phaseSnd) z) := by
        funext z
        simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, phaseSnd_apply,
          Complex.ofRealCLM_apply]
        rw [real_inner_comm]
      rw [this]
      exact (Complex.ofRealCLM.comp ((innerSL ℝ _).comp phaseSnd)).differentiableAt
    exact (hl.const_mul _).cexp
  have : ContinuousSMul ℝ (Phase d) := IsBoundedSMul.continuousSMul
  have hf : DifferentiableAt ℝ (fun z : Phase d => tfShift w (tfShift z f)) 0 :=
    ((tfShift w).toContinuousLinearMap.restrictScalars ℝ).differentiableAt.comp (0 : Phase d) h0
  exact hc.smul hf

end Joint

/-- `H¹` (Mathlib's Sobolev class) gives the Fourier-side moment hypothesis. -/
theorem memLp_norm_mul_fourier_of_memSobolev {d : ℕ} (f : L2 d)
    (hf : TemperedDistribution.MemSobolev 1 2 (MeasureTheory.Lp.toTemperedDistribution f)) :
    MemLp (fun ξ : Rd d => (‖ξ‖ : ℂ) * ((𝓕 f : L2 d) : Rd d → ℂ) ξ) 2 volume :=
  HRT.memLp_norm_mul_fourier f hf

/-- Under `H¹` and `|x| f ∈ L²`, `z ↦ π(w + z) f` is differentiable at `0`. -/
theorem differentiableAt_tfShift_add_of_memSobolev {d : ℕ} (f : L2 d)
    (hf : TemperedDistribution.MemSobolev 1 2 (MeasureTheory.Lp.toTemperedDistribution f))
    (hx : MemLp (fun t : Rd d => (‖t‖ : ℂ) * (f : Rd d → ℂ) t) 2 volume) (w : Phase d) :
    DifferentiableAt ℝ (fun z : Phase d => tfShift (w + z) f) 0 :=
  differentiableAt_tfShift_add f hx (memLp_norm_mul_fourier_of_memSobolev f hf) w

end HRT.Shape

end

end
