module

public import Mathlib

/-!
# Analytic parametric exponential integrals

Not a frozen anchor. Shared lemma for the Phase 4 providers (routes PR-20, PR-21):

* `analyticOnNhd_integral_mul_exp`: if `F` is measurable, `L : X → (E →L[ℝ] ℂ)` is continuous and
  `‖F x‖ e^{R ‖L x‖}` is integrable for every `R`, then `z ↦ ∫ F x e^{L x z} dμ` is real analytic
  on `E`. The proof sums the exponential power series term by term (`expIntSeries`), with infinite
  radius of convergence.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped Nat

namespace HRT.ExpInt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] {μ : Measure X}

/-- `(z₁,…,zₙ) ↦ ∏ ℓ zᵢ`. -/
def mono (ℓ : E →L[ℝ] ℂ) (n : ℕ) : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebraFin ℝ n ℂ).compContinuousLinearMap (fun _ => ℓ)

theorem mono_apply (ℓ : E →L[ℝ] ℂ) (n : ℕ) (z : E) : mono ℓ n (fun _ => z) = (ℓ z) ^ n := by
  simp [mono]

theorem norm_mono_le (ℓ : E →L[ℝ] ℂ) (n : ℕ) : ‖mono ℓ n‖ ≤ ‖ℓ‖ ^ n := by
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [ContinuousMultilinearMap.norm_mkPiAlgebraFin, one_mul, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

theorem continuous_mono (n : ℕ) : Continuous (fun ℓ : E →L[ℝ] ℂ => mono ℓ n) := by
  have h : (fun ℓ : E →L[ℝ] ℂ => mono ℓ n) = fun ℓ =>
      ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
        (fun _ : Fin n => E) (fun _ => ℂ) ℂ (fun _ => ℓ)
        (ContinuousMultilinearMap.mkPiAlgebraFin ℝ n ℂ) := by
    ext ℓ v; simp [mono]
  rw [h]
  exact ((ContinuousMultilinearMap.coe_continuous _).comp
    (continuous_pi fun _ => continuous_id)).clm_apply continuous_const

/-- The power series of `z ↦ ∫ F x * exp (L x z) dμ` at `0`. -/
def expIntSeries (F : X → ℂ) (L : X → E →L[ℝ] ℂ) (μ : Measure X) :
    FormalMultilinearSeries ℝ E ℂ :=
  fun n => ((n ! : ℝ)⁻¹) • ∫ x, F x • mono (L x) n ∂μ

variable {F : X → ℂ} {L : X → E →L[ℝ] ℂ}

theorem integrable_term (hF : AEStronglyMeasurable F μ) (hL : Continuous L)
    (hint : ∀ R : ℝ, Integrable (fun x => ‖F x‖ * Real.exp (R * ‖L x‖)) μ) (n : ℕ) :
    Integrable (fun x => F x • mono (L x) n) μ := by
  refine Integrable.mono' ((hint 1).const_mul (n ! : ℝ)) (hF.smul
    ((continuous_mono n).comp hL).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [norm_smul]
  have h1 := norm_mono_le (L x) n
  have h2 : ‖L x‖ ^ n ≤ n ! * Real.exp ‖L x‖ := by
    have := Real.pow_div_factorial_le_exp _ (norm_nonneg (L x)) n
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  calc ‖F x‖ * ‖mono (L x) n‖ ≤ ‖F x‖ * (n ! * Real.exp ‖L x‖) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (norm_nonneg _)
    _ = n ! * (‖F x‖ * Real.exp (1 * ‖L x‖)) := by ring_nf

theorem hasFPowerSeriesOnBall_expInt (hF : AEStronglyMeasurable F μ) (hL : Continuous L)
    (hint : ∀ R : ℝ, Integrable (fun x => ‖F x‖ * Real.exp (R * ‖L x‖)) μ) :
    HasFPowerSeriesOnBall (fun z => ∫ x, F x * Complex.exp (L x z) ∂μ)
      (expIntSeries F L μ) 0 ⊤ where
  r_le := by
    refine ENNReal.le_of_forall_nnreal_lt fun r _ => ?_
    refine (expIntSeries F L μ).le_radius_of_bound
      (∫ x, ‖F x‖ * Real.exp (r * ‖L x‖) ∂μ) fun n => ?_
    simp only [expIntSeries]
    rw [norm_smul, norm_inv, Real.norm_natCast]
    calc (n ! : ℝ)⁻¹ * ‖∫ x, F x • mono (L x) n ∂μ‖ * (r : ℝ) ^ n
        ≤ (n ! : ℝ)⁻¹ * (∫ x, ‖F x‖ * ‖L x‖ ^ n ∂μ) * (r : ℝ) ^ n := by
          gcongr
          refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
            (ae_of_all _ fun _ => norm_nonneg _) ?_ (ae_of_all _ fun x => ?_))
          · refine Integrable.mono' ((hint 1).const_mul (n ! : ℝ)) ?_ (ae_of_all _ fun x => ?_)
            · exact hF.norm.mul (hL.norm.pow n).aestronglyMeasurable
            · have := Real.pow_div_factorial_le_exp _ (norm_nonneg (L x)) n
              rw [div_le_iff₀ (by positivity)] at this
              rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_mul]
              have hF0 := norm_nonneg (F x)
              calc ‖F x‖ * ‖L x‖ ^ n ≤ ‖F x‖ * (Real.exp ‖L x‖ * n !) :=
                    mul_le_mul_of_nonneg_left this hF0
                _ = n ! * (‖F x‖ * Real.exp ‖L x‖) := by ring
          · show ‖F x • mono (L x) n‖ ≤ ‖F x‖ * ‖L x‖ ^ n
            rw [norm_smul]
            exact mul_le_mul_of_nonneg_left (norm_mono_le _ _) (norm_nonneg _)
      _ = ∫ x, ‖F x‖ * ((r * ‖L x‖) ^ n / n !) ∂μ := by
          rw [← integral_const_mul, ← integral_mul_const]
          congr 1; ext x; rw [mul_pow]; field_simp
      _ ≤ ∫ x, ‖F x‖ * Real.exp (r * ‖L x‖) ∂μ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun x => by positivity) (hint r)
            (ae_of_all _ fun x => ?_)
          exact mul_le_mul_of_nonneg_left
            (Real.pow_div_factorial_le_exp _ (by positivity) n) (norm_nonneg _)
  r_pos := ENNReal.zero_lt_top
  hasSum := by
    intro y _
    rw [zero_add]
    have hap : ∀ n, (∫ x, F x • mono (L x) n ∂μ) (fun _ => y) = ∫ x, F x * (L x y) ^ n ∂μ := by
      intro n
      have := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) ℂ
        (fun _ => y)).integral_comp_comm (integrable_term hF hL hint n)
      simpa [mono_apply] using this.symm
    have hterm : ∀ n, expIntSeries F L μ n (fun _ => y) =
        ∫ x, ((n ! : ℝ)⁻¹ : ℝ) • (F x * (L x y) ^ n) ∂μ := by
      intro n
      show ((n ! : ℝ)⁻¹ • (∫ x, F x • mono (L x) n ∂μ)) (fun _ => y) = _
      rw [smul_apply, hap, integral_smul]
    simp_rw [hterm]
    have hint' : ∀ n, Integrable (fun x => ((n ! : ℝ)⁻¹ : ℝ) • (F x * (L x y) ^ n)) μ := by
      intro n
      refine (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) ℂ
        (fun _ => y)).integrable_comp (integrable_term hF hL hint n)).smul
        ((n ! : ℝ)⁻¹)).congr (ae_of_all _ fun x => ?_)
      simp [mono_apply]
    have hsum := hasSum_integral_of_summable_integral_norm hint' ?_
    · convert hsum using 1
      congr 1; ext x
      have h := (NormedSpace.expSeries_div_hasSum_exp (L x y)).mul_left (F x)
      rw [← Complex.exp_eq_exp_ℂ] at h
      rw [← h.tsum_eq]
      congr 1; ext n
      rw [Complex.real_smul]; push_cast; ring
    · let C := ∫ x, ‖F x‖ * Real.exp ((2 * ‖y‖) * ‖L x‖) ∂μ
      refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun x =>
        norm_nonneg (((n ! : ℝ)⁻¹ : ℝ) • (F x * (L x y) ^ n)))
        (fun n => ?_) (summable_geometric_two.mul_left C)
      show _ ≤ (∫ x, ‖F x‖ * Real.exp ((2 * ‖y‖) * ‖L x‖) ∂μ) * (1 / 2) ^ n
      rw [← integral_mul_const]
      refine integral_mono_of_nonneg (ae_of_all _ fun x =>
        norm_nonneg (((n ! : ℝ)⁻¹ : ℝ) • (F x * (L x y) ^ n)))
        ((hint (2 * ‖y‖)).mul_const _) (ae_of_all _ fun x => ?_)
      have hb : ‖L x y‖ ≤ ‖L x‖ * ‖y‖ := (L x).le_opNorm y
      have he := Real.pow_div_factorial_le_exp _ (by positivity : 0 ≤ 2 * (‖y‖ * ‖L x‖)) n
      simp only
      rw [norm_smul, norm_mul, norm_pow, norm_inv, Real.norm_natCast]
      have h2 : (0 : ℝ) < 2 ^ n := by positivity
      have hn : (0 : ℝ) < n ! := by positivity
      calc (n ! : ℝ)⁻¹ * (‖F x‖ * ‖L x y‖ ^ n)
          ≤ (n ! : ℝ)⁻¹ * (‖F x‖ * (‖y‖ * ‖L x‖) ^ n) := by
            gcongr; linarith
        _ = ‖F x‖ * ((2 * (‖y‖ * ‖L x‖)) ^ n / n !) * (1 / 2) ^ n := by
            rw [mul_pow, one_div_pow]; field_simp; ring
        _ ≤ ‖F x‖ * Real.exp (2 * (‖y‖ * ‖L x‖)) * (1 / 2) ^ n := by gcongr
        _ = ‖F x‖ * Real.exp ((2 * ‖y‖) * ‖L x‖) * (1 / 2) ^ n := by ring_nf

theorem analyticOnNhd_integral_mul_exp (hF : AEStronglyMeasurable F μ) (hL : Continuous L)
    (hint : ∀ R : ℝ, Integrable (fun x => ‖F x‖ * Real.exp (R * ‖L x‖)) μ) :
    AnalyticOnNhd ℝ (fun z => ∫ x, F x * Complex.exp (L x z) ∂μ) Set.univ := fun z _ =>
  (hasFPowerSeriesOnBall_expInt hF hL hint).analyticAt_of_mem (by simp)


end HRT.ExpInt

end

end
