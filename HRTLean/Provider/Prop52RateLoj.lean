module

public import Mathlib
public import HRTLean.Frozen.Defs.GaussWin
public import HRTLean.Frozen.Defs.Lojasiewicz
public import HRTLean.Frozen.Defs.ExceptionalSet
public import HRTLean.Frozen.Defs.EffExceptionalSet
public import HRTLean.Frozen.NormGaussWin
public import HRTLean.Frozen.TfShiftApplyAe
public import HRTLean.Frozen.Thm43
public import HRTLean.Infra.ExcDist
public import HRTLean.Infra.ExpIntegral
public import HRTLean.Infra.GaussGram
public import HRTLean.Infra.GaussProp55
public import HRTLean.Infra.GaussSharp
public import HRTLean.Infra.TFShift
public import HRTLean.Infra.Lojasiewicz

/-!
# Provider for `HRT.hausdorffEDist_effExceptionalSet_gaussWin_le_of_lojasiewicz`

Source route (l.1304-1305), Lean route PR-21:

* `φ(z) = dist(π(z) g_d, V)² = 1 - ∑_j ‖⟨v_j, π(z) g_d⟩‖²` (`phiG_eq`, with `‖π(z) g_d‖ = 1`),
  and `⟨v, π(z) g_d⟩ = e^{-π‖a‖²} ∫ conj(v(t)) g_d(t) e^{2π⟨t,a⟩ + 2πi⟨t,b⟩} dt`
  (`inner_tfShift_gaussWin_eq`). The integral is real analytic in `z` by
  `HRT.ExpInt.analyticOnNhd_integral_mul_exp` (Gaussian decay gives the integrability of
  `‖F‖ e^{R‖L‖}`), so `φ` is real analytic (`analyticOnNhd_phiG`), instead of using
  (eq:hermite-coef) and the Bargmann transform.
* `{φ ≤ 1/4}` is compact (`HRT.ExcDist.eventually_half_lt_infDist`), and the Łojasiewicz
  descent (`HRT.Loj.exists_zero_mem_connectedComponentIn` with
  `HRT.Loj.eventually_fderiv_ne_zero_of_lojasiewicz`) gives `η₀ > 0` such that for `η < η₀`
  every component of `{φ ≤ η}` contains a zero of `φ`.
* The sealed Theorem 4.3 covers `E_ε = {φ ≤ ε²}` by `m` closed balls of radius
  `ρ = (ε/ε₀)^{1/m}`, so by `HRT.Loj.dist_le_of_isPreconnected_of_cover` every point of `E_ε`
  lies within `2mρ = C ε^{1/m}` of `E`, with `C = 2m ε₀^{-1/m}`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Real

namespace HRT.Provider

namespace RateLoj

open HRT HRT.Gauss HRT.ExpInt HRT.ExcDist

variable {d : ℕ}

/-- `t ↦ (z ↦ 2π⟨t,a⟩ + 2πi⟨t,b⟩)` as a linear map in `t`. -/
def gaussLlin : Rd d →ₗ[ℝ] (Phase d →L[ℝ] ℂ) where
  toFun t := (2 * π : ℂ) • (Complex.ofRealCLM.comp ((innerSL ℝ t).comp phaseFst)) +
    (2 * π * Complex.I : ℂ) • (Complex.ofRealCLM.comp ((innerSL ℝ t).comp phaseSnd))
  map_add' s t := by ext z; simp; ring
  map_smul' c t := by ext z; simp; ring

/-- `L(t) z = 2π⟨t,a⟩ + 2πi⟨t,b⟩` for `z = (a,b)`. -/
def gaussL (t : Rd d) : Phase d →L[ℝ] ℂ := gaussLlin t

theorem gaussL_apply (t : Rd d) (z : Phase d) :
    gaussL t z = (2 * π : ℂ) * ((inner ℝ t (WithLp.ofLp z).1 : ℝ) : ℂ) +
      (2 * π * Complex.I) * ((inner ℝ t (WithLp.ofLp z).2 : ℝ) : ℂ) := by
  simp [gaussL, gaussLlin]

theorem continuous_gaussL : Continuous (gaussL (d := d)) :=
  (gaussLlin (d := d)).continuous_of_finiteDimensional

theorem inner_tfShift_gaussWin_eq (v : L2 d) (z : Phase d) :
    inner ℂ v (tfShift z (gaussWin d)) =
      ((Real.exp (-π * ‖(WithLp.ofLp z).1‖ ^ 2) : ℝ) : ℂ) *
        ∫ t, (starRingEnd ℂ ((v : Rd d → ℂ) t) * gfun d t) * Complex.exp (gaussL t z) := by
  rw [MeasureTheory.L2.inner_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  have hgz : (fun t => gaussWin d (t - (WithLp.ofLp z).1)) =ᵐ[volume]
      fun t => gfun d (t - (WithLp.ofLp z).1) :=
    (measurePreserving_sub_right volume _).quasiMeasurePreserving.ae_eq_comp gaussWin_ae
  filter_upwards [_root_.HRT.tfShift_apply_ae z (gaussWin d), hgz] with t h1 h2
  rw [h1, h2]
  simp only [gfun, RCLike.inner_apply, gaussL_apply, Complex.ofReal_mul, Complex.ofReal_exp]
  rw [norm_sub_sq_real]
  have key : ∀ (p c A B C D E : ℂ), A + B = C + D + E →
      Complex.exp A * (c * Complex.exp B) * p =
        Complex.exp C * (p * (c * Complex.exp D) * Complex.exp E) := by
    intro p c A B C D E h
    rw [show Complex.exp A * (c * Complex.exp B) * p = c * p * Complex.exp (A + B) by
        rw [Complex.exp_add]; ring,
      show Complex.exp C * (p * (c * Complex.exp D) * Complex.exp E) =
        c * p * Complex.exp (C + D + E) by rw [Complex.exp_add, Complex.exp_add]; ring, h]
  apply key
  rw [real_inner_comm (WithLp.ofLp z).2 t]
  push_cast
  ring

theorem norm_gaussL_le (t : Rd d) : ‖gaussL t‖ ≤ 4 * π * ‖t‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  rw [gaussL_apply]
  have ha := (abs_real_inner_le_norm t (WithLp.ofLp z).1).trans
    (mul_le_mul_of_nonneg_left (norm_fst_le z) (norm_nonneg t))
  have hb := (abs_real_inner_le_norm t (WithLp.ofLp z).2).trans
    (mul_le_mul_of_nonneg_left (norm_snd_le z) (norm_nonneg t))
  calc _ ≤ ‖(2 * π : ℂ) * ((inner ℝ t (WithLp.ofLp z).1 : ℝ) : ℂ)‖ +
        ‖(2 * π * Complex.I) * ((inner ℝ t (WithLp.ofLp z).2 : ℝ) : ℂ)‖ := norm_add_le _ _
    _ = 2 * π * |inner ℝ t (WithLp.ofLp z).1| + 2 * π * |inner ℝ t (WithLp.ofLp z).2| := by
        simp [Complex.norm_real, abs_of_pos pi_pos]
    _ ≤ 4 * π * ‖t‖ * ‖z‖ := by nlinarith [pi_pos]

theorem continuous_gfun : Continuous (gfun d) := by
  unfold gfun; fun_prop

theorem memLp_gfun_mul_exp (c : ℝ) (hc : 0 ≤ c) :
    MemLp (fun t : Rd d => ‖gfun d t‖ * Real.exp (c * ‖t‖)) 2 volume := by
  refine (memLp_two_iff_integrable_sq
    ((continuous_gfun.norm.mul (by fun_prop)).aestronglyMeasurable)).2 ?_
  refine ((integrable_dom (d := d) 0 (c := 2 * c) (by positivity)).const_mul
    (((2 : ℝ) ^ ((d : ℝ) / 4)) ^ 2)).congr (ae_of_all _ fun t => ?_)
  simp only [domF, pow_zero, one_mul, Pi.mul_apply]
  have h2 : Real.exp (c * ‖t‖) ^ 2 = Real.exp (2 * c * ‖t‖) := by
    rw [← Real.exp_natCast_mul]; push_cast; ring_nf
  rw [mul_pow, norm_gfun_sq, h2]
  ring

theorem integrable_expInt_gauss (v : L2 d) (R : ℝ) :
    Integrable (fun t => ‖starRingEnd ℂ ((v : Rd d → ℂ) t) * gfun d t‖ *
      Real.exp (R * ‖gaussL t‖)) volume := by
  have hv : MemLp (fun t => ‖(v : Rd d → ℂ) t‖) 2 volume := (Lp.memLp v).norm
  have hG := memLp_gfun_mul_exp (d := d) (4 * π * |R|) (by positivity)
  have hprod := hv.integrable_mul hG
  refine hprod.mono' ?_ (ae_of_all _ fun t => ?_)
  · refine ((((Lp.memLp v).aestronglyMeasurable.star).mul
      continuous_gfun.aestronglyMeasurable).norm.mul ?_)
    exact (Real.continuous_exp.comp (continuous_const.mul
      continuous_gaussL.norm)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_mul, Complex.norm_conj]
    simp only [Pi.mul_apply]
    have h1 : R * ‖gaussL t‖ ≤ |R| * ‖gaussL t‖ :=
      mul_le_mul_of_nonneg_right (le_abs_self R) (norm_nonneg _)
    have h2 : |R| * ‖gaussL t‖ ≤ |R| * (4 * π * ‖t‖) :=
      mul_le_mul_of_nonneg_left (norm_gaussL_le t) (abs_nonneg R)
    have hexp : Real.exp (R * ‖gaussL t‖) ≤ Real.exp (4 * π * |R| * ‖t‖) :=
      Real.exp_le_exp.2 (by nlinarith)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (norm_nonneg _))
      (norm_nonneg _)

theorem analyticOnNhd_normSq_fst :
    AnalyticOnNhd ℝ (fun z : Phase d => ‖(WithLp.ofLp z).1‖ ^ 2) Set.univ := by
  have h : (fun z : Phase d => ‖(WithLp.ofLp z).1‖ ^ 2) =
      fun z => ∑ i, ((EuclideanSpace.proj i).comp (phaseFst (d := d)) z) ^ 2 := by
    funext z
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [phaseFst, Real.norm_eq_abs, sq_abs]
  rw [h]
  exact Finset.analyticOnNhd_fun_sum _ fun i _ =>
    (((EuclideanSpace.proj i).comp (phaseFst (d := d)) : Phase d →L[ℝ] ℝ).analyticOnNhd
      Set.univ).pow 2

theorem analyticOnNhd_inner_tfShift_gaussWin (v : L2 d) :
    AnalyticOnNhd ℝ (fun z : Phase d => inner ℂ v (tfShift z (gaussWin d))) Set.univ := by
  have h1 : AnalyticOnNhd ℝ (fun z : Phase d => ∫ t, (starRingEnd ℂ ((v : Rd d → ℂ) t) *
      gfun d t) * Complex.exp (gaussL t z)) Set.univ :=
    analyticOnNhd_integral_mul_exp
      (((Lp.memLp v).aestronglyMeasurable.star).mul continuous_gfun.aestronglyMeasurable)
      continuous_gaussL (integrable_expInt_gauss v)
  have h2 : AnalyticOnNhd ℝ (fun z : Phase d =>
      ((Real.exp (-π * ‖(WithLp.ofLp z).1‖ ^ 2) : ℝ) : ℂ)) Set.univ := by
    have h3 : AnalyticOnNhd ℝ (fun z : Phase d => Real.exp (-π * ‖(WithLp.ofLp z).1‖ ^ 2))
        Set.univ :=
      (analyticOnNhd_const.mul analyticOnNhd_normSq_fst).rexp
    exact (Complex.ofRealCLM.analyticOnNhd _).comp h3 (Set.mapsTo_univ _ _)
  have heq : (fun z : Phase d => inner ℂ v (tfShift z (gaussWin d))) = fun z =>
      ((Real.exp (-π * ‖(WithLp.ofLp z).1‖ ^ 2) : ℝ) : ℂ) * ∫ t, (starRingEnd ℂ
        ((v : Rd d → ℂ) t) * gfun d t) * Complex.exp (gaussL t z) :=
    funext (inner_tfShift_gaussWin_eq v)
  rw [heq]
  exact h2.mul h1

/-- `Φ(z) = dist(π(z)g_d, V)²`. -/
def phiG (V : Submodule ℂ (L2 d)) (z : Phase d) : ℝ :=
  infDist (tfShift z (gaussWin d)) (V : Set (L2 d)) ^ 2

theorem phiG_eq (V : Submodule ℂ (L2 d)) [FiniteDimensional ℂ V] (z : Phase d) :
    phiG V z = 1 - ∑ i, ((Complex.reCLM (inner ℂ (((stdOrthonormalBasis ℂ V) i : V) : L2 d)
      (tfShift z (gaussWin d)))) ^ 2 + (Complex.imCLM (inner ℂ
        (((stdOrthonormalBasis ℂ V) i : V) : L2 d) (tfShift z (gaussWin d)))) ^ 2) := by
  rw [phiG, infDist_sq_eq_sub, LinearIsometry.norm_map, _root_.HRT.norm_gaussWin, one_pow]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.reCLM_apply, Complex.imCLM_apply]
  ring

theorem analyticOnNhd_phiG (V : Submodule ℂ (L2 d)) [FiniteDimensional ℂ V] :
    AnalyticOnNhd ℝ (phiG V) Set.univ := by
  rw [show phiG V = _ from funext (phiG_eq V)]
  refine analyticOnNhd_const.sub (Finset.analyticOnNhd_fun_sum _ fun i _ => ?_)
  have hi := analyticOnNhd_inner_tfShift_gaussWin (d := d)
    (((stdOrthonormalBasis ℂ V) i : V) : L2 d)
  have hre := (Complex.reCLM.analyticOnNhd Set.univ).comp hi (Set.mapsTo_univ _ _)
  have him := (Complex.imCLM.analyticOnNhd Set.univ).comp hi (Set.mapsTo_univ _ _)
  exact (hre.pow 2).add (him.pow 2)

end RateLoj

open HRT HRT.Gauss HRT.Loj HRT.ExcDist RateLoj

variable {d : ℕ}

/-- Proposition 5.2 (rate), assuming the Łojasiewicz gradient inequality (route PR-21). -/
theorem hausdorffEDist_effExceptionalSet_gaussWin_le_of_lojasiewicz
    (hL : LojasiewiczGradientInequality) (hd : 1 ≤ d) {m : ℕ} (hm : 2 ≤ m) :
    ∃ C > 0, ∀ V : Submodule ℂ (L2 d), Module.finrank ℂ V = m →
      (exceptionalSet (gaussWin d) V).Nonempty → ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        hausdorffEDist (exceptionalSet (gaussWin d) V) (effExceptionalSet (gaussWin d) V ε) ≤
          ENNReal.ofReal (C * ε ^ (1 / (m : ℝ))) := by
  obtain ⟨ε₁, hε₁, hcov⟩ := _root_.HRT.effExceptionalSet_gaussWin_cover_volume hm
  obtain ⟨C₂, -, hcovd⟩ := hcov d hd
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  set C : ℝ := 2 * m / ε₁ ^ (1 / (m : ℝ)) with hCdef
  have hε₁p : 0 < ε₁ ^ (1 / (m : ℝ)) := Real.rpow_pos_of_pos hε₁ _
  refine ⟨C, by positivity, fun V hV _ => ?_⟩
  have : FiniteDimensional ℂ V := Module.finite_of_finrank_pos (by omega)
  have : ContinuousSMul ℝ (Phase d) := IsBoundedSMul.continuousSMul
  set Φ := phiG (d := d) V with hΦdef
  have hΦa : AnalyticOnNhd ℝ Φ Set.univ := analyticOnNhd_phiG V
  have hdiff : Differentiable ℝ Φ := differentiableOn_univ.1 hΦa.differentiableOn
  have hnn : ∀ x, 0 ≤ Φ x := fun x => sq_nonneg _
  have hcont : Continuous Φ := hdiff.continuous
  have hcl : IsClosed {x | Φ x ≤ 1 / 4} := isClosed_le hcont continuous_const
  have hcpt : IsCompact {x | Φ x ≤ 1 / 4} := by
    obtain ⟨K, hK, hKc⟩ := mem_cocompact.1
      (eventually_half_lt_infDist (gaussWin d) (_root_.HRT.norm_gaussWin d) V)
    refine hK.of_isClosed_subset hcl fun x hx => ?_
    by_contra hxK
    have h1 : 1 / 2 < infDist (tfShift x (gaussWin d)) (V : Set (L2 d)) := hKc hxK
    have h2 : Φ x ≤ 1 / 4 := hx
    have h3 : (1 / 2 : ℝ) ^ 2 < Φ x := by
      show (1 / 2 : ℝ) ^ 2 < infDist (tfShift x (gaussWin d)) (V : Set (L2 d)) ^ 2
      exact pow_lt_pow_left₀ h1 (by norm_num) two_ne_zero
    norm_num at h3
    linarith
  have hloj : ∀ z₀, Φ z₀ = 0 → ∀ᶠ x in 𝓝 z₀, Φ x ≠ 0 → fderiv ℝ Φ x ≠ 0 :=
    fun z₀ hz₀ => eventually_fderiv_ne_zero_of_lojasiewicz hL hΦa hz₀
  obtain ⟨η₀, hη₀, hdesc⟩ :=
    exists_zero_mem_connectedComponentIn hdiff hnn (by norm_num) hcpt hloj
  refine ⟨min ε₁ (Real.sqrt η₀), lt_min hε₁ (Real.sqrt_pos.2 hη₀), fun ε hε hεlt => ?_⟩
  have hεε₁ : ε ≤ ε₁ := (lt_of_lt_of_le hεlt (min_le_left _ _)).le
  have hεη : ε ^ 2 < η₀ := by
    have h := lt_of_lt_of_le hεlt (min_le_right _ _)
    have h2 := pow_lt_pow_left₀ h hε.le two_ne_zero
    rwa [Real.sq_sqrt hη₀.le] at h2
  obtain ⟨⟨s, hs, hscov⟩, -⟩ := hcovd V inferInstance hV.le ε hε hεε₁
  set ρ := (ε / ε₁) ^ (1 / (m : ℝ)) with hρdef
  have hρ : 0 ≤ ρ := Real.rpow_nonneg (div_nonneg hε.le hε₁.le) _
  have hrate : 2 * (m : ℝ) * ρ = C * ε ^ (1 / (m : ℝ)) := by
    rw [hρdef, Real.div_rpow hε.le hε₁.le, hCdef]
    field_simp
  have hsub : {x | Φ x ≤ ε ^ 2} = effExceptionalSet (gaussWin d) V ε := by
    ext x
    show infDist (tfShift x (gaussWin d)) (V : Set (L2 d)) ^ 2 ≤ ε ^ 2 ↔
      infDist (tfShift x (gaussWin d)) (V : Set (L2 d)) ≤ ε
    exact sq_le_sq₀ infDist_nonneg hε.le
  have hCnn : 0 ≤ C * ε ^ (1 / (m : ℝ)) := by rw [← hrate]; positivity
  refine hausdorffEDist_le_of_mem_edist (fun x hx => ⟨x, ?_, by simp⟩) (fun z hz => ?_)
  · show infDist (tfShift x (gaussWin d)) (V : Set (L2 d)) ≤ ε
    rw [(mem_exceptionalSet_iff_infDist _ V x).1 hx]
    exact hε.le
  · have hzΦ : Φ z ≤ ε ^ 2 := by rw [← hsub] at hz; exact hz
    obtain ⟨z₀, hz₀K, hz₀⟩ := hdesc (ε ^ 2) hεη z hzΦ
    have hz₀E : z₀ ∈ exceptionalSet (gaussWin d) V := by
      rw [mem_exceptionalSet_iff_infDist]
      exact pow_eq_zero_iff two_ne_zero |>.1 hz₀
    refine ⟨z₀, hz₀E, ?_⟩
    rw [edist_le_ofReal hCnn, ← hrate]
    have hK : connectedComponentIn {x | Φ x ≤ ε ^ 2} z ⊆ ⋃ x ∈ s, closedBall x ρ :=
      (connectedComponentIn_subset _ _).trans (hsub ▸ hscov)
    have h := dist_le_of_isPreconnected_of_cover isPreconnected_connectedComponentIn hK
      hz₀K (mem_connectedComponentIn hzΦ)
    have hcard : (s.card : ℝ) ≤ m := by exact_mod_cast hs
    calc dist z z₀ ≤ 2 * s.card * ρ := h
      _ ≤ 2 * m * ρ := by gcongr

end HRT.Provider

end

end
