module

public import Mathlib
public import HRTLean.Infra.StftDecay
import HRTLean.Provider.TfShiftApplyAe

/-!
# Moyal's identity and the integral formula behind Theorem 3.3

Not a frozen anchor. Used by the provider of Theorem 3.3 (`thm:gram-projections`).

Mathlib has the Fourier transform on `L²(ℝ^d)` only as the abstract extension of the Schwartz-space
transform (`MeasureTheory.Lp.fourierTransformₗᵢ`, with Plancherel). This file connects it to the
Fourier integral and derives what the source uses as (eq:fwp) and Moyal's identity [Gr01, 3.2.1]:

* `fourier_toLp_ae`: for `h ∈ L¹ ∩ L²` the `L²` transform agrees a.e. with `𝓕 h`. Both define the
  same tempered distribution (self-duality of the Fourier integral against Schwartz functions),
  and locally integrable functions with equal integrals against all test functions agree a.e.
* `integral_conj_fourier_mul`: Parseval's identity on `L¹ ∩ L²`.
* `stft_toLp_eq_fourier`: `V_g f(x, ξ) = 𝓕(t ↦ conj(g(t - x)) f(t))(ξ)`.
* `integrable_norm_V_sq`, `integral_conj_V_mul_V`: Moyal's identity
  `∫ conj(V_{g₂} f₂) V_{g₁} f₁ = ⟪f₂, f₁⟫ ⟪g₁, g₂⟫` on `ℝ^d × ℝ^d`, by Tonelli/Fubini in `(x, t)`
  and, for a.e. `x`, Parseval between the frequency `ξ` and the time variable `t`.
* `integral_norm_V_sq_mul_ech`: `∫ |V_f f(w)|² e^{2πi σ(z,w)} dw = |V_f f(z)|²`, from Moyal's
  identity with windows `f` and `π(z) f` and the covariance `stft_eq_conj_mul_stft`.
* `sum_conj_mul_norm_stft_sq`: the quadratic form identity (source eq:cAc)
  `∑_{i,j} conj(c_i) c_j |V_f f(z_j - z_i)|² = ∫ |V_f f(w)|² |∑_j c_j e^{2πi σ(z_j,w)}|² dw`.
* `phaseEuclid`, `inner_phaseJ`, `dist_phaseJ`: `σ(z, w) = ⟪J z, w⟫` with `J` an isometry, and the
  Euclidean identification `ℝ^d × ℝ^d ≅ ℝ^{d+d}` used to apply `HRT.ExpSum.expSum_lower_bound`.

Phase space is integrated as `ℝ^d × ℝ^d` with the product of Lebesgue measures; points are sent to
`Phase d` by `WithLp.toLp 2`.
-/

public section

noncomputable section

open MeasureTheory FourierTransform SchwartzMap
open scoped ContDiff ComplexInnerProductSpace

namespace HRT.Moyal

variable {d : ℕ}

/-- For `h ∈ L¹ ∩ L²`, the `L²` Fourier transform of `h` agrees a.e. with the Fourier integral. -/
theorem fourier_toLp_ae {h : Rd d → ℂ} (h1 : Integrable h) (h2 : MemLp h 2) :
    ((𝓕 (h2.toLp h) : L2 d) : Rd d → ℂ) =ᵐ[volume] 𝓕 h := by
  set u : L2 d := 𝓕 (h2.toLp h) with hu
  have hloc1 : LocallyIntegrable (u : Rd d → ℂ) volume :=
    (Lp.memLp u).locallyIntegrable (by norm_num)
  have hcont : Continuous (𝓕 h) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ h1
  have hloc : LocallyIntegrable (fun x => (u : Rd d → ℂ) x - 𝓕 h x) volume :=
    hloc1.sub hcont.locallyIntegrable
  have := ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc ?_
  · filter_upwards [this] with x hx
    exact sub_eq_zero.mp hx
  intro g hg hgs
  have hcg : HasCompactSupport (fun x => (g x : ℂ)) := hgs.comp_left Complex.ofReal_zero
  have hdg : ContDiff ℝ ∞ (fun x => (g x : ℂ)) := Complex.ofRealCLM.contDiff.comp hg
  set φ : 𝓢(Rd d, ℂ) := hcg.toSchwartzMap hdg
  have hφ : ∀ x, φ x = (g x : ℂ) := fun x => rfl
  have hI1 : Integrable (fun x => g x • (u : Rd d → ℂ) x) :=
    hloc1.integrable_smul_left_of_hasCompactSupport hg.continuous hgs
  have hI2 : Integrable (fun x => g x • 𝓕 h x) :=
    hcont.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hg.continuous hgs
  simp_rw [smul_sub]
  rw [integral_sub hI1 hI2, sub_eq_zero]
  have e1 : ∫ x, g x • (u : Rd d → ℂ) x = (u : 𝓢'(Rd d, ℂ)) φ := by
    rw [Lp.toTemperedDistribution_apply]
    congr 1
  have e2 : ∫ x, g x • 𝓕 h x = ∫ x, φ x • 𝓕 h x := by
    congr 1
  rw [e1, e2, hu, ← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply,
    Lp.toTemperedDistribution_apply]
  rw [integral_congr_ae (h2.coeFn_toLp.mono fun x hx => by rw [hx])]
  rw [SchwartzMap.fourier_coe]
  have := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ (Rd d))
    (μ := volume) (ν := volume) Real.continuous_fourierChar continuous_inner φ.integrable h1
  have hflip : (innerₗ (Rd d)).flip = innerₗ (Rd d) := by
    ext x y
    simp
  rw [hflip] at this
  exact this

theorem memLp_fourier {h : Rd d → ℂ} (h1 : Integrable h) (h2 : MemLp h 2) :
    MemLp (𝓕 h) 2 :=
  (Lp.memLp (𝓕 (h2.toLp h) : L2 d)).ae_eq (fourier_toLp_ae h1 h2)

/-- Parseval's identity for `L¹ ∩ L²` functions. -/
theorem integral_conj_fourier_mul {h k : Rd d → ℂ} (h1 : Integrable h) (h2 : MemLp h 2)
    (k1 : Integrable k) (k2 : MemLp k 2) :
    ∫ ξ, starRingEnd ℂ (𝓕 k ξ) * 𝓕 h ξ = ∫ t, starRingEnd ℂ (k t) * h t := by
  have e := Lp.inner_fourier_eq (E := Rd d) (F := ℂ) (k2.toLp k) (h2.toLp h)
  rw [L2.inner_def, L2.inner_def] at e
  have a1 := fourier_toLp_ae h1 h2
  have a2 := fourier_toLp_ae k1 k2
  have b1 := h2.coeFn_toLp
  have b2 := k2.coeFn_toLp
  calc ∫ ξ, starRingEnd ℂ (𝓕 k ξ) * 𝓕 h ξ
      = ∫ ξ, inner ℂ ((𝓕 (k2.toLp k) : L2 d) ξ) ((𝓕 (h2.toLp h) : L2 d) ξ) := by
        apply integral_congr_ae
        filter_upwards [a1, a2] with ξ e1 e2
        rw [e1, e2, RCLike.inner_apply, mul_comm]
    _ = ∫ t, inner ℂ ((k2.toLp k : L2 d) t) ((h2.toLp h : L2 d) t) := e
    _ = ∫ t, starRingEnd ℂ (k t) * h t := by
        apply integral_congr_ae
        filter_upwards [b1, b2] with t e1 e2
        rw [e1, e2, RCLike.inner_apply, mul_comm]

/-- The windowed function `t ↦ conj(g(t - x)) f(t)`. -/
@[expose] def win (g f : L2 d) (x t : Rd d) : ℂ := starRingEnd ℂ (g (t - x)) * f t

theorem translation_apply_ae (x : Rd d) (g : L2 d) :
    (translation x g : Rd d → ℂ) =ᵐ[volume] fun t => g (t - x) :=
  Lp.coeFn_compMeasurePreserving g (measurePreserving_sub_right volume x)

theorem integrable_win (g f : L2 d) (x : Rd d) : Integrable (win g f x) := by
  refine (L2.integrable_inner (translation x g) f).congr ?_
  filter_upwards [translation_apply_ae x g] with t ht
  rw [win, ht, RCLike.inner_apply, mul_comm]

/-- `V_g f (x, ξ) = 𝓕(t ↦ conj(g(t - x)) f(t))(ξ)`. -/
theorem stft_toLp_eq_fourier (g f : L2 d) (x ξ : Rd d) :
    stft g f (WithLp.toLp 2 (x, ξ)) = 𝓕 (win g f x) ξ := by
  rw [stft, L2.inner_def, Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards [HRT.Provider.tfShift_apply_ae (WithLp.toLp 2 (x, ξ)) g] with t ht
  rw [ht, RCLike.inner_apply, win, smul_eq_mul, map_mul, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  rw [real_inner_comm]
  push_cast
  ring_nf

theorem aestronglyMeasurable_comp_sub (g : L2 d) :
    AEStronglyMeasurable (fun p : Rd d × Rd d => g (p.2 - p.1)) (volume.prod volume) := by
  have hq : QuasiMeasurePreserving (fun p : Rd d × Rd d => p.2 - p.1)
      (volume.prod volume) volume :=
    (quasiMeasurePreserving_sub volume volume).comp
      (Measure.measurePreserving_swap).quasiMeasurePreserving
  exact (Lp.aestronglyMeasurable g).comp_quasiMeasurePreserving hq

theorem aestronglyMeasurable_win (g f : L2 d) :
    AEStronglyMeasurable (fun p : Rd d × Rd d => win g f p.1 p.2) (volume.prod volume) :=
  (continuous_star.comp_aestronglyMeasurable (aestronglyMeasurable_comp_sub g)).mul
    (Lp.aestronglyMeasurable f).comp_snd

theorem integrable_sq_norm (g : L2 d) : Integrable (fun t => ‖g t‖ ^ 2) :=
  (Lp.memLp g).integrable_norm_pow two_ne_zero

theorem norm_win_sq (g f : L2 d) (x t : Rd d) :
    ‖win g f x t‖ ^ 2 = ‖g (t - x)‖ ^ 2 * ‖f t‖ ^ 2 := by
  rw [win, norm_mul, RCLike.norm_conj, mul_pow]

/-- `(x, t) ↦ |g(t - x)|² |f(t)|²` is integrable on `ℝ^d × ℝ^d`. -/
theorem integrable_norm_win_sq (g f : L2 d) :
    Integrable (fun p : Rd d × Rd d => ‖win g f p.1 p.2‖ ^ 2) (volume.prod volume) := by
  have hm : AEStronglyMeasurable (fun p : Rd d × Rd d => ‖win g f p.1 p.2‖ ^ 2)
      (volume.prod volume) := (aestronglyMeasurable_win g f).norm.pow 2
  refine (integrable_prod_iff' hm).2 ⟨Filter.Eventually.of_forall fun t => ?_, ?_⟩
  · simp only [norm_win_sq]
    exact ((integrable_sq_norm g).comp_sub_left t).mul_const _
  · have : (fun t => ∫ x, ‖‖win g f (x, t).1 (x, t).2‖ ^ 2‖) =
        fun t => (∫ u, ‖g u‖ ^ 2) * ‖f t‖ ^ 2 := by
      ext t
      simp only [norm_win_sq, norm_mul, norm_pow, norm_norm]
      rw [integral_mul_const, integral_sub_left_eq_self (fun u => ‖g u‖ ^ 2)]
    rw [this]
    exact (integrable_sq_norm f).const_mul _

/-- For a.e. `x`, the window `t ↦ conj(g(t - x)) f(t)` is in `L²`. -/
theorem ae_memLp_win (g f : L2 d) : ∀ᵐ x, MemLp (win g f x) 2 := by
  filter_upwards [(integrable_norm_win_sq g f).prod_right_ae] with x hx
  exact (memLp_two_iff_integrable_sq_norm (integrable_win g f x).1).2 hx

theorem integral_norm_fourier_sq {h : Rd d → ℂ} (h1 : Integrable h) (h2 : MemLp h 2) :
    ∫ ξ, ‖𝓕 h ξ‖ ^ 2 = ∫ t, ‖h t‖ ^ 2 := by
  have e := integral_conj_fourier_mul h1 h2 h1 h2
  simp only [RCLike.conj_mul] at e
  have e' : ((∫ ξ, ‖𝓕 h ξ‖ ^ 2 : ℝ) : ℂ) = ((∫ t, ‖h t‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal, ← integral_complex_ofReal]
    push_cast
    exact e
  exact_mod_cast e'

/-- The STFT as a function on `ℝ^d × ℝ^d`. -/
@[expose] def V (g f : L2 d) (p : Rd d × Rd d) : ℂ := stft g f (WithLp.toLp 2 p)

theorem continuous_V (g f : L2 d) : Continuous (V g f) :=
  (continuous_stft g f).comp (WithLp.prod_continuous_toLp 2 _ _)

theorem V_eq_fourier (g f : L2 d) (x ξ : Rd d) : V g f (x, ξ) = 𝓕 (win g f x) ξ :=
  stft_toLp_eq_fourier g f x ξ

/-- Moyal's identity, norm form: `V_g f ∈ L²(ℝ^d × ℝ^d)`. -/
theorem integrable_norm_V_sq (g f : L2 d) :
    Integrable (fun p => ‖V g f p‖ ^ 2) (volume.prod volume) := by
  have hm : AEStronglyMeasurable (fun p => ‖V g f p‖ ^ 2) (volume.prod volume) :=
    ((continuous_V g f).norm.pow 2).aestronglyMeasurable
  refine (integrable_prod_iff hm).2 ⟨?_, ?_⟩
  · filter_upwards [ae_memLp_win g f] with x hx
    simp only [V_eq_fourier]
    exact (memLp_fourier (integrable_win g f x) hx).integrable_norm_pow two_ne_zero
  · refine (integrable_norm_win_sq g f).integral_prod_left.congr ?_
    filter_upwards [ae_memLp_win g f] with x hx
    simp only [norm_pow, norm_norm, V_eq_fourier]
    exact (integral_norm_fourier_sq (integrable_win g f x) hx).symm

theorem norm_conj_mul_le (a b : ℂ) : ‖starRingEnd ℂ a * b‖ ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [norm_mul, RCLike.norm_conj]
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg a, norm_nonneg b]

/-- Moyal's identity: `∫ conj(V_{g₂} f₂) V_{g₁} f₁ = ⟪f₂, f₁⟫ ⟪g₁, g₂⟫`. -/
theorem integral_conj_V_mul_V (f₁ g₁ f₂ g₂ : L2 d) :
    ∫ p, starRingEnd ℂ (V g₂ f₂ p) * V g₁ f₁ p ∂(volume.prod volume) =
      inner ℂ f₂ f₁ * inner ℂ g₁ g₂ := by
  have hint : Integrable (fun p => starRingEnd ℂ (V g₂ f₂ p) * V g₁ f₁ p)
      (volume.prod volume) := by
    refine Integrable.mono' ((integrable_norm_V_sq g₂ f₂).add (integrable_norm_V_sq g₁ f₁))
      ((continuous_star.comp (continuous_V g₂ f₂)).mul
        (continuous_V g₁ f₁)).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    exact norm_conj_mul_le _ _
  have hint2 : Integrable (fun p : Rd d × Rd d =>
      starRingEnd ℂ (win g₂ f₂ p.1 p.2) * win g₁ f₁ p.1 p.2) (volume.prod volume) := by
    refine Integrable.mono' ((integrable_norm_win_sq g₂ f₂).add (integrable_norm_win_sq g₁ f₁))
      ((continuous_star.comp_aestronglyMeasurable (aestronglyMeasurable_win g₂ f₂)).mul
        (aestronglyMeasurable_win g₁ f₁)) (ae_of_all _ fun p => ?_)
    exact norm_conj_mul_le _ _
  rw [integral_prod _ hint]
  calc ∫ x, ∫ ξ, starRingEnd ℂ (V g₂ f₂ (x, ξ)) * V g₁ f₁ (x, ξ)
      = ∫ x, ∫ t, starRingEnd ℂ (win g₂ f₂ x t) * win g₁ f₁ x t := by
        apply integral_congr_ae
        filter_upwards [ae_memLp_win g₁ f₁, ae_memLp_win g₂ f₂] with x h1 h2
        simp only [V_eq_fourier]
        exact integral_conj_fourier_mul (integrable_win g₁ f₁ x) h1 (integrable_win g₂ f₂ x) h2
    _ = ∫ t, ∫ x, starRingEnd ℂ (win g₂ f₂ x t) * win g₁ f₁ x t :=
        integral_integral_swap hint2
    _ = ∫ t, inner ℂ g₁ g₂ * (starRingEnd ℂ (f₂ t) * f₁ t) := by
        congr 1
        ext t
        have : ∀ x, starRingEnd ℂ (win g₂ f₂ x t) * win g₁ f₁ x t =
            (starRingEnd ℂ (g₁ (t - x)) * g₂ (t - x)) * (starRingEnd ℂ (f₂ t) * f₁ t) := by
          intro x
          simp only [win, map_mul, RCLike.conj_conj]
          ring
        simp_rw [this]
        rw [integral_mul_const,
          integral_sub_left_eq_self (fun u => starRingEnd ℂ (g₁ u) * g₂ u), L2.inner_def]
        simp only [RCLike.inner_apply']
    _ = inner ℂ f₂ f₁ * inner ℂ g₁ g₂ := by
        rw [integral_const_mul, mul_comm, L2.inner_def f₂ f₁]
        simp only [RCLike.inner_apply']

theorem symp_comm (z w : Phase d) : symp w z = -symp z w := by
  simp only [symp_apply]
  rw [real_inner_comm (WithLp.ofLp w).1, real_inner_comm (WithLp.ofLp w).2]
  ring

/-- Expansion of the phase-space character: `e(σ(z, ·))`. -/
@[expose] def ech (z : Phase d) (p : Rd d × Rd d) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (symp z (WithLp.toLp 2 p) : ℂ))

theorem norm_ech (z : Phase d) (p : Rd d × Rd d) : ‖ech z p‖ = 1 :=
  norm_exp_two_pi_I_mul _

theorem continuous_ech (z : Phase d) : Continuous (ech z) := by
  unfold ech
  have : Continuous fun p : Rd d × Rd d => symp z (WithLp.toLp 2 p) :=
    (symp z).continuous.comp (WithLp.prod_continuous_toLp 2 _ _)
  fun_prop

theorem conj_V_tfShift_mul_V (f : L2 d) (z : Phase d) (p : Rd d × Rd d) :
    starRingEnd ℂ (V (tfShift z f) (tfShift z f) p) * V f f p =
      ((‖V f f p‖ ^ 2 : ℝ) : ℂ) * ech z p := by
  set E := Complex.exp (2 * Real.pi * Complex.I * (symp (WithLp.toLp 2 p) z : ℂ))
  set W := V (tfShift z f) (tfShift z f) p
  have h : V f f p = starRingEnd ℂ E * W := stft_eq_conj_mul_stft f f _ z
  have hE : ‖E‖ = 1 := norm_exp_two_pi_I_mul _
  have hconj : starRingEnd ℂ E = ech z p := by
    rw [ech, ← Complex.exp_conj]
    congr 1
    rw [symp_comm]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    push_cast
    ring
  rw [h, norm_mul, RCLike.norm_conj, hE, one_mul, ← hconj,
    show starRingEnd ℂ W * (starRingEnd ℂ E * W) = starRingEnd ℂ E * (starRingEnd ℂ W * W) by
      ring, Complex.conj_mul']
  push_cast
  ring

/-- Key identity (`thm:gram-projections`): `∫ |V_f f(w)|² e^{2πi σ(z,w)} dw = |V_f f(z)|²`. -/
theorem integral_norm_V_sq_mul_ech (f : L2 d) (z : Phase d) :
    ∫ p, ((‖V f f p‖ ^ 2 : ℝ) : ℂ) * ech z p ∂(volume.prod volume) =
      ((‖stft f f z‖ ^ 2 : ℝ) : ℂ) := by
  simp_rw [← conj_V_tfShift_mul_V]
  rw [integral_conj_V_mul_V, ← inner_conj_symm f (tfShift z f)]
  change stft f f z * starRingEnd ℂ (stft f f z) = _
  rw [Complex.mul_conj']
  push_cast
  rfl

theorem integrable_norm_V_sq_mul (f : L2 d) {u : Rd d × Rd d → ℂ} (hu : Continuous u)
    (hb : ∀ p, ‖u p‖ ≤ 1) :
    Integrable (fun p => ((‖V f f p‖ ^ 2 : ℝ) : ℂ) * u p) (volume.prod volume) := by
  refine Integrable.mono' (integrable_norm_V_sq f f)
    ((Complex.continuous_ofReal.comp ((continuous_V f f).norm.pow 2)).mul
      hu).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (hb p)

/-- The exponential sum `F(w) = Σ_j c_j e^{2πi σ(z_j, w)}`. -/
@[expose] def esum {N : ℕ} (Z : Fin N → Phase d) (c : Fin N → ℂ) (p : Rd d × Rd d) : ℂ :=
  ∑ j, c j * ech (Z j) p

theorem ech_sub (z z' : Phase d) (p : Rd d × Rd d) :
    ech (z - z') p = starRingEnd ℂ (ech z' p) * ech z p := by
  simp only [ech, symp_sub_left, ← Complex.exp_conj, ← Complex.exp_add, map_mul,
    Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  congr 1
  push_cast
  ring

/-- Quadratic form identity: `Σ_{i,j} conj(c_i) c_j |V_f f(z_j - z_i)|² = ∫ |V_f f|² |F|²`. -/
theorem sum_conj_mul_norm_stft_sq {N : ℕ} (f : L2 d) (Z : Fin N → Phase d) (c : Fin N → ℂ) :
    ∑ i, starRingEnd ℂ (c i) * ∑ j, ((‖stft f f (Z j - Z i)‖ ^ 2 : ℝ) : ℂ) * c j =
      ((∫ p, ‖V f f p‖ ^ 2 * ‖esum Z c p‖ ^ 2 ∂(volume.prod volume) : ℝ) : ℂ) := by
  have hint : ∀ i j, Integrable (fun p => ((‖V f f p‖ ^ 2 : ℝ) : ℂ) * ech (Z j - Z i) p)
      (volume.prod volume) := fun i j =>
    integrable_norm_V_sq_mul f (continuous_ech _) fun p => (norm_ech _ p).le
  rw [← integral_complex_ofReal]
  have hpt : ∀ p, (((‖V f f p‖ ^ 2 * ‖esum Z c p‖ ^ 2 : ℝ)) : ℂ) =
      ∑ i, starRingEnd ℂ (c i) * ∑ j, (((‖V f f p‖ ^ 2 : ℝ) : ℂ) * ech (Z j - Z i) p) * c j := by
    intro p
    rw [Complex.ofReal_mul, Complex.ofReal_pow (‖esum Z c p‖), ← Complex.conj_mul', esum,
      map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ech_sub, map_mul]
    ring
  simp_rw [hpt]
  rw [integral_finsetSum _ fun i _ => ?_]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_finsetSum _ fun j _ => (hint i j).mul_const _]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_mul_const, integral_norm_V_sq_mul_ech]
  · exact (integrable_finsetSum _ fun j _ => (hint i j).mul_const _).const_mul _

/-- `ℝ^d × ℝ^d ≅ ℝ^{d+d}` as Euclidean spaces. -/
def phaseEuclid (d : ℕ) : Phase d ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + d)) :=
  (PiLp.sumPiLpEquivProdLpPiLp 2 (𝕜 := ℝ) (fun _ : Fin d ⊕ Fin d => ℝ)).symm.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv)

theorem inner_phaseJ (z w : Phase d) : inner ℝ (phaseJ z) w = symp z w := by
  rw [WithLp.prod_inner_apply, symp_apply]
  simp only [phaseJ, WithLp.ofLp_toLp, inner_neg_left]
  ring

theorem phaseJ_sub (z w : Phase d) : phaseJ (z - w) = phaseJ z - phaseJ w := by
  simp only [phaseJ, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, neg_sub]
  rw [← WithLp.toLp_sub]
  congr 1
  ext <;> simp; abel

theorem dist_phaseJ (z w : Phase d) : dist (phaseJ z) (phaseJ w) = dist z w := by
  rw [dist_eq_norm, dist_eq_norm, ← phaseJ_sub, norm_phaseJ]

theorem norm_le_of_abs_le {n : ℕ} {s : ℝ} (hs : 0 ≤ s) (v : EuclideanSpace ℝ (Fin n))
    (hv : ∀ k, |v k| ≤ s) : ‖v‖ ≤ Real.sqrt n * s := by
  rw [EuclideanSpace.norm_eq]
  rw [← Real.sqrt_sq hs, ← Real.sqrt_mul (Nat.cast_nonneg n)]
  apply Real.sqrt_le_sqrt
  calc ∑ k, ‖v k‖ ^ 2 ≤ ∑ _k : Fin n, s ^ 2 := by
        gcongr with k
        rw [Real.norm_eq_abs]
        exact hv k
    _ = n * s ^ 2 := by simp

theorem norm_esum_le {N : ℕ} (Z : Fin N → Phase d) (c : Fin N → ℂ) (p : Rd d × Rd d) :
    ‖esum Z c p‖ ≤ ∑ j, ‖c j‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, norm_ech, mul_one]

theorem continuous_esum {N : ℕ} (Z : Fin N → Phase d) (c : Fin N → ℂ) :
    Continuous (esum Z c) := by
  unfold esum
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_ech _)

theorem integrable_norm_V_sq_mul_norm_esum_sq {N : ℕ} (f : L2 d) (Z : Fin N → Phase d)
    (c : Fin N → ℂ) :
    Integrable (fun p => ‖V f f p‖ ^ 2 * ‖esum Z c p‖ ^ 2) (volume.prod volume) := by
  refine Integrable.mono' ((integrable_norm_V_sq f f).mul_const ((∑ j, ‖c j‖) ^ 2))
    (((continuous_V f f).norm.pow 2).mul
      ((continuous_esum Z c).norm.pow 2)).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  gcongr
  exact norm_esum_le Z c p

end HRT.Moyal

end

end
