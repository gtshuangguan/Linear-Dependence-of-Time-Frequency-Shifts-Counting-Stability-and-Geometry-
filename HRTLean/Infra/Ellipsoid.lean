module

public import Mathlib
public import HRTLean.Frozen.Defs.Ellipsoid
public import HRTLean.Frozen.Defs.NondegMatrix
public import HRTLean.Infra.Packing
public import HRTLean.Infra.TFShift

/-!
# Ellipsoids and the sandwich argument

Not a frozen anchor. Route PR-19 (2): `⟨M z, z⟩ = ‖S z‖²` with `S = M^{1/2}` built from an
orthonormal eigenbasis (`sqrtMap`, `sqrtPhase`), so `K_M = S⁻¹(closed unit ball)`
(`ellipsoid_eq_preimage`), `‖K_M‖ = (det M)^{-1/2} ω_{2d}` by the linear change of variables for
Haar measure (`volume_ellipsoid`), and the dilation sandwich
`(1 + η)⁻¹ K ⊆ S_ε ⊆ (1 - η)⁻¹ K` gives the Hausdorff and volume limits
(`hausdorffEDist_le_of_squeeze`, `tendsto_and_isEquivalent_of_sandwich`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Real

namespace HRT.Shape

section Euclid

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}

theorem quad_eq (hM : M.IsHermitian) (x : EuclideanSpace ℝ ι) :
    dotProduct (WithLp.ofLp x) (M.mulVec (WithLp.ofLp x)) =
      ∑ i, hM.eigenvalues i * (hM.eigenvectorBasis.repr x i) ^ 2 := by
  set b := hM.eigenvectorBasis
  have hx : WithLp.ofLp x = ∑ i, b.repr x i • ⇑(b i) := by
    conv_lhs => rw [← b.sum_repr x]
    simp
  have hMx : M.mulVec (WithLp.ofLp x) = ∑ i, (b.repr x i * hM.eigenvalues i) • ⇑(b i) := by
    rw [hx, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_smul, hM.mulVec_eigenvectorBasis, smul_smul]
  rw [hMx, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dotProduct_smul, smul_eq_mul]
  have : dotProduct (WithLp.ofLp x) ⇑(b i) = b.repr x i := by
    rw [b.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
    simp
  rw [this]; ring

/-- The positive square root of `M`, as a linear map. -/
def sqrtMap (hM : M.IsHermitian) : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι :=
  (hM.eigenvectorBasis.repr.symm.toLinearEquiv : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) ∘ₗ
    Matrix.toEuclideanLin (Matrix.diagonal fun i => √(hM.eigenvalues i)) ∘ₗ
      (hM.eigenvectorBasis.repr.symm.toLinearEquiv.symm :
        EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)

theorem det_sqrtMap (hM : M.IsHermitian) :
    LinearMap.det (sqrtMap hM) = ∏ i, √(hM.eigenvalues i) := by
  rw [sqrtMap, LinearMap.det_conj, Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin,
    Matrix.det_diagonal]

theorem norm_sq_sqrtMap (hM : M.PosSemidef) (x : EuclideanSpace ℝ ι) :
    ‖sqrtMap hM.1 x‖ ^ 2 = dotProduct (WithLp.ofLp x) (M.mulVec (WithLp.ofLp x)) := by
  rw [quad_eq hM.1, sqrtMap]
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.norm_map]
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Matrix.mulVec_diagonal, mul_pow, Real.sq_sqrt (hM.eigenvalues_nonneg i)]

end Euclid

variable {d : ℕ}

/-- Coordinates of a phase-space point, in the order used by `ellipsoid` and `nondegMatrix`. -/
def coordE : Phase d ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d ⊕ Fin d) :=
  (PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2 (fun _ : Fin d ⊕ Fin d => ℝ)).symm

theorem coordE_apply (y : Phase d) :
    WithLp.ofLp (coordE y) =
      Sum.elim (fun j => (WithLp.ofLp y).1 j) (fun j => (WithLp.ofLp y).2 j) := by
  ext (j | j) <;> rfl

theorem mem_ellipsoid_iff (M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) (y : Phase d) :
    y ∈ ellipsoid M ↔
      dotProduct (WithLp.ofLp (coordE y)) (M.mulVec (WithLp.ofLp (coordE y))) ≤ 1 := by
  rw [coordE_apply]; rfl

/-- `y ↦ √M · y` on phase space, in the coordinates of `coordE`. -/
def sqrtPhase {M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ} (hM : M.IsHermitian) :
    Phase d →ₗ[ℝ] Phase d :=
  ((coordE (d := d)).symm.toLinearEquiv : EuclideanSpace ℝ (Fin d ⊕ Fin d) →ₗ[ℝ] Phase d) ∘ₗ
    sqrtMap hM ∘ₗ ((coordE (d := d)).symm.toLinearEquiv.symm :
      Phase d →ₗ[ℝ] EuclideanSpace ℝ (Fin d ⊕ Fin d))

theorem ellipsoid_eq_preimage {M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ} (hM : M.PosSemidef) :
    ellipsoid M = sqrtPhase hM.1 ⁻¹' closedBall 0 1 := by
  ext y
  rw [mem_ellipsoid_iff, ← norm_sq_sqrtMap hM, Set.mem_preimage, mem_closedBall_zero_iff,
    sqrtPhase]
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.norm_map]
  rw [sq_le_one_iff₀ (norm_nonneg _)]
  exact Iff.rfl

theorem det_sqrtPhase {M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ} (hM : M.IsHermitian) :
    LinearMap.det (sqrtPhase hM) = ∏ i, √(hM.eigenvalues i) := by
  rw [sqrtPhase, LinearMap.det_conj, det_sqrtMap]

theorem prod_sqrt_eigenvalues {M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ} (hM : M.PosDef) :
    ∏ i, √(hM.1.eigenvalues i) = √M.det := by
  rw [hM.1.det_eq_prod_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [Real.sqrt_prod _ fun i _ => (hM.eigenvalues_pos i).le]

/-- `|K_M| = ω_{2d} (det M)^{-1/2}`. -/
theorem volume_ellipsoid {M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ} (hM : M.PosDef) :
    volume (ellipsoid M) =
      ENNReal.ofReal (M.det ^ (-(1 / 2 : ℝ))) * volume (ball (0 : Phase d) 1) := by
  have hdet : 0 < M.det := hM.det_pos
  have hne : LinearMap.det (sqrtPhase hM.1) ≠ 0 := by
    rw [det_sqrtPhase, prod_sqrt_eigenvalues hM]; positivity
  rw [ellipsoid_eq_preimage hM.posSemidef, Measure.addHaar_preimage_linearMap _ hne,
    Measure.addHaar_closedBall _ _ zero_le_one, one_pow, ENNReal.ofReal_one, one_mul,
    det_sqrtPhase, prod_sqrt_eigenvalues hM, Real.sqrt_eq_rpow, ← Real.rpow_neg hdet.le,
    abs_of_pos (by positivity)]

end HRT.Shape

open MeasureTheory Metric Filter Topology Asymptotics Module
open scoped Pointwise

namespace HRT.Shape

section Sandwich

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_pos_mul_norm_le (S : E →ₗ[ℝ] E) (hS : LinearMap.ker S = ⊥) :
    ∃ c > 0, ∀ y, c * ‖y‖ ≤ ‖S y‖ := by
  obtain ⟨K, hK, hA⟩ := S.exists_antilipschitzWith hS
  refine ⟨(K : ℝ)⁻¹, by positivity, fun y => ?_⟩
  have h := hA.le_mul_dist y 0
  simp only [dist_zero_right, map_zero] at h
  rw [inv_mul_le_iff₀ (by positivity)]
  exact h

omit [FiniteDimensional ℝ E] in
/-- The two-sided first-order comparison `(1 - η) ‖S z‖ ≤ φ z ≤ (1 + η) ‖S z‖` near `0`. -/
theorem exists_ball_sandwich (S : E →ₗ[ℝ] E) {c : ℝ} (hc : 0 < c)
    (hcS : ∀ y, c * ‖y‖ ≤ ‖S y‖) {φ : E → ℝ}
    (hφ : (fun w => φ w - ‖S w‖) =o[𝓝 0] fun w => w) {η : ℝ} (hη : 0 < η) :
    ∃ ρ > 0, ∀ w, ‖w‖ < ρ → |φ w - ‖S w‖| ≤ η * ‖S w‖ := by
  have h := hφ.def (show 0 < η * c by positivity)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨ρ, hρ, fun w hw => ?_⟩
  have := hball (show dist w 0 < ρ by simpa using hw)
  rw [Real.norm_eq_abs] at this
  calc |φ w - ‖S w‖| ≤ η * c * ‖w‖ := this
    _ = η * (c * ‖w‖) := by ring
    _ ≤ η * ‖S w‖ := by gcongr; exact hcS w

omit [FiniteDimensional ℝ E] in
/-- The rescaled sublevel sets `S_ε = {y | ε y ∈ U, φ (ε y) ≤ ε}` are squeezed between
`‖S y‖ ≤ (1 + η)⁻¹` and `‖S y‖ ≤ (1 - η)⁻¹` for small `ε`. -/
theorem eventually_sandwich (S : E →ₗ[ℝ] E) {c : ℝ} (hc : 0 < c)
    (hcS : ∀ y, c * ‖y‖ ≤ ‖S y‖) {φ : E → ℝ}
    (hφ : (fun w => φ w - ‖S w‖) =o[𝓝 0] fun w => w) :
    ∃ ρ > 0, ∀ U ∈ 𝓝 (0 : E), U ⊆ ball 0 ρ → ∀ η, 0 < η → η ≤ 1 / 2 →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y,
        ((ε • y ∈ U ∧ φ (ε • y) ≤ ε) → ‖S y‖ ≤ (1 - η)⁻¹) ∧
        (‖S y‖ ≤ (1 + η)⁻¹ → (ε • y ∈ U ∧ φ (ε • y) ≤ ε)) := by
  obtain ⟨ρ, hρ, hρs⟩ := exists_ball_sandwich S hc hcS hφ (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨ρ, hρ, fun U hU hUρ η hη hη2 => ?_⟩
  obtain ⟨ρη, hρη, hρηs⟩ := exists_ball_sandwich S hc hcS hφ hη
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  have hε₁ : 0 < c * min r ρη / 2 := by positivity
  filter_upwards [Ioo_mem_nhdsGT hε₁] with ε hε y
  obtain ⟨hε0, hε1⟩ := hε
  have hmin : c * min r ρη / 2 ≤ c * ρη / 2 := by gcongr; exact min_le_right _ _
  have hmin' : c * min r ρη / 2 ≤ c * r / 2 := by gcongr; exact min_le_left _ _
  have hSε : ‖S (ε • y)‖ = ε * ‖S y‖ := by
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hε0]
  have hnε : ‖ε • y‖ = ε * ‖y‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε0]
  constructor
  · rintro ⟨hyU, hφy⟩
    have h1 := hρs (ε • y) (by simpa using hUρ hyU)
    have hle : ‖S (ε • y)‖ ≤ 2 * ε := by
      have := (abs_le.1 h1).1; linarith
    have hsmall : ‖ε • y‖ < ρη := by
      have := hcS (ε • y)
      have hc' : c * ‖ε • y‖ < c * ρη := by linarith
      exact lt_of_mul_lt_mul_left hc' hc.le
    have h2 := hρηs (ε • y) hsmall
    have h3 : (1 - η) * ‖S (ε • y)‖ ≤ ε := by
      have := (abs_le.1 h2).1; nlinarith
    rw [hSε] at h3
    have h4 : ε * ((1 - η) * ‖S y‖) ≤ ε * 1 := by linarith
    have h5 := le_of_mul_le_mul_left h4 hε0
    rw [← one_div, le_div_iff₀ (by linarith)]
    linarith
  · intro hSy
    have hy1 : ‖S y‖ ≤ 1 := hSy.trans (inv_le_one_of_one_le₀ (by linarith))
    have hcy : c * ‖y‖ ≤ 1 := (hcS y).trans hy1
    have hεy : c * ‖ε • y‖ ≤ ε := by
      rw [hnε, mul_left_comm]; exact mul_le_of_le_one_right hε0.le hcy
    have hr' : ‖ε • y‖ < r := by
      have : c * ‖ε • y‖ < c * r := by linarith
      exact lt_of_mul_lt_mul_left this hc.le
    have hρ' : ‖ε • y‖ < ρη := by
      have : c * ‖ε • y‖ < c * ρη := by linarith
      exact lt_of_mul_lt_mul_left this hc.le
    refine ⟨hrU (by simpa using hr'), ?_⟩
    have h2 := hρηs (ε • y) hρ'
    have := (abs_le.1 h2).2
    rw [hSε] at this
    have h4 : (1 + η) * ‖S y‖ ≤ 1 := by
      rw [← one_div, le_div_iff₀ (by linarith)] at hSy
      linarith
    nlinarith

omit [FiniteDimensional ℝ E] in
/-- Hausdorff distance between a set squeezed between two dilates of `K = S⁻¹ B̄(0,1)`
and `K` itself. -/
theorem hausdorffEDist_le_of_squeeze (S : E →ₗ[ℝ] E) {c : ℝ} (hc : 0 < c)
    (hcS : ∀ y, c * ‖y‖ ≤ ‖S y‖) {A : Set E} {a b : ℝ} (ha0 : 0 < a) (ha : a ≤ 1)
    (hb : 1 ≤ b) (h1 : ∀ y ∈ A, ‖S y‖ ≤ b) (h2 : ∀ y, ‖S y‖ ≤ a → y ∈ A) :
    hausdorffEDist A (S ⁻¹' closedBall 0 1) ≤ ENNReal.ofReal (max (b - 1) (1 - a) / c) := by
  have hb0 : 0 < b := by linarith
  have hnorm : ∀ y, ‖y‖ ≤ ‖S y‖ / c := fun y => by
    rw [le_div_iff₀ hc, mul_comm]; exact hcS y
  apply hausdorffEDist_le_of_mem_edist
  · intro x hx
    refine ⟨b⁻¹ • x, ?_, ?_⟩
    · simp only [Set.mem_preimage, mem_closedBall_zero_iff, map_smul, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_of_pos hb0]
      rw [inv_mul_le_iff₀ hb0, mul_one]; exact h1 x hx
    · rw [edist_dist, dist_eq_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      have : x - b⁻¹ • x = (1 - b⁻¹) • x := by rw [sub_smul, one_smul]
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by
        rw [sub_nonneg]; exact inv_le_one_of_one_le₀ hb)]
      calc (1 - b⁻¹) * ‖x‖ ≤ (1 - b⁻¹) * (b / c) := by
            gcongr
            · rw [sub_nonneg]; exact inv_le_one_of_one_le₀ hb
            · exact (hnorm x).trans (by gcongr; exact h1 x hx)
        _ = (b - 1) / c := by field_simp
        _ ≤ max (b - 1) (1 - a) / c := by gcongr; exact le_max_left _ _
  · intro k hk
    simp only [Set.mem_preimage, mem_closedBall_zero_iff] at hk
    refine ⟨a • k, h2 _ ?_, ?_⟩
    · rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ha0]
      calc a * ‖S k‖ ≤ a * 1 := by gcongr
        _ = a := mul_one a
    · rw [edist_dist, dist_eq_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      have : k - a • k = (1 - a) • k := by rw [sub_smul, one_smul]
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      calc (1 - a) * ‖k‖ ≤ (1 - a) * (1 / c) :=
            mul_le_mul_of_nonneg_left ((hnorm k).trans (by gcongr)) (by linarith)
        _ = (1 - a) / c := by ring
        _ ≤ max (b - 1) (1 - a) / c := by gcongr; exact le_max_right _ _

theorem exists_eta (n : ℕ) {l u : ℝ} (hl : l < 1) (hu : 1 < u) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ l < ((1 + η)⁻¹) ^ n ∧ ((1 - η)⁻¹) ^ n < u := by
  have hf : Tendsto (fun η : ℝ => ((1 + η)⁻¹) ^ n) (𝓝 0) (𝓝 1) := by
    have h : ContinuousAt (fun η : ℝ => ((1 + η)⁻¹) ^ n) 0 := by
      apply ContinuousAt.pow
      exact ContinuousAt.inv₀ (f := fun η : ℝ => 1 + η) (by fun_prop) (by norm_num)
    simpa using h.tendsto
  have hg : Tendsto (fun η : ℝ => ((1 - η)⁻¹) ^ n) (𝓝 0) (𝓝 1) := by
    have h : ContinuousAt (fun η : ℝ => ((1 - η)⁻¹) ^ n) 0 := by
      apply ContinuousAt.pow
      exact ContinuousAt.inv₀ (f := fun η : ℝ => 1 - η) (by fun_prop) (by norm_num)
    simpa using h.tendsto
  have h1 := (hf.eventually (lt_mem_nhds hl)).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have h2 := (hg.eventually (gt_mem_nhds hu)).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have h0 : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Set.Ioc 0 (1 / 2) := Ioc_mem_nhdsGT (by norm_num)
  obtain ⟨η, ⟨hη1, hη2⟩, hη3, hη4⟩ := (h0.and (h1.and h2)).exists
  exact ⟨η, hη1, hη2, hη3, hη4⟩

theorem det_ne_zero_ker {S : E →ₗ[ℝ] E} (hdet : LinearMap.det S ≠ 0) : LinearMap.ker S = ⊥ :=
  (LinearMap.isUnit_iff_ker_eq_bot S).1
    ((LinearMap.isUnit_iff_isUnit_det S).2 (isUnit_iff_ne_zero.2 hdet))

section Volume

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem measure_preimage_closedBall {S : E →ₗ[ℝ] E} (hdet : LinearMap.det S ≠ 0) {r : ℝ}
    (hr : 0 ≤ r) :
    μ (S ⁻¹' closedBall 0 r) = ENNReal.ofReal (r ^ finrank ℝ E) * μ (S ⁻¹' closedBall 0 1) := by
  rw [Measure.addHaar_preimage_linearMap μ hdet, Measure.addHaar_preimage_linearMap μ hdet,
    Measure.addHaar_closedBall μ _ hr, Measure.addHaar_closedBall μ _ zero_le_one, one_pow,
    ENNReal.ofReal_one, one_mul, mul_left_comm]

theorem measure_preimage_closedBall_pos {S : E →ₗ[ℝ] E} (hdet : LinearMap.det S ≠ 0) :
    0 < μ (S ⁻¹' closedBall 0 1) := by
  rw [Measure.addHaar_preimage_linearMap μ hdet]
  refine ENNReal.mul_pos ?_ (measure_closedBall_pos μ _ zero_lt_one).ne'
  simpa using hdet

theorem measure_preimage_closedBall_lt_top {S : E →ₗ[ℝ] E} (hdet : LinearMap.det S ≠ 0) :
    μ (S ⁻¹' closedBall 0 1) < ⊤ := by
  rw [Measure.addHaar_preimage_linearMap μ hdet]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top

/-- The abstract form of Proposition 5.3: if `φ w = ‖S w‖ + o(‖w‖)` with `S` invertible, the
rescaled sublevel sets converge to `K = S⁻¹ B̄(0,1)` and their volumes are `∼ |K| ε^n`. -/
theorem tendsto_and_isEquivalent_of_sandwich {S : E →ₗ[ℝ] E} (hdet : LinearMap.det S ≠ 0)
    {φ : E → ℝ} (hφ : (fun w => φ w - ‖S w‖) =o[𝓝 0] fun w => w) :
    ∃ ρ > 0, ∀ U ∈ 𝓝 (0 : E), U ⊆ ball 0 ρ →
      Tendsto (fun ε : ℝ => hausdorffEDist {y | ε • y ∈ U ∧ φ (ε • y) ≤ ε}
        (S ⁻¹' closedBall 0 1)) (𝓝[>] 0) (𝓝 0) ∧
      (fun ε : ℝ => (μ {w | w ∈ U ∧ φ w ≤ ε}).toReal) ~[𝓝[>] 0]
        fun ε => (μ (S ⁻¹' closedBall 0 1)).toReal * ε ^ finrank ℝ E := by
  obtain ⟨c, hc, hcS⟩ := exists_pos_mul_norm_le S (det_ne_zero_ker hdet)
  obtain ⟨ρ, hρ, hsand⟩ := eventually_sandwich S hc hcS hφ
  refine ⟨ρ, hρ, fun U hU hUρ => ⟨?_, ?_⟩⟩
  · rw [ENNReal.tendsto_nhds_zero]
    intro δ hδ
    rcases eq_or_ne δ ⊤ with rfl | hδt
    · exact Eventually.of_forall fun _ => le_top
    have hδr : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hδt
    set η := min (1 / 2) (c * δ.toReal / 2) with hη
    have hη0 : 0 < η := by positivity
    have hη2 : η ≤ 1 / 2 := min_le_left _ _
    have hη3 : η ≤ c * δ.toReal / 2 := min_le_right _ _
    filter_upwards [hsand U hU hUρ η hη0 hη2] with ε hε
    have ha0 : 0 < (1 + η)⁻¹ := by positivity
    have ha : (1 + η)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hb : 1 ≤ (1 - η)⁻¹ := one_le_inv₀ (by linarith) |>.2 (by linarith)
    refine (hausdorffEDist_le_of_squeeze S hc hcS ha0 ha hb (fun y hy => (hε y).1 hy)
      (fun y hy => (hε y).2 hy)).trans ?_
    rw [← ENNReal.ofReal_toReal hδt]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ hc]
    have e1 : (1 - η)⁻¹ - 1 ≤ 2 * η := by
      rw [inv_eq_one_div, div_sub_one (by linarith), div_le_iff₀ (by linarith)]
      linarith [mul_le_mul_of_nonneg_left hη2 hη0.le]
    have e2 : 1 - (1 + η)⁻¹ ≤ 2 * η := by
      rw [inv_eq_one_div, one_sub_div (by linarith), div_le_iff₀ (by linarith)]
      linarith [mul_nonneg hη0.le hη0.le]
    have := max_le e1 e2
    linarith
  · have hK0 := measure_preimage_closedBall_pos μ hdet
    have hKt := measure_preimage_closedBall_lt_top μ hdet
    have hKr : 0 < (μ (S ⁻¹' closedBall 0 1)).toReal := ENNReal.toReal_pos hK0.ne' hKt.ne
    refine isEquivalent_of_tendsto_one ?_
    have key : ∀ η : ℝ, 0 < η → η ≤ 1 / 2 → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ((1 + η)⁻¹) ^ finrank ℝ E ≤ (μ {w | w ∈ U ∧ φ w ≤ ε}).toReal /
          ((μ (S ⁻¹' closedBall 0 1)).toReal * ε ^ finrank ℝ E) ∧
        (μ {w | w ∈ U ∧ φ w ≤ ε}).toReal /
          ((μ (S ⁻¹' closedBall 0 1)).toReal * ε ^ finrank ℝ E) ≤ ((1 - η)⁻¹) ^ finrank ℝ E := by
      intro η hη0 hη2
      filter_upwards [hsand U hU hUρ η hη0 hη2, self_mem_nhdsWithin] with ε hε hεpos
      have hεpos : 0 < ε := hεpos
      have hAeq : {w | w ∈ U ∧ φ w ≤ ε} = ε • {y | ε • y ∈ U ∧ φ (ε • y) ≤ ε} := by
        ext w
        rw [Set.mem_smul_set_iff_inv_smul_mem₀ hεpos.ne']
        simp [smul_smul, mul_inv_cancel₀ hεpos.ne']
      have hμA : μ {w | w ∈ U ∧ φ w ≤ ε} =
          ENNReal.ofReal (ε ^ finrank ℝ E) * μ {y | ε • y ∈ U ∧ φ (ε • y) ≤ ε} := by
        rw [hAeq, Measure.addHaar_smul_of_nonneg μ hεpos.le]
      have ha0 : 0 ≤ (1 + η)⁻¹ := by positivity
      have hb0 : 0 ≤ (1 - η)⁻¹ := by
        have : 0 < 1 - η := by linarith
        positivity
      have hlow : μ (S ⁻¹' closedBall 0 (1 + η)⁻¹) ≤ μ {y | ε • y ∈ U ∧ φ (ε • y) ≤ ε} :=
        measure_mono fun y hy => (hε y).2 (by simpa using hy)
      have hup : μ {y | ε • y ∈ U ∧ φ (ε • y) ≤ ε} ≤ μ (S ⁻¹' closedBall 0 (1 - η)⁻¹) :=
        measure_mono fun y hy => by simpa using (hε y).1 hy
      rw [measure_preimage_closedBall μ hdet ha0] at hlow
      rw [measure_preimage_closedBall μ hdet hb0] at hup
      have hfin := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := (1 - η)⁻¹ ^ finrank ℝ E)) hKt
      have hAt := (hup.trans_lt hfin).ne
      have hlow' := ENNReal.toReal_mono hAt hlow
      have hup' := ENNReal.toReal_mono hfin.ne hup
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hlow' hup'
      rw [hμA, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      have hεn : 0 < ε ^ finrank ℝ E := by positivity
      constructor
      · rw [le_div_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hlow' hεn.le]
      · rw [div_le_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hup' hεn.le]
    rw [tendsto_order]
    constructor
    · intro l hl
      obtain ⟨η, hη0, hη2, hη3, -⟩ := exists_eta (finrank ℝ E) hl (show (1 : ℝ) < 2 by norm_num)
      filter_upwards [key η hη0 hη2] with ε hε
      exact hη3.trans_le hε.1
    · intro u hu
      obtain ⟨η, hη0, hη2, -, hη4⟩ :=
        exists_eta (finrank ℝ E) (show (0 : ℝ) < 1 by norm_num) hu
      filter_upwards [key η hη0 hη2] with ε hε
      exact hε.2.trans_lt hη4

end Volume

end Sandwich

end HRT.Shape

open MeasureTheory Metric Filter Topology Asymptotics Module
open scoped Pointwise

namespace HRT.Shape

variable {d : ℕ}

theorem norm_sq_sum_real_smul {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (c : ι → ℝ) (v : ι → H) :
    ‖∑ i, c i • v i‖ ^ 2 = ∑ i, ∑ j, c i * c j * (inner ℂ (v i) (v j)).re := by
  have h : ∑ i, c i • v i = ∑ i, (c i : ℂ) • v i := by simp [Complex.coe_smul]
  rw [h, norm_sq_eq_re_inner (𝕜 := ℂ), sum_inner, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left, inner_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_right, Complex.conj_ofReal, RCLike.re_to_complex, ← mul_assoc,
    ← Complex.ofReal_mul, Complex.re_ofReal_mul]

theorem dotProduct_mulVec_of {ι : Type*} [Fintype ι] (c : ι → ℝ) (g : ι → ι → ℝ) :
    dotProduct c ((Matrix.of g).mulVec c) = ∑ i, ∑ j, c i * c j * g i j := by
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The coordinate vectors of phase space, in the order used by `nondegMatrix`. -/
def phaseBasis (i : Fin d ⊕ Fin d) : Phase d :=
  Sum.elim (fun l => WithLp.toLp 2 (EuclideanSpace.single l (1 : ℝ), 0))
    (fun l => WithLp.toLp 2 (0, EuclideanSpace.single l (1 : ℝ))) i

theorem coordE_phaseBasis (i : Fin d ⊕ Fin d) :
    coordE (phaseBasis i) = EuclideanSpace.single i (1 : ℝ) := by
  ext j
  rw [coordE_apply]
  rcases i with i | i <;> rcases j with j | j <;>
    simp [phaseBasis, PiLp.single_apply]

theorem sum_coordE_smul (w : Phase d) :
    ∑ i, (WithLp.ofLp (coordE w)) i • phaseBasis i = w := by
  apply (coordE (d := d)).injective
  rw [map_sum]
  simp_rw [map_smul, coordE_phaseBasis]
  conv_rhs => rw [← (EuclideanSpace.basisFun (Fin d ⊕ Fin d) ℝ).sum_repr (coordE w)]
  simp

end HRT.Shape

namespace HRT.Shape

open MeasureTheory Metric Filter Topology Asymptotics Module
open scoped Pointwise

variable {d : ℕ}

theorem norm_sqrtPhase {M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ} (hM : M.PosSemidef)
    (w : Phase d) :
    ‖sqrtPhase hM.1 w‖ ^ 2 =
      dotProduct (WithLp.ofLp (coordE w)) (M.mulVec (WithLp.ofLp (coordE w))) := by
  rw [← norm_sq_sqrtMap hM, sqrtPhase]
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.norm_map]
  rfl

end HRT.Shape

end

end
