module

public import Mathlib
public import HRTLean.Frozen.Defs.Ellipsoid
public import HRTLean.Frozen.Defs.MemH1
public import HRTLean.Frozen.Defs.NondegMatrix
public import HRTLean.Frozen.Defs.ExceptionalSet
public import HRTLean.Frozen.Defs.EffExceptionalSet
public import HRTLean.Infra.Ellipsoid
public import HRTLean.Infra.ExcDist
public import HRTLean.Infra.TFShiftDeriv

/-!
# Provider for `HRT.tendsto_hausdorffEDist_ellipsoid` (Proposition 5.3)

Source route (l.1308-1374), Lean route PR-19. `prop53_of_differentiableAt` proves the statement
assuming only that `z ↦ π(z₀ + z) f` is differentiable at `0`: with `D` the derivative,
`dist(π(z₀ + z) f, V)² = ‖P_{V^⊥} D z‖² + o(|z|²) = ⟨M_{z₀} z, z⟩ + o(|z|²)`, and the ellipsoid
sandwich of `HRT.Infra.Ellipsoid` gives the Hausdorff limit and the volume asymptotics. The export
supplies differentiability from `H¹` and `|x| f ∈ L²`
(`HRT.Shape.differentiableAt_tfShift_add_of_memSobolev`).
The hypotheses `1 ≤ d` and `‖f‖ = 1` of the frozen statement are not used.
-/

@[expose] public section

noncomputable section

open HRT.ExcDist

namespace HRT.Shape

open MeasureTheory Metric Filter Topology Asymptotics Module
open scoped Pointwise

variable {d : ℕ}

/-- Proposition 5.3, assuming only differentiability of the shift map at `z₀`. -/
theorem prop53_of_differentiableAt (f : L2 d)
    {m : ℕ} (hm : 2 ≤ m) (V : Submodule ℂ (L2 d)) (hV : Module.finrank ℂ V = m)
    (z₀ : Phase d) (hz₀ : z₀ ∈ exceptionalSet f V)
    (hdiff : DifferentiableAt ℝ (fun w : Phase d => tfShift (z₀ + w) f) 0)
    (hM : (nondegMatrix f V z₀).PosDef) :
    ∃ ρ > 0, ∀ U ∈ 𝓝 (0 : Phase d), U ⊆ ball 0 ρ →
      Tendsto (fun ε : ℝ => hausdorffEDist
          ((fun z => ε⁻¹ • (z - z₀)) '' (effExceptionalSet f V ε ∩ {z | z - z₀ ∈ U}))
          (ellipsoid (nondegMatrix f V z₀))) (𝓝[>] 0) (𝓝 0) ∧
      (fun ε : ℝ => (volume (effExceptionalSet f V ε ∩ {z | z - z₀ ∈ U})).toReal) ~[𝓝[>] 0]
        fun ε => (volume (ball (0 : Phase d) 1)).toReal *
          (nondegMatrix f V z₀).det ^ (-(1 / 2 : ℝ)) * ε ^ (2 * d) := by
  have : FiniteDimensional ℂ V := Module.finite_of_finrank_pos (by omega)
  have : ContinuousSMul ℝ (Phase d) := IsBoundedSMul.continuousSMul
  set F : Phase d → L2 d := fun w => tfShift (z₀ + w) f with hFdef
  have hF : HasFDerivAt F (fderiv ℝ F 0) 0 := hdiff.hasFDerivAt
  set M := nondegMatrix f V z₀ with hMdef
  set S := sqrtPhase hM.1 with hSdef
  have hdet : LinearMap.det S ≠ 0 := by
    rw [hSdef, det_sqrtPhase, prod_sqrt_eigenvalues hM]
    exact (Real.sqrt_pos.2 hM.det_pos).ne'
  -- the projected derivative and the Gram identity
  have hLS : ∀ w, ‖Vᗮ.starProjection (fderiv ℝ F 0 w)‖ = ‖S w‖ := by
    intro w
    have h1 : Vᗮ.starProjection (fderiv ℝ F 0 w) =
        ∑ i, (WithLp.ofLp (coordE w)) i • Vᗮ.starProjection (fderiv ℝ F 0 (phaseBasis i)) := by
      conv_lhs => rw [← sum_coordE_smul w]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
      exact (Vᗮ.starProjection.toLinearMap.restrictScalars ℝ).map_smul _ _
    have h2 : ‖Vᗮ.starProjection (fderiv ℝ F 0 w)‖ ^ 2 = ‖S w‖ ^ 2 := by
      have h3 := norm_sq_sum_real_smul (fun i => (WithLp.ofLp (coordE w)) i)
        (fun i => Vᗮ.starProjection (fderiv ℝ F 0 (phaseBasis i)))
      rw [h1]
      refine (Eq.trans ?_ h3).trans ?_
      · rfl
      rw [norm_sqrtPhase hM.posSemidef, hMdef, nondegMatrix, dotProduct_mulVec_of]
      rfl
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2
  set φ : Phase d → ℝ := fun w => infDist (F w) (V : Set (L2 d)) with hφdef
  have hφP : ∀ w, φ w = ‖Vᗮ.starProjection (F w)‖ := fun w => by
    show infDist (F w) (V : Set (L2 d)) = _
    rw [← V.dist_starProjection_eq_infDist, dist_eq_norm,
      Submodule.starProjection_orthogonal_val]
  have hP0 : Vᗮ.starProjection (F 0) = 0 :=
    Submodule.starProjection_orthogonal_apply_eq_zero
      (by simp only [hFdef, add_zero]; exact hz₀)
  have hφ : (fun w => φ w - ‖S w‖) =o[𝓝 0] fun w => w := by
    have h := hasFDerivAt_iff_isLittleO_nhds_zero.1 hF
    refine IsBigO.trans_isLittleO ?_ h
    refine IsBigO.of_bound 1 (Eventually.of_forall fun w => ?_)
    rw [one_mul, Real.norm_eq_abs, hφP, ← hLS, zero_add]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [← map_sub, show F w - fderiv ℝ F 0 w = F w - F 0 - fderiv ℝ F 0 w + F 0 by abel,
      map_add, hP0, add_zero]
    exact Submodule.norm_starProjection_apply_le _ _
  obtain ⟨ρ, hρ, hmain⟩ := tendsto_and_isEquivalent_of_sandwich volume hdet hφ
  refine ⟨ρ, hρ, fun U hU hUρ => ?_⟩
  obtain ⟨h1, h2⟩ := hmain U hU hUρ
  have hK : ellipsoid M = S ⁻¹' closedBall 0 1 := ellipsoid_eq_preimage hM.posSemidef
  constructor
  · rw [hK]
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε : 0 < ε := hε
    congr 1
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_inter_iff, effExceptionalSet]
    constructor
    · rintro ⟨hyU, hφy⟩
      refine ⟨z₀ + ε • y, ⟨?_, ?_⟩, ?_⟩
      · simpa [hφdef, hFdef] using hφy
      · simpa using hyU
      · simp [smul_smul, inv_mul_cancel₀ hε.ne']
    · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
      have e : ε • ε⁻¹ • (z - z₀) = z - z₀ := by simp [smul_smul, mul_inv_cancel₀ hε.ne']
      refine ⟨by rw [e]; exact hz2, ?_⟩
      simpa [hφdef, hFdef, e] using hz1
  · have hset : ∀ ε, effExceptionalSet f V ε ∩ {z | z - z₀ ∈ U} =
        (fun z => z + -z₀) ⁻¹' {w | w ∈ U ∧ φ w ≤ ε} := by
      intro ε
      ext z
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, effExceptionalSet,
        hφdef, hFdef, ← sub_eq_add_neg, add_sub_cancel]
      tauto
    have hvol : ∀ ε, (volume (effExceptionalSet f V ε ∩ {z | z - z₀ ∈ U})).toReal =
        (volume {w | w ∈ U ∧ φ w ≤ ε}).toReal := fun ε => by
      rw [hset, measure_preimage_add_right]
    have hKvol : (volume (S ⁻¹' closedBall (0 : Phase d) 1)).toReal =
        (volume (ball (0 : Phase d) 1)).toReal * M.det ^ (-(1 / 2 : ℝ)) := by
      rw [← hK, volume_ellipsoid hM, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (Real.rpow_nonneg hM.det_pos.le _), mul_comm]
    simp_rw [hvol]
    convert h2 using 2 with ε
    rw [hKvol, HRT.finrank_phase]

end HRT.Shape

namespace HRT.Provider

open MeasureTheory Metric Filter Topology Asymptotics

variable {d : ℕ}

/-- Proposition 5.3 (`prop:ellipsoid`), route PR-19. -/
theorem tendsto_hausdorffEDist_ellipsoid (_hd : 1 ≤ d) (f : L2 d) (_hf : ‖f‖ = 1)
    (hH1 : memH1 f) (hx : MemLp (fun x : Rd d => (‖x‖ : ℂ) * (f : Rd d → ℂ) x) 2 volume)
    {m : ℕ} (hm : 2 ≤ m) (V : Submodule ℂ (L2 d)) (hV : Module.finrank ℂ V = m)
    (z₀ : Phase d) (hz₀ : z₀ ∈ exceptionalSet f V) (hM : (nondegMatrix f V z₀).PosDef) :
    ∃ ρ > 0, ∀ U ∈ 𝓝 (0 : Phase d), U ⊆ ball 0 ρ →
      Tendsto (fun ε : ℝ => hausdorffEDist
          ((fun z => ε⁻¹ • (z - z₀)) '' (effExceptionalSet f V ε ∩ {z | z - z₀ ∈ U}))
          (ellipsoid (nondegMatrix f V z₀))) (𝓝[>] 0) (𝓝 0) ∧
      (fun ε : ℝ => (volume (effExceptionalSet f V ε ∩ {z | z - z₀ ∈ U})).toReal) ~[𝓝[>] 0]
        fun ε => (volume (ball (0 : Phase d) 1)).toReal *
          (nondegMatrix f V z₀).det ^ (-(1 / 2 : ℝ)) * ε ^ (2 * d) :=
  HRT.Shape.prop53_of_differentiableAt f hm V hV z₀ hz₀
    (HRT.Shape.differentiableAt_tfShift_add_of_memSobolev f hH1 hx z₀) hM

end HRT.Provider

end

end
