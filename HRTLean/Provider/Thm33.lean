module

public import Mathlib
public import HRTLean.Frozen.Defs.GramBeta
public import HRTLean.Frozen.Defs.Stft
import HRTLean.Infra.ExpSum
import HRTLean.Infra.Gabor
import HRTLean.Infra.GramBeta
public import HRTLean.Infra.Moyal

/-!
# Provider for `HRT.posSemidef_projGram_sub_gramBeta` (Theorem 3.3)

Source route (L413-L494): `⟨Ac, c⟩ = ∫ |V_f f(w)|² |F(w)|² dw` with `F = ∑ c_j e^{2πi σ(z_j, ·)}`
(eq:cAc); restricting to the cube `Q = [-s, s]^{2d} ⊆ B(0, r)`, `s = r/√(2d)`, gives
`⟨Ac, c⟩ ≥ κ² ‖F‖²_{L²(Q)}` (eq:cube); the cutoff-function argument bounds `‖F‖²_{L²(Q)}` below by
`β/κ² · ∑ |c_j|²`.

Lean:
* (eq:cAc) is `HRT.Moyal.sum_conj_mul_norm_stft_sq`. The source obtains it from the Hilbert–Schmidt
  Plancherel identity (eq:fwp) for `T = ∑ c_j P_{z_j}`; the Lean proof expands the quadratic form
  and integrates the identity `∫ |V_f f(w)|² e^{2πi σ(z,w)} dw = |V_f f(z)|²`, which follows from
  Moyal's identity (both proved in `HRTLean.Infra.Moyal` from Mathlib's `L²` Plancherel theorem).
  No Hilbert–Schmidt operators are used. Recorded as route PR-14 in `docs/DEVIATIONS.md`.
* `ν_j = J z_j` is sent to `ℝ^{d+d}` by the isometry `HRT.Moyal.phaseEuclid`, which also carries
  `ℝ^d × ℝ^d` onto `ℝ^{d+d}` preserving Lebesgue measure, so `Q` is the preimage of
  `HRT.ExpSum.cube (d + d) s` and `⟪ν_j, ·⟫ = σ(z_j, ·)`.
* The exponential-sum bound is `HRT.ExpSum.expSum_lower_bound`, with the source's constant;
  `HRT.gramBeta_eq` matches it with `gramBeta`.

The hypotheses `‖f‖ = 1` and `κ < 1` of the frozen statement are not used by the proof.
-/

public section

noncomputable section

open MeasureTheory
open HRT.Moyal

namespace HRT.Provider

variable {d : ℕ}

/-- Lower bound: `β ∑ |c_j|² ≤ ∫ |V_f f|² |F|²`, from the exponential-sum bound on the cube
`[-s, s]^{2d}` with `s = r / √(2d)`, which lies in the ball of radius `r`. -/
theorem gramBeta_mul_le_integral (hd : 1 ≤ d) (f : L2 d) {κ r : ℝ} (hκ0 : 0 < κ) (hr : 0 < r)
    (hfr : ∀ w : Phase d, ‖w‖ ≤ r → κ ≤ ‖stft f f w‖) {N : ℕ} (hN : 1 ≤ N) {δ : ℝ}
    (hδ : 0 < δ) (Z : Fin N → Phase d) (hZ : ∀ i j, i ≠ j → δ ≤ dist (Z i) (Z j))
    (c : Fin N → ℂ) :
    gramBeta d N r κ δ * ∑ j, ‖c j‖ ^ 2 ≤
      ∫ p, ‖V f f p‖ ^ 2 * ‖esum Z c p‖ ^ 2 ∂(volume.prod volume) := by
  have hn0 : (0 : ℝ) < ((d + d : ℕ) : ℝ) := by
    have : 1 ≤ d + d := by omega
    exact_mod_cast this
  have hsq : 0 < Real.sqrt ((d + d : ℕ) : ℝ) := Real.sqrt_pos.2 hn0
  have hs : 0 < r / Real.sqrt ((d + d : ℕ) : ℝ) := div_pos hr hsq
  let L := phaseEuclid d
  let T : Rd d × Rd d → (Fin (d + d) → ℝ) := fun p => WithLp.ofLp (L (WithLp.toLp 2 p))
  have hT : MeasurePreserving T (volume.prod volume) volume :=
    (PiLp.volume_preserving_ofLp (Fin (d + d))).comp
      (L.measurePreserving.comp (WithLp.volume_preserving_toLp (Rd d) (Rd d)))
  let Tm : (Rd d × Rd d) ≃ᵐ (Fin (d + d) → ℝ) :=
    (MeasurableEquiv.toLp 2 (Rd d × Rd d)).trans
      (L.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 (Fin (d + d) → ℝ)).symm)
  have hTe : MeasurableEmbedding T := Tm.measurableEmbedding
  let ν : Fin N → EuclideanSpace ℝ (Fin (d + d)) := fun k => L (phaseJ (Z k))
  have hν : ∀ i j, i ≠ j → δ ≤ dist (ν i) (ν j) := fun i j hij => by
    simp only [ν, LinearIsometryEquiv.dist_map, dist_phaseJ]
    exact hZ i j hij
  have hF : ∀ p, esum Z c p = ExpSum.Fsum c ν (T p) := by
    intro p
    simp only [esum, ExpSum.Fsum, ExpSum.ex, ech, T, ν, WithLp.toLp_ofLp,
      LinearIsometryEquiv.inner_map_map, inner_phaseJ]
  have hcube : MeasurableSet (ExpSum.cube (d + d) (r / Real.sqrt ((d + d : ℕ) : ℝ))) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  set S := T ⁻¹' ExpSum.cube (d + d) (r / Real.sqrt ((d + d : ℕ) : ℝ)) with hS
  have hSm : MeasurableSet S := hT.measurable hcube
  have hSr : ∀ p ∈ S, κ ^ 2 ≤ ‖V f f p‖ ^ 2 := by
    intro p hp
    have hle : ‖(WithLp.toLp 2 p : Phase d)‖ ≤ r := by
      have h1 : ‖(WithLp.toLp 2 p : Phase d)‖ = ‖(WithLp.toLp 2 (T p) :
          EuclideanSpace ℝ (Fin (d + d)))‖ := by
        simp only [T, WithLp.toLp_ofLp, LinearIsometryEquiv.norm_map]
      rw [h1]
      refine (norm_le_of_abs_le hs.le _ fun k => ?_).trans_eq ?_
      · have hk := Set.mem_univ_pi.1 hp k
        exact abs_le.2 ⟨hk.1, hk.2⟩
      · field_simp
    exact pow_le_pow_left₀ hκ0.le (hfr _ hle) 2
  have hexp := ExpSum.expSum_lower_bound hN hs hδ ν hν c
  have hInt := integrable_norm_V_sq_mul_norm_esum_sq f Z c
  rw [gramBeta_eq hd hN hr hδ, mul_assoc]
  calc κ ^ 2 * (1 / N * (2 * (r / Real.sqrt ((d + d : ℕ) : ℝ)) / ((N : ℝ) + 1) ^ 2) ^ (d + d) /
        (1 + Real.sqrt ((d + d : ℕ) : ℝ) * N / (4 * (r / Real.sqrt ((d + d : ℕ) : ℝ))) / δ) ^
          (2 * (N - 1)) * ∑ j, ‖c j‖ ^ 2)
      ≤ κ ^ 2 * ∫ y in ExpSum.cube (d + d) (r / Real.sqrt ((d + d : ℕ) : ℝ)),
          ‖ExpSum.Fsum c ν y‖ ^ 2 := by
        gcongr
    _ = κ ^ 2 * ∫ p in S, ‖ExpSum.Fsum c ν (T p)‖ ^ 2 ∂(volume.prod volume) := by
        rw [hS, hT.setIntegral_preimage_emb hTe (fun y => ‖ExpSum.Fsum c ν y‖ ^ 2)]
    _ = ∫ p in S, κ ^ 2 * ‖esum Z c p‖ ^ 2 ∂(volume.prod volume) := by
        rw [← integral_const_mul]
        simp only [hF]
    _ ≤ ∫ p in S, ‖V f f p‖ ^ 2 * ‖esum Z c p‖ ^ 2 ∂(volume.prod volume) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun p => by positivity) hInt.integrableOn ?_
        refine (ae_restrict_iff' hSm).2 (Filter.Eventually.of_forall fun p hp => ?_)
        exact mul_le_mul_of_nonneg_right (hSr p hp) (by positivity)
    _ ≤ ∫ p, ‖V f f p‖ ^ 2 * ‖esum Z c p‖ ^ 2 ∂(volume.prod volume) :=
        setIntegral_le_integral hInt (ae_of_all _ fun p => by positivity)

open scoped ComplexOrder Matrix in
/-- Theorem 3.3 (`thm:gram-projections`): `β > 0` and `A - β I` is positive semidefinite. -/
theorem posSemidef_projGram_sub_gramBeta (hd : 1 ≤ d) (f : L2 d) (_hf : ‖f‖ = 1) {κ r : ℝ}
    (hκ0 : 0 < κ) (_hκ1 : κ < 1) (hr : 0 < r) (hfr : ∀ w : Phase d, ‖w‖ ≤ r → κ ≤ ‖stft f f w‖)
    {N : ℕ} (hN : 2 ≤ N) {δ : ℝ} (hδ : 0 < δ) (Z : Fin N → Phase d)
    (hZ : ∀ i j, i ≠ j → δ ≤ dist (Z i) (Z j)) :
    0 < gramBeta d N r κ δ ∧
      (Matrix.of (fun i j => ((‖inner ℂ (tfShift (Z i) f) (tfShift (Z j) f)‖ ^ 2 : ℝ) : ℂ)) -
        ((gramBeta d N r κ δ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef := by
  refine ⟨gramBeta_pos hd (by omega) hκ0 hr hδ, ?_⟩
  set β := gramBeta d N r κ δ
  set A := Matrix.of (fun i j => ((‖inner ℂ (tfShift (Z i) f) (tfShift (Z j) f)‖ ^ 2 : ℝ) : ℂ))
  have hA : ∀ i j, A i j = ((‖stft f f (Z j - Z i)‖ ^ 2 : ℝ) : ℂ) := by
    intro i j
    simp only [A, Matrix.of_apply, norm_inner_tfShift_tfShift_eq, stft, norm_inner_symm]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.IsHermitian.ext fun i j => ?_, fun x => ?_⟩
  · simp only [A, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply,
      star_sub, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [norm_inner_symm]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  · have key := sum_conj_mul_norm_stft_sq f Z x
    have hlow := gramBeta_mul_le_integral hd f hκ0 hr hfr (by omega) hδ Z hZ x
    have e1 : star x ⬝ᵥ (A *ᵥ x) =
        ((∫ p, ‖V f f p‖ ^ 2 * ‖esum Z x p‖ ^ 2 ∂(volume.prod volume) : ℝ) : ℂ) := by
      rw [← key]
      simp only [dotProduct, Matrix.mulVec, hA, Pi.star_apply, Complex.star_def]
    have e2 : star x ⬝ᵥ x = ((∑ j, ‖x j‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']
      push_cast
      rfl
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, e1, e2, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
    exact Complex.zero_le_real.2 (sub_nonneg.2 hlow)

end HRT.Provider

end

end
