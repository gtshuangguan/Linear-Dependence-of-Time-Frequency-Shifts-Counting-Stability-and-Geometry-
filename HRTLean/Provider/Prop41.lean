module

public import Mathlib
public import HRTLean.Frozen.Defs.DecayRadius
public import HRTLean.Frozen.Defs.EffExceptionalSet
public import HRTLean.Frozen.Defs.ExceptionalSet
public import HRTLean.Frozen.Defs.GramEig
import HRTLean.Frozen.GramEigSpec
import HRTLean.Infra.Gabor
import HRTLean.Provider.Lemma22

/-!
# Provider for `HRT.effExceptionalSet_subset_iUnion_closedEBall` (Proposition 4.1)

Source route (L844-L858): with `T c = ∑ cₖ π(zₖ) f` and `P_V = T G⁻¹ T*`,
`1 - dist(π(z) f, V)² = ⟪G⁻¹ b, b⟫ ≤ ‖b‖² / λ_min(G)`, `bₖ = ⟪π(z) f, π(zₖ) f⟫`, so some
`|V_f f(z - zₖ)|² ≥ (1 - ε²) λ_min / m`, and the definition of `R_f` finishes.

Lean route (PR-10): the same bound in the form `λ_min (1 - dist²) ≤ ‖b‖²`
(`gramEig_last_mul_sub_infDist_sq_le`), proved by Cauchy-Schwarz and the Rayleigh bound
`gramEig_last_mul_le` instead of `G⁻¹`. It does not divide by `λ_min`, so linear independence
is not used.
-/

public section

noncomputable section

open MeasureTheory Filter Metric

namespace HRT.Provider

open HRT

section Gram

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Rayleigh lower bound for the smallest Gram eigenvalue: `λ_N(G) ∑ |cⱼ|² ≤ ‖∑ cⱼ vⱼ‖²`
(expand `c` in the orthonormal eigenbasis of `G`). -/
theorem gramEig_last_mul_le {N : ℕ} (v : Fin N → H) (hN : 0 < N) (c : Fin N → ℂ) :
    gramEig v ⟨N - 1, by omega⟩ * ∑ j, ‖c j‖ ^ 2 ≤ ‖∑ j, c j • v j‖ ^ 2 := by
  classical
  obtain ⟨hanti, hnn, -⟩ := HRT.gramEig_spec v
  set hA := Matrix.isHermitian_gram ℂ v
  set u := hA.eigenvectorBasis
  set lam := hA.eigenvalues
  set g : Fin N → H := fun k => ∑ j, (u k j) • v j with hgdef
  have hg : ∀ k l, inner ℂ (g k) (g l) = if k = l then (lam k : ℂ) else 0 :=
    inner_sum_eigenvectorBasis_smul v
  set α : Fin N → ℂ := fun k => ∑ j, (starRingEnd ℂ) (u k j) * c j
  have hc : ∀ j, c j = ∑ k, α k * u k j := by
    intro j
    simp only [α, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc, mul_comm (c _), ← mul_assoc, ← Finset.sum_mul, sum_conj_mul_eq_ite,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hsum : ∑ j, c j • v j = ∑ k, α k • g k := by
    simp_rw [g, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hc j, Finset.sum_smul]
  have hnormsq : ‖∑ k, α k • g k‖ ^ 2 = ∑ k, ‖α k‖ ^ 2 * lam k := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right, hg, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, RCLike.conj_mul]
    norm_cast
    simp [-Complex.ofReal_pow]
  have hpars : ∑ k, ‖α k‖ ^ 2 = ∑ j, ‖c j‖ ^ 2 := by
    have h := u.sum_sq_norm_inner_right (WithLp.toLp 2 c)
    rw [EuclideanSpace.norm_sq_eq] at h
    have hα : ∀ k, inner ℂ (u k) (WithLp.toLp 2 c) = α k := by
      intro k
      simp only [α, PiLp.inner_apply, RCLike.inner_apply]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    simp_rw [hα] at h
    exact h
  have hlam : ∀ k, gramEig v ⟨N - 1, by omega⟩ ≤ lam k := by
    intro k
    have h1 : lam k = gramEig v (Fin.cast (Fintype.card_fin N)
        ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm k)) := by
      simp [lam, gramEig, Matrix.IsHermitian.eigenvalues]
    rw [h1]
    have h2 := Fin.isLt ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))).symm k)
    simp only [Fintype.card_fin] at h2
    exact hanti (Fin.le_def.mpr (by simp; omega))
  rw [hsum, hnormsq, ← hpars, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hlam k) (by positivity)

/-- The projection bound of the proof of Proposition 4.1 (L845-L851), without inverting `G`:
for `V = span{wₖ}`, `λ_min(G) (‖x‖² - dist(x, V)²) = λ_min(G) ‖P_V x‖² ≤ ∑ₖ |⟪wₖ, x⟫|²`.
Write `P_V x = ∑ cₖ wₖ`; then `‖P_V x‖² = ⟪P_V x, x⟫ ≤ ‖c‖ ‖b‖` (Cauchy-Schwarz, `bₖ = ⟪wₖ, x⟫`)
and `λ_min ‖c‖² ≤ ‖P_V x‖²` (Rayleigh). -/
theorem gramEig_last_mul_sub_infDist_sq_le {N : ℕ} (w : Fin N → H) (hN : 0 < N) (x : H) :
    gramEig w ⟨N - 1, by omega⟩ *
        (‖x‖ ^ 2 - infDist x (Submodule.span ℂ (Set.range w) : Set H) ^ 2) ≤
      ∑ k, ‖inner ℂ (w k) x‖ ^ 2 := by
  set V := Submodule.span ℂ (Set.range w)
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range w)
  have hpyth : ‖x‖ ^ 2 - infDist x (V : Set H) ^ 2 = ‖V.starProjection x‖ ^ 2 := by
    have h := Submodule.norm_sq_eq_add_norm_sq_projection x V
    have h1 : ‖V.orthogonalProjectionOnto x‖ = ‖V.starProjection x‖ := by
      rw [Submodule.starProjection_apply, Submodule.norm_coe]
    have h2 : ‖Vᗮ.orthogonalProjectionOnto x‖ = infDist x (V : Set H) := by
      rw [← Submodule.norm_coe, ← Submodule.starProjection_apply,
        Submodule.starProjection_orthogonal_val, ← V.dist_starProjection_eq_infDist, dist_eq_norm]
    rw [h1, h2] at h
    linarith
  rw [hpyth]
  set y := V.starProjection x with hy
  have hyV : y ∈ V := V.starProjection_apply_mem x
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hyV
  have hyx : inner ℂ y x = ((‖y‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : V.starProjection y = y := Submodule.starProjection_eq_self_iff.mpr hyV
    calc inner ℂ y x = inner ℂ (V.starProjection y) x := by rw [h1]
      _ = inner ℂ y (V.starProjection x) := Submodule.inner_starProjection_left_eq_right _ _ _
      _ = ((‖y‖ ^ 2 : ℝ) : ℂ) := by rw [← hy, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have hCS : ‖y‖ ^ 2 ≤ ∑ k, ‖c k‖ * ‖inner ℂ (w k) x‖ := by
    have : ‖y‖ ^ 2 = ‖inner ℂ y x‖ := by
      rw [hyx, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [this, ← hc, sum_inner]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
    rw [inner_smul_left, norm_mul, RCLike.norm_conj]
  have hCS2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => ‖c k‖) (fun k => ‖inner ℂ (w k) x‖)
  have hR := gramEig_last_mul_le w hN c
  rw [hc] at hR
  set lam := gramEig w ⟨N - 1, by omega⟩
  have hlam : 0 ≤ lam := (HRT.gramEig_spec w).2.1 _
  set C := ∑ k, ‖c k‖ ^ 2
  set B := ∑ k, ‖inner ℂ (w k) x‖ ^ 2
  set Y := ‖y‖ ^ 2
  have hY : 0 ≤ Y := by positivity
  have hB : 0 ≤ B := by positivity
  have hC : 0 ≤ C := by positivity
  have h1 : Y ^ 2 ≤ C * B := by
    calc Y ^ 2 ≤ (∑ k, ‖c k‖ * ‖inner ℂ (w k) x‖) ^ 2 := by
          gcongr
      _ ≤ C * B := hCS2
  rcases eq_or_lt_of_le hY with h0 | hpos
  · rw [← h0, mul_zero]; exact hB
  · nlinarith [mul_le_mul_of_nonneg_right hR hB]

end Gram

variable {d : ℕ}

/-- Proposition 4.1 (`prop:localization`). The linear independence hypothesis and `d ≥ 1` are not
needed by the argument (route PR-10). -/
theorem effExceptionalSet_subset_iUnion_closedEBall (_hd : 1 ≤ d) (f : L2 d) (hf : ‖f‖ = 1)
    {m : ℕ} (hm : 1 ≤ m) (z : Fin m → Phase d)
    (_hz : LinearIndependent ℂ (fun k => tfShift (z k) f)) :
    (∀ ε : ℝ, 0 ≤ ε → ε < 1 →
      effExceptionalSet f (Submodule.span ℂ (Set.range fun k => tfShift (z k) f)) ε ⊆
        ⋃ k, closedEBall (z k) (decayRadius f (Real.sqrt
          ((1 - ε ^ 2) * gramEig (fun k => tfShift (z k) f) ⟨m - 1, by omega⟩ / m)))) ∧
    ∀ z₀ ∈ exceptionalSet f (Submodule.span ℂ (Set.range fun k => tfShift (z k) f)),
      infEDist z₀ (Set.range z) ≤ decayRadius f (Real.sqrt
        (gramEig (fun k => tfShift (z k) f) ⟨m - 1, by omega⟩ / m)) := by
  set w : Fin m → L2 d := fun k => tfShift (z k) f with hwdef
  set V := Submodule.span ℂ (Set.range w)
  set lam := gramEig w ⟨m - 1, by omega⟩
  have hlam : 0 ≤ lam := (HRT.gramEig_spec w).2.1 _
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  -- the localization step, for any ε ≥ 0 with membership in E_ε
  have key : ∀ ε : ℝ, 0 ≤ ε → ∀ x ∈ effExceptionalSet f V ε, ∃ k,
      edist x (z k) ≤ decayRadius f (Real.sqrt ((1 - ε ^ 2) * lam / m)) := by
    intro ε hε x hx
    have hx' : infDist (tfShift x f) (V : Set (L2 d)) ≤ ε := hx
    have hnorm : ‖tfShift x f‖ = 1 := by rw [LinearIsometry.norm_map, hf]
    have hB := gramEig_last_mul_sub_infDist_sq_le w (by omega) (tfShift x f)
    rw [hnorm, one_pow] at hB
    have hd2 : infDist (tfShift x f) (V : Set (L2 d)) ^ 2 ≤ ε ^ 2 :=
      pow_le_pow_left₀ infDist_nonneg hx' 2
    have hsum : ∑ _k : Fin m, (1 - ε ^ 2) * lam / m ≤ ∑ k, ‖inner ℂ (w k) (tfShift x f)‖ ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_div_cancel₀ _ hm0.ne']
      nlinarith
    obtain ⟨k, -, hk⟩ := Finset.exists_le_of_sum_le
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) hsum
    refine ⟨k, ?_⟩
    have hmod : ‖inner ℂ (w k) (tfShift x f)‖ = ‖stft f f (x - z k)‖ := by
      rw [hwdef, norm_inner_tfShift_tfShift_eq, stft, norm_inner_symm]
    rw [hmod] at hk
    have ht : Real.sqrt ((1 - ε ^ 2) * lam / m) ≤ ‖stft f f (x - z k)‖ := by
      calc Real.sqrt ((1 - ε ^ 2) * lam / m) ≤ Real.sqrt (‖stft f f (x - z k)‖ ^ 2) :=
            Real.sqrt_le_sqrt hk
        _ = ‖stft f f (x - z k)‖ := Real.sqrt_sq (norm_nonneg _)
    rw [eDist_eq_eNorm_sub]
    exact le_iSup₂ (f := fun (w : Phase d) (_ : Real.sqrt ((1 - ε ^ 2) * lam / m) ≤
      ‖stft f f w‖) => ‖w‖ₑ) (x - z k) ht
  refine ⟨fun ε hε0 _ x hx => ?_, fun z₀ hz₀ => ?_⟩
  · obtain ⟨k, hk⟩ := key ε hε0 x hx
    exact Set.mem_iUnion.mpr ⟨k, hk⟩
  · have hmem : z₀ ∈ effExceptionalSet f V 0 := by
      show infDist (tfShift z₀ f) (V : Set (L2 d)) ≤ 0
      rw [infDist_zero_of_mem (show tfShift z₀ f ∈ (V : Set (L2 d)) from hz₀)]
    obtain ⟨k, hk⟩ := key 0 le_rfl z₀ hmem
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, one_mul] at hk
    exact (infEDist_le_edist_of_mem (Set.mem_range_self k)).trans hk

end HRT.Provider

end

end
