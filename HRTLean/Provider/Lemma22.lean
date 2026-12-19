module

public import Mathlib
public import HRTLean.Frozen.Defs.GramEig
import HRTLean.Frozen.GramEigSpec

/-!
# Provider for `HRT.gramEig_le_sum_infDist_sq` (Lemma 2.2)

Source route (L332-L342): with `T c = ∑ cⱼ vⱼ` and `G = T*T`, `∑ⱼ dist(vⱼ, V)² = tr G - tr(P_V T T* P_V)`
and Ky Fan's maximum principle bounds the second trace by the `m` largest eigenvalues.

Lean route (same mathematics, no operator traces):
* `gₖ = ∑ⱼ (uₖ)ⱼ vⱼ` along the Gram eigenvectors `uₖ` is an orthogonal family with
  `‖gₖ‖² = λₖ` (`inner_sum_eigenvectorBasis_smul`), and the unitary change of coefficients gives
  `∑ⱼ dist(vⱼ, V)² = ∑ₖ ‖gₖ - P_V gₖ‖² = ∑ₖ λₖ - ∑ₖ ‖P_V gₖ‖²` (`sum_norm_sq_sum_smul`).
* Ky Fan for the orthogonal family (`sum_norm_starProjection_sq_le`): the weights
  `wₖ = ‖P_V gₖ‖² / λₖ ∈ [0, 1]` sum to at most `dim V ≤ m` (Bessel,
  `sum_norm_inner_sq_div_le`), and the threshold `t = λ_{m+1}` gives
  `∑ₖ ‖P_V gₖ‖² ≤ ∑_{i ≤ m} λᵢ`.
-/

public section

noncomputable section

open MeasureTheory Filter Metric

namespace HRT.Provider

open HRT

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Completeness relation for an orthonormal basis `u` of `ℂ^N` (the matrix whose columns are
the `u k` is unitary): `∑ₖ conj (u k i) * u k j = δᵢⱼ`. -/
theorem sum_conj_mul_eq_ite {N : ℕ} (u : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N)))
    (i j : Fin N) : ∑ k, (starRingEnd ℂ) (u k i) * u k j = if i = j then 1 else 0 := by
  have h := u.sum_inner_mul_inner (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
  simp only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, map_one,
    one_mul] at h
  simp_rw [mul_comm ((starRingEnd ℂ) _)]
  rw [h]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- A unitary change of coefficients preserves `∑ ‖·‖²`: for an orthonormal basis `u` of `ℂ^N`
and any family `a`, `∑ₖ ‖∑ⱼ u k j • a j‖² = ∑ⱼ ‖a j‖²`. -/
theorem sum_norm_sq_sum_smul {N : ℕ} (u : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N)))
    (a : Fin N → H) :
    ∑ k, ‖∑ j, (u k j) • a j‖ ^ 2 = ∑ j, ‖a j‖ ^ 2 := by
  have hC : ∑ k, inner ℂ (∑ j, (u k j) • a j) (∑ j, (u k j) • a j) = ∑ j, inner ℂ (a j) (a j) := by
    simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right]
    calc ∑ k, ∑ i, ∑ j, (starRingEnd ℂ) (u k i) * (u k j * inner ℂ (a i) (a j))
        = ∑ i, ∑ j, (∑ k, (starRingEnd ℂ) (u k i) * u k j) * inner ℂ (a i) (a j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ i, inner ℂ (a i) (a i) := by
          simp_rw [sum_conj_mul_eq_ite, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
            Finset.mem_univ, ite_true]
  have := congrArg RCLike.re hC
  simpa only [map_sum, inner_self_eq_norm_sq] using this

/-- The combinations `gₖ = ∑ⱼ (uₖ)ⱼ vⱼ` of the vectors along the eigenvectors `uₖ` of the Gram
matrix are pairwise orthogonal with `‖gₖ‖² = λₖ` (unsorted eigenvalues). -/
theorem inner_sum_eigenvectorBasis_smul {N : ℕ} (v : Fin N → H) (k l : Fin N) :
    inner ℂ (∑ j, ((Matrix.isHermitian_gram ℂ v).eigenvectorBasis k j) • v j)
      (∑ j, ((Matrix.isHermitian_gram ℂ v).eigenvectorBasis l j) • v j) =
      if k = l then (((Matrix.isHermitian_gram ℂ v).eigenvalues k : ℝ) : ℂ) else 0 := by
  set hA := Matrix.isHermitian_gram ℂ v
  set u := hA.eigenvectorBasis
  simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  have hmv : ∀ i, ∑ j, inner ℂ (v i) (v j) * u l j = (hA.eigenvalues l : ℂ) * u l i := by
    intro i
    have := congrFun (hA.mulVec_eigenvectorBasis l) i
    simpa [Matrix.mulVec, dotProduct, Matrix.gram_apply, RCLike.real_smul_eq_coe_smul (K := ℂ)]
      using this
  calc ∑ i, ∑ j, (starRingEnd ℂ) (u k i) * (u l j * inner ℂ (v i) (v j))
      = ∑ i, (starRingEnd ℂ) (u k i) * ∑ j, inner ℂ (v i) (v j) * u l j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = (hA.eigenvalues l : ℂ) * inner ℂ (u k) (u l) := by
        simp_rw [hmv, PiLp.inner_apply, RCLike.inner_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by
        rw [orthonormal_iff_ite.mp u.orthonormal k l]
        split_ifs with h
        · subst h; simp
        · simp

/-- Bessel's inequality for an orthogonal family with `‖gₖ‖² = λₖ`:
`∑ₖ |⟪gₖ, y⟫|² / λₖ ≤ ‖y‖²` (terms with `λₖ = 0` vanish since `x / 0 = 0`). -/
theorem sum_norm_inner_sq_div_le {N : ℕ} (g : Fin N → H) (lam : Fin N → ℝ)
    (hg : ∀ k l, inner ℂ (g k) (g l) = if k = l then (lam k : ℂ) else 0) (y : H) :
    ∑ k, ‖inner ℂ (g k) y‖ ^ 2 / lam k ≤ ‖y‖ ^ 2 := by
  classical
  have hlam : ∀ k, 0 ≤ lam k := by
    intro k
    have h : ‖g k‖ ^ 2 = lam k := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hg k k]; simp
    rw [← h]; positivity
  set s := Finset.univ.filter (fun k : Fin N => lam k ≠ 0) with hs
  let c : Fin N → ℝ := fun k => (Real.sqrt (lam k))⁻¹
  have hc : ∀ k, lam k ≠ 0 → c k ^ 2 * lam k = 1 := by
    intro k hk
    simp only [c, inv_pow, Real.sq_sqrt (hlam k)]
    exact inv_mul_cancel₀ hk
  let e : s → H := fun k => ((c k : ℝ) : ℂ) • g k
  have he : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    rintro ⟨k, hk⟩ ⟨l, hl⟩
    simp only [e, inner_smul_left, inner_smul_right, hg, Complex.conj_ofReal, Subtype.mk.injEq]
    split_ifs with h
    · subst h
      have hk' : lam k ≠ 0 := (Finset.mem_filter.mp hk).2
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← sq, hc k hk',
        Complex.ofReal_one]
    · simp
  have hB := he.sum_inner_products_le (s := Finset.univ) (x := y)
  calc ∑ k, ‖inner ℂ (g k) y‖ ^ 2 / lam k
      = ∑ k ∈ s, ‖inner ℂ (g k) y‖ ^ 2 / lam k := by
        rw [hs, Finset.sum_filter_of_ne]
        intro k _ hk h0
        exact hk (by rw [h0, div_zero])
    _ = ∑ k : s, ‖inner ℂ (e k) y‖ ^ 2 := by
        rw [← Finset.sum_coe_sort s]
        refine Finset.sum_congr rfl fun ⟨k, hk⟩ _ => ?_
        have hk' : lam k ≠ 0 := (Finset.mem_filter.mp hk).2
        simp only [e, inner_smul_left, Complex.conj_ofReal, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, mul_pow, sq_abs]
        rw [div_eq_mul_inv, mul_comm]
        congr 1
        have := hc k hk'
        field_simp
        linarith [this]
    _ ≤ ‖y‖ ^ 2 := hB

/-- Ky Fan's maximum principle in the form used here: for an orthogonal family with
`‖gₖ‖² = λₖ`, a subspace `V` and any threshold `t ≥ 0`,
`∑ₖ ‖P_V gₖ‖² ≤ t · dim V + ∑ₖ max (λₖ - t) 0` (the weights `‖P_V gₖ‖² / λₖ` lie in `[0, 1]`
and sum to at most `dim V` by Bessel). -/
theorem sum_norm_starProjection_sq_le {N : ℕ} (g : Fin N → H) (lam : Fin N → ℝ)
    (hg : ∀ k l, inner ℂ (g k) (g l) = if k = l then (lam k : ℂ) else 0)
    (V : Submodule ℂ H) [FiniteDimensional ℂ V] (t : ℝ) (ht : 0 ≤ t) :
    ∑ k, ‖V.starProjection (g k)‖ ^ 2 ≤
      t * Module.finrank ℂ V + ∑ k, max (lam k - t) 0 := by
  classical
  have hnorm : ∀ k, ‖g k‖ ^ 2 = lam k := by
    intro k
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hg k k]; simp
  set b := stdOrthonormalBasis ℂ V
  -- ‖P y‖^2 = ∑_a ‖⟪b a, y⟫‖^2
  have hP : ∀ y : H, ‖V.starProjection y‖ ^ 2 = ∑ a, ‖inner ℂ ((b a : V) : H) y‖ ^ 2 := by
    intro y
    have h1 : ‖V.starProjection y‖ = ‖V.orthogonalProjectionOnto y‖ := by
      rw [Submodule.starProjection_apply, Submodule.norm_coe]
    rw [h1, ← b.sum_sq_norm_inner_right]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  -- weights
  set w : Fin N → ℝ := fun k => ‖V.starProjection (g k)‖ ^ 2 / lam k
  have hw : ∑ k, w k ≤ Module.finrank ℂ V := by
    calc ∑ k, w k = ∑ a, ∑ k, ‖inner ℂ (g k) ((b a : V) : H)‖ ^ 2 / lam k := by
          simp only [w, hP, Finset.sum_div]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
          rw [← norm_inner_symm]
      _ ≤ ∑ _a : Fin (Module.finrank ℂ V), (1 : ℝ) := by
          refine Finset.sum_le_sum fun a _ => ?_
          have := sum_norm_inner_sq_div_le g lam hg ((b a : V) : H)
          rwa [Submodule.norm_coe, b.orthonormal.1 a, one_pow] at this
      _ = Module.finrank ℂ V := by simp
  have hpt : ∀ k, ‖V.starProjection (g k)‖ ^ 2 ≤ t * w k + max (lam k - t) 0 := by
    intro k
    have hx0 : 0 ≤ ‖V.starProjection (g k)‖ ^ 2 := by positivity
    have hxl : ‖V.starProjection (g k)‖ ^ 2 ≤ lam k := by
      rw [← hnorm k]
      gcongr
      exact V.norm_starProjection_apply_le (g k)
    rcases eq_or_lt_of_le (show 0 ≤ lam k from (hnorm k) ▸ by positivity) with h0 | hpos
    · have : ‖V.starProjection (g k)‖ ^ 2 = 0 := le_antisymm (h0 ▸ hxl) hx0
      rw [this]
      exact add_nonneg (mul_nonneg ht (by simp [w, this])) (le_max_right _ _)
    · have hwk : w k * lam k = ‖V.starProjection (g k)‖ ^ 2 := by
        simp only [w]; field_simp
      have hw1 : w k ≤ 1 := by simp only [w]; rw [div_le_one hpos]; exact hxl
      have hw0 : 0 ≤ w k := by simp only [w]; positivity
      rcases le_total t (lam k) with htl | hlt
      · rw [max_eq_left (by linarith)]
        nlinarith
      · nlinarith [le_max_right (lam k - t) 0]
  calc ∑ k, ‖V.starProjection (g k)‖ ^ 2 ≤ ∑ k, (t * w k + max (lam k - t) 0) :=
        Finset.sum_le_sum fun k _ => hpt k
    _ = t * ∑ k, w k + ∑ k, max (lam k - t) 0 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ t * Module.finrank ℂ V + ∑ k, max (lam k - t) 0 := by gcongr

/-- Lemma 2.2 (`lem:kyfan`). -/
theorem gramEig_le_sum_infDist_sq [CompleteSpace H] {N : ℕ} (v : Fin N → H) (m : ℕ) (hm : m < N)
    (V : Submodule ℂ H) [FiniteDimensional ℂ V] (hV : Module.finrank ℂ V ≤ m) :
    gramEig v ⟨m, hm⟩ ≤ ∑ i : Fin N with m ≤ i.val, gramEig v i ∧
      ∑ i : Fin N with m ≤ i.val, gramEig v i ≤ ∑ j, infDist (v j) (V : Set H) ^ 2 := by
  classical
  obtain ⟨hanti, hnn, -⟩ := HRT.gramEig_spec v
  refine ⟨Finset.single_le_sum (f := gramEig v) (fun i _ => hnn i)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩), ?_⟩
  set hA := Matrix.isHermitian_gram ℂ v
  set u := hA.eigenvectorBasis
  set lam := hA.eigenvalues
  set g : Fin N → H := fun k => ∑ j, (u k j) • v j with hgdef
  have hg : ∀ k l, inner ℂ (g k) (g l) = if k = l then (lam k : ℂ) else 0 :=
    inner_sum_eigenvectorBasis_smul v
  have hnorm : ∀ k, ‖g k‖ ^ 2 = lam k := by
    intro k
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hg k k]; simp
  set P := V.starProjection
  -- distances
  have hdist : ∀ x : H, infDist x (V : Set H) = ‖x - P x‖ := fun x => by
    rw [← V.dist_starProjection_eq_infDist, dist_eq_norm]
  have hsum : ∑ j, infDist (v j) (V : Set H) ^ 2 = ∑ k, ‖g k - P (g k)‖ ^ 2 := by
    simp_rw [hdist]
    rw [← sum_norm_sq_sum_smul u (fun j => v j - P (v j))]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [g, map_sum, map_smul, smul_sub, Finset.sum_sub_distrib]
  have hpyth : ∀ x : H, ‖x - P x‖ ^ 2 = ‖x‖ ^ 2 - ‖P x‖ ^ 2 := by
    intro x
    have h := Submodule.norm_sq_eq_add_norm_sq_projection x V
    have h1 : ‖V.orthogonalProjectionOnto x‖ = ‖P x‖ := by
      rw [Submodule.starProjection_apply, Submodule.norm_coe]
    have h2 : ‖Vᗮ.orthogonalProjectionOnto x‖ = ‖x - P x‖ := by
      rw [← Submodule.norm_coe, ← Submodule.starProjection_apply,
        Submodule.starProjection_orthogonal_val]
    rw [h1, h2] at h
    linarith
  -- reindexing to sorted order
  set σ : Fin N ≃ Fin N :=
    (finCongr (Fintype.card_fin N).symm).trans (Fintype.equivOfCardEq (Fintype.card_fin _))
  have hσ : ∀ k, lam (σ k) = gramEig v k := by
    intro k
    simp [lam, σ, Matrix.IsHermitian.eigenvalues, gramEig]
  set t := gramEig v ⟨m, hm⟩
  have ht : 0 ≤ t := hnn _
  have hKF := sum_norm_starProjection_sq_le g lam hg V t ht
  have hmax : ∑ k, max (lam k - t) 0 = ∑ i : Fin N with i.val < m, gramEig v i - m * t := by
    rw [← σ.sum_comp]
    simp_rw [hσ]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N => i.val < m)]
    have h1 : ∀ i ∈ Finset.univ.filter (fun i : Fin N => i.val < m),
        max (gramEig v i - t) 0 = gramEig v i - t := by
      intro i hi
      have : i ≤ ⟨m, hm⟩ := Fin.le_def.mpr (le_of_lt (Finset.mem_filter.mp hi).2)
      exact max_eq_left (by linarith [hanti this])
    have h2 : ∀ i ∈ Finset.univ.filter (fun i : Fin N => ¬ i.val < m),
        max (gramEig v i - t) 0 = 0 := by
      intro i hi
      have : (⟨m, hm⟩ : Fin N) ≤ i := Fin.le_def.mpr (not_lt.mp (Finset.mem_filter.mp hi).2)
      exact max_eq_right (by linarith [hanti this])
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const_zero, add_zero,
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Fin.card_filter_val_lt,
      min_eq_right hm.le]
  have htot : ∑ k, lam k = ∑ i, gramEig v i := by
    rw [← σ.sum_comp]; simp_rw [hσ]
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N => i.val < m)
    (gramEig v)
  have hfilt : ∑ i : Fin N with ¬ i.val < m, gramEig v i =
      ∑ i : Fin N with m ≤ i.val, gramEig v i := by
    simp_rw [not_lt]
  rw [hsum]
  simp_rw [hpyth, hnorm]
  rw [Finset.sum_sub_distrib, htot]
  have hfr : t * (Module.finrank ℂ V : ℝ) ≤ t * m :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hV) ht
  linarith

end HRT.Provider

end

end
