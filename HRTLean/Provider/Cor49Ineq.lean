module

public import Mathlib
public import HRTLean.Frozen.Defs.GramBeta
public import HRTLean.Frozen.Defs.Stft
import HRTLean.Frozen.GramEigSpec
import HRTLean.Frozen.Lemma22
import HRTLean.Frozen.Thm33
import HRTLean.Provider.Prop46

/-!
# Provider for `HRT.sum_infDist_sq_ge_gramBeta` (Corollary 4.9, inequality (eq:dist-sum))

Source route (L1119-L1129): with `u = π(z_j) f` and `v = P_V u`,
`‖P_{z_j} - P_V P_{z_j} P_V‖²_HS = 1 - ‖v‖⁴ ≤ 2 dist(π(z_j) f, V)²`; Lemma 2.2 applied to the
`P_{z_j}` in the Hilbert–Schmidt class with the subspace `End(V)` (dimension at most `m²`), and
`A ≥ β I` from Theorem 3.3, give `(N - m²) β ≤ 2 ∑ dist(π(z_j) f, V)²`.

Lean (route PR-13): Mathlib has no Hilbert–Schmidt space on `L²`. All operators involved map the
finite-dimensional space `W = V + span{π(z_j) f}` into itself and vanish on `W^⊥`, so they are
represented by their matrices in an orthonormal basis `b` of `W`, as vectors of
`EuclideanSpace ℂ (ι × ι)` (`rankOneCoord`): `x ⊗ y*` has entries `⟪b_k, x⟫ conj ⟪b_l, y⟫`, and
`⟪x ⊗ x*, y ⊗ y*⟫ = |⟪x, y⟫|²` (`inner_rankOneCoord`), which is the Hilbert–Schmidt inner product
of the rank-one projections. `End(V)` is the span of the `b_s ⊗ b_t*` over an orthonormal basis of
`V`. The eigenvalue bound `λ_i(A) ≥ β` comes from `A - βI ≥ 0` through a Riesz bound
(`riesz_of_posSemidef`, `le_gramEig_last_of_riesz`) and the ordering of `gramEig`.

The export `sum_infDist_sq_ge_gramBeta` applies `sum_infDist_sq_ge_of_posSemidef` to the conclusion
of the sealed Theorem 3.3 (`HRT.posSemidef_projGram_sub_gramBeta`).
-/

public section

noncomputable section

open Metric Matrix

namespace HRT.Provider

open HRT

section RankOne

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Coordinates, in the family `b`, of the rank-one operator `x ⊗ y*`
(entry `(k, l)` is `⟪b k, x⟫ · conj ⟪b l, y⟫`). -/
noncomputable def rankOneCoord {ι : Type*} [Fintype ι] (b : ι → E) (x y : E) :
    EuclideanSpace ℂ (ι × ι) :=
  WithLp.toLp 2 (fun p => inner ℂ (b p.1) x * starRingEnd ℂ (inner ℂ (b p.2) y))

theorem inner_rankOneCoord {W : Submodule ℂ E} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ W) {x y x' y' : E} (hx : x ∈ W) (hy : y ∈ W) (hx' : x' ∈ W)
    (hy' : y' ∈ W) :
    inner ℂ (rankOneCoord (fun k => (b k : E)) x y) (rankOneCoord (fun k => (b k : E)) x' y') =
      inner ℂ x x' * inner ℂ y' y := by
  have h1 := b.sum_inner_mul_inner (⟨x, hx⟩ : W) ⟨x', hx'⟩
  have h2 := b.sum_inner_mul_inner (⟨y', hy'⟩ : W) ⟨y, hy⟩
  simp only [Submodule.coe_inner] at h1 h2
  rw [← h1, ← h2, Finset.sum_mul_sum, ← Finset.sum_product']
  simp only [rankOneCoord, PiLp.inner_apply, RCLike.inner_apply, map_mul, RCLike.conj_conj,
    Finset.univ_product_univ]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← inner_conj_symm y' (b p.2 : E), ← inner_conj_symm x (b p.1 : E)]
  ring


theorem rankOneCoord_sum {ι κ : Type*} [Fintype ι] (b : ι → E) (s : Finset κ) (a c : κ → ℂ)
    (x y : κ → E) :
    rankOneCoord b (∑ i ∈ s, a i • x i) (∑ j ∈ s, c j • y j) =
      ∑ i ∈ s, ∑ j ∈ s, (a i * starRingEnd ℂ (c j)) • rankOneCoord b (x i) (y j) := by
  ext p
  simp [rankOneCoord, inner_sum, inner_smul_right, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- `x ⊗ x*` for `x ∈ V` lies in the span of the `b_s ⊗ b_t*` over an orthonormal basis of `V`. -/
theorem rankOneCoord_mem_span {ι : Type*} [Fintype ι] (b : ι → E) (V : Submodule ℂ E)
    [FiniteDimensional ℂ V] {v : E} (hv : v ∈ V) :
    rankOneCoord b v v ∈ Submodule.span ℂ (Set.range fun st :
      Fin (Module.finrank ℂ V) × Fin (Module.finrank ℂ V) =>
        rankOneCoord b ((stdOrthonormalBasis ℂ V st.1 : V) : E)
          ((stdOrthonormalBasis ℂ V st.2 : V) : E)) := by
  set bV := stdOrthonormalBasis ℂ V
  have hrep : v = ∑ s, inner ℂ (bV s : E) v • (bV s : E) := by
    have h := congrArg (fun x : V => (x : E)) (bV.sum_repr' ⟨v, hv⟩)
    simpa [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_inner] using h.symm
  rw [hrep, rankOneCoord_sum]
  refine Submodule.sum_mem _ fun s _ => Submodule.sum_mem _ fun t _ => ?_
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(s, t), rfl⟩)

theorem infDist_rankOneCoord_sq_le {W : Submodule ℂ E} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ W) (V : Submodule ℂ E) [FiniteDimensional ℂ V] (hVW : V ≤ W)
    {u : E} (hu : u ∈ W) (hu1 : ‖u‖ = 1) (F : Submodule ℂ (EuclideanSpace ℂ (ι × ι)))
    (hF : ∀ v ∈ V, rankOneCoord (fun k => (b k : E)) v v ∈ F) :
    infDist (rankOneCoord (fun k => (b k : E)) u u) (F : Set _) ^ 2 ≤
      2 * infDist u (V : Set E) ^ 2 := by
  set Φ := fun x : E => rankOneCoord (fun k => (b k : E)) x x
  set v := V.starProjection u
  have hvV : v ∈ V := V.starProjection_apply_mem u
  have hvW : v ∈ W := hVW hvV
  have huv : inner ℂ u v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    have h0 : inner ℂ v (u - v) = 0 :=
      Submodule.inner_right_of_mem_orthogonal hvV (V.sub_starProjection_mem_orthogonal u)
    rw [inner_sub_right, sub_eq_zero] at h0
    rw [← inner_conj_symm, h0, inner_self_eq_norm_sq_to_K]
    simp
  have hnorm : ∀ x ∈ W, ‖Φ x‖ ^ 2 = ‖x‖ ^ 4 := fun x hx => by
    rw [@norm_sq_eq_re_inner ℂ, inner_rankOneCoord b hx hx hx hx, inner_self_eq_norm_sq_to_K]
    rw [← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.ofReal_re]
    ring
  have hvu : inner ℂ v u = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm, huv]
    simp
  have hcross : RCLike.re (inner ℂ (Φ u) (Φ v)) = (‖v‖ ^ 2) ^ 2 := by
    have h := inner_rankOneCoord b hu hu hvW hvW
    rw [huv, hvu] at h
    rw [show Φ u = rankOneCoord (fun k => (b k : E)) u u from rfl, h]
    simp only [← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re]
    ring
  have hd1 : dist u v ^ 2 = 1 - ‖v‖ ^ 2 := by
    rw [dist_eq_norm, norm_sub_sq (𝕜 := ℂ), huv, hu1, RCLike.re_to_complex, Complex.ofReal_re]
    ring
  have hdist : infDist u (V : Set E) = dist u v := (V.dist_starProjection_eq_infDist u).symm
  have hle : infDist (Φ u) (F : Set _) ≤ dist (Φ u) (Φ v) :=
    infDist_le_dist_of_mem (hF v hvV)
  have hd2 : dist (Φ u) (Φ v) ^ 2 = 1 - (‖v‖ ^ 2) ^ 2 := by
    rw [dist_eq_norm, norm_sub_sq (𝕜 := ℂ), hnorm u hu, hnorm v hvW, hcross, hu1]
    ring
  have ha0 : 0 ≤ ‖v‖ ^ 2 := by positivity
  have ha1 : ‖v‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg (dist u v)]
  have h0 : 0 ≤ infDist (Φ u) (F : Set _) := infDist_nonneg
  calc infDist (Φ u) (F : Set _) ^ 2 ≤ dist (Φ u) (Φ v) ^ 2 := by gcongr
    _ = 1 - (‖v‖ ^ 2) ^ 2 := hd2
    _ ≤ 2 * (1 - ‖v‖ ^ 2) := by nlinarith
    _ = 2 * infDist u (V : Set E) ^ 2 := by rw [hdist, hd1]

open scoped ComplexOrder in
theorem riesz_of_posSemidef {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {N : ℕ}
    (v : Fin N → H) (A : Matrix (Fin N) (Fin N) ℂ) (hA : ∀ i j, inner ℂ (v i) (v j) = A i j)
    {β : ℝ} (hpsd : (A - (β : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef) (c : Fin N → ℂ) :
    β * ∑ j, ‖c j‖ ^ 2 ≤ ‖∑ j, c j • v j‖ ^ 2 := by
  have h := hpsd.dotProduct_mulVec_nonneg c
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul] at h
  have hq : star c ⬝ᵥ A *ᵥ c = inner ℂ (∑ j, c j • v j) (∑ j, c j • v j) := by
    rw [sum_inner]
    simp only [inner_sum, inner_smul_left, inner_smul_right, hA, dotProduct, Matrix.mulVec,
      Finset.mul_sum, Pi.star_apply, RCLike.star_def]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hre := (Complex.le_def.mp h).1
  have hS : (inner ℂ (∑ j, c j • v j) (∑ j, c j • v j)).re = ‖∑ j, c j • v j‖ ^ 2 := by
    rw [← RCLike.re_to_complex]
    exact inner_self_eq_norm_sq _
  have hc : (star c ⬝ᵥ c).re = ∑ j, ‖c j‖ ^ 2 := by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hq, Complex.sub_re, Complex.zero_re, smul_eq_mul, Complex.re_ofReal_mul, hS, hc] at hre
  linarith

theorem card_filter_le_val (N k : ℕ) :
    (Finset.univ.filter (fun i : Fin N => k ≤ i.val)).card = N - k := by
  have h : (Finset.univ.filter (fun i : Fin N => k ≤ i.val)).map Fin.valEmbedding =
      Finset.Ico k N := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hi, i.isLt⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨x, h2⟩, h1, rfl⟩
  rw [← Finset.card_map, h, Nat.card_Ico]

open scoped ComplexOrder in
/-- Corollary 4.9, inequality (eq:dist-sum), from the conclusion `A ≥ βI` of Theorem 3.3:
the rank-one projections `P_{u_i}` are embedded in a finite-dimensional Hilbert–Schmidt space,
where Lemma 2.2 applies with the subspace `End(V)` of dimension at most `m²`. -/
theorem sum_infDist_sq_ge_of_posSemidef {N : ℕ} (u : Fin N → E) (hu : ∀ i, ‖u i‖ = 1) {β : ℝ}
    (hpsd : (Matrix.of (fun i j => ((‖inner ℂ (u i) (u j)‖ ^ 2 : ℝ) : ℂ)) -
      (β : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef)
    (V : Submodule ℂ E) [FiniteDimensional ℂ V] {m : ℕ} (hV : Module.finrank ℂ V ≤ m)
    (hmN : m ^ 2 < N) :
    ((N : ℝ) - m ^ 2) / 2 * β ≤ ∑ i, infDist (u i) (V : Set E) ^ 2 := by
  classical
  set W : Submodule ℂ E := V ⊔ Submodule.span ℂ (Set.range u)
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range u)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range u)
  have : FiniteDimensional ℂ W := Submodule.finiteDimensional_sup _ _
  set b := stdOrthonormalBasis ℂ W
  set n := Module.finrank ℂ W
  set p := Module.finrank ℂ V
  set bV := stdOrthonormalBasis ℂ V
  set w : Fin N → EuclideanSpace ℂ (Fin n × Fin n) :=
    fun i => rankOneCoord (fun k => (b k : E)) (u i) (u i)
  set F : Submodule ℂ (EuclideanSpace ℂ (Fin n × Fin n)) := Submodule.span ℂ (Set.range
    fun st : Fin p × Fin p => rankOneCoord (fun k => (b k : E)) ((bV st.1 : V) : E)
      ((bV st.2 : V) : E))
  have hFdim : Module.finrank ℂ F ≤ m ^ 2 := by
    refine (finrank_range_le_card _).trans ?_
    rw [Fintype.card_prod, Fintype.card_fin, sq]
    exact Nat.mul_le_mul hV hV
  have hVW : V ≤ W := le_sup_left
  have huW : ∀ i, u i ∈ W := fun i =>
    Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩)
  have hgram : ∀ i j, inner ℂ (w i) (w j) =
      Matrix.of (fun i j => ((‖inner ℂ (u i) (u j)‖ ^ 2 : ℝ) : ℂ)) i j := fun i j => by
    rw [inner_rankOneCoord b (huW i) (huW i) (huW j) (huW j), ← inner_conj_symm (u j) (u i),
      Complex.mul_conj', Matrix.of_apply, Complex.ofReal_pow]
  have hN : 0 < N := by omega
  have hlast : β ≤ gramEig w ⟨N - 1, by omega⟩ :=
    le_gramEig_last_of_riesz w hN (riesz_of_posSemidef w _ hgram hpsd)
  have hall : ∀ i, β ≤ gramEig w i := fun i =>
    hlast.trans ((gramEig_spec w).1 (Fin.mk_le_mk.mpr (by omega)))
  obtain ⟨-, hKF⟩ := gramEig_le_sum_infDist_sq w (m ^ 2) hmN F hFdim
  have hlow : ((N : ℝ) - m ^ 2) * β ≤
      ∑ i : Fin N with m ^ 2 ≤ i.val, gramEig w i := by
    calc ((N : ℝ) - m ^ 2) * β = ∑ i : Fin N with m ^ 2 ≤ i.val, β := by
          rw [Finset.sum_const, card_filter_le_val, nsmul_eq_mul, Nat.cast_sub hmN.le]
          push_cast
          ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => hall i
  have hdist : ∑ j, infDist (w j) (F : Set _) ^ 2 ≤ ∑ j, 2 * infDist (u j) (V : Set E) ^ 2 :=
    Finset.sum_le_sum fun j _ => infDist_rankOneCoord_sq_le b V hVW (huW j) (hu j) F
      fun v hv => rankOneCoord_mem_span _ V hv
  rw [← Finset.mul_sum] at hdist
  linarith

end RankOne

section Export

variable {d : ℕ}

/-- Corollary 4.9, inequality (eq:dist-sum). -/
theorem sum_infDist_sq_ge_gramBeta (hd : 1 ≤ d) (f : L2 d) (hf : ‖f‖ = 1) {κ r : ℝ}
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hr : 0 < r) (hfr : ∀ w : Phase d, ‖w‖ ≤ r → κ ≤ ‖stft f f w‖)
    {N : ℕ} (hN : 2 ≤ N) {δ : ℝ} (hδ : 0 < δ) (Z : Fin N → Phase d)
    (hZ : ∀ i j, i ≠ j → δ ≤ dist (Z i) (Z j)) (V : Submodule ℂ (L2 d)) [FiniteDimensional ℂ V]
    {m : ℕ} (hV : Module.finrank ℂ V ≤ m) (hmN : m ^ 2 < N) :
    ((N : ℝ) - m ^ 2) / 2 * gramBeta d N r κ δ ≤
      ∑ i, infDist (tfShift (Z i) f) (V : Set (L2 d)) ^ 2 :=
  sum_infDist_sq_ge_of_posSemidef (fun i => tfShift (Z i) f)
    (fun i => by rw [LinearIsometry.norm_map, hf])
    (HRT.posSemidef_projGram_sub_gramBeta hd f hf hκ0 hκ1 hr hfr hN hδ Z hZ).2 V hV hmN

end Export

end HRT.Provider

end

end
