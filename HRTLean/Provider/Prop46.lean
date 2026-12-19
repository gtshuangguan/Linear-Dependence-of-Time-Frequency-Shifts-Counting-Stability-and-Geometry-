module

public import Mathlib
public import HRTLean.Frozen.Defs.EffExceptionalSet
public import HRTLean.Frozen.Defs.SigmaSep
import HRTLean.Infra.Gabor
import HRTLean.Infra.Packing
import HRTLean.Infra.StftDecay
import HRTLean.Infra.TFShift
import HRTLean.Provider.Lemma22
import HRTLean.Provider.Thm47

/-!
# Provider for `HRT.tfae_linearIndependent_sigmaSep_cover` (Proposition 4.6)

Source route (L1013-L1026): (1) ⇒ (2) by contradiction through the compactness Lemma 4.5
(`lem:blocks`: subsequences, block-diagonal limits of Gram matrices, continuity of eigenvalues);
(2) ⇒ (3) by Lemma 2.2 and a maximal separated subset; (3) ⇒ (1) by pigeonhole.

Lean route (PR-11) for (1) ⇒ (2): a uniform Riesz lower bound
`η ∑ |cᵢ|² ≤ ‖∑ cᵢ π(zᵢ) f‖²` on `δ`-separated configurations (`exists_riesz`), proved by strong
induction on the index set. Bounded configurations are handled by compactness of the
configuration space after translation; unbounded ones split at a gap into two groups that are far
apart, where the decay of `V_f f` (Lemma 2.1 (4)) makes the cross terms small. A Riesz bound bounds
`λ_{m+1}(G)` below (`le_gramEig_last_of_riesz`). Lemma 4.5 and eigenvalue continuity are not used.
(2) ⇒ (3) and (3) ⇒ (1) follow the source.
-/

public section

noncomputable section

open MeasureTheory Filter Metric

namespace HRT.Provider

open HRT

section Gram
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A Riesz lower bound bounds the smallest Gram eigenvalue: if `η ∑ |cⱼ|² ≤ ‖∑ cⱼ vⱼ‖²` for all
`c`, then `η ≤ λ_N(G)` (take `c` a unit eigenvector of `G` for `λ_N`). -/
theorem le_gramEig_last_of_riesz {N : ℕ} (v : Fin N → H) (hN : 0 < N) {η : ℝ}
    (h : ∀ c : Fin N → ℂ, η * ∑ j, ‖c j‖ ^ 2 ≤ ‖∑ j, c j • v j‖ ^ 2) :
    η ≤ gramEig v ⟨N - 1, by omega⟩ := by
  classical
  set hA := Matrix.isHermitian_gram ℂ v
  set u := hA.eigenvectorBasis
  set i := (Fintype.equivOfCardEq (Fintype.card_fin _))
    (Fin.cast (Fintype.card_fin N).symm (⟨N - 1, by omega⟩ : Fin N))
  have hlam : hA.eigenvalues i = gramEig v ⟨N - 1, by omega⟩ := by
    simp [i, gramEig, Matrix.IsHermitian.eigenvalues]
  have hnorm : ‖∑ j, (u i j) • v j‖ ^ 2 = hA.eigenvalues i := by
    have hg := inner_sum_eigenvectorBasis_smul v i i
    simp only [↓reduceIte] at hg
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    simp only [u, hg]
    simp
  have hc : ∑ j, ‖u i j‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, u.orthonormal.1 i, one_pow]
  have := h (fun j => u i j)
  rwa [hc, mul_one, hnorm, hlam] at this

/-- Cross term: `|⟪∑_{A} cᵢ vᵢ, ∑_{B} cⱼ vⱼ⟫| ≤ ε ∑_{A} ∑_{B} |cᵢ| |cⱼ|` when every
`|⟪vᵢ, vⱼ⟫| ≤ ε`. -/
theorem norm_inner_sum_sum_le {ι : Type*} (A B : Finset ι) (v : ι → H) (c : ι → ℂ) {ε : ℝ}
    (h : ∀ i ∈ A, ∀ j ∈ B, ‖inner ℂ (v i) (v j)‖ ≤ ε) :
    ‖inner ℂ (∑ i ∈ A, c i • v i) (∑ j ∈ B, c j • v j)‖ ≤
      ε * ∑ i ∈ A, ∑ j ∈ B, ‖c i‖ * ‖c j‖ := by
  rw [sum_inner, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [inner_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, RCLike.norm_conj]
  have := h i hi j hj
  have h1 : 0 ≤ ‖c i‖ := norm_nonneg _
  have h2 : 0 ≤ ‖c j‖ := norm_nonneg _
  calc ‖c i‖ * (‖c j‖ * ‖inner ℂ (v i) (v j)‖) ≤ ‖c i‖ * (‖c j‖ * ε) := by gcongr
    _ = ε * (‖c i‖ * ‖c j‖) := by ring

/-- Splitting a configuration into two far-apart groups: Riesz bounds `η` on `A₁` and `A₂` and
cross inner products at most `ε` give the Riesz bound `η - n ε` on `A₁ ∪ A₂`
(`2 |cᵢ| |cⱼ| ≤ |cᵢ|² + |cⱼ|²`, `#Aₖ ≤ n`). -/
theorem riesz_of_split {ι : Type*} [DecidableEq ι] (A₁ A₂ : Finset ι) (hdisj : Disjoint A₁ A₂)
    (v : ι → H) (c : ι → ℂ) {η ε : ℝ} (n : ℕ) (hn₁ : A₁.card ≤ n) (hn₂ : A₂.card ≤ n)
    (hε : 0 ≤ ε)
    (h₁ : η * ∑ i ∈ A₁, ‖c i‖ ^ 2 ≤ ‖∑ i ∈ A₁, c i • v i‖ ^ 2)
    (h₂ : η * ∑ i ∈ A₂, ‖c i‖ ^ 2 ≤ ‖∑ i ∈ A₂, c i • v i‖ ^ 2)
    (hx : ∀ i ∈ A₁, ∀ j ∈ A₂, ‖inner ℂ (v i) (v j)‖ ≤ ε) :
    (η - n * ε) * ∑ i ∈ A₁ ∪ A₂, ‖c i‖ ^ 2 ≤ ‖∑ i ∈ A₁ ∪ A₂, c i • v i‖ ^ 2 := by
  rw [Finset.sum_union hdisj, Finset.sum_union hdisj, norm_add_sq (𝕜 := ℂ)]
  set S₁ := ∑ i ∈ A₁, ‖c i‖ ^ 2
  set S₂ := ∑ i ∈ A₂, ‖c i‖ ^ 2
  set T := ∑ i ∈ A₁, ∑ j ∈ A₂, ‖c i‖ * ‖c j‖
  have hcross := norm_inner_sum_sum_le A₁ A₂ v c hx
  have hre := (abs_le.1 (RCLike.abs_re_le_norm
    (inner ℂ (∑ i ∈ A₁, c i • v i) (∑ j ∈ A₂, c j • v j)))).1
  have hS₁ : 0 ≤ S₁ := Finset.sum_nonneg fun _ _ => by positivity
  have hS₂ : 0 ≤ S₂ := Finset.sum_nonneg fun _ _ => by positivity
  have hT : 2 * T ≤ n * (S₁ + S₂) := by
    have h1 : 2 * T ≤ ∑ i ∈ A₁, ∑ j ∈ A₂, (‖c i‖ ^ 2 + ‖c j‖ ^ 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg (‖c i‖ - ‖c j‖)]
    have h2 : ∑ i ∈ A₁, ∑ j ∈ A₂, (‖c i‖ ^ 2 + ‖c j‖ ^ 2) = A₂.card * S₁ + A₁.card * S₂ := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, S₁, S₂]
    have h3 : (A₂.card : ℝ) ≤ n := by exact_mod_cast hn₂
    have h4 : (A₁.card : ℝ) ≤ n := by exact_mod_cast hn₁
    nlinarith [mul_le_mul_of_nonneg_right h3 hS₁, mul_le_mul_of_nonneg_right h4 hS₂]
  nlinarith [mul_le_mul_of_nonneg_left hT hε]

end Gram

/-- A common positive bound for finitely many statements that are monotone in the bound. -/
theorem exists_pos_forall_mem {α : Type*} (S : Finset α) (P : α → ℝ → Prop)
    (hmono : ∀ a η η', η' ≤ η → P a η → P a η') (h : ∀ a ∈ S, ∃ η > 0, P a η) :
    ∃ η > 0, ∀ a ∈ S, P a η := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun a ha => absurd ha (Finset.notMem_empty a)⟩
  | insert a S ha ih =>
    obtain ⟨η₁, hη₁, h₁⟩ := h a (Finset.mem_insert_self a S)
    obtain ⟨η₂, hη₂, h₂⟩ := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun b hb => ?_⟩
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact hmono b η₁ _ (min_le_left _ _) h₁
    · exact hmono b η₂ _ (min_le_right _ _) (h₂ b hb)

/-- A gap in the radii: if `#A ≤ N`, `r(i₀) = 0` and `r(i₁) > N ρ`, some `t ≥ 0` has no radius
of `A` in `(t, t + ρ]` and `r(i₁) > t + ρ` (pigeonhole over the `N` intervals `(kρ, (k+1)ρ]`). -/
theorem exists_gap {ι : Type*} [DecidableEq ι] (A : Finset ι) (r : ι → ℝ) {i₀ i₁ : ι}
    (h₀ : i₀ ∈ A) (h₁ : i₁ ∈ A) (hr₀ : r i₀ = 0) {ρ : ℝ} (hρ : 0 < ρ) {N : ℕ}
    (hA : A.card ≤ N) (hfar : N * ρ < r i₁) :
    ∃ t : ℝ, 0 ≤ t ∧ t + ρ < r i₁ ∧ ∀ i ∈ A, r i ≤ t ∨ t + ρ < r i := by
  by_contra hcon
  push Not at hcon
  have : Nonempty ι := ⟨i₀⟩
  have hk : ∀ k ∈ Finset.range N, ∃ i ∈ A, (k : ℝ) * ρ < r i ∧ r i ≤ k * ρ + ρ := by
    intro k hk
    have hkN : (k : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.1 hk
    exact hcon (k * ρ) (by positivity) (by nlinarith)
  choose! g hgA hg using hk
  have hne : i₀ ≠ i₁ := by
    intro h
    rw [h] at hr₀
    have : (0 : ℝ) ≤ N * ρ := by positivity
    linarith
  have hmaps : ∀ k ∈ Finset.range N, g k ∈ (A.erase i₀).erase i₁ := by
    intro k hk
    have hkN : (k : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.1 hk
    obtain ⟨hlo, hhi⟩ := hg k hk
    refine Finset.mem_erase.2 ⟨fun h => ?_, Finset.mem_erase.2 ⟨fun h => ?_, hgA k hk⟩⟩
    · rw [h] at hhi; nlinarith
    · rw [h, hr₀] at hlo; nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hinj : Set.InjOn g (Finset.range N : Set ℕ) := by
    intro k hk k' hk' hkk'
    by_contra hne'
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · have : (k : ℝ) + 1 ≤ k' := by exact_mod_cast hlt
      have h1 := (hg k hk).2
      have h2 := (hg k' hk').1
      rw [hkk'] at h1
      nlinarith
    · have : (k' : ℝ) + 1 ≤ k := by exact_mod_cast hlt
      have h1 := (hg k' hk').2
      have h2 := (hg k hk).1
      rw [← hkk'] at h1
      nlinarith
  have hcard := Finset.card_le_card_of_injOn g hmaps hinj
  rw [Finset.card_range, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne.symm, h₁⟩),
    Finset.card_erase_of_mem h₀] at hcard
  have : 0 < A.card := Finset.card_pos.2 ⟨i₀, h₀⟩
  omega

variable {d : ℕ}

/-- Translation invariance: applying `π(-w)` turns `∑ cᵢ π(zᵢ) f` into `∑ c'ᵢ π(zᵢ - w) f` with
`|c'ᵢ| = |cᵢ|` (composition law), and preserves the norm. -/
theorem exists_norm_sum_tfShift_sub {ι : Type*} (A : Finset ι) (Z : ι → Phase d) (w : Phase d)
    (f : L2 d) (c : ι → ℂ) :
    ∃ c' : ι → ℂ, (∀ i, ‖c' i‖ = ‖c i‖) ∧
      ‖∑ i ∈ A, c i • tfShift (Z i) f‖ = ‖∑ i ∈ A, c' i • tfShift (Z i - w) f‖ := by
  refine ⟨fun i => c i * Complex.exp (2 * Real.pi * Complex.I *
      ((-inner ℝ (WithLp.ofLp (Z i)).2 (WithLp.ofLp (-w)).1 : ℝ) : ℂ)), fun i => ?_, ?_⟩
  · rw [norm_mul, norm_exp_two_pi_I_mul, mul_one]
  · rw [← LinearIsometry.norm_map (tfShift (-w)), map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, tfShift_tfShift, smul_smul, neg_add_eq_sub]

/-- Decay of `|⟪f, π(w) f⟫| = |V_f f(w)|` at infinity (Lemma 2.1 (4)). -/
theorem exists_norm_inner_tfShift_le (f : L2 d) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ w : Phase d, ρ < ‖w‖ → ‖inner ℂ f (tfShift w f)‖ ≤ ε := by
  have hev : ∀ᶠ w in cocompact (Phase d), ‖stft f f w‖ < ε := by
    have := (tendsto_stft_cocompact f f).norm
    simpa using this.eventually (gt_mem_nhds (by simpa using hε))
  obtain ⟨K, hK, hKsub⟩ := (Filter.hasBasis_cocompact).mem_iff.mp hev
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  refine ⟨max R 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun w hw => ?_⟩
  have hwK : w ∉ K := by
    intro h
    have := hR h
    rw [mem_closedBall, dist_zero_right] at this
    linarith [le_max_left R 1]
  have := hKsub hwK
  simp only [Set.mem_ofPred_eq, stft] at this
  rw [norm_inner_symm]
  exact this.le

/-- Statement (1) passes to fewer points: if any `m + 1` distinct shifts of `f` are independent,
so are the shifts at distinct points indexed by any `A ⊆ Fin (m + 1)` (extend by far points
`(M + 1 + i) e`). Stated as: a vanishing combination over `A` has zero coefficients. -/
theorem eq_zero_of_sum_tfShift_eq_zero (hd : 1 ≤ d) (f : L2 d) {m : ℕ}
    (h1 : ∀ Z : Fin (m + 1) → Phase d, Function.Injective Z →
      LinearIndependent ℂ (fun i => tfShift (Z i) f))
    (A : Finset (Fin (m + 1))) (Z : Fin (m + 1) → Phase d) (hZ : Set.InjOn Z A)
    (c : Fin (m + 1) → ℂ) (hc : ∑ i ∈ A, c i • tfShift (Z i) f = 0) : ∀ i ∈ A, c i = 0 := by
  classical
  have : Nontrivial (Phase d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_phase]; omega)
  obtain ⟨e, he⟩ := exists_norm_eq (Phase d) zero_le_one
  set M := ∑ i, ‖Z i‖
  have hM : ∀ i, ‖Z i‖ ≤ M := fun i =>
    Finset.single_le_sum (f := fun i => ‖Z i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set Z' : Fin (m + 1) → Phase d := fun i => if i ∈ A then Z i else (M + 1 + (i : ℕ) : ℝ) • e
  have hfar : ∀ i, i ∉ A → ‖Z' i‖ = M + 1 + (i : ℕ) := by
    intro i hi
    simp only [Z', hi, ↓reduceIte, norm_smul, he, mul_one, Real.norm_eq_abs]
    exact abs_of_pos (by positivity)
  have hinj : Function.Injective Z' := by
    intro i j hij
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
    · simp only [Z', hi, hj, ↓reduceIte] at hij
      exact hZ hi hj hij
    · have h := congrArg norm hij
      rw [hfar j hj] at h
      simp only [Z', hi, ↓reduceIte] at h
      have := hM i
      have : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
      linarith
    · have h := congrArg norm hij
      rw [hfar i hi] at h
      simp only [Z', hj, ↓reduceIte] at h
      have := hM j
      have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
      linarith
    · have h := congrArg norm hij
      rw [hfar i hi, hfar j hj] at h
      have : ((i : ℕ) : ℝ) = (j : ℕ) := by linarith
      exact Fin.ext (by exact_mod_cast this)
  have hli := h1 Z' hinj
  set g : Fin (m + 1) → ℂ := fun i => if i ∈ A then c i else 0
  have hsum : ∑ i, g i • tfShift (Z' i) f = 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ A) (fun i _ hi => by simp [g, hi]), ← hc]
    exact Finset.sum_congr rfl fun i hi => by simp [g, Z', hi]
  intro i hi
  have := Fintype.linearIndependent_iff.1 hli g hsum i
  simpa [g, hi] using this

/-- The bounded case, by compactness: if separated configurations on `A` have independent shifts,
there is a uniform Riesz bound for those inside `closedBall 0 R` (minimize
`‖∑_{A} cᵢ π(zᵢ) f‖²` over the compact set of such configurations and unit `c`). -/
theorem exists_riesz_bounded {ι : Type*} [Fintype ι] [DecidableEq ι] (f : L2 d) (A : Finset ι)
    {δ : ℝ} (R : ℝ)
    (hind : ∀ Z : ι → Phase d, (∀ i ∈ A, ∀ j ∈ A, i ≠ j → δ ≤ dist (Z i) (Z j)) →
      ∀ c : ι → ℂ, ∑ i ∈ A, c i • tfShift (Z i) f = 0 → ∀ i ∈ A, c i = 0) :
    ∃ η > 0, ∀ Z : ι → Phase d, (∀ i ∈ A, ∀ j ∈ A, i ≠ j → δ ≤ dist (Z i) (Z j)) →
      (∀ i ∈ A, ‖Z i‖ ≤ R) → ∀ c : ι → ℂ,
        η * ∑ i ∈ A, ‖c i‖ ^ 2 ≤ ‖∑ i ∈ A, c i • tfShift (Z i) f‖ ^ 2 := by
  set K : Set (ι → Phase d) := (Set.univ.pi fun i => if i ∈ A then closedBall 0 R else {0}) ∩
    {Z | ∀ i ∈ A, ∀ j ∈ A, i ≠ j → δ ≤ dist (Z i) (Z j)}
  set C : Set (ι → ℂ) := (Set.univ.pi fun i => if i ∈ A then closedBall 0 1 else {0}) ∩
    {c | ∑ i ∈ A, ‖c i‖ ^ 2 = 1}
  have hK : IsCompact K := by
    refine (isCompact_univ_pi fun i => ?_).inter_right ?_
    · split_ifs
      · exact isCompact_closedBall _ _
      · exact isCompact_singleton
    · simp only [Set.ofPred_forall]
      refine isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun j =>
        isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
      exact isClosed_le continuous_const ((continuous_apply i).dist (continuous_apply j))
  have hC : IsCompact C := by
    refine (isCompact_univ_pi fun i => ?_).inter_right ?_
    · split_ifs
      · exact isCompact_closedBall _ _
      · exact isCompact_singleton
    · exact isClosed_eq (continuous_finsetSum _ fun i _ => (continuous_apply i).norm.pow 2)
        continuous_const
  set F : (ι → Phase d) × (ι → ℂ) → ℝ := fun p => ‖∑ i ∈ A, p.2 i • tfShift (p.1 i) f‖ ^ 2
  have hF : Continuous F :=
    (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_snd).smul
      ((continuous_tfShift_apply f).comp ((continuous_apply i).comp continuous_fst))).norm.pow 2
  have hpos : ∀ p ∈ K ×ˢ C, 0 < F p := by
    rintro ⟨Z, c⟩ ⟨hZ, hc⟩
    refine lt_of_le_of_ne (by positivity) (fun h0 => ?_)
    have h0' : ∑ i ∈ A, c i • tfShift (Z i) f = 0 := by
      have : ‖∑ i ∈ A, c i • tfShift (Z i) f‖ ^ 2 = 0 := h0.symm
      simpa using this
    have := hind Z hZ.2 c h0'
    have h1 : ∑ i ∈ A, ‖c i‖ ^ 2 = 0 := Finset.sum_eq_zero fun i hi => by simp [this i hi]
    rw [hc.2] at h1
    exact one_ne_zero h1
  obtain ⟨η, hη, hηF⟩ : ∃ η > 0, ∀ p ∈ K ×ˢ C, η ≤ F p := by
    by_cases hne : (K ×ˢ C).Nonempty
    · obtain ⟨p, hp, hmin⟩ := (hK.prod hC).exists_isMinOn hne hF.continuousOn
      exact ⟨F p, hpos p hp, fun q hq => hmin hq⟩
    · exact ⟨1, one_pos, fun p hp => absurd ⟨p, hp⟩ hne⟩
  refine ⟨η, hη, fun Z hsep hR c => ?_⟩
  set S := ∑ i ∈ A, ‖c i‖ ^ 2
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
  rcases hS0.eq_or_lt with hS | hS
  · rw [← hS, mul_zero]; positivity
  set s := Real.sqrt S
  have hs : 0 < s := Real.sqrt_pos.2 hS
  have hs2 : s ^ 2 = S := Real.sq_sqrt hS0
  set Z' : ι → Phase d := fun i => if i ∈ A then Z i else 0
  set c' : ι → ℂ := fun i => if i ∈ A then c i / (s : ℂ) else 0
  have hsum : ∑ i ∈ A, c' i • tfShift (Z' i) f = (s⁻¹ : ℂ) • ∑ i ∈ A, c i • tfShift (Z i) f := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i hi => by
      simp only [c', Z', hi, ↓reduceIte, smul_smul, div_eq_inv_mul]
  have hmem : (Z', c') ∈ K ×ˢ C := by
    refine ⟨⟨fun i _ => ?_, fun i hi j hj hij => ?_⟩, ⟨fun i _ => ?_, ?_⟩⟩
    · by_cases hi : i ∈ A
      · simp only [Z', hi, ↓reduceIte, mem_closedBall_zero_iff]; exact hR i hi
      · simp [Z', hi]
    · simp only [Z', hi, hj, ↓reduceIte]; exact hsep i hi j hj hij
    · by_cases hi : i ∈ A
      · simp only [c', hi, ↓reduceIte, mem_closedBall_zero_iff, norm_div, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hs]
        rw [div_le_one hs]
        have h1 : ‖c i‖ ^ 2 ≤ S :=
          Finset.single_le_sum (f := fun i => ‖c i‖ ^ 2) (fun _ _ => by positivity) hi
        calc ‖c i‖ = Real.sqrt (‖c i‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ s := Real.sqrt_le_sqrt h1
      · simp [c', hi]
    · show ∑ i ∈ A, ‖c' i‖ ^ 2 = 1
      have h1 : ∀ i ∈ A, ‖c' i‖ ^ 2 = ‖c i‖ ^ 2 / s ^ 2 := fun i hi => by
        simp only [c', hi, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hs, div_pow]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_div, hs2, div_self hS.ne']
  have := hηF _ hmem
  simp only [F, hsum, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs,
    mul_pow, inv_pow, hs2] at this
  rw [← hs2] at this ⊢
  have hs2pos : 0 < s ^ 2 := by positivity
  rw [inv_mul_eq_div, le_div_iff₀ hs2pos] at this
  linarith

/-- (1) ⇒ uniform Riesz bound on `δ`-separated configurations (route PR-11, replacing Lemma 4.5),
by strong induction on the index set `A`: if all points of `A` lie within `(m+1) ρ` of a base
point, translate and use compactness; otherwise a gap splits `A` into two proper groups more than
`ρ` apart, where `|V_f f| ≤ η'/(2(m+1))`, and the split estimate gives `η'/2`. -/
theorem exists_riesz (hd : 1 ≤ d) (f : L2 d) {m : ℕ}
    (h1 : ∀ Z : Fin (m + 1) → Phase d, Function.Injective Z →
      LinearIndependent ℂ (fun i => tfShift (Z i) f))
    {δ : ℝ} (hδ : 0 < δ) (A : Finset (Fin (m + 1))) :
    ∃ η > 0, ∀ Z : Fin (m + 1) → Phase d, (∀ i ∈ A, ∀ j ∈ A, i ≠ j → δ ≤ dist (Z i) (Z j)) →
      ∀ c : Fin (m + 1) → ℂ, η * ∑ i ∈ A, ‖c i‖ ^ 2 ≤ ‖∑ i ∈ A, c i • tfShift (Z i) f‖ ^ 2 := by
  classical
  induction A using Finset.strongInduction with
  | H A ih =>
  rcases A.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · exact ⟨1, one_pos, fun Z _ c => by simp⟩
  -- a common bound for the proper subsets
  obtain ⟨η', hη', hB⟩ := exists_pos_forall_mem A.ssubsets
    (fun B η => ∀ Z : Fin (m + 1) → Phase d,
      (∀ i ∈ B, ∀ j ∈ B, i ≠ j → δ ≤ dist (Z i) (Z j)) → ∀ c : Fin (m + 1) → ℂ,
        η * ∑ i ∈ B, ‖c i‖ ^ 2 ≤ ‖∑ i ∈ B, c i • tfShift (Z i) f‖ ^ 2)
    (fun B η η'' hle hP Z hZ c => (mul_le_mul_of_nonneg_right hle
      (Finset.sum_nonneg fun _ _ => by positivity)).trans (hP Z hZ c))
    (fun B hB => ih B (Finset.mem_ssubsets.1 hB))
  have hN : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  set ε := η' / (2 * ((m + 1 : ℕ) : ℝ))
  have hε : 0 < ε := by positivity
  obtain ⟨ρ, hρ, hdecay⟩ := exists_norm_inner_tfShift_le f hε
  have hind : ∀ Z : Fin (m + 1) → Phase d, (∀ i ∈ A, ∀ j ∈ A, i ≠ j → δ ≤ dist (Z i) (Z j)) →
      ∀ c : Fin (m + 1) → ℂ, ∑ i ∈ A, c i • tfShift (Z i) f = 0 → ∀ i ∈ A, c i = 0 := by
    intro Z hZ c hc
    refine eq_zero_of_sum_tfShift_eq_zero hd f h1 A Z (fun i hi j hj hij => ?_) c hc
    by_contra hne
    have := hZ i hi j hj hne
    rw [hij, dist_self] at this
    linarith
  obtain ⟨ηc, hηc, hbdd⟩ := exists_riesz_bounded f A (((m + 1 : ℕ) : ℝ) * ρ) hind
  refine ⟨min ηc (η' / 2), lt_min hηc (by positivity), fun Z hsep c => ?_⟩
  have hS : 0 ≤ ∑ i ∈ A, ‖c i‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  by_cases hfar : ∃ i₁ ∈ A, ((m + 1 : ℕ) : ℝ) * ρ < ‖Z i₁ - Z i₀‖
  · obtain ⟨i₁, hi₁, hfar⟩ := hfar
    set r : Fin (m + 1) → ℝ := fun i => ‖Z i - Z i₀‖
    obtain ⟨t, ht0, ht1, hgap⟩ := exists_gap A r hi₀ hi₁ (by simp [r]) hρ
      (by simpa using Finset.card_le_univ A) hfar
    set A₁ := A.filter (fun i => r i ≤ t)
    set A₂ := A.filter (fun i => ¬ r i ≤ t)
    have hA₁ : A₁ ⊂ A := Finset.filter_ssubset.2 ⟨i₁, hi₁, by linarith⟩
    have hA₂ : A₂ ⊂ A := Finset.filter_ssubset.2 ⟨i₀, hi₀, by simp [r]; linarith⟩
    have hsub : ∀ B ⊆ A, ∀ i ∈ B, ∀ j ∈ B, i ≠ j → δ ≤ dist (Z i) (Z j) :=
      fun B hBA i hi j hj hij => hsep i (hBA hi) j (hBA hj) hij
    have hx : ∀ i ∈ A₁, ∀ j ∈ A₂,
        ‖inner ℂ (tfShift (Z i) f) (tfShift (Z j) f)‖ ≤ ε := by
      intro i hi j hj
      rw [norm_inner_tfShift_tfShift_eq]
      refine hdecay _ ?_
      have hri : r i ≤ t := (Finset.mem_filter.1 hi).2
      have hrj : t + ρ < r j := by
        rcases hgap j (Finset.mem_filter.1 hj).1 with h | h
        · exact absurd h (Finset.mem_filter.1 hj).2
        · exact h
      have htri : r j ≤ ‖Z j - Z i‖ + r i := by
        simp only [r]
        calc ‖Z j - Z i₀‖ = ‖(Z j - Z i) + (Z i - Z i₀)‖ := by rw [sub_add_sub_cancel]
          _ ≤ _ := norm_add_le _ _
      linarith
    have hcard : ∀ B : Finset (Fin (m + 1)), B.card ≤ m + 1 := fun B => by
      simpa using Finset.card_le_univ B
    have key := riesz_of_split A₁ A₂ (Finset.disjoint_filter_filter_not _ _ _)
      (fun i => tfShift (Z i) f) c (m + 1) (hcard A₁) (hcard A₂) hε.le
      (hB A₁ (Finset.mem_ssubsets.2 hA₁) Z (hsub A₁ hA₁.subset) c)
      (hB A₂ (Finset.mem_ssubsets.2 hA₂) Z (hsub A₂ hA₂.subset) c) hx
    rw [Finset.filter_union_filter_not_eq] at key
    have hNε : ((m + 1 : ℕ) : ℝ) * ε = η' / 2 := by
      simp only [ε]; field_simp
    rw [hNε, show η' - η' / 2 = η' / 2 by ring] at key
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hS).trans key
  · push Not at hfar
    obtain ⟨c', hc', heq⟩ := exists_norm_sum_tfShift_sub A Z (Z i₀) f c
    have hsep' : ∀ i ∈ A, ∀ j ∈ A, i ≠ j →
        δ ≤ dist ((fun i => Z i - Z i₀) i) ((fun i => Z i - Z i₀) j) := by
      intro i hi j hj hij
      simp only [dist_sub_right]
      exact hsep i hi j hj hij
    have := hbdd (fun i => Z i - Z i₀) hsep' hfar c'
    simp only [hc'] at this
    rw [heq]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hS).trans this

/-- An injective finite family has a positive minimal distance. -/
theorem exists_pos_le_dist {X ι : Type*} [MetricSpace X] [Fintype ι] [DecidableEq ι]
    (Z : ι → X) (hZ : Function.Injective Z) :
    ∃ D > 0, ∀ i j, i ≠ j → D ≤ dist (Z i) (Z j) := by
  by_cases hne : (Finset.univ.offDiag : Finset (ι × ι)).Nonempty
  · refine ⟨Finset.univ.offDiag.inf' hne (fun p => dist (Z p.1) (Z p.2)),
      (Finset.lt_inf'_iff hne).2 fun p hp => dist_pos.2 (hZ.ne (Finset.mem_offDiag.1 hp).2.2),
      fun i j hij => ?_⟩
    exact Finset.inf'_le (fun p : ι × ι => dist (Z p.1) (Z p.2)) (b := (i, j))
      (Finset.mem_offDiag.2 ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩)
  · refine ⟨1, one_pos, fun i j hij => ?_⟩
    have hmem : (i, j) ∈ (Finset.univ.offDiag : Finset (ι × ι)) :=
      Finset.mem_offDiag.2 ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩
    exact (hne ⟨(i, j), hmem⟩).elim

/-- Proposition 4.6 (`prop:hrt-equiv`). (1) ⇒ (2) by `exists_riesz` and
`le_gramEig_last_of_riesz`; (2) ⇒ (3) as in the source (L1021) via `card_le_of_sigmaSep` and
`HRT.exists_finset_cover_of_separated_card_le`; (3) ⇒ (1) as in the source (L1023-L1025). -/
theorem tfae_linearIndependent_sigmaSep_cover (hd : 1 ≤ d) (f : L2 d) (_hf : ‖f‖ = 1) {m : ℕ}
    (hm : 1 ≤ m) :
    List.TFAE
      [∀ Z : Fin (m + 1) → Phase d, Function.Injective Z →
          LinearIndependent ℂ (fun i => tfShift (Z i) f),
        ∀ δ : ℝ, 0 < δ → 0 < sigmaSep f m δ,
        ∀ δ : ℝ, 0 < δ → ∃ ε > 0, ∀ V : Submodule ℂ (L2 d), FiniteDimensional ℂ V →
          Module.finrank ℂ V ≤ m → ∃ s : Finset (Phase d), s.card ≤ m ∧
            effExceptionalSet f V ε ⊆ ⋃ x ∈ s, closedBall x δ] := by
  classical
  tfae_have 1 → 2 := by
    intro h1 δ hδ
    obtain ⟨η, hη, hR⟩ := exists_riesz hd f h1 hδ Finset.univ
    refine lt_of_lt_of_le (EReal.coe_pos.2 hη) (le_iInf₂ fun Z hZ => ?_)
    have hlast : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp)
    have := le_gramEig_last_of_riesz (fun i => tfShift (Z i) f) (Nat.succ_pos m)
      (fun c => hR Z (fun i _ j _ hij => hZ i j hij) c)
    rw [hlast] at this
    exact EReal.coe_le_coe_iff.2 this
  tfae_have 2 → 3 := by
    intro h2 δ hδ
    obtain ⟨a, ha0, haσ⟩ := EReal.lt_iff_exists_real_btwn.1 (h2 δ hδ)
    have ha : 0 < a := EReal.coe_pos.1 ha0
    have hm1 : (0 : ℝ) < m + 1 := by positivity
    refine ⟨Real.sqrt (a / (2 * (m + 1))), Real.sqrt_pos.2 (by positivity), fun V hV hdim => ?_⟩
    have hlt : (m + 1) * Real.sqrt (a / (2 * (m + 1))) ^ 2 < a := by
      rw [Real.sq_sqrt (by positivity)]
      field_simp
      linarith
    obtain ⟨s, hcard, -, hcover⟩ := exists_finset_cover_of_separated_card_le
      (effExceptionalSet f V (Real.sqrt (a / (2 * (m + 1))))) hδ.le m
      (fun t ht hsep => card_le_of_sigmaSep f m V hdim haσ.le hlt t ht hsep)
    exact ⟨s, hcard, hcover⟩
  tfae_have 3 → 1 := by
    intro h3 Z hZ
    by_contra hli
    set v : Fin (m + 1) → L2 d := fun i => tfShift (Z i) f
    set V : Submodule ℂ (L2 d) := Submodule.span ℂ (Set.range v)
    have hVfin : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
    have hdim : Module.finrank ℂ V ≤ m := by
      have h1 := finrank_range_le_card (R := ℂ) v
      have h2 : Fintype.card (Fin (m + 1)) ≠ (Set.range v).finrank ℂ :=
        fun h => hli (linearIndependent_iff_card_eq_finrank_span.2 h)
      simp only [Fintype.card_fin] at h1 h2
      change (Set.range v).finrank ℂ ≤ m
      omega
    obtain ⟨D, hD, hDle⟩ := exists_pos_le_dist Z hZ
    obtain ⟨ε, hε, hcov⟩ := h3 (D / 3) (by positivity)
    obtain ⟨s, hs, hsub⟩ := hcov V hVfin hdim
    have hmem : ∀ i, ∃ x ∈ s, Z i ∈ closedBall x (D / 3) := by
      intro i
      have hi : Z i ∈ effExceptionalSet f V ε := by
        show infDist (tfShift (Z i) f) (V : Set (L2 d)) ≤ ε
        have hv : tfShift (Z i) f ∈ (V : Set (L2 d)) :=
          Submodule.subset_span (Set.mem_range_self (f := v) i)
        rw [infDist_zero_of_mem hv]
        exact hε.le
      simpa using hsub hi
    choose g hgs hg using hmem
    obtain ⟨i, -, j, -, hij, hgij⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.univ) (t := s) (by simpa using Nat.lt_succ_of_le hs)
      (fun i _ => hgs i)
    have h1 := hg i
    have h2 := hg j
    rw [mem_closedBall] at h1 h2
    rw [hgij] at h1
    have := (dist_triangle_right (Z i) (Z j) (g j)).trans (add_le_add h1 h2)
    have := hDle i j hij
    linarith
  tfae_finish

end HRT.Provider

end

end
