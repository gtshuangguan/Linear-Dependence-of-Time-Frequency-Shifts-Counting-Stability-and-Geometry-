module

public import Mathlib
public import HRTLean.Frozen.Defs.ExceptionalSet
public import HRTLean.Frozen.Defs.EffExceptionalSet
public import HRTLean.Infra.StftDecay
public import HRTLean.Infra.TFShift

/-!
# Distances to a finite-dimensional subspace along the orbit `z ↦ π(z) f`

Not a frozen anchor. Shared lemmas for the Phase 4 providers:

* `infDist_sq_eq_sub`: `dist(x, W)² = ‖x‖² - ∑ ‖⟨w_i, x⟩‖²` for an orthonormal basis `w` of `W`.
* `eventually_half_lt_infDist`: `dist(π(z) f, V) > 1/2` outside a compact set when `‖f‖ = 1`
  (the STFT decays at infinity).
* `mem_exceptionalSet_iff_infDist`: `z ∈ E(f, V) ↔ dist(π(z) f, V) = 0`.
* `eventually_effExceptionalSet_subset`: for small `ε`, `E_ε(f, V)` lies in any open set
  containing `E(f, V)`.
* `norm_fst_le`, `norm_snd_le`: the two components of `z ∈ ℝ^d × ℝ^d` have norm at most `‖z‖`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric

namespace HRT.ExcDist

open HRT

section Hilb

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem infDist_sq_eq_sub (W : Submodule ℂ H) [FiniteDimensional ℂ W] (x : H) :
    infDist x (W : Set H) ^ 2 =
      ‖x‖ ^ 2 - ∑ i, ‖inner ℂ (((stdOrthonormalBasis ℂ W) i : W) : H) x‖ ^ 2 := by
  set b := stdOrthonormalBasis ℂ W
  have hP : ‖W.starProjection x‖ ^ 2 = ∑ i, ‖inner ℂ ((b i : W) : H) x‖ ^ 2 := by
    rw [Submodule.starProjection_apply, Submodule.norm_coe, ← b.sum_sq_norm_inner_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Submodule.coe_inner, ← Submodule.starProjection_apply,
      ← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr (b i).2]
  rw [← W.dist_starProjection_eq_infDist, dist_eq_norm, ← hP,
    ← W.starProjection_orthogonal_val, Submodule.norm_sq_eq_add_norm_sq_starProjection x W]
  ring

end Hilb

variable {d : ℕ}

theorem norm_fst_le (z : Phase d) : ‖(WithLp.ofLp z).1‖ ≤ ‖z‖ := by
  have h := WithLp.prod_norm_sq_eq_of_L2 z
  change ‖WithLp.fst z‖ ≤ ‖z‖
  nlinarith [norm_nonneg (WithLp.fst z), norm_nonneg (WithLp.snd z), norm_nonneg z,
    sq_nonneg ‖WithLp.snd z‖]

theorem norm_snd_le (z : Phase d) : ‖(WithLp.ofLp z).2‖ ≤ ‖z‖ := by
  have h := WithLp.prod_norm_sq_eq_of_L2 z
  change ‖WithLp.snd z‖ ≤ ‖z‖
  nlinarith [norm_nonneg (WithLp.fst z), norm_nonneg (WithLp.snd z), norm_nonneg z,
    sq_nonneg ‖WithLp.fst z‖]

/-- `dist(π(z)f, V) → ‖f‖` at infinity, in the weak form needed here. -/
theorem eventually_half_lt_infDist (f : L2 d) (hf : ‖f‖ = 1) (V : Submodule ℂ (L2 d))
    [FiniteDimensional ℂ V] :
    ∀ᶠ z in cocompact (Phase d), 1 / 2 < infDist (tfShift z f) (V : Set (L2 d)) := by
  set b := stdOrthonormalBasis ℂ V
  have hsum : Tendsto (fun z : Phase d => ∑ i, ‖inner ℂ ((b i : V) : L2 d) (tfShift z f)‖ ^ 2)
      (cocompact (Phase d)) (𝓝 0) := by
    have : ∀ i, Tendsto (fun z : Phase d => ‖inner ℂ ((b i : V) : L2 d) (tfShift z f)‖ ^ 2)
        (cocompact (Phase d)) (𝓝 0) := by
      intro i
      have h := (tendsto_stft_cocompact f ((b i : V) : L2 d)).norm
      rw [norm_zero] at h
      have h2 := h.pow 2
      rw [zero_pow two_ne_zero] at h2
      refine h2.congr fun z => ?_
      rw [stft, ← inner_conj_symm, RCLike.norm_conj]
    simpa using tendsto_finsetSum (Finset.univ) fun i _ => this i
  filter_upwards [hsum.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))] with z hz
  set x := tfShift z f
  have hx : ‖x‖ = 1 := by rw [LinearIsometry.norm_map, hf]
  have h2 := infDist_sq_eq_sub V x
  rw [hx] at h2
  have h3 : (1 / 2 : ℝ) ^ 2 < infDist x (V : Set (L2 d)) ^ 2 := by rw [h2]; linarith
  exact lt_of_pow_lt_pow_left₀ 2 infDist_nonneg h3

theorem mem_exceptionalSet_iff_infDist (f : L2 d) (V : Submodule ℂ (L2 d))
    [FiniteDimensional ℂ V] (z : Phase d) :
    z ∈ exceptionalSet f V ↔ infDist (tfShift z f) (V : Set (L2 d)) = 0 := by
  have hcl : IsClosed (V : Set (L2 d)) := Submodule.isClosed_of_finiteDimensional V
  show tfShift z f ∈ V ↔ _
  rw [← SetLike.mem_coe]
  conv_lhs => rw [← hcl.closure_eq]
  exact mem_closure_iff_infDist_zero ⟨0, V.zero_mem⟩

/-- For small `ε`, `E_ε` lies in any open set containing `E` (`E_ε` decreases to `E`). -/
theorem eventually_effExceptionalSet_subset (f : L2 d) (hf : ‖f‖ = 1) (V : Submodule ℂ (L2 d))
    [FiniteDimensional ℂ V] {W : Set (Phase d)} (hW : IsOpen W)
    (hEW : exceptionalSet f V ⊆ W) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), effExceptionalSet f V ε ⊆ W := by
  set g : Phase d → ℝ := fun z => infDist (tfShift z f) (V : Set (L2 d)) with hgdef
  have hg : Continuous g := (continuous_infDist_pt _).comp (continuous_tfShift_apply f)
  obtain ⟨K, hK, hKc⟩ := mem_cocompact.1 (eventually_half_lt_infDist f hf V)
  have hpos : ∀ z, z ∉ W → 0 < g z := by
    intro z hz
    rcases (infDist_nonneg : 0 ≤ g z).eq_or_lt with h | h
    · exfalso
      exact hz (hEW ((mem_exceptionalSet_iff_infDist f V z).2 h.symm))
    · exact h
  obtain ⟨δ, hδ, hδg⟩ : ∃ δ > 0, ∀ z, z ∉ W → δ ≤ g z := by
    rcases (K \ W).eq_empty_or_nonempty with h | h
    · refine ⟨1 / 2, by norm_num, fun z hz => ?_⟩
      have hzK : z ∉ K := fun hzK => (Set.eq_empty_iff_forall_notMem.1 h z ⟨hzK, hz⟩)
      exact (hKc hzK).le
    · have hc : IsCompact (K \ W) := hK.diff hW
      obtain ⟨z₁, hz₁, hmin⟩ := hc.exists_isMinOn h hg.continuousOn
      refine ⟨min (1 / 2) (g z₁), lt_min (by norm_num) (hpos z₁ hz₁.2), fun z hz => ?_⟩
      by_cases hzK : z ∈ K
      · exact (min_le_right _ _).trans (hmin ⟨hzK, hz⟩)
      · exact (min_le_left _ _).trans (hKc hzK).le
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε z hz
  by_contra hzW
  exact absurd ((hδg z hzW).trans hz) (not_le.2 hε.2)

end HRT.ExcDist

end

end
