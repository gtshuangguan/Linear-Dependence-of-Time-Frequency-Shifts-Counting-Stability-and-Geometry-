module

public import Mathlib
public import HRTLean.Frozen.Defs.Lojasiewicz

/-!
# The Łojasiewicz descent

Not a frozen anchor. Shared lemmas for the Phase 4 providers (routes PR-20, PR-21):

* `dist_le_of_isPreconnected_of_cover`: a preconnected set covered by `n` closed balls of radius `ρ`
  has all its points within `2nρ` of each other.
* `exists_zero_mem_connectedComponentIn`: if `φ ≥ 0` is differentiable, a sublevel set is compact,
  and near each zero `∇φ` vanishes only at zeros, then for small `η` every connected component of
  `{φ ≤ η}` contains a zero of `φ` (the minimum of `φ` on the compact component).
* `eventually_fderiv_ne_zero_of_lojasiewicz`: the frozen `LojasiewiczGradientInequality` on `ℝⁿ`,
  transported to a real-analytic function on any finite-dimensional real inner product space.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set

namespace HRT.Loj

open HRT

/-- A preconnected set covered by `N` closed balls of radius `ρ` has all its points within
`2Nρ` of each other. -/
theorem dist_le_of_isPreconnected_of_cover {E : Type*} [PseudoMetricSpace E] {K : Set E}
    (hK : IsPreconnected K) {s : Finset E} {ρ : ℝ} (hcov : K ⊆ ⋃ x ∈ s, closedBall x ρ)
    {z₀ z : E} (hz₀ : z₀ ∈ K) (hz : z ∈ K) : dist z z₀ ≤ 2 * s.card * ρ := by
  classical
  by_contra hlt
  push Not at hlt
  set D := dist z z₀ with hD
  set N := s.card with hN
  have hcen : ∀ y ∈ K, ∃ c ∈ s, dist y c ≤ ρ := fun y hy => by
    obtain ⟨c, hc, hyc⟩ := Set.mem_iUnion₂.1 (hcov hy)
    exact ⟨c, hc, hyc⟩
  obtain ⟨c₀, hc₀, hzc₀⟩ := hcen z hz
  have hρ : 0 ≤ ρ := dist_nonneg.trans hzc₀
  have hN1 : 1 ≤ N := Finset.card_pos.2 ⟨c₀, hc₀⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  set t := D / N with ht
  have ht2 : 2 * ρ < t := by rw [ht, lt_div_iff₀ hNpos]; linarith
  have htpos : 0 < t := by linarith
  have hIVT := hK.intermediate_value hz₀ hz (f := fun y => dist y z₀)
    (continuous_id.dist continuous_const).continuousOn
  have hpts : ∀ j ∈ Finset.range (N + 1), ∃ y ∈ K, dist y z₀ = j * t := by
    intro j hj
    have hj' : (j : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hmem : (j : ℝ) * t ∈ Icc (dist z₀ z₀) (dist z z₀) := by
      rw [dist_self]
      refine ⟨by positivity, ?_⟩
      calc (j : ℝ) * t ≤ N * t := by gcongr
        _ = D := by rw [ht]; field_simp
    obtain ⟨y, hy, hyd⟩ := hIVT hmem
    exact ⟨y, hy, hyd⟩
  have : Nonempty E := ⟨z⟩
  choose! y hyK hyd using hpts
  have hc : ∀ j ∈ Finset.range (N + 1), ∃ c ∈ s, dist (y j) c ≤ ρ := fun j hj =>
    hcen (y j) (hyK j hj)
  choose! c hcs hcd using hc
  obtain ⟨i, hi, j, hj, hij, hcij⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by rw [Finset.card_range]; omega : s.card < (Finset.range (N + 1)).card)
    (f := c) (fun j hj => hcs j hj)
  have h1 : dist (y i) (y j) ≤ 2 * ρ := by
    calc dist (y i) (y j) ≤ dist (y i) (c i) + dist (c i) (y j) := dist_triangle _ _ _
      _ ≤ ρ + ρ := by
          rw [hcij, dist_comm (c j)]
          exact add_le_add (hcij ▸ hcd i hi) (hcd j hj)
      _ = 2 * ρ := by ring
  have h2 : t ≤ dist (y i) (y j) := by
    have h3 := abs_dist_sub_le (y i) (y j) z₀
    rw [hyd i hi, hyd j hj, ← sub_mul, abs_mul, abs_of_pos htpos] at h3
    have h4 : (1 : ℝ) ≤ |(i : ℝ) - j| := by
      rcases lt_or_gt_of_ne hij with h | h
      · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt h
        rw [abs_of_neg (by linarith)]
        linarith
      · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt h
        rw [abs_of_pos (by linarith)]
        linarith
    nlinarith [htpos]
  linarith

/-- The Łojasiewicz descent step: if `φ ≥ 0` is differentiable, some sublevel set is compact, and
near each zero the derivative of `φ` vanishes only at zeros of `φ`, then for small `η` every
connected component of `{φ ≤ η}` contains a zero of `φ`. -/
theorem exists_zero_mem_connectedComponentIn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → ℝ} (hdiff : Differentiable ℝ φ) (hnn : ∀ x, 0 ≤ φ x)
    {η₁ : ℝ} (hη₁ : 0 < η₁) (hcpt : IsCompact {x | φ x ≤ η₁})
    (hloj : ∀ z₀, φ z₀ = 0 → ∀ᶠ x in 𝓝 z₀, φ x ≠ 0 → fderiv ℝ φ x ≠ 0) :
    ∃ η₀ > 0, ∀ η, η < η₀ → ∀ z, φ z ≤ η →
      ∃ z₀ ∈ connectedComponentIn {x | φ x ≤ η} z, φ z₀ = 0 := by
  have hcont : Continuous φ := hdiff.continuous
  set G := {x | φ x ≠ 0 → fderiv ℝ φ x ≠ 0} with hGdef
  set A := {x | φ x ≤ η₁} \ interior G with hAdef
  have hAc : IsCompact A := hcpt.diff isOpen_interior
  obtain ⟨η₀, hη₀, hη₀1, hgood⟩ :
      ∃ η₀ > 0, η₀ ≤ η₁ ∧ ∀ x, 0 < φ x → φ x < η₀ → fderiv ℝ φ x ≠ 0 := by
    rcases A.eq_empty_or_nonempty with hA | hA
    · refine ⟨η₁, hη₁, le_rfl, fun x hx0 hx1 => ?_⟩
      have hxG : x ∈ interior G := by
        by_contra h
        have hxA : x ∈ A := ⟨hx1.le, h⟩
        rw [hA] at hxA
        exact hxA
      exact interior_subset hxG hx0.ne'
    · obtain ⟨a, haA, hamin⟩ := hAc.exists_isMinOn hA hcont.continuousOn
      have ha0 : 0 < φ a := by
        rcases (hnn a).lt_or_eq with h | h
        · exact h
        · exfalso
          exact haA.2 (mem_interior_iff_mem_nhds.2 (hloj a h.symm))
      refine ⟨min η₁ (φ a), lt_min hη₁ ha0, min_le_left _ _, fun x hx0 hx1 => ?_⟩
      have hxG : x ∈ interior G := by
        by_contra h
        have hxA : x ∈ A := ⟨hx1.le.trans (min_le_left _ _), h⟩
        have h1 := isMinOn_iff.1 hamin x hxA
        have h2 : φ x < φ a := lt_of_lt_of_le hx1 (min_le_right _ _)
        linarith
      exact interior_subset hxG hx0.ne'
  refine ⟨η₀, hη₀, fun η hη z hz => ?_⟩
  set S := {x | φ x ≤ η} with hSdef
  have hSc : IsClosed S := isClosed_le hcont continuous_const
  have hScpt : IsCompact S :=
    hcpt.of_isClosed_subset hSc fun x hx => le_trans hx (hη.le.trans hη₀1)
  set K := connectedComponentIn S z with hKdef
  have hzK : z ∈ K := mem_connectedComponentIn hz
  have hKS : K ⊆ S := connectedComponentIn_subset S z
  have hKc : IsClosed K := by
    have h1 : closure K ⊆ K :=
      isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure hzK) (closure_minimal hKS hSc)
    exact closure_subset_iff_isClosed.1 h1
  have hKcpt : IsCompact K := hScpt.of_isClosed_subset hKc hKS
  obtain ⟨w, hwK, hwmin⟩ := hKcpt.exists_isMinOn ⟨z, hzK⟩ hcont.continuousOn
  refine ⟨w, hwK, ?_⟩
  by_contra hw0
  have hwpos : 0 < φ w := lt_of_le_of_ne (hnn w) (Ne.symm hw0)
  have hwη : φ w < η₀ := lt_of_le_of_lt (hKS hwK) hη
  have hL := hgood w hwpos hwη
  obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ φ w v < 0 := by
    by_contra hall
    push Not at hall
    apply hL
    ext u
    have h1 := hall u
    have h2 := hall (-u)
    rw [map_neg] at h2
    change fderiv ℝ φ w u = 0
    linarith
  have hgd : HasDerivAt (fun t : ℝ => φ (w + t • v)) (fderiv ℝ φ w v) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => w + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add w
    have h2 : HasFDerivAt φ (fderiv ℝ φ w) (w + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]; exact (hdiff w).hasFDerivAt
    exact h2.comp_hasDerivAt (0 : ℝ) h1
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t⁻¹ • (φ (w + (0 + t) • v) - φ (w + (0 : ℝ) • v)) < 0 :=
    hgd.tendsto_slope_zero_right.eventually (gt_mem_nhds hv)
  obtain ⟨t₁, ht₁, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hev.and self_mem_nhdsWithin)
  have ht₁' : (0 : ℝ) < t₁ := ht₁
  have hdec : ∀ t ∈ Ioo (0 : ℝ) t₁, φ (w + t • v) < φ w := fun t ht => by
    obtain ⟨h1, h2⟩ := hsub ht
    have h2' : (0 : ℝ) < t := h2
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at h1
    by_contra hge
    push Not at hge
    have : 0 ≤ t⁻¹ * (φ (w + t • v) - φ w) := mul_nonneg (inv_nonneg.2 h2'.le) (by linarith)
    linarith
  set t₂ := t₁ / 2 with ht₂def
  have ht₂ : t₂ ∈ Ioo 0 t₁ := ⟨by positivity, by linarith⟩
  have hwφ : φ w ≤ η := hKS hwK
  have hseg : (fun t : ℝ => w + t • v) '' Icc 0 t₂ ⊆ K := by
    have hwK' : K = connectedComponentIn S w := connectedComponentIn_eq hwK
    rw [hwK']
    refine (isPreconnected_Icc.image _
      (by fun_prop : Continuous fun t : ℝ => w + t • v).continuousOn).subset_connectedComponentIn
      ⟨0, ⟨le_rfl, ht₂.1.le⟩, by simp⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    show φ (w + t • v) ≤ η
    rcases ht.1.lt_or_eq with h | h
    · have h3 := hdec t ⟨h, lt_of_le_of_lt ht.2 ht₂.2⟩
      linarith
    · rw [← h, zero_smul, add_zero]
      exact hwφ
  have hy : w + t₂ • v ∈ K := hseg ⟨t₂, ⟨ht₂.1.le, le_rfl⟩, rfl⟩
  have h1 := isMinOn_iff.1 hwmin _ hy
  have h2 := hdec t₂ ht₂
  linarith

/-- The frozen Łojasiewicz statement, transported to any finite-dimensional real inner product
space: near a zero of a real-analytic `φ`, the derivative vanishes only at zeros of `φ`. -/
theorem eventually_fderiv_ne_zero_of_lojasiewicz (hL : LojasiewiczGradientInequality)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {φ : E → ℝ} (hφ : AnalyticOnNhd ℝ φ Set.univ) {z₀ : E} (hz₀ : φ z₀ = 0) :
    ∀ᶠ x in 𝓝 z₀, φ x ≠ 0 → fderiv ℝ φ x ≠ 0 := by
  set e := (stdOrthonormalBasis ℝ E).repr.symm with he
  set ψ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ := φ ∘ e with hψ
  have hψa : AnalyticOnNhd ℝ ψ Set.univ :=
    hφ.comp (e.toContinuousLinearEquiv.toContinuousLinearMap.analyticOnNhd _)
      (Set.mapsTo_univ _ _)
  obtain ⟨c, hc, θ, hθ0, hθ1, hev⟩ := hL _ ψ hψa (e.symm z₀) (by simp [hψ, hz₀])
  have hev' := (e.symm.continuous.tendsto z₀).eventually hev
  filter_upwards [hev'] with x hx hφx hfd
  have hcomp : fderiv ℝ ψ (e.symm x) =
      (fderiv ℝ φ x).comp (e.toContinuousLinearEquiv : _ →L[ℝ] E) := by
    have := e.toContinuousLinearEquiv.comp_right_fderiv (f := φ) (x := e.symm x)
    simpa [hψ] using this
  rw [hcomp, hfd, ContinuousLinearMap.zero_comp, norm_zero] at hx
  have hψx : ψ (e.symm x) = φ x := by simp [hψ]
  rw [hψx] at hx
  have hpos : 0 < |φ x| ^ θ := Real.rpow_pos_of_pos (abs_pos.2 hφx) θ
  nlinarith

end HRT.Loj

end

end
