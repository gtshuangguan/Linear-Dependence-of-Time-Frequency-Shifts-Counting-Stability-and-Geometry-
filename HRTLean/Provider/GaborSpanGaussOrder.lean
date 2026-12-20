module

public import Mathlib
public import HRTLean.Frozen.Defs.GaborSpan
public import HRTLean.Frozen.Defs.GaussWin
public import HRTLean.Frozen.Defs.NondegMatrix
public import HRTLean.Frozen.Defs.ExceptionalSet
public import HRTLean.Frozen.Defs.EffExceptionalSet
public import HRTLean.Frozen.NormGaussWin
public import HRTLean.Frozen.Prop55
public import HRTLean.Frozen.Thm35
public import HRTLean.Infra.Gabor
public import HRTLean.Infra.GaussProp55
public import HRTLean.Provider.Cor54

/-!
# Provider for `HRT.hausdorffEDist_volume_effExceptionalSet_gaborSpan_gaussWin`

The Gaussian consequence (l.969 and S-3), Lean route PR-19. By the sealed Proposition 5.5,
`E(g_d, span{π(w) g_d : w ∈ Λ}) = Λ` and `M_w` is positive definite at every `w ∈ Λ`; the shift map
of `g_d` is differentiable (`HRT.Gauss.hasFDerivAt_tfShift_gaussWin`). Then the order-`ε` bounds
`c ε ≤ d_H(E, E_ε) ≤ C ε` (`hausdorffEDist_order_of_differentiableAt`, from the ellipsoid limit at
each point) and the volume asymptotics of Corollary 5.4 (`cor54_of_differentiableAt`) follow.
-/

@[expose] public section

noncomputable section

open HRT.ExcDist

namespace HRT.Shape

open MeasureTheory Metric Filter Topology Asymptotics Module

variable {d : ℕ}

theorem det_sqrtPhase_ne_zero {M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ} (hM : M.PosDef) :
    LinearMap.det (sqrtPhase hM.1) ≠ 0 := by
  rw [det_sqrtPhase, prod_sqrt_eigenvalues hM]
  exact (Real.sqrt_pos.2 hM.det_pos).ne'

/-- The ellipsoid of a positive definite matrix is bounded. -/
theorem exists_norm_le_of_mem_ellipsoid {M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}
    (hM : M.PosDef) : ∃ R > 0, ∀ y ∈ ellipsoid M, ‖y‖ ≤ R := by
  obtain ⟨c, hc, hcS⟩ := exists_pos_mul_norm_le _ (det_ne_zero_ker (det_sqrtPhase_ne_zero hM))
  refine ⟨1 / c, by positivity, fun y hy => ?_⟩
  rw [ellipsoid_eq_preimage hM.posSemidef, Set.mem_preimage, mem_closedBall_zero_iff] at hy
  rw [le_div_iff₀ hc]
  linarith [hcS y]

/-- The ellipsoid of a positive definite matrix contains a nonzero point. -/
theorem exists_mem_ellipsoid_norm_pos (hd : 1 ≤ d)
    {M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ} (hM : M.PosDef) :
    ∃ k ∈ ellipsoid M, 0 < ‖k‖ := by
  have hker := det_ne_zero_ker (det_sqrtPhase_ne_zero hM)
  have : Nontrivial (Phase d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [HRT.finrank_phase]; omega)
  obtain ⟨v, hv⟩ := exists_ne (0 : Phase d)
  set S := sqrtPhase hM.1 with hSdef
  have hSv : S v ≠ 0 := fun h => hv (by
    have hmem : v ∈ LinearMap.ker S := h
    rw [hker] at hmem
    exact hmem)
  refine ⟨‖S v‖⁻¹ • v, ?_, ?_⟩
  · rw [ellipsoid_eq_preimage hM.posSemidef, Set.mem_preimage, mem_closedBall_zero_iff, ← hSdef,
      map_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hSv)]
  · rw [norm_smul, norm_inv, norm_norm]
    exact mul_pos (inv_pos.2 (norm_pos_iff.2 hSv)) (norm_pos_iff.2 hv)

/-- Under the hypotheses of Corollary 5.4, `d_H(E, E_ε)` is of exact order `ε`. -/
theorem hausdorffEDist_order_of_differentiableAt (hd : 1 ≤ d) (f : L2 d) (hf : ‖f‖ = 1)
    {m : ℕ} (hm : 2 ≤ m) (V : Submodule ℂ (L2 d)) (hV : Module.finrank ℂ V = m)
    (hE : (exceptionalSet f V).Nonempty)
    (hdiff : ∀ z₀ ∈ exceptionalSet f V,
      DifferentiableAt ℝ (fun w : Phase d => tfShift (z₀ + w) f) 0)
    (hM : ∀ z₀ ∈ exceptionalSet f V, (nondegMatrix f V z₀).PosDef) :
    ∃ c > 0, ∃ C > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ENNReal.ofReal (c * ε) ≤ hausdorffEDist (exceptionalSet f V) (effExceptionalSet f V ε) ∧
        hausdorffEDist (exceptionalSet f V) (effExceptionalSet f V ε) ≤
          ENNReal.ofReal (C * ε) := by
  have : FiniteDimensional ℂ V := Module.finite_of_finrank_pos (by omega)
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hf
    exact zero_ne_one hf
  have hfin : (exceptionalSet f V).Finite :=
    Set.finite_of_encard_le_coe (_root_.HRT.exceptionalSet_encard_le hd f hf0 V hm hV)
  set E := hfin.toFinset with hEdef
  have hEne : E.Nonempty := by
    obtain ⟨z, hz⟩ := hE
    exact ⟨z, hfin.mem_toFinset.2 hz⟩
  have hloc : ∀ z₀ ∈ exceptionalSet f V, ∃ ρ > 0, ∀ U ∈ 𝓝 (0 : Phase d), U ⊆ ball 0 ρ →
      Tendsto (fun ε : ℝ => hausdorffEDist
          ((fun z => ε⁻¹ • (z - z₀)) '' (effExceptionalSet f V ε ∩ {z | z - z₀ ∈ U}))
          (ellipsoid (nondegMatrix f V z₀))) (𝓝[>] 0) (𝓝 0) := fun z₀ hz₀ => by
    obtain ⟨ρ, hρ, h⟩ := prop53_of_differentiableAt f hm V hV z₀ hz₀ (hdiff z₀ hz₀) (hM z₀ hz₀)
    exact ⟨ρ, hρ, fun U hU hUρ => (h U hU hUρ).1⟩
  choose! ρ hρpos hρ using hloc
  have hRex : ∀ z₀ ∈ exceptionalSet f V,
      ∃ R > 0, ∀ y ∈ ellipsoid (nondegMatrix f V z₀), ‖y‖ ≤ R :=
    fun z₀ hz₀ => exists_norm_le_of_mem_ellipsoid (hM z₀ hz₀)
  choose! R hRpos hR using hRex
  obtain ⟨r₁, hr₁, hr₁ρ⟩ : ∃ r₁ > 0, ∀ z₀ ∈ E, r₁ ≤ ρ z₀ :=
    ⟨E.inf' hEne ρ, (Finset.lt_inf'_iff _).2 fun z₀ hz₀ => hρpos z₀ (hfin.mem_toFinset.1 hz₀),
      fun z₀ hz₀ => Finset.inf'_le _ hz₀⟩
  obtain ⟨r₂, hr₂, hr₂s⟩ : ∃ r₂ > 0, ∀ a ∈ E, ∀ b ∈ E, a ≠ b → 2 * r₂ ≤ dist a b := by
    set P := (E ×ˢ E).filter (fun p => p.1 ≠ p.2) with hPdef
    have hmemP : ∀ a ∈ E, ∀ b ∈ E, a ≠ b → (a, b) ∈ P := fun a ha b hb hab =>
      Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, hb⟩, hab⟩
    rcases P.eq_empty_or_nonempty with hP | hP
    · refine ⟨1, one_pos, fun a ha b hb hab => ?_⟩
      have := hmemP a ha b hb hab
      rw [hP] at this
      simp at this
    · have hpos : 0 < P.inf' hP (fun p => dist p.1 p.2) :=
        (Finset.lt_inf'_iff _).2 fun p hp => dist_pos.2 (Finset.mem_filter.1 hp).2
      refine ⟨P.inf' hP (fun p => dist p.1 p.2) / 2, by positivity, fun a ha b hb hab => ?_⟩
      have := Finset.inf'_le (fun p : Phase d × Phase d => dist p.1 p.2) (hmemP a ha b hb hab)
      linarith
  set r := min r₁ r₂ with hrdef
  have hr : 0 < r := lt_min hr₁ hr₂
  have hrr₂ : r ≤ r₂ := min_le_right _ _
  set U : Set (Phase d) := ball 0 r with hUdef
  have hU : U ∈ 𝓝 (0 : Phase d) := ball_mem_nhds 0 hr
  have hUρ : ∀ z₀ ∈ E, U ⊆ ball 0 (ρ z₀) := fun z₀ hz₀ =>
    ball_subset_ball ((min_le_left _ _).trans (hr₁ρ z₀ hz₀))
  set W := ⋃ z₀ ∈ E, {z | z - z₀ ∈ U} with hWdef
  have hWo : IsOpen W := isOpen_biUnion fun z₀ _ => by
    rw [hUdef, setOf_sub_mem_ball]; exact isOpen_ball
  have hEW : exceptionalSet f V ⊆ W := fun z hz =>
    Set.mem_biUnion (hfin.mem_toFinset.2 hz) (by simp [hUdef, hr])
  have hev := eventually_effExceptionalSet_subset f hf V hWo hEW
  -- the constants
  set C := 1 + ∑ z₀ ∈ E, R z₀ with hCdef
  have hRC : ∀ z₀ ∈ E, R z₀ + 1 ≤ C := fun z₀ hz₀ => by
    have := Finset.single_le_sum (f := R)
      (fun i hi => (hRpos i (hfin.mem_toFinset.1 hi)).le) hz₀
    linarith
  have hC : 0 < C := by
    obtain ⟨z₀, hz₀⟩ := hEne
    have := hRC z₀ hz₀
    have := hRpos z₀ (hfin.mem_toFinset.1 hz₀)
    linarith
  obtain ⟨z₁, hz₁⟩ := hEne
  have hz₁E : z₁ ∈ exceptionalSet f V := hfin.mem_toFinset.1 hz₁
  obtain ⟨k₀, hk₀, hk₀pos⟩ := exists_mem_ellipsoid_norm_pos hd (hM z₁ hz₁E)
  set c₁ := ‖k₀‖ with hc₁def
  -- the eventual statements
  have hup : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z₀ ∈ E, hausdorffEDist
      ((fun z => ε⁻¹ • (z - z₀)) '' (effExceptionalSet f V ε ∩ {z | z - z₀ ∈ U}))
      (ellipsoid (nondegMatrix f V z₀)) < ENNReal.ofReal 1 :=
    (Filter.eventually_all_finset E).2 fun z₀ hz₀ =>
      (hρ z₀ (hfin.mem_toFinset.1 hz₀) U hU (hUρ z₀ hz₀)).eventually
        (gt_mem_nhds (ENNReal.ofReal_pos.2 one_pos))
  have hlow : ∀ᶠ ε in 𝓝[>] (0 : ℝ), hausdorffEDist
      ((fun z => ε⁻¹ • (z - z₁)) '' (effExceptionalSet f V ε ∩ {z | z - z₁ ∈ U}))
      (ellipsoid (nondegMatrix f V z₁)) < ENNReal.ofReal (c₁ / 2) :=
    (hρ z₁ hz₁E U hU (hUρ z₁ hz₁)).eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.2 (by positivity)))
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ((hev.and hup).and hlow)
  refine ⟨c₁ / 2, by positivity, C, hC, min u (2 * r / c₁), lt_min hu (by positivity),
    fun ε hε hεε => ?_⟩
  have hεu : ε < u := hεε.trans_le (min_le_left _ _)
  have hεr : c₁ * ε < 2 * r := by
    have := hεε.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ hk₀pos] at this
    linarith
  obtain ⟨⟨hεW, hεup⟩, hεlow⟩ := hsub ⟨hε, hεu⟩
  -- a useful identity
  have hnorm : ∀ z₀ x : Phase d, ‖x - z₀‖ = ε * ‖ε⁻¹ • (x - z₀)‖ := fun z₀ x => by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε, mul_inv_cancel_left₀ hε.ne']
  refine ⟨?_, ?_⟩
  · -- lower bound: a point of `E_ε` at distance `≥ c₁ ε / 2` from `E`
    rw [hausdorffEDist_comm] at hεlow
    obtain ⟨a, ha, hka⟩ := exists_edist_lt_of_hausdorffEDist_lt hk₀ hεlow
    rw [edist_lt_ofReal, dist_eq_norm] at hka
    obtain ⟨x, ⟨hxE, hxU⟩, rfl⟩ := ha
    have hxa : c₁ / 2 * ε < ‖x - z₁‖ := by
      have h1 := norm_sub_norm_le k₀ (ε⁻¹ • (x - z₁))
      rw [hnorm z₁ x]
      nlinarith
    have hxr : ‖x - z₁‖ < r := by simpa [hUdef] using hxU
    refine le_trans ?_ (infEDist_le_hausdorffEDist_of_mem (s := effExceptionalSet f V ε)
      (t := exceptionalSet f V) hxE) |>.trans_eq hausdorffEDist_comm
    refine le_infEDist.2 fun y hy => ?_
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hyz : y = z₁
    · rw [hyz, dist_eq_norm]; exact hxa.le
    · have h3 := hr₂s z₁ hz₁ y (hfin.mem_toFinset.2 hy) (Ne.symm hyz)
      have h4 := dist_triangle z₁ x y
      rw [dist_comm z₁ x, dist_eq_norm x z₁] at h4
      linarith
  · -- upper bound
    refine hausdorffEDist_le_of_mem_edist (fun x hx => ⟨x, ?_, by simp⟩) (fun x hx => ?_)
    · show infDist (tfShift x f) (V : Set (L2 d)) ≤ ε
      rw [infDist_zero_of_mem (show tfShift x f ∈ (V : Set (L2 d)) from hx)]
      exact hε.le
    · obtain ⟨z₀, hz₀, hxz⟩ := Set.mem_iUnion₂.1 (hεW hx)
      have ha : ε⁻¹ • (x - z₀) ∈ (fun z => ε⁻¹ • (z - z₀)) ''
          (effExceptionalSet f V ε ∩ {z | z - z₀ ∈ U}) := ⟨x, ⟨hx, hxz⟩, rfl⟩
      obtain ⟨k, hk, hak⟩ := exists_edist_lt_of_hausdorffEDist_lt ha (hεup z₀ hz₀)
      rw [edist_lt_ofReal, dist_eq_norm] at hak
      have hkR := hR z₀ (hfin.mem_toFinset.1 hz₀) k hk
      have h1 := norm_sub_norm_le (ε⁻¹ • (x - z₀)) k
      have h2 := hRC z₀ hz₀
      refine ⟨z₀, hfin.mem_toFinset.1 hz₀, ?_⟩
      rw [edist_dist, dist_eq_norm, hnorm z₀ x]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_comm C ε]
      exact mul_le_mul_of_nonneg_left (by linarith) hε.le

/-- The Gaussian-shift consequence: the statement of the frozen anchor, proved here. -/
theorem gaussShiftOrder (hd : 1 ≤ d) (Λ : Finset (Phase d)) (hΛ : 2 ≤ Λ.card) :
    (∃ c > 0, ∃ C > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ENNReal.ofReal (c * ε) ≤
          hausdorffEDist (exceptionalSet (gaussWin d) (gaborSpan (gaussWin d) Λ))
            (effExceptionalSet (gaussWin d) (gaborSpan (gaussWin d) Λ) ε) ∧
        hausdorffEDist (exceptionalSet (gaussWin d) (gaborSpan (gaussWin d) Λ))
            (effExceptionalSet (gaussWin d) (gaborSpan (gaussWin d) Λ) ε) ≤
          ENNReal.ofReal (C * ε)) ∧
    (fun ε : ℝ => (volume (effExceptionalSet (gaussWin d) (gaborSpan (gaussWin d) Λ) ε)).toReal)
      ~[𝓝[>] 0] fun ε => (volume (ball (0 : Phase d) 1)).toReal * ε ^ (2 * d) *
        ∑ w ∈ Λ, (nondegMatrix (gaussWin d) (gaborSpan (gaussWin d) Λ) w).det ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨hEΛ, hgood⟩ := _root_.HRT.exceptionalSet_gaborSpan_gaussWin hd Λ
  have hg : ‖gaussWin d‖ = 1 := _root_.HRT.norm_gaussWin d
  have hg0 : gaussWin d ≠ 0 := by
    rintro h
    rw [h, norm_zero] at hg
    exact zero_ne_one hg
  have : FiniteDimensional ℂ (gaborSpan (gaussWin d) Λ) :=
    _root_.HRT.finiteDimensional_gaborSpan (gaussWin d) Λ
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < Λ.card)
  have hmem : ∀ z ∈ Λ, tfShift z (gaussWin d) ∈ gaborSpan (gaussWin d) Λ := fun z hz =>
    Submodule.subset_span ⟨z, hz, rfl⟩
  have hm : 2 ≤ Module.finrank ℂ (gaborSpan (gaussWin d) Λ) :=
    _root_.HRT.two_le_finrank_of_mem (gaussWin d) hg0 _ hab (hmem a ha) (hmem b hb)
  have hE : (exceptionalSet (gaussWin d) (gaborSpan (gaussWin d) Λ)).Nonempty := by
    rw [hEΛ]; exact ⟨a, ha⟩
  have hdiff : ∀ z₀ ∈ exceptionalSet (gaussWin d) (gaborSpan (gaussWin d) Λ),
      DifferentiableAt ℝ (fun w : Phase d => tfShift (z₀ + w) (gaussWin d)) 0 :=
    fun z₀ hz₀ => (hgood z₀ (by rw [hEΛ] at hz₀; exact hz₀)).1
  have hM : ∀ z₀ ∈ exceptionalSet (gaussWin d) (gaborSpan (gaussWin d) Λ),
      (nondegMatrix (gaussWin d) (gaborSpan (gaussWin d) Λ) z₀).PosDef :=
    fun z₀ hz₀ => (hgood z₀ (by rw [hEΛ] at hz₀; exact hz₀)).2
  refine ⟨hausdorffEDist_order_of_differentiableAt hd _ hg hm _ rfl hE hdiff hM, ?_⟩
  have h := cor54_of_differentiableAt hd _ hg hm _ rfl hE hdiff hM
  rw [hEΛ, finsum_mem_coe_finset] at h
  exact h

end HRT.Shape

namespace HRT.Provider

open MeasureTheory Metric Filter Topology Asymptotics

variable {d : ℕ}

/-- The Gaussian Gabor-span consequence of Theorem D (S-3), route PR-19. -/
theorem hausdorffEDist_volume_effExceptionalSet_gaborSpan_gaussWin (hd : 1 ≤ d)
    (Λ : Finset (Phase d)) (hΛ : 2 ≤ Λ.card) :
    (∃ c > 0, ∃ C > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ENNReal.ofReal (c * ε) ≤
          hausdorffEDist (exceptionalSet (gaussWin d) (gaborSpan (gaussWin d) Λ))
            (effExceptionalSet (gaussWin d) (gaborSpan (gaussWin d) Λ) ε) ∧
        hausdorffEDist (exceptionalSet (gaussWin d) (gaborSpan (gaussWin d) Λ))
            (effExceptionalSet (gaussWin d) (gaborSpan (gaussWin d) Λ) ε) ≤
          ENNReal.ofReal (C * ε)) ∧
    (fun ε : ℝ => (volume (effExceptionalSet (gaussWin d) (gaborSpan (gaussWin d) Λ) ε)).toReal)
      ~[𝓝[>] 0] fun ε => (volume (ball (0 : Phase d) 1)).toReal * ε ^ (2 * d) *
        ∑ w ∈ Λ, (nondegMatrix (gaussWin d) (gaborSpan (gaussWin d) Λ) w).det ^ (-(1 / 2 : ℝ)) :=
  HRT.Shape.gaussShiftOrder hd Λ hΛ

end HRT.Provider


end

end
