module

public import Mathlib
public import HRTLean.Frozen.Prop39
public import HRTLean.Infra.CountingFn
public import HRTLean.Provider.EssPoints
public import HRTLean.Provider.SmallConfigurations
public import HRTLean.Provider.Prop39

/-!
# Five time-frequency shifts in dimension one (Theorem 3.9)
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped Pointwise

namespace HRT

variable {d : ℕ}

/-- A vertex of the convex hull of `Λ` has only one representation as a midpoint of `Λ`. -/
theorem eq_of_add_eq_add_self {S : Set (Phase d)} {p x y : Phase d}
    (hp : p ∈ (convexHull ℝ S).extremePoints ℝ) (hx : x ∈ S) (hy : y ∈ S)
    (h : x + y = p + p) : x = p ∧ y = p := by
  have hmid : p ∈ openSegment ℝ x y := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [← smul_add, h, ← two_smul ℝ p, smul_smul]
    norm_num
  have h1 := (mem_extremePoints.1 hp).2 x (subset_convexHull ℝ _ hx) y
    (subset_convexHull ℝ _ hy) hmid
  exact ⟨h1.1, h1.2⟩

/-- The convex hull of a nonempty finite subset of phase space has a vertex. -/
theorem exists_mem_extremePoints {Λ : Finset (Phase d)} (hne : Λ.Nonempty) :
    ∃ p, p ∈ (convexHull ℝ (Λ : Set (Phase d))).extremePoints ℝ := by
  have : ContinuousSMul ℝ (Phase d) := IsBoundedSMul.continuousSMul
  exact (Set.Finite.isCompact_convexHull (𝕜 := ℝ) Λ.finite_toSet).extremePoints_nonempty
    (hne.to_set.convexHull (𝕜 := ℝ))

/-- A set with more than `k` elements contains `k + 1` of them. -/
theorem exists_finset_card_eq_of_not_encard_le {α : Type*} {S : Set α} {k : ℕ}
    (h : ¬ S.encard ≤ k) : ∃ F : Finset α, (F : Set α) ⊆ S ∧ F.card = k + 1 := by
  have h1 : ((k + 1 : ℕ) : ℕ∞) ≤ S.encard := by
    push_cast
    exact Order.add_one_le_of_lt (not_le.1 h)
  obtain ⟨F, hF, hFcard⟩ := Set.exists_subset_encard_eq h1
  obtain ⟨F, rfl⟩ := (Set.finite_of_encard_eq_coe hFcard).exists_finset_coe
  rw [Set.encard_coe_eq_coe_finsetCard] at hFcard
  exact ⟨F, hF, by exact_mod_cast hFcard⟩

namespace Provider

/-- If five shifts span a space of dimension at most three and `p` is a vertex of the convex hull of
the five points, then `ω(z - p, w - p)` is an integer for any two of the other points. -/
theorem exists_int_sympForm_of_finrank_le_three (f : L2 d) (hf : f ≠ 0) (Λ : Finset (Phase d))
    (hcard : Λ.card = 5) (hdim : Module.finrank ℂ (gaborSpan f Λ) ≤ 3) {p : Phase d}
    (hp : p ∈ (convexHull ℝ (Λ : Set (Phase d))).extremePoints ℝ) {z w : Phase d} (hz : z ∈ Λ)
    (hw : w ∈ Λ) (hzp : z ≠ p) (hwp : w ≠ p) (hzw : z ≠ w) :
    ∃ n : ℤ, sympForm (z - p) (w - p) = n := by
  classical
  have hpΛ : p ∈ Λ := by simpa using extremePoints_convexHull_subset hp
  set Λ' := (Λ.erase z).erase w with hΛ'
  have hcard' : Λ'.card = 3 := by
    rw [hΛ', Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hzw.symm, hw⟩),
      Finset.card_erase_of_mem hz, hcard]
  have hsub : Λ' ⊆ Λ := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hpΛ' : p ∈ Λ' := by simp [hΛ', hzp.symm, hwp.symm, hpΛ]
  have hzΛ' : z ∉ Λ' := by simp [hΛ']
  have hwΛ' : w ∉ Λ' := by simp [hΛ']
  have hdim' : Module.finrank ℂ (gaborSpan f Λ') = 3 := by
    rw [← hcard', ← linearIndepOn_iff_finrank_gaborSpan]
    exact linearIndepOn_tfShift_of_card_le_three f hf Λ' hcard'.le
  have hfd := finiteDimensional_gaborSpan f Λ
  have hspan : gaborSpan f Λ' = gaborSpan f Λ :=
    Submodule.eq_of_le_of_finrank_le (gaborSpan_mono f hsub) (hdim'.symm ▸ hdim)
  have hess : ∀ x ∈ Λ, x ∉ Λ' → x ∈ essExceptionalSet f Λ' := by
    intro x hx hxΛ'
    refine mem_essExceptionalSet_of_mem hxΛ' ?_ ?_
    · rw [hspan]
      exact coe_subset_exceptionalSet_gaborSpan f Λ hx
    · intro l hl
      refine linearIndepOn_tfShift_of_card_le_three f hf _ ?_
      rw [Finset.card_insert_of_notMem fun h => hxΛ' (Finset.mem_of_mem_erase h),
        Finset.card_erase_of_mem hl, hcard']
  obtain ⟨-, c, hc, hcz⟩ := hess z hz hzΛ'
  obtain ⟨-, e, he, hew⟩ := hess w hw hwΛ'
  obtain ⟨a, b, x, -, -, -, habx⟩ := Finset.card_eq_three.1 hcard'
  refine exists_int_sympForm_eq f Λ' Λ' (linearIndepOn_add_triple f hf a b x Λ' ?_) z w c e hc he
    hcz hew p p hpΛ' hpΛ' ?_
  · intro y hy
    rw [habx] at hy
    simpa using hy
  · intro l hl m hm hlm
    exact eq_of_add_eq_add_self hp (hsub hl) (hsub hm) hlm

/-- Theorem 3.9, first assertion. -/
theorem four_le_finrank_gaborSpan (f : L2 1) (hf : f ≠ 0) (Λ : Finset (Phase 1))
    (hΛ : Λ.card = 5) : 4 ≤ Module.finrank ℂ (gaborSpan f Λ) := by
  classical
  by_contra hlt
  have hdim : Module.finrank ℂ (gaborSpan f Λ) ≤ 3 := by omega
  -- the five shifts are dependent
  have hdep : ¬ LinearIndepOn ℂ (fun z => tfShift z f) (Λ : Set (Phase 1)) := by
    rw [linearIndepOn_iff_finrank_gaborSpan, hΛ]
    omega
  have hne : Λ.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨p, hp⟩ := exists_mem_extremePoints hne
  have hpΛ : p ∈ Λ := by simpa using extremePoints_convexHull_subset hp
  have hint : ∀ z ∈ Λ, ∀ w ∈ Λ, ∃ n : ℤ, sympForm (z - p) (w - p) = n := by
    intro z hz w hw
    by_cases hzp : z = p
    · exact ⟨0, by simp [hzp, sympForm]⟩
    by_cases hwp : w = p
    · exact ⟨0, by simp [hwp, sympForm]⟩
    by_cases hzw : z = w
    · exact ⟨0, by rw [hzw, sympForm_self, Int.cast_zero]⟩
    exact exists_int_sympForm_of_finrank_le_three f hf Λ hΛ hdim hp hz hw hzp hwp hzw
  obtain ⟨a, ha, hap⟩ : ∃ a ∈ Λ, a ≠ p := Finset.exists_mem_ne (by omega) p
  by_cases hcol : ∀ b ∈ Λ, ∃ r : ℝ, b = r • (a - p) + p
  · exact hdep (linearIndepOn_tfShift_of_collinear f hf Λ
      ((collinear_iff_exists_forall_eq_smul_vadd _).2 ⟨p, a - p, hcol⟩))
  · push Not at hcol
    obtain ⟨b, hb, hbr⟩ := hcol
    have hpair : ∀ s t : ℝ, s • (a - p) + t • (b - p) = 0 → s = 0 ∧ t = 0 := by
      intro s t hst
      have ht : t = 0 := by
        by_contra ht
        apply hbr (-(t⁻¹ * s))
        have h1 : t • (b - p) = -(s • (a - p)) := eq_neg_of_add_eq_zero_right hst
        have h2 : b - p = -(t⁻¹ * s) • (a - p) := by
          calc b - p = t⁻¹ • t • (b - p) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
            _ = _ := by rw [h1, smul_neg, smul_smul, neg_smul]
        rw [← h2, sub_add_cancel]
      rw [ht, zero_smul, add_zero] at hst
      exact ⟨(smul_eq_zero.1 hst).resolve_right (sub_ne_zero.2 hap), ht⟩
    have := discreteTopology_dualPair (eq_zero_of_sympForm_pair hpair)
    exact hdep (linearIndepOn_tfShift_of_lattice f hf (dualPair (a - p) (b - p)) p Λ
      fun z hz => mem_dualPair.2 ⟨hint a ha z hz, hint b hb z hz⟩)

/-- For `f ≠ 0` and `dim V ≤ 3`, the exceptional set of `V` has at most four points. -/
theorem encard_exceptionalSet_le_four (f : L2 1) (hf : f ≠ 0) (V : Submodule ℂ (L2 1))
    [FiniteDimensional ℂ V] (hV : Module.finrank ℂ V ≤ 3) : (exceptionalSet f V).encard ≤ 4 := by
  by_contra h
  obtain ⟨F, hF, hc⟩ := exists_finset_card_eq_of_not_encard_le (k := 4) h
  have h1 := four_le_finrank_gaborSpan f hf F hc
  have h2 := Submodule.finrank_mono (gaborSpan_le_of_subset hF)
  omega

/-- Four distinct dependent shifts span a space of dimension three. -/
theorem finrank_gaborSpan_of_four_dependent (f : L2 d) (hf : f ≠ 0) (Λ : Finset (Phase d))
    (hΛ : Λ.card = 4) (hdep : ¬ LinearIndepOn ℂ (fun z => tfShift z f) (Λ : Set (Phase d))) :
    Module.finrank ℂ (gaborSpan f Λ) = 3 := by
  obtain ⟨Λ', hsub, hcard⟩ := Finset.exists_subset_card_eq (show 3 ≤ Λ.card by omega)
  have h1 := (linearIndepOn_iff_finrank_gaborSpan f Λ').1
    (linearIndepOn_tfShift_of_card_le_three f hf Λ' hcard.le)
  have h2 := finrank_gaborSpan_mono f hsub
  have h3 := finrank_gaborSpan_le_card f Λ
  rw [linearIndepOn_iff_finrank_gaborSpan] at hdep
  omega

/-- Theorem 3.9, second assertion. -/
theorem countingFn_three (f : L2 1) (hf : f ≠ 0) :
    ((∃ Λ : Finset (Phase 1), Λ.card = 4 ∧
        ¬ LinearIndepOn ℂ (fun z => tfShift z f) (Λ : Set (Phase 1))) →
      countingFn f 3 = 4) ∧
    ((∀ Λ : Finset (Phase 1), Λ.card = 4 →
        LinearIndepOn ℂ (fun z => tfShift z f) (Λ : Set (Phase 1))) →
      countingFn f 3 = 3) := by
  constructor
  · rintro ⟨Λ, hΛ, hdep⟩
    apply le_antisymm
    · refine iSup₂_le fun Λ hΛ => ?_
      have := finiteDimensional_gaborSpan f Λ
      exact encard_exceptionalSet_le_four f hf _ hΛ.le
    · refine le_trans ?_
        (encard_le_countingFn f Λ (finrank_gaborSpan_of_four_dependent f hf Λ hΛ hdep))
      calc (4 : ℕ∞) = (Λ : Set (Phase 1)).encard := by
            rw [Set.encard_coe_eq_coe_finsetCard, hΛ]
            rfl
        _ ≤ _ := Set.encard_le_encard (coe_subset_exceptionalSet_gaborSpan f Λ)
  · intro h
    apply le_antisymm
    · refine iSup₂_le fun Λ hΛ => ?_
      have hfd := finiteDimensional_gaborSpan f Λ
      by_contra hlt
      obtain ⟨F, hF, hc⟩ := exists_finset_card_eq_of_not_encard_le (k := 3) hlt
      have h1 := (linearIndepOn_iff_finrank_gaborSpan f F).1 (h F hc)
      have h2 := Submodule.finrank_mono (gaborSpan_le_of_subset hF)
      omega
    · exact_mod_cast natCast_le_countingFn le_rfl f hf 3 (by norm_num)

/-- Theorem 3.9, last assertion, relative to the cited examples. -/
theorem iSup_countingFn_three :
    (⨆ (f : L2 1) (_ : f ≠ 0), countingFn f 3) ≤ 4 ∧
    ((⨆ (f : L2 1) (_ : f ≠ 0), countingFn f 3) = 4 ↔
      ∃ f : L2 1, f ≠ 0 ∧ ∃ Λ : Finset (Phase 1), Λ.card = 4 ∧
        ¬ LinearIndepOn ℂ (fun z => tfShift z f) (Λ : Set (Phase 1))) := by
  have hle : (⨆ (f : L2 1) (_ : f ≠ 0), countingFn f 3) ≤ 4 := by
    refine iSup₂_le fun f hf => ?_
    by_cases h : ∃ Λ : Finset (Phase 1), Λ.card = 4 ∧
        ¬ LinearIndepOn ℂ (fun z => tfShift z f) (Λ : Set (Phase 1))
    · exact ((countingFn_three f hf).1 h).le
    · push Not at h
      rw [(countingFn_three f hf).2 h]
      norm_num
  refine ⟨hle, fun h => ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    have h3 : (⨆ (f : L2 1) (_ : f ≠ 0), countingFn f 3) ≤ 3 :=
      iSup₂_le fun f hf => ((countingFn_three f hf).2 (hcon f hf)).le
    rw [h] at h3
    exact absurd h3 (by norm_num)
  · rintro ⟨f, hf, hΛ⟩
    refine le_antisymm hle ?_
    rw [← (countingFn_three f hf).1 hΛ]
    exact le_iSup₂_of_le (f := fun (f : L2 1) (_ : f ≠ 0) => countingFn f 3) f hf le_rfl

/-- First consequence of Theorem 3.9. -/
theorem exceptionalSet_diff_of_card_eq_three (f : L2 1) (hf : f ≠ 0) (Λ : Finset (Phase 1))
    (hΛ : Λ.card = 3) :
    (exceptionalSet f (gaborSpan f Λ) \ (Λ : Set (Phase 1))).encard ≤ 1 ∧
      exceptionalSet f (gaborSpan f Λ) \ (Λ : Set (Phase 1)) = essExceptionalSet f Λ := by
  classical
  have hfd := finiteDimensional_gaborSpan f Λ
  constructor
  · have h1 := encard_exceptionalSet_le_four f hf (gaborSpan f Λ)
      ((finrank_gaborSpan_le_card f Λ).trans hΛ.le)
    rw [← Set.encard_sdiff_add_encard_of_subset (coe_subset_exceptionalSet_gaborSpan f Λ),
      Set.encard_coe_eq_coe_finsetCard, hΛ] at h1
    have h2 : (exceptionalSet f (gaborSpan f Λ) \ (Λ : Set (Phase 1))).encard + (3 : ℕ) ≤
        1 + (3 : ℕ) := by
      refine h1.trans_eq ?_
      norm_num
    exact (ENat.add_le_add_iff_right (ENat.natCast_ne_top 3)).1 h2
  · refine Set.Subset.antisymm ?_ (essExceptionalSet_subset f Λ)
    rintro z ⟨hz, hzΛ⟩
    have hzΛ' : z ∉ Λ := by simpa using hzΛ
    refine mem_essExceptionalSet_of_mem hzΛ' hz fun l hl => ?_
    refine linearIndepOn_tfShift_of_card_le_three f hf _ ?_
    rw [Finset.card_insert_of_notMem fun h => hzΛ' (Finset.mem_of_mem_erase h),
      Finset.card_erase_of_mem hl, hΛ]

/-- Second consequence of Theorem 3.9. -/
theorem exceptionalSet_of_four_dependent (f : L2 1) (hf : f ≠ 0) (Λ : Finset (Phase 1))
    (hΛ : Λ.card = 4) (hdep : ¬ LinearIndepOn ℂ (fun z => tfShift z f) (Λ : Set (Phase 1)))
    (Λ' : Finset (Phase 1)) (hsub : Λ' ⊆ Λ) (hΛ' : Λ'.card = 3) :
    exceptionalSet f (gaborSpan f Λ') = (Λ : Set (Phase 1)) := by
  have hfd := finiteDimensional_gaborSpan f Λ
  have hfd' := finiteDimensional_gaborSpan f Λ'
  have h3 := (linearIndepOn_iff_finrank_gaborSpan f Λ').1
    (linearIndepOn_tfShift_of_card_le_three f hf Λ' hΛ'.le)
  have hspan : gaborSpan f Λ' = gaborSpan f Λ :=
    Submodule.eq_of_le_of_finrank_le (gaborSpan_mono f hsub)
      (by rw [finrank_gaborSpan_of_four_dependent f hf Λ hΛ hdep, h3, hΛ'])
  have h4 := encard_exceptionalSet_le_four f hf (gaborSpan f Λ') (h3.le.trans hΛ'.le)
  have hsub' : (Λ : Set (Phase 1)) ⊆ exceptionalSet f (gaborSpan f Λ') := by
    rw [hspan]
    exact coe_subset_exceptionalSet_gaborSpan f Λ
  refine (Λ.finite_toSet.eq_of_subset_of_encard_le hsub' ?_).symm
  · rw [Set.encard_coe_eq_coe_finsetCard, hΛ]
    exact_mod_cast h4

/-- `N_{1,f}(2) = 2`, and `N_{1,f}(m) ≥ m + ⌊m/3⌋` if four distinct shifts are dependent. -/
theorem countingFn_two_and_lower_bound (f : L2 1) (hf : f ≠ 0) :
    countingFn f 2 = 2 ∧
    ((∃ Λ : Finset (Phase 1), Λ.card = 4 ∧
        ¬ LinearIndepOn ℂ (fun z => tfShift z f) (Λ : Set (Phase 1))) →
      ∀ m : ℕ, 1 ≤ m → ((m + m / 3 : ℕ) : ℕ∞) ≤ countingFn f m) := by
  constructor
  · apply le_antisymm
    · refine iSup₂_le fun Λ hΛ => ?_
      have hfd := finiteDimensional_gaborSpan f Λ
      by_contra hlt
      obtain ⟨F, hF, hc⟩ := exists_finset_card_eq_of_not_encard_le (k := 2) hlt
      have h1 := (linearIndepOn_iff_finrank_gaborSpan f F).1
        (linearIndepOn_tfShift_of_card_le_three f hf F hc.le)
      have h2 := Submodule.finrank_mono (gaborSpan_le_of_subset hF)
      omega
    · exact_mod_cast natCast_le_countingFn le_rfl f hf 2 (by norm_num)
  · intro hdep m
    have h3 := (countingFn_three f hf).1 hdep
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      rcases lt_trichotomy m 3 with hlt | rfl | hgt
      · rw [Nat.div_eq_of_lt hlt, add_zero]
        exact natCast_le_countingFn le_rfl f hf m hm
      · rw [h3]
        norm_num
      · have h1 := ih (m - 3) (by omega) (by omega)
        have h2 := (HRT.countingFn_superadditive le_rfl f hf).1 (m - 3) 3 (by omega) (by norm_num)
        rw [Nat.sub_add_cancel hgt.le] at h2
        refine le_trans ?_ h2
        have h5 : m + m / 3 = m - 3 + (m - 3) / 3 + 4 := by omega
        calc ((m + m / 3 : ℕ) : ℕ∞) = ((m - 3 + (m - 3) / 3 : ℕ) : ℕ∞) + 4 := by
              rw [h5, Nat.cast_add _ 4]
              rfl
          _ ≤ _ := by
              rw [h3]
              exact add_le_add_left h1 4

end Provider

end HRT

end

end
