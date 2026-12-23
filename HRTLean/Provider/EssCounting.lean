module

public import Mathlib
public import HRTLean.Proposed.Defs.EssCountingFn
public import HRTLean.Proposed.Defs.PhasePt
public import HRTLean.Frozen.Thm35
public import HRTLean.Provider.FivePoints
import HRTLean.Provider.Cor36

/-!
# Essential exceptional points: uniqueness and counting
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped Pointwise

namespace HRT

variable {d : ℕ}

namespace Provider

/-- Proposition 3.10, in every dimension. -/
theorem essExceptionalSet_eq_singleton (f : L2 d) (hf : f ≠ 0) (L : Submodule ℤ (Phase d))
    [DiscreteTopology L] (z₀ : Phase d) (Λ : Finset (Phase d)) (hΛ : ∀ l ∈ Λ, l - z₀ ∈ L)
    (z : Phase d) (hz : z ∈ essExceptionalSet f Λ)
    (hw : ∀ w : Phase d,
      (∀ l ∈ (convexHull ℝ (Λ : Set (Phase d))).extremePoints ℝ,
        ∃ n : ℤ, sympForm (z - l) w = n) → w = 0) :
    essExceptionalSet f Λ = {z} := by
  classical
  have hind : LinearIndepOn ℂ (fun z => tfShift z f)
      ((Λ : Set (Phase d)) + (Λ : Set (Phase d))) := by
    rw [← Finset.coe_add]
    refine linearIndepOn_tfShift_of_lattice f hf L (z₀ + z₀) _ fun y hy => ?_
    obtain ⟨l, hl, m, hm, rfl⟩ := Finset.mem_add.1 hy
    rw [add_sub_add_comm]
    exact L.add_mem (hΛ l hl) (hΛ m hm)
  refine Set.eq_singleton_iff_unique_mem.2 ⟨hz, fun z' hz' => ?_⟩
  obtain ⟨-, c, hc, hcz⟩ := hz
  obtain ⟨-, e, he, hez⟩ := hz'
  refine sub_eq_zero.1 (hw (z' - z) fun l hl => ?_)
  have hlΛ : l ∈ Λ := by simpa using extremePoints_convexHull_subset hl
  obtain ⟨n, hn⟩ := exists_int_sympForm_eq f Λ Λ hind z z' c e hc he hcz hez l l hlΛ hlΛ
    fun x hx y hy hxy => eq_of_add_eq_add_self hl hx hy hxy
  refine ⟨n, ?_⟩
  rw [← hn, show z' - l = (z' - z) + (z - l) by abel, sympForm_add_right, sympForm_self, add_zero]

end Provider

/-- For `d ≥ 1` and `f ≠ 0` there are linearly independent Gabor systems of every size. -/
theorem exists_linearIndepOn_card (hd : 1 ≤ d) (f : L2 d) (hf : f ≠ 0) (m : ℕ) :
    ∃ Λ : Finset (Phase d), Λ.card = m ∧
      LinearIndepOn ℂ (fun z => tfShift z f) (Λ : Set (Phase d)) := by
  classical
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nontrivial (Rd d) := inferInstance
  have : Nontrivial (Phase d) := inferInstance
  have : Infinite (Phase d) := Module.Free.infinite ℝ (Phase d)
  induction m with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ m ih =>
    obtain ⟨Λ, hΛ, hind⟩ := ih
    have hfd := finiteDimensional_gaborSpan f Λ
    obtain ⟨z, hz⟩ := (Provider.finite_exceptionalSet hd f hf (gaborSpan f Λ)).exists_notMem
    have hzΛ : z ∉ Λ := fun h => hz (coe_subset_exceptionalSet_gaborSpan f Λ h)
    refine ⟨insert z Λ, by rw [Finset.card_insert_of_notMem hzΛ, hΛ], ?_⟩
    rw [Finset.coe_insert]
    exact (linearIndepOn_insert (by simpa using hzΛ)).2 ⟨hind, hz⟩

/-- `N_{d,f}(m)` is finite for `m ≥ 1`. -/
theorem countingFn_lt_top (hd : 1 ≤ d) (f : L2 d) (hf : f ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    countingFn f m < ⊤ := by
  rcases Nat.lt_or_ge m 2 with h | h
  · rw [show m = 1 by omega, countingFn_one f hf]
    exact ENat.one_lt_top
  · refine lt_of_le_of_lt (iSup₂_le fun Λ hΛ => ?_) (ENat.natCast_lt_top (m ^ 2 - 1))
    exact HRT.exceptionalSet_encard_le hd f hf _ h hΛ

/-- `#E_ess(f,Λ) + m ≤ N_{d,f}(m)` for `#Λ = m` and `G(f,Λ)` independent. -/
theorem encard_essExceptionalSet_add_le (f : L2 d) {m : ℕ} {Λ : Finset (Phase d)}
    (hΛ : Λ.card = m) (hind : LinearIndepOn ℂ (fun z => tfShift z f) (Λ : Set (Phase d))) :
    (essExceptionalSet f Λ).encard + m ≤ countingFn f m := by
  have h1 : Module.finrank ℂ (gaborSpan f Λ) = m := by
    rw [(linearIndepOn_iff_finrank_gaborSpan f Λ).1 hind, hΛ]
  refine le_trans ?_ (Provider.encard_le_countingFn f Λ h1)
  rw [← Set.encard_sdiff_add_encard_of_subset (coe_subset_exceptionalSet_gaborSpan f Λ),
    Set.encard_coe_eq_coe_finsetCard, hΛ]
  gcongr
  exact essExceptionalSet_subset f Λ

namespace Provider

/-- The maximum in the definition of `N^ess_{d,f}(m)` is attained and finite, and
`N^ess_{d,f}(m) + m ≤ N_{d,f}(m)`. -/
theorem essCountingFn_attained (hd : 1 ≤ d) (f : L2 d) (hf : f ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    (∃ Λ : Finset (Phase d), Λ.card = m ∧
      LinearIndepOn ℂ (fun z => tfShift z f) (Λ : Set (Phase d)) ∧
      (essExceptionalSet f Λ).Finite ∧ (essExceptionalSet f Λ).encard = essCountingFn f m) ∧
    essCountingFn f m + m ≤ countingFn f m := by
  let ι := {Λ : Finset (Phase d) // Λ.card = m ∧
    LinearIndepOn ℂ (fun z => tfShift z f) (Λ : Set (Phase d))}
  have hι : Nonempty ι := by
    obtain ⟨Λ, h⟩ := exists_linearIndepOn_card hd f hf m
    exact ⟨⟨Λ, h⟩⟩
  have heq : essCountingFn f m = ⨆ Λ : ι, (essExceptionalSet f Λ.1).encard := by
    unfold essCountingFn
    apply le_antisymm
    · refine iSup_le fun Λ => iSup_le fun h1 => iSup_le fun h2 => ?_
      exact le_iSup (fun Λ : ι => (essExceptionalSet f Λ.1).encard) ⟨Λ, h1, h2⟩
    · refine iSup_le fun Λ => ?_
      exact le_iSup_of_le Λ.1 (le_iSup_of_le Λ.2.1 (le_iSup_of_le Λ.2.2 le_rfl))
  have hlt := countingFn_lt_top hd f hf hm
  have hbdd : ∀ Λ : ι, (essExceptionalSet f Λ.1).encard ≤ countingFn f m := fun Λ =>
    le_self_add.trans (encard_essExceptionalSet_add_le f Λ.2.1 Λ.2.2)
  obtain ⟨Λ, hΛ⟩ := ENat.exists_eq_iSup_of_lt_top
    (f := fun Λ : ι => (essExceptionalSet f Λ.1).encard) ((iSup_le hbdd).trans_lt hlt)
  have hΛ' : (essExceptionalSet f Λ.1).encard = essCountingFn f m := hΛ.trans heq.symm
  refine ⟨⟨Λ.1, Λ.2.1, Λ.2.2, ?_, hΛ'⟩, ?_⟩
  · exact Set.encard_lt_top_iff.1 ((hbdd Λ).trans_lt hlt)
  · rw [← hΛ']
    exact encard_essExceptionalSet_add_le f Λ.2.1 Λ.2.2

/-- In dimension one, `N^ess_{1,f}(3) = N_{1,f}(3) - 3 ∈ {0, 1}`. -/
theorem essCountingFn_three (f : L2 1) (hf : f ≠ 0) :
    essCountingFn f 3 + 3 = countingFn f 3 ∧ (essCountingFn f 3 = 0 ∨ essCountingFn f 3 = 1) := by
  classical
  have hle := (essCountingFn_attained le_rfl f hf 3 (by norm_num)).2
  have h3 : ((3 : ℕ) : ℕ∞) = 3 := rfl
  rw [h3] at hle
  by_cases h : ∃ Λ : Finset (Phase 1), Λ.card = 4 ∧
      ¬ LinearIndepOn ℂ (fun z => tfShift z f) (Λ : Set (Phase 1))
  · rw [(countingFn_three f hf).1 h] at hle ⊢
    obtain ⟨Λ, hΛ, hdep⟩ := h
    obtain ⟨Λ', hsub, hcard⟩ := Finset.exists_subset_card_eq (show 3 ≤ Λ.card by omega)
    have h1 : (1 : ℕ∞) ≤ (essExceptionalSet f Λ').encard := by
      rw [← (exceptionalSet_diff_of_card_eq_three f hf Λ' hcard).2,
        exceptionalSet_of_four_dependent f hf Λ hΛ hdep Λ' hsub hcard,
        Set.one_le_encard_iff_nonempty]
      obtain ⟨z, hz, hz'⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show Λ'.card < Λ.card by omega)
      exact ⟨z, by simpa using hz, by simpa using hz'⟩
    have h2 : (1 : ℕ∞) ≤ essCountingFn f 3 := h1.trans (le_iSup_of_le Λ' (le_iSup_of_le hcard
      (le_iSup_of_le (linearIndepOn_tfShift_of_card_le_three f hf Λ' hcard.le) le_rfl)))
    have h4 : essCountingFn f 3 ≤ 1 := by
      refine (ENat.add_le_add_iff_right (ENat.natCast_ne_top 3)).1 (hle.trans_eq ?_)
      norm_num
    have h5 := le_antisymm h4 h2
    rw [h5]
    exact ⟨by norm_num, Or.inr rfl⟩
  · push Not at h
    rw [(countingFn_three f hf).2 h] at hle ⊢
    have h4 : essCountingFn f 3 ≤ 0 := by
      refine (ENat.add_le_add_iff_right (ENat.natCast_ne_top 3)).1 (hle.trans_eq ?_)
      norm_num
    have h5 : essCountingFn f 3 = 0 := le_antisymm h4 zero_le
    rw [h5]
    exact ⟨by norm_num, Or.inl rfl⟩

end Provider

end HRT

end

end
