module

public import Mathlib
public import HRTLean.Frozen.Defs.CountingFn
public import HRTLean.Proposed.Defs.EssExceptionalSet
public import HRTLean.Infra.Gabor

/-!
# Dimensions of Gabor spans and essential exceptional points: linear algebra
-/

public section

noncomputable section

open MeasureTheory Filter Topology

namespace HRT

variable {d : ℕ}

/-- `G(f,Λ)` is linearly independent iff its span has dimension `#Λ`. -/
theorem linearIndepOn_iff_finrank_gaborSpan (f : L2 d) (Λ : Finset (Phase d)) :
    LinearIndepOn ℂ (fun z => tfShift z f) (Λ : Set (Phase d)) ↔
      Module.finrank ℂ (gaborSpan f Λ) = Λ.card := by
  have h : Set.range (fun z : (Λ : Set (Phase d)) => tfShift (z : Phase d) f) =
      (fun z => tfShift z f) '' (Λ : Set (Phase d)) := by
    ext x
    simp
  rw [LinearIndepOn, linearIndependent_iff_card_eq_finrank_span, h, Set.finrank, gaborSpan]
  simp only [Finset.coe_sort_coe, Fintype.card_coe]
  exact eq_comm

theorem finrank_gaborSpan_le_card (f : L2 d) (Λ : Finset (Phase d)) :
    Module.finrank ℂ (gaborSpan f Λ) ≤ Λ.card := by
  classical
  unfold gaborSpan
  rw [← Finset.coe_image]
  exact (finrank_span_finset_le_card _).trans Finset.card_image_le

theorem gaborSpan_mono (f : L2 d) {Λ Λ' : Finset (Phase d)} (h : Λ ⊆ Λ') :
    gaborSpan f Λ ≤ gaborSpan f Λ' :=
  Submodule.span_mono (Set.image_mono (by exact_mod_cast h))

theorem finrank_gaborSpan_mono (f : L2 d) {Λ Λ' : Finset (Phase d)} (h : Λ ⊆ Λ') :
    Module.finrank ℂ (gaborSpan f Λ) ≤ Module.finrank ℂ (gaborSpan f Λ') := by
  have := finiteDimensional_gaborSpan f Λ'
  exact Submodule.finrank_mono (gaborSpan_mono f h)

theorem mem_gaborSpan_iff (f : L2 d) (Λ : Finset (Phase d)) (x : L2 d) :
    x ∈ gaborSpan f Λ ↔ ∃ c : Phase d → ℂ, x = ∑ w ∈ Λ, c w • tfShift w f := by
  classical
  unfold gaborSpan
  rw [Submodule.mem_span_image_finset_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨fun w => if h : w ∈ Λ then c ⟨w, h⟩ else 0, ?_⟩
    rw [← Finset.sum_coe_sort Λ]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp
  · rintro ⟨c, rfl⟩
    exact ⟨fun w => c w, Finset.sum_coe_sort Λ fun w => c w • tfShift w f⟩

/-- Points of a set spanned by a subset: `Λ ⊆ E(f, V)` implies `span G(f,Λ) ≤ V`. -/
theorem gaborSpan_le_of_subset {f : L2 d} {Λ : Finset (Phase d)} {V : Submodule ℂ (L2 d)}
    (h : (Λ : Set (Phase d)) ⊆ exceptionalSet f V) : gaborSpan f Λ ≤ V := by
  unfold gaborSpan
  rw [Submodule.span_le]
  rintro _ ⟨z, hz, rfl⟩
  exact h hz

theorem essExceptionalSet_subset (f : L2 d) (Λ : Finset (Phase d)) :
    essExceptionalSet f Λ ⊆ exceptionalSet f (gaborSpan f Λ) \ (Λ : Set (Phase d)) := by
  rintro z ⟨hz, c, -, hc⟩
  exact ⟨(mem_gaborSpan_iff f Λ _).2 ⟨c, hc⟩, by simpa using hz⟩

/-- If `π(z) f = ∑ c_w π(w) f` over `Λ` with `c_l = 0`, then the shifts at `z` and `Λ \ {l}` are
dependent. -/
theorem not_linearIndepOn_insert_erase {f : L2 d} [DecidableEq (Phase d)] {Λ : Finset (Phase d)}
    {z l : Phase d} {c : Phase d → ℂ} (hzΛ : z ∉ Λ)
    (hz : tfShift z f = ∑ w ∈ Λ, c w • tfShift w f) (hl : l ∈ Λ) (hcl : c l = 0) :
    ¬ LinearIndepOn ℂ (fun z => tfShift z f)
      ((insert z (Λ.erase l) : Finset (Phase d)) : Set (Phase d)) := by
  have hz' : tfShift z f ∈ gaborSpan f (Λ.erase l) := by
    rw [mem_gaborSpan_iff]
    refine ⟨c, ?_⟩
    rw [hz, ← Finset.add_sum_erase _ _ hl, hcl, zero_smul, zero_add]
  intro h
  rw [linearIndepOn_iff_finrank_gaborSpan, Finset.card_insert_of_notMem
    (fun h' => hzΛ (Finset.mem_of_mem_erase h'))] at h
  have h1 : gaborSpan f (insert z (Λ.erase l)) ≤ gaborSpan f (Λ.erase l) := by
    refine gaborSpan_le_of_subset fun w hw => ?_
    rw [Finset.mem_coe, Finset.mem_insert] at hw
    rcases hw with rfl | hw
    · exact hz'
    · exact coe_subset_exceptionalSet_gaborSpan f _ (by exact_mod_cast hw)
  have := finiteDimensional_gaborSpan f (Λ.erase l)
  have h2 := Submodule.finrank_mono h1
  have h3 := finrank_gaborSpan_le_card f (Λ.erase l)
  omega

/-- An exceptional point `z ∉ Λ` is essential if `z` together with any proper subset of `Λ` gives an
independent system. -/
theorem mem_essExceptionalSet_of_mem {f : L2 d} [DecidableEq (Phase d)] {Λ : Finset (Phase d)}
    {z : Phase d} (hzΛ : z ∉ Λ) (hz : z ∈ exceptionalSet f (gaborSpan f Λ))
    (h : ∀ l ∈ Λ, LinearIndepOn ℂ (fun z => tfShift z f)
      ((insert z (Λ.erase l) : Finset (Phase d)) : Set (Phase d))) :
    z ∈ essExceptionalSet f Λ := by
  obtain ⟨c, hc⟩ := (mem_gaborSpan_iff f Λ _).1 hz
  exact ⟨hzΛ, c, fun l hl hcl => not_linearIndepOn_insert_erase hzΛ hc hl hcl (h l hl), hc⟩

namespace Provider

/-- The equivalent description of essential exceptional points in Section 1.1. -/
theorem mem_essExceptionalSet_iff (f : L2 d) (Λ : Finset (Phase d))
    (hind : LinearIndepOn ℂ (fun z => tfShift z f) (Λ : Set (Phase d))) (z : Phase d) :
    z ∈ essExceptionalSet f Λ ↔
      z ∉ Λ ∧ ¬ LinearIndepOn ℂ (fun w => tfShift w f) (insert z (Λ : Set (Phase d))) ∧
        ∀ S : Set (Phase d), S ⊂ insert z (Λ : Set (Phase d)) →
          LinearIndepOn ℂ (fun w => tfShift w f) S := by
  classical
  constructor
  · rintro ⟨hzΛ, c, hc0, hc⟩
    have hzS : tfShift z f ∈ Submodule.span ℂ ((fun w => tfShift w f) '' (Λ : Set (Phase d))) :=
      (mem_gaborSpan_iff f Λ _).2 ⟨c, hc⟩
    refine ⟨hzΛ, ?_, fun S hS => ?_⟩
    · intro h
      exact ((linearIndepOn_insert (by simpa using hzΛ)).1 h).2 hzS
    · obtain ⟨hsub, l, hl, hlS⟩ := Set.ssubset_iff_exists.1 hS
      rcases hl with rfl | hl
      · refine hind.mono fun w hw => ?_
        rcases hsub hw with rfl | hw'
        · exact absurd hw hlS
        · exact hw'
      · have hlz : l ≠ z := by
          rintro rfl
          exact hzΛ (by simpa using hl)
        have hsub' : S ⊆ insert z ((Λ.erase l : Finset (Phase d)) : Set (Phase d)) := by
          intro w hw
          rcases hsub hw with rfl | hw'
          · exact Set.mem_insert _ _
          · refine Set.mem_insert_of_mem _ ?_
            rw [Finset.mem_coe, Finset.mem_erase]
            exact ⟨fun h => hlS (h ▸ hw), hw'⟩
        refine LinearIndepOn.mono ((linearIndepOn_insert ?_).2 ⟨?_, ?_⟩) hsub'
        · simp [hzΛ]
        · exact hind.mono (by simp)
        · intro hmem
          obtain ⟨e, he⟩ := (mem_gaborSpan_iff f (Λ.erase l) _).1 hmem
          have h0 : ∑ w ∈ Λ, (c w - if w = l then 0 else e w) • tfShift w f = 0 := by
            simp only [sub_smul, Finset.sum_sub_distrib, ← hc]
            rw [he, sub_eq_zero, ← Finset.add_sum_erase Λ _ hl]
            simp only [↓reduceIte, zero_smul, zero_add]
            refine Finset.sum_congr rfl fun w hw => ?_
            rw [ite_eq_right (Finset.ne_of_mem_erase hw)]
          have := linearIndepOn_finset_iff.1 hind _ h0 l hl
          simp only [↓reduceIte, sub_zero] at this
          exact hc0 l hl this
  · rintro ⟨hzΛ, hdep, hprop⟩
    refine mem_essExceptionalSet_of_mem hzΛ ?_ ?_
    · by_contra hmem
      exact hdep ((linearIndepOn_insert (by simpa using hzΛ)).2 ⟨hind, hmem⟩)
    · intro l hl
      refine hprop _ (Set.ssubset_iff_exists.2 ⟨?_, l, Set.mem_insert_of_mem _ hl, ?_⟩)
      · rw [Finset.coe_insert]
        exact Set.insert_subset_insert (by simp)
      · have : l ≠ z := by
          rintro rfl
          exact hzΛ hl
        simp [this]

end Provider

end HRT

end

end
