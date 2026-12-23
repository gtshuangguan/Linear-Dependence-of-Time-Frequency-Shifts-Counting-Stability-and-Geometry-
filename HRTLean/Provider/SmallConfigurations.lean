module

public import Mathlib
public import HRTLean.Provider.SympInteger

/-!
# Three points, sums of three points, and dual lattices
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped Pointwise

namespace HRT

variable {d : ℕ}

/-- Two linearly independent vectors of phase space generate a discrete subgroup. -/
theorem discreteTopology_span_pair {u v : Phase d}
    (h : ∀ s t : ℝ, s • u + t • v = 0 → s = 0 ∧ t = 0) :
    DiscreteTopology (Submodule.span ℤ ({u, v} : Set (Phase d))) := by
  have huv : u ≠ v := by
    rintro rfl
    have := h 1 (-1) (by simp)
    simp at this
  have hli : LinearIndepOn ℝ id ({u, v} : Set (Phase d)) :=
    (LinearIndepOn.pair_iff (R := ℝ) id huv).2 h
  let b := Module.Basis.extend hli
  have hfin : Finite (hli.extend (Set.subset_univ _)) := b.finite_index_of_rank_lt_aleph0
    (Module.rank_lt_aleph0 ℝ (Phase d))
  have hsub : (Submodule.span ℤ ({u, v} : Set (Phase d)) : Set (Phase d)) ⊆
      (Submodule.span ℤ (Set.range b) : Set (Phase d)) := by
    apply Submodule.span_mono
    rw [Module.Basis.range_extend]
    exact hli.subset_extend _
  have : DiscreteTopology (Submodule.span ℤ (Set.range b)) := inferInstance
  exact DiscreteTopology.of_subset (s := (Submodule.span ℤ (Set.range b) : Set (Phase d))) this hsub

/-- Three points are collinear, or two difference vectors are linearly independent. -/
theorem pair_independent_or_collinear (p a b : Phase d) :
    (∀ s t : ℝ, s • (a - p) + t • (b - p) = 0 → s = 0 ∧ t = 0) ∨
      ∃ (v : Phase d) (r s : ℝ), a = r • v + p ∧ b = s • v + p := by
  by_cases h : ∀ s t : ℝ, s • (a - p) + t • (b - p) = 0 → s = 0 ∧ t = 0
  · exact Or.inl h
  · right
    push Not at h
    obtain ⟨s, t, hst, hne⟩ := h
    by_cases hs : s = 0
    · have ht := hne hs
      rw [hs, zero_smul, zero_add] at hst
      have hb := (smul_eq_zero.1 hst).resolve_left ht
      exact ⟨a - p, 1, 0, by simp, by simp [sub_eq_zero.1 hb]⟩
    · refine ⟨b - p, -(t / s), 1, ?_, by simp⟩
      have h1 : a - p = -(t / s) • (b - p) := by
        have h2 : s • (a - p) = -(t • (b - p)) := eq_neg_of_add_eq_zero_left hst
        calc a - p = s⁻¹ • s • (a - p) := by rw [smul_smul, inv_mul_cancel₀ hs, one_smul]
          _ = _ := by
            rw [h2, smul_neg, smul_smul, neg_smul]
            congr 2
            ring
      rw [← h1, sub_add_cancel]

namespace Provider

/-- The shifts of `f ≠ 0` at any points among three given ones are linearly independent. -/
theorem linearIndepOn_triple (f : L2 d) (hf : f ≠ 0) (p a b : Phase d) (Λ : Finset (Phase d))
    (hΛ : ∀ z ∈ Λ, z = p ∨ z = a ∨ z = b) :
    LinearIndepOn ℂ (fun z => tfShift z f) (Λ : Set (Phase d)) := by
  rcases pair_independent_or_collinear p a b with h | ⟨v, r, s, rfl, rfl⟩
  · have := discreteTopology_span_pair h
    refine linearIndepOn_tfShift_of_lattice f hf (Submodule.span ℤ {a - p, b - p}) p Λ ?_
    intro z hz
    rcases hΛ z hz with rfl | rfl | rfl
    · simp
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
  · refine linearIndepOn_tfShift_of_collinear f hf Λ
      ((collinear_iff_exists_forall_eq_smul_vadd _).2 ⟨p, v, fun z hz => ?_⟩)
    rcases hΛ z hz with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨r, rfl⟩
    · exact ⟨s, rfl⟩

/-- Any (at most) three distinct time-frequency shifts of a nonzero `f` are linearly independent
(cited from [20] in Section 3), in every dimension. -/
theorem linearIndepOn_tfShift_of_card_le_three (f : L2 d) (hf : f ≠ 0) (Λ : Finset (Phase d))
    (hΛ : Λ.card ≤ 3) :
    LinearIndepOn ℂ (fun z => tfShift z f) (Λ : Set (Phase d)) := by
  classical
  obtain ⟨p, a, b, h⟩ : ∃ p a b : Phase d, ∀ z ∈ Λ, z = p ∨ z = a ∨ z = b := by
    have h3 : Λ.card = 0 ∨ Λ.card = 1 ∨ Λ.card = 2 ∨ Λ.card = 3 := by omega
    rcases h3 with h | h | h | h
    · rw [Finset.card_eq_zero] at h
      exact ⟨0, 0, 0, by simp [h]⟩
    · obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 h
      exact ⟨p, p, p, by simp⟩
    · obtain ⟨p, a, -, rfl⟩ := Finset.card_eq_two.1 h
      exact ⟨p, a, a, by simp⟩
    · obtain ⟨p, a, b, -, -, -, rfl⟩ := Finset.card_eq_three.1 h
      exact ⟨p, a, b, by simp⟩
  exact linearIndepOn_triple f hf p a b Λ h

/-- For a set `Λ` of at most three points, the shifts of `f ≠ 0` at `Λ + Λ` are linearly
independent. -/
theorem linearIndepOn_add_triple (f : L2 d) (hf : f ≠ 0) (p a b : Phase d) (Λ : Finset (Phase d))
    (hΛ : ∀ z ∈ Λ, z = p ∨ z = a ∨ z = b) :
    LinearIndepOn ℂ (fun z => tfShift z f) ((Λ : Set (Phase d)) + (Λ : Set (Phase d))) := by
  classical
  rw [← Finset.coe_add]
  rcases pair_independent_or_collinear p a b with h | ⟨v, r, s, rfl, rfl⟩
  · have := discreteTopology_span_pair h
    have hmem : ∀ z ∈ Λ, z - p ∈ Submodule.span ℤ ({a - p, b - p} : Set (Phase d)) := by
      intro z hz
      rcases hΛ z hz with rfl | rfl | rfl
      · simp
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
    refine linearIndepOn_tfShift_of_lattice f hf (Submodule.span ℤ {a - p, b - p}) (p + p) _ ?_
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.1 hz
    rw [add_sub_add_comm]
    exact Submodule.add_mem _ (hmem x hx) (hmem y hy)
  · have hmem : ∀ z ∈ Λ, ∃ t : ℝ, z = t • v + p := by
      intro z hz
      rcases hΛ z hz with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨r, rfl⟩
      · exact ⟨s, rfl⟩
    refine linearIndepOn_tfShift_of_collinear f hf _
      ((collinear_iff_exists_forall_eq_smul_vadd _).2 ⟨p + p, v, fun z hz => ?_⟩)
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.1 hz
    obtain ⟨t, rfl⟩ := hmem x hx
    obtain ⟨t', rfl⟩ := hmem y hy
    exact ⟨t + t', by rw [vadd_eq_add, add_smul]; abel⟩

end Provider

/-- The set of `w` with `ω(u, w)` and `ω(v, w)` integers. -/
def dualPair (u v : Phase d) : Submodule ℤ (Phase d) where
  carrier := {w | (∃ n : ℤ, sympForm u w = n) ∧ ∃ n : ℤ, sympForm v w = n}
  add_mem' := by
    rintro w w' ⟨⟨n, hn⟩, m, hm⟩ ⟨⟨n', hn'⟩, m', hm'⟩
    exact ⟨⟨n + n', by rw [sympForm_add_right, hn, hn']; push_cast; rfl⟩,
      ⟨m + m', by rw [sympForm_add_right, hm, hm']; push_cast; rfl⟩⟩
  zero_mem' := ⟨⟨0, by simp [sympForm]⟩, ⟨0, by simp [sympForm]⟩⟩
  smul_mem' := by
    rintro k w ⟨⟨n, hn⟩, m, hm⟩
    refine ⟨⟨k * n, ?_⟩, ⟨k * m, ?_⟩⟩
    · rw [sympForm_eq_symp, map_zsmul, ← sympForm_eq_symp, hn]
      push_cast
      simp
    · rw [sympForm_eq_symp, map_zsmul, ← sympForm_eq_symp, hm]
      push_cast
      simp

theorem mem_dualPair {u v w : Phase d} : w ∈ dualPair u v ↔
    (∃ n : ℤ, sympForm u w = n) ∧ ∃ n : ℤ, sympForm v w = n := Iff.rfl

/-- If only `w = 0` satisfies `ω(u, w) = ω(v, w) = 0`, then `dualPair u v` is discrete. -/
theorem discreteTopology_dualPair {u v : Phase d}
    (h : ∀ w, sympForm u w = 0 → sympForm v w = 0 → w = 0) :
    DiscreteTopology (dualPair u v) := by
  rw [discreteTopology_iff_isOpen_singleton_zero]
  have hU : IsOpen {w : Phase d | |sympForm u w| < 1 ∧ |sympForm v w| < 1} := by
    simp only [sympForm_eq_symp]
    exact (isOpen_lt (symp u).continuous.abs continuous_const).inter
      (isOpen_lt (symp v).continuous.abs continuous_const)
  refine ⟨_, hU, ?_⟩
  ext ⟨w, hw⟩
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff, Submodule.mk_eq_zero]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨⟨n, hn⟩, m, hm⟩ := hw
    rw [hn] at h1
    rw [hm] at h2
    have hn0 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
    have hm0 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
    exact h w (by rw [hn, hn0, Int.cast_zero]) (by rw [hm, hm0, Int.cast_zero])
  · rintro rfl
    simp [sympForm]

/-- In dimension one, `ω(u, w) = ω(v, w) = 0` with `u, v` linearly independent forces `w = 0`. -/
theorem eq_zero_of_sympForm_pair {u v : Phase 1}
    (h : ∀ s t : ℝ, s • u + t • v = 0 → s = 0 ∧ t = 0) (w : Phase 1)
    (hu : sympForm u w = 0) (hv : sympForm v w = 0) : w = 0 := by
  -- coordinates
  have hform : ∀ z z' : Phase 1, sympForm z z' =
      (WithLp.ofLp z).1 0 * (WithLp.ofLp z').2 0 - (WithLp.ofLp z).2 0 * (WithLp.ofLp z').1 0 := by
    intro z z'
    simp [sympForm, PiLp.inner_apply, mul_comm]
  have hext : ∀ z : Phase 1, (WithLp.ofLp z).1 0 = 0 → (WithLp.ofLp z).2 0 = 0 → z = 0 := by
    intro z h1 h2
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · ext i
      rw [Subsingleton.elim i 0]
      exact h1
    · ext i
      rw [Subsingleton.elim i 0]
      exact h2
  have hcomb : ∀ s t : ℝ, s * (WithLp.ofLp u).1 0 + t * (WithLp.ofLp v).1 0 = 0 →
      s * (WithLp.ofLp u).2 0 + t * (WithLp.ofLp v).2 0 = 0 → s = 0 ∧ t = 0 :=
    fun s t h1 h2 => h s t (hext _ h1 h2)
  rw [hform] at hu hv
  generalize (WithLp.ofLp u).1 0 = u₁ at *
  generalize (WithLp.ofLp u).2 0 = u₂ at *
  generalize (WithLp.ofLp v).1 0 = v₁ at *
  generalize (WithLp.ofLp v).2 0 = v₂ at *
  -- determinant
  have hdet : u₁ * v₂ - u₂ * v₁ ≠ 0 := by
    intro hD
    have h1 := hcomb v₁ (-u₁) (by ring) (by linear_combination -hD)
    have h2 := hcomb v₂ (-u₂) (by linear_combination hD) (by ring)
    have h3 := hcomb 1 0 (by linear_combination -h1.2) (by linear_combination -h2.2)
    exact one_ne_zero h3.1
  apply hext
  · have : (u₁ * v₂ - u₂ * v₁) * (WithLp.ofLp w).1 0 = 0 := by linear_combination v₁ * hu - u₁ * hv
    exact (mul_eq_zero.1 this).resolve_left hdet
  · have : (u₁ * v₂ - u₂ * v₁) * (WithLp.ofLp w).2 0 = 0 := by linear_combination v₂ * hu - u₂ * hv
    exact (mul_eq_zero.1 this).resolve_left hdet

end HRT

end

end
