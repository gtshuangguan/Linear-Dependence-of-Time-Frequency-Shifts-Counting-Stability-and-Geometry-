module

public import Mathlib
public import HRTLean.Proposed.Defs.SympForm
public import HRTLean.Provider.CollinearIndependence

/-!
# Integrality of the symplectic form on linear relations (Lemma 3.8)
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped Pointwise

namespace HRT

variable {d : ℕ}

theorem sympForm_eq_symp (z w : Phase d) : sympForm z w = symp z w := by
  rw [symp_apply, sympForm]

theorem sympForm_sub_left (z z' w : Phase d) :
    sympForm (z - z') w = sympForm z w - sympForm z' w := by
  simp only [sympForm_eq_symp, symp_sub_left]

theorem sympForm_sub_right (z w w' : Phase d) :
    sympForm z (w - w') = sympForm z w - sympForm z w' := by
  simp only [sympForm_eq_symp, map_sub]

theorem sympForm_add_right (z w w' : Phase d) :
    sympForm z (w + w') = sympForm z w + sympForm z w' := by
  simp only [sympForm_eq_symp, map_add]

theorem sympForm_self (z : Phase d) : sympForm z z = 0 := by
  rw [sympForm, real_inner_comm, sub_self]

theorem sympForm_swap (z w : Phase d) : sympForm w z = -sympForm z w := by
  simp only [sympForm, real_inner_comm]
  ring

theorem cocyc_eq_ee (w z : Phase d) :
    cocyc w z = ee (-inner ℝ (WithLp.ofLp z).2 (WithLp.ofLp w).1) := by
  rw [cocyc, ee]

/-- `κ(w, z) = e(ω(z, w)) κ(z, w)` for the cocycle `κ` of the composition law. -/
theorem cocyc_swap (w z : Phase d) : cocyc w z = ee (sympForm z w) * cocyc z w := by
  rw [cocyc_eq_ee, cocyc_eq_ee, ← ee_add]
  congr 1
  simp only [sympForm]
  rw [real_inner_comm (WithLp.ofLp z).1]
  ring

/-- `π(w) π(z) f = e(ω(z, w)) π(z) π(w) f`. -/
theorem tfShift_swap (w z : Phase d) (f : L2 d) :
    tfShift w (tfShift z f) = ee (sympForm z w) • tfShift z (tfShift w f) := by
  rw [tfShift_tfShift', tfShift_tfShift', smul_smul, cocyc_swap, add_comm]

/-- `π(z)π(w)f` for a combination `π(w) f = ∑ e_m π(m) f`, `π(z) f = ∑ c_l π(l) f`. -/
theorem tfShift_tfShift_of_relations {f : L2 d} {Λ₁ Λ₂ : Finset (Phase d)} {z w : Phase d}
    {c e : Phase d → ℂ} (hz : tfShift z f = ∑ l ∈ Λ₁, c l • tfShift l f)
    (hw : tfShift w f = ∑ m ∈ Λ₂, e m • tfShift m f) :
    tfShift z (tfShift w f) = ∑ m ∈ Λ₂, ∑ l ∈ Λ₁,
      (e m * ee (sympForm m z) * c l * cocyc m l) • tfShift (m + l) f := by
  rw [hw, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, tfShift_swap z m f, hz, map_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, tfShift_tfShift', smul_smul, smul_smul, smul_smul]

namespace Provider

/-- Lemma 3.8: if `G(f, Λ₁ + Λ₂)` is linearly independent, `π(z) f` and `π(w) f` are combinations of
`G(f, Λ₁)` and `G(f, Λ₂)` with nonzero coefficients, and `l₀ + m₀` has only one representation in
`Λ₁ + Λ₂`, then `ω(z - l₀, w - m₀)` is an integer. -/
theorem exists_int_sympForm_eq (f : L2 d) (Λ₁ Λ₂ : Finset (Phase d))
    (hind : LinearIndepOn ℂ (fun z => tfShift z f)
      ((Λ₁ : Set (Phase d)) + (Λ₂ : Set (Phase d))))
    (z w : Phase d) (c e : Phase d → ℂ) (hc : ∀ l ∈ Λ₁, c l ≠ 0) (he : ∀ m ∈ Λ₂, e m ≠ 0)
    (hz : tfShift z f = ∑ l ∈ Λ₁, c l • tfShift l f)
    (hw : tfShift w f = ∑ m ∈ Λ₂, e m • tfShift m f)
    (l₀ m₀ : Phase d) (hl₀ : l₀ ∈ Λ₁) (hm₀ : m₀ ∈ Λ₂)
    (huniq : ∀ l ∈ Λ₁, ∀ m ∈ Λ₂, l + m = l₀ + m₀ → l = l₀ ∧ m = m₀) :
    ∃ n : ℤ, sympForm (z - l₀) (w - m₀) = n := by
  classical
  -- `π(w)π(z)f` computed in two ways
  let K : Phase d × Phase d → ℂ := fun p =>
    c p.1 * ee (sympForm p.1 w) * e p.2 * cocyc p.1 p.2 -
      ee (sympForm z w) * (e p.2 * ee (sympForm p.2 z) * c p.1 * cocyc p.2 p.1)
  have h0 : ∑ p ∈ Λ₁ ×ˢ Λ₂, K p • tfShift (p.1 + p.2) f = 0 := by
    have h1 := tfShift_tfShift_of_relations hw hz
    have h2 := tfShift_tfShift_of_relations hz hw
    have h3 := tfShift_swap w z f
    rw [h1, h2, ← sub_eq_zero] at h3
    rw [← h3, Finset.sum_comm (s := Λ₂), Finset.smul_sum, ← Finset.sum_sub_distrib,
      Finset.sum_product]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [K, sub_smul, smul_smul, add_comm m l]
  have hmaps : ∀ p ∈ Λ₁ ×ˢ Λ₂, p.1 + p.2 ∈ Λ₁ + Λ₂ := by
    intro p hp
    rw [Finset.mem_product] at hp
    exact Finset.add_mem_add hp.1 hp.2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps] at h0
  have h4 : ∑ v ∈ Λ₁ + Λ₂, (∑ p ∈ Λ₁ ×ˢ Λ₂ with p.1 + p.2 = v, K p) • tfShift v f = 0 := by
    rw [← h0]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.1 hp).2]
  rw [← Finset.coe_add, linearIndepOn_finset_iff] at hind
  have h5 := hind _ h4 (l₀ + m₀) (Finset.add_mem_add hl₀ hm₀)
  rw [Finset.sum_eq_single_of_mem (l₀, m₀) (by simp [hl₀, hm₀]) (by
    rintro ⟨l, m⟩ hp hne
    rw [Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨rfl, rfl⟩ := huniq l hp.1.1 m hp.1.2 hp.2
    exact absurd rfl hne)] at h5
  have h6 : ee (sympForm l₀ w + sympForm m₀ l₀) = ee (sympForm z w + sympForm m₀ z) := by
    have h7 : c l₀ * e m₀ * cocyc m₀ l₀ *
        (ee (sympForm l₀ w + sympForm m₀ l₀) - ee (sympForm z w + sympForm m₀ z)) = 0 := by
      rw [← h5]
      simp only [K, ee_add]
      rw [cocyc_swap l₀ m₀]
      ring
    have hne : c l₀ * e m₀ * cocyc m₀ l₀ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (hc _ hl₀) (he _ hm₀)) (cocyc_ne_zero _ _)
    exact sub_eq_zero.1 ((mul_eq_zero.1 h7).resolve_left hne)
  have h8 : ee (sympForm (z - l₀) (w - m₀)) = 1 := by
    have h9 : sympForm z w + sympForm m₀ z =
        sympForm (z - l₀) (w - m₀) + (sympForm l₀ w + sympForm m₀ l₀) := by
      rw [sympForm_sub_left, sympForm_sub_right, sympForm_sub_right, sympForm_swap z m₀,
        sympForm_swap l₀ m₀]
      ring
    rw [h9, ee_add (sympForm (z - l₀) (w - m₀))] at h6
    exact (mul_eq_right₀ (ee_ne_zero _)).1 h6.symm
  exact ee_eq_one_iff.1 h8

end Provider

end HRT

end

end
