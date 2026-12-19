module

public import Mathlib
public import HRTLean.Frozen.Defs.GaborSpan
public import HRTLean.Infra.Gabor
import HRTLean.Frozen.Thm35

/-!
# Provider for `HRT.ceil_sqrt_le_finrank_gaborSpan` (Corollary 3.8)

Source `cor:rank` (statement L633–L635, proof L637–L639): with `V = span G(f,Λ)` and
`m = dim V`, distinct time-frequency shifts are never proportional, so `m ≥ 2`
(`two_le_finrank_of_mem`); since `Λ ⊆ E(f,V)`, Theorem 3.5 (the sealed frozen export
`HRT.exceptionalSet_encard_le`) gives `N ≤ m² - 1`, i.e. `√(N+1) ≤ m`.
-/

public section

noncomputable section

namespace HRT.Provider

open HRT

variable {d : ℕ}

/-- Corollary 3.8: `N ≥ 2` distinct shifts of `f ≠ 0` span a space of dimension at least
`⌈√(N+1)⌉`. -/
theorem ceil_sqrt_le_finrank_gaborSpan (hd : 1 ≤ d) (f : L2 d) (hf : f ≠ 0)
    (Λ : Finset (Phase d)) (hΛ : 2 ≤ Λ.card) :
    ⌈Real.sqrt ((Λ.card : ℝ) + 1)⌉₊ ≤ Module.finrank ℂ (gaborSpan f Λ) := by
  have := finiteDimensional_gaborSpan f Λ
  have hsub := coe_subset_exceptionalSet_gaborSpan f Λ
  obtain ⟨z₁, hz₁, z₂, hz₂, hne⟩ := Finset.one_lt_card.1 hΛ
  have hm2 : 2 ≤ Module.finrank ℂ (gaborSpan f Λ) :=
    two_le_finrank_of_mem f hf _ hne (hsub hz₁) (hsub hz₂)
  have hE := HRT.exceptionalSet_encard_le hd f hf (gaborSpan f Λ) hm2 rfl
  have hle : (Λ.card : ℕ∞) ≤ ((Module.finrank ℂ (gaborSpan f Λ) ^ 2 - 1 : ℕ) : ℕ∞) := by
    rw [← Set.encard_coe_eq_coe_finsetCard]
    exact (Set.encard_le_encard hsub).trans hE
  have hle' : Λ.card ≤ Module.finrank ℂ (gaborSpan f Λ) ^ 2 - 1 := by exact_mod_cast hle
  have hsq : 4 ≤ Module.finrank ℂ (gaborSpan f Λ) ^ 2 := by nlinarith
  have hnat : Λ.card + 1 ≤ Module.finrank ℂ (gaborSpan f Λ) ^ 2 := by
    generalize Module.finrank ℂ (gaborSpan f Λ) ^ 2 = M at hle' hsq
    omega
  have hreal : (Λ.card : ℝ) + 1 ≤ (Module.finrank ℂ (gaborSpan f Λ) : ℝ) ^ 2 := by
    exact_mod_cast hnat
  rw [Nat.ceil_le]
  calc Real.sqrt ((Λ.card : ℝ) + 1)
      ≤ Real.sqrt ((Module.finrank ℂ (gaborSpan f Λ) : ℝ) ^ 2) := Real.sqrt_le_sqrt hreal
    _ = Module.finrank ℂ (gaborSpan f Λ) := Real.sqrt_sq (Nat.cast_nonneg _)

end HRT.Provider

end

end
