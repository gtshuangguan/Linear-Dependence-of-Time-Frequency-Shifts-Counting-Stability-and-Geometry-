module

public import Mathlib
public import HRTLean.Frozen.Defs.GramEig
import HRTLean.Frozen.GramEigSpec

/-!
# Provider for `HRT.gramEig_unique`
-/

public section

noncomputable section

open MeasureTheory Filter

namespace HRT.Provider

open HRT

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {d : ℕ}

/-- Uniqueness for the characterization: a nonincreasing tuple over which the characteristic
polynomial of the Gram matrix splits is `gramEig v`. -/
theorem gramEig_unique {N : ℕ} (v : Fin N → H) (μ : Fin N → ℝ) (hμ : Antitone μ)
    (hchar : (Matrix.gram ℂ v).charpoly = ∏ k, (Polynomial.X - Polynomial.C ((μ k : ℝ) : ℂ))) :
    μ = gramEig v := by
  obtain ⟨hA, -, hG⟩ := HRT.gramEig_spec v
  have hroots : (Finset.univ.val.map fun k => ((μ k : ℝ) : ℂ)) =
      (Finset.univ.val.map fun k => ((gramEig v k : ℝ) : ℂ)) := by
    have h1 := congrArg Polynomial.roots hchar
    have h2 := congrArg Polynomial.roots hG
    have e : ∀ g : Fin N → ℂ, (∏ k, (Polynomial.X - Polynomial.C (g k))).roots =
        Finset.univ.val.map g := by
      intro g
      rw [Finset.prod_eq_multiset_prod]
      have := Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map g)
      rwa [Multiset.map_map] at this
    rw [e] at h1 h2
    exact h1.symm.trans h2
  have hre := congrArg (Multiset.map Complex.re) hroots
  simp only [Multiset.map_map, Function.comp_def, Complex.ofReal_re] at hre
  have hperm : List.Perm (List.ofFn μ) (List.ofFn (gramEig v)) := by
    rw [← Multiset.coe_eq_coe]
    simpa [Fin.univ_val_map] using hre
  have hs1 : (List.ofFn μ).SortedGE := hμ.sortedGE_ofFn
  have hs2 : (List.ofFn (gramEig v)).SortedGE := hA.sortedGE_ofFn
  exact List.ofFn_injective (hperm.eq_of_sortedGE hs1 hs2)

end HRT.Provider

end

end
