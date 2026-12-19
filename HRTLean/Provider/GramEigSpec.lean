module

public import Mathlib
public import HRTLean.Frozen.Defs.GramEig

/-!
# Provider for `HRT.gramEig_spec`
-/

public section

noncomputable section

open MeasureTheory Filter

namespace HRT.Provider

open HRT

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {d : ℕ}

/-- Characterization of `gramEig`: the values are nonnegative, nonincreasing, and are the
eigenvalues of the Gram matrix with multiplicity (its characteristic polynomial splits over them). -/
theorem gramEig_spec {N : ℕ} (v : Fin N → H) :
    Antitone (gramEig v) ∧ (∀ k, 0 ≤ gramEig v k) ∧
      (Matrix.gram ℂ v).charpoly = ∏ k, (Polynomial.X - Polynomial.C ((gramEig v k : ℝ) : ℂ)) := by
  have hA := Matrix.isHermitian_gram ℂ v
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    exact hA.eigenvalues₀_antitone (show (Fin.cast _ i : Fin _) ≤ Fin.cast _ j from hij)
  · intro k
    have := (Matrix.posSemidef_gram ℂ v).eigenvalues_nonneg
      ((Fintype.equivOfCardEq (Fintype.card_fin _)) (Fin.cast (Fintype.card_fin N).symm k))
    simpa [Matrix.IsHermitian.eigenvalues, gramEig] using this
  · rw [hA.charpoly_eq]
    simp only [Matrix.IsHermitian.eigenvalues, gramEig]
    exact (Fintype.prod_equiv ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm.trans
      (finCongr (Fintype.card_fin N))) _ _ (fun i => by simp)).trans rfl

end HRT.Provider

end

end
