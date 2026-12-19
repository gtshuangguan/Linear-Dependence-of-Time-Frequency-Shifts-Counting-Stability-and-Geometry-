module

public import Mathlib

/-!
# Sorted eigenvalues of a Gram matrix

Frozen definition anchor (see `manifest/frozen-anchors.json`). Do not edit.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace HRT

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {d : ℕ}

/-- The eigenvalues of the Gram matrix `G = (⟨v_j, v_i⟩)_{i,j}` of `v₁, …, v_N`, in nonincreasing
order, indexed from `0`: `gramEig v k = λ_{k+1}(G)` (§2.3). `Matrix.gram ℂ v i j = ⟪v i, v j⟫`,
which is the paper's `⟨v_j, v_i⟩` (linear in the first slot). -/
def gramEig {N : ℕ} (v : Fin N → H) : Fin N → ℝ :=
  fun k => (Matrix.isHermitian_gram ℂ v).eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm k)

end HRT

end

end
