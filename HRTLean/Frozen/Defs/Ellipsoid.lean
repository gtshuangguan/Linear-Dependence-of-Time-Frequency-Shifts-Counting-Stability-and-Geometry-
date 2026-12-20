module

public import Mathlib
public import HRTLean.Frozen.Defs.Phase

/-!
# The ellipsoid K_M of Proposition 5.3

Frozen definition anchor (see `manifest/frozen-anchors.json`). Do not edit.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Metric Real Asymptotics Topology
open scoped ComplexOrder

namespace HRT

variable {d : ℕ}

/-- The ellipsoid `K_M = {y ∈ ℝ^{2d} : yᵗ M y ≤ 1}` of Proposition 5.3 and Theorem D (2). The
coordinates of `y = (a, b) ∈ ℝ^d × ℝ^d` are indexed by `Fin d ⊕ Fin d` as in `nondegMatrix`:
`Sum.inl j` is `a_j` and `Sum.inr j` is `b_j`. -/
def ellipsoid (M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) : Set (Phase d) :=
  {y | dotProduct (Sum.elim (fun j => (WithLp.ofLp y).1 j) (fun j => (WithLp.ofLp y).2 j))
    (M.mulVec (Sum.elim (fun j => (WithLp.ofLp y).1 j) (fun j => (WithLp.ofLp y).2 j))) ≤ 1}

end HRT

end

end
