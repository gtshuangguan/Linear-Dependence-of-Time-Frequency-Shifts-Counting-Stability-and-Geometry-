module

public import Mathlib
public import HRTLean.Frozen.Defs.TfShift

/-!
# The matrix M_{z₀} of Theorem D(2)

Frozen definition anchor (see `manifest/frozen-anchors.json`). Do not edit.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Metric Real
open scoped ComplexOrder

namespace HRT

variable {d : ℕ}

/-- `M_{z₀}` (Theorem D(2), §5.2): the real part of the Gram matrix of the first-order partial
derivatives of `z ↦ π(z₀ + z) f` at `z = 0`, projected onto `V^⊥`. The `2d` coordinates of
`z = (a, b) ∈ ℝ^d × ℝ^d` are indexed by `Fin d ⊕ Fin d`: `Sum.inl j` is `a_j` (time) and
`Sum.inr j` is `b_j` (frequency). -/
def nondegMatrix (f : L2 d) (V : Submodule ℂ (L2 d)) (z₀ : Phase d) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.of fun i j =>
    (inner ℂ
      (Vᗮ.starProjection (fderiv ℝ (fun z : Phase d => tfShift (z₀ + z) f) 0
        (Sum.elim (fun l => WithLp.toLp 2 (EuclideanSpace.single l 1, 0))
          (fun l => WithLp.toLp 2 (0, EuclideanSpace.single l 1)) i)))
      (Vᗮ.starProjection (fderiv ℝ (fun z : Phase d => tfShift (z₀ + z) f) 0
        (Sum.elim (fun l => WithLp.toLp 2 (EuclideanSpace.single l 1, 0))
          (fun l => WithLp.toLp 2 (0, EuclideanSpace.single l 1)) j)))).re

end HRT

end

end
