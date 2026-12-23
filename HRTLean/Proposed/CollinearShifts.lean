module

public import Mathlib
public import HRTLean.Frozen.Defs.TfShift
import HRTLean.Provider.CollinearIndependence

/-!
# Shifts at collinear points (cited in Section 3)

Proposed theorem anchor (December 23 draft of the paper), not frozen yet.
-/

public section

noncomputable section

open MeasureTheory Filter Topology

namespace HRT

variable {d : ℕ}

/-- The second fact used for Theorem 3.9: the time-frequency shifts of a nonzero `f` at finitely
many collinear points are linearly independent. -/
theorem linearIndepOn_tfShift_of_collinear (f : L2 d) (hf : f ≠ 0) (Λ : Finset (Phase d))
    (hΛ : Collinear ℝ (Λ : Set (Phase d))) :
    LinearIndepOn ℂ (fun z => tfShift z f) (Λ : Set (Phase d)) :=
  by exact HRT.Provider.linearIndepOn_tfShift_of_collinear f hf Λ hΛ

end HRT

end

end
