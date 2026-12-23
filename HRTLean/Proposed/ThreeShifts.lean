module

public import Mathlib
public import HRTLean.Frozen.Defs.TfShift
import HRTLean.Provider.SmallConfigurations

/-!
# Three time-frequency shifts (cited as [20] in Section 3)

Proposed theorem anchor (December 23 draft of the paper), not frozen yet.
-/

public section

noncomputable section

open MeasureTheory Filter Topology

namespace HRT

variable {d : ℕ}

/-- The first fact used for Theorem 3.9, cited from [20]: any three distinct time-frequency shifts
of a nonzero `f` are linearly independent. -/
theorem linearIndepOn_tfShift_of_card_le_three (f : L2 d) (hf : f ≠ 0) (Λ : Finset (Phase d))
    (hΛ : Λ.card ≤ 3) :
    LinearIndepOn ℂ (fun z => tfShift z f) (Λ : Set (Phase d)) :=
  by exact HRT.Provider.linearIndepOn_tfShift_of_card_le_three f hf Λ hΛ

end HRT

end

end
