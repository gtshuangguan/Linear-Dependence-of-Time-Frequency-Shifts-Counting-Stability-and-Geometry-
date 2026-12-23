module

public import Mathlib
public import HRTLean.Frozen.Defs.CountingFn
import HRTLean.Provider.FivePoints

/-!
# Theorem 3.9, the value of N_{1,f}(3)

Proposed theorem anchor (December 23 draft of the paper), not frozen yet.
-/

public section

noncomputable section

open MeasureTheory Filter Topology

namespace HRT

/-- Theorem 3.9, second assertion: `N_{1,f}(3) = 4` if some four distinct time-frequency shifts of
`f` are linearly dependent, and `N_{1,f}(3) = 3` otherwise. -/
theorem countingFn_three (f : L2 1) (hf : f ≠ 0) :
    ((∃ Λ : Finset (Phase 1), Λ.card = 4 ∧
        ¬ LinearIndepOn ℂ (fun z => tfShift z f) (Λ : Set (Phase 1))) →
      countingFn f 3 = 4) ∧
    ((∀ Λ : Finset (Phase 1), Λ.card = 4 →
        LinearIndepOn ℂ (fun z => tfShift z f) (Λ : Set (Phase 1))) →
      countingFn f 3 = 3) :=
  by exact HRT.Provider.countingFn_three f hf

end HRT

end

end
