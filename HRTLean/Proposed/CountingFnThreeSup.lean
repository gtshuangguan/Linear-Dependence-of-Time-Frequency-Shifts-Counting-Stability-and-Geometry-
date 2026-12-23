module

public import Mathlib
public import HRTLean.Frozen.Defs.CountingFn
import HRTLean.Provider.FivePoints

/-!
# Theorem 3.9, the supremum over f

Proposed theorem anchor (December 23 draft of the paper), not frozen yet.
-/

public section

noncomputable section

open MeasureTheory Filter Topology

namespace HRT

/-- Theorem 3.9, last assertion, relative to the cited examples: the supremum of `N_{1,f}(3)` over
all nonzero `f ∈ L²(ℝ)` is at most `4`, and it equals `4` if and only if some nonzero `f` has four
distinct linearly dependent time-frequency shifts. The existence of such an `f` is the theorem of
[36] and [7]; it is not formalized here. -/
theorem iSup_countingFn_three :
    (⨆ (f : L2 1) (_ : f ≠ 0), countingFn f 3) ≤ 4 ∧
    ((⨆ (f : L2 1) (_ : f ≠ 0), countingFn f 3) = 4 ↔
      ∃ f : L2 1, f ≠ 0 ∧ ∃ Λ : Finset (Phase 1), Λ.card = 4 ∧
        ¬ LinearIndepOn ℂ (fun z => tfShift z f) (Λ : Set (Phase 1))) :=
  by exact HRT.Provider.iSup_countingFn_three

end HRT

end

end
