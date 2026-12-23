module

public import Mathlib
public import HRTLean.Frozen.Defs.CountingFn
public import HRTLean.Proposed.Defs.EssCountingFn
import HRTLean.Provider.EssCounting

/-!
# The essential counting function: maximum and upper bound

Proposed theorem anchor (December 23 draft of the paper), not frozen yet.
-/

public section

noncomputable section

open MeasureTheory Filter Topology

namespace HRT

variable {d : ℕ}

/-- The maximum in the definition of `N^ess_{d,f}(m)` is attained and finite, and
`N^ess_{d,f}(m) ≤ N_{d,f}(m) - m`. -/
theorem essCountingFn_attained (hd : 1 ≤ d) (f : L2 d) (hf : f ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    (∃ Λ : Finset (Phase d), Λ.card = m ∧
      LinearIndepOn ℂ (fun z => tfShift z f) (Λ : Set (Phase d)) ∧
      (essExceptionalSet f Λ).Finite ∧ (essExceptionalSet f Λ).encard = essCountingFn f m) ∧
    essCountingFn f m + m ≤ countingFn f m :=
  by exact HRT.Provider.essCountingFn_attained hd f hf m hm

end HRT

end

end
