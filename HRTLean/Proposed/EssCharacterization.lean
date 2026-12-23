module

public import Mathlib
public import HRTLean.Proposed.Defs.EssExceptionalSet
import HRTLean.Provider.EssPoints

/-!
# Equivalent description of essential exceptional points (Section 1.1)

Proposed theorem anchor (December 23 draft of the paper), not frozen yet.
-/

public section

noncomputable section

open MeasureTheory Filter Topology

namespace HRT

variable {d : ℕ}

/-- The equivalent description of essential exceptional points in Section 1.1: `G(f, Λ ∪ {z})` is
linearly dependent, whereas each of its proper subsets is linearly independent. -/
theorem mem_essExceptionalSet_iff (f : L2 d) (Λ : Finset (Phase d))
    (hind : LinearIndepOn ℂ (fun z => tfShift z f) (Λ : Set (Phase d))) (z : Phase d) :
    z ∈ essExceptionalSet f Λ ↔
      z ∉ Λ ∧ ¬ LinearIndepOn ℂ (fun w => tfShift w f) (insert z (Λ : Set (Phase d))) ∧
        ∀ S : Set (Phase d), S ⊂ insert z (Λ : Set (Phase d)) →
          LinearIndepOn ℂ (fun w => tfShift w f) S :=
  by exact HRT.Provider.mem_essExceptionalSet_iff f Λ hind z

end HRT

end

end
