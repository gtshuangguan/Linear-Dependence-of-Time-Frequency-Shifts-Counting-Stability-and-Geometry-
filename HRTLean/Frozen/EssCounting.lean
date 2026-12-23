-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTLean.Frozen.Defs.CountingFn
public import HRTLean.Frozen.Defs.EssCountingFn
import HRTLean.Provider.EssCounting

/-!
# The essential counting function: maximum and upper bound

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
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
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRT.Provider.essCountingFn_attained hd f hf m hm
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRT

end

end
-- FROZEN_ANCHOR_SUFFIX_END
