-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTLean.Frozen.Defs.CountingFn
import HRTLean.Provider.FivePoints

/-!
# N_{1,f}(2) and the lower bound for N_{1,f}(m)

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
-/

public section

noncomputable section

open MeasureTheory Filter Topology

namespace HRT

/-- `N_{1,f}(2) = 2` for every nonzero `f ∈ L²(ℝ)`, and `N_{1,f}(m) ≥ m + ⌊m/3⌋` for all `m ≥ 1` if
some four distinct time-frequency shifts of `f` are linearly dependent. -/
theorem countingFn_two_and_lower_bound (f : L2 1) (hf : f ≠ 0) :
    countingFn f 2 = 2 ∧
    ((∃ Λ : Finset (Phase 1), Λ.card = 4 ∧
        ¬ LinearIndepOn ℂ (fun z => tfShift z f) (Λ : Set (Phase 1))) →
      ∀ m : ℕ, 1 ≤ m → ((m + m / 3 : ℕ) : ℕ∞) ≤ countingFn f m) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRT.Provider.countingFn_two_and_lower_bound f hf
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRT

end

end
-- FROZEN_ANCHOR_SUFFIX_END
