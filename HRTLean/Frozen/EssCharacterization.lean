-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTLean.Frozen.Defs.EssExceptionalSet
import HRTLean.Provider.EssPoints

/-!
# Equivalent description of essential exceptional points (Section 1.1)

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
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
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRT.Provider.mem_essExceptionalSet_iff f Λ hind z
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRT

end

end
-- FROZEN_ANCHOR_SUFFIX_END
