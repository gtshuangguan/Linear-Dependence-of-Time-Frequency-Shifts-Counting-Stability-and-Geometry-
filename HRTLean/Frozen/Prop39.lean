-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTLean.Frozen.Defs.CountingFn
import HRTLean.Provider.Prop39

/-!
# Proposition 3.9

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
-/

public section

noncomputable section

open MeasureTheory Filter

namespace HRT

variable {d : ℕ}

/-- Proposition 3.9. -/
theorem countingFn_superadditive (hd : 1 ≤ d) (f : L2 d) (hf : f ≠ 0) :
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → countingFn f m + countingFn f n ≤ countingFn f (m + n)) ∧
      ∀ m : ℕ, 1 ≤ m → countingFn f m + 1 ≤ countingFn f (m + 1) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRT.Provider.countingFn_superadditive hd f hf
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRT

end

end
-- FROZEN_ANCHOR_SUFFIX_END
