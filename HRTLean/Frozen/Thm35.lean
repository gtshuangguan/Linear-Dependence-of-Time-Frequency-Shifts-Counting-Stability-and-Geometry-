-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTLean.Frozen.Defs.ExceptionalSet
import HRTLean.Provider.Thm35

/-!
# Theorem 3.5 (Theorem A)

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
-/

public section

noncomputable section

open MeasureTheory Filter

namespace HRT

variable {d : ℕ}

/-- Theorem A (Theorem 3.5). -/
theorem exceptionalSet_encard_le (hd : 1 ≤ d) (f : L2 d) (hf : f ≠ 0)
    (V : Submodule ℂ (L2 d)) {m : ℕ} (hm : 2 ≤ m) (hV : Module.finrank ℂ V = m) :
    (exceptionalSet f V).encard ≤ ((m ^ 2 - 1 : ℕ) : ℕ∞) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRT.Provider.exceptionalSet_encard_le hd f hf V hm hV
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRT

end

end
-- FROZEN_ANCHOR_SUFFIX_END
