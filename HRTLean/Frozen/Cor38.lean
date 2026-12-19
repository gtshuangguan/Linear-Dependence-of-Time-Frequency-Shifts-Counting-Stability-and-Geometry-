-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTLean.Frozen.Defs.GaborSpan
import HRTLean.Provider.Cor38

/-!
# Corollary 3.8

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
-/

public section

noncomputable section

open MeasureTheory Filter

namespace HRT

variable {d : ℕ}

/-- Corollary 3.8. -/
theorem ceil_sqrt_le_finrank_gaborSpan (hd : 1 ≤ d) (f : L2 d) (hf : f ≠ 0)
    (Λ : Finset (Phase d)) (hΛ : 2 ≤ Λ.card) :
    ⌈Real.sqrt ((Λ.card : ℝ) + 1)⌉₊ ≤ Module.finrank ℂ (gaborSpan f Λ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRT.Provider.ceil_sqrt_le_finrank_gaborSpan hd f hf Λ hΛ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRT

end

end
-- FROZEN_ANCHOR_SUFFIX_END
