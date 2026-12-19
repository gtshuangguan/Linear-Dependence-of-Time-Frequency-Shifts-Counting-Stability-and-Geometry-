-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTLean.Frozen.Defs.DecayRadius
import HRTLean.Provider.DecayRadiusLtTop

/-!
# R_f(t) is finite

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
-/

public section

noncomputable section

open MeasureTheory Filter Metric

namespace HRT

variable {d : ℕ}

/-- `R_f(t) < ∞` (§4, after the definition): for `‖f‖ = 1` and `0 < t ≤ 1` the superlevel set
`{w : |V_f f(w)| ≥ t}` is nonempty and compact. -/
theorem decayRadius_lt_top (f : L2 d) (hf : ‖f‖ = 1) {t : ℝ} (ht0 : 0 < t)
    (ht1 : t ≤ 1) :
    {w : Phase d | t ≤ ‖stft f f w‖}.Nonempty ∧ IsCompact {w : Phase d | t ≤ ‖stft f f w‖} ∧
      decayRadius f t < ⊤ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRT.Provider.decayRadius_lt_top f hf ht0 ht1
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRT

end

end
-- FROZEN_ANCHOR_SUFFIX_END
