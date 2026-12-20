-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTLean.Frozen.Defs.GaussWin
import HRTLean.Provider.NormGaussWin

/-!
# ‖g_d‖ = 1

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
-/

public section

noncomputable section

open MeasureTheory Filter Metric Real
open scoped ComplexOrder

namespace HRT

variable {d : ℕ}

/-- `‖g_d‖ = 1` (l.876). Proved in this draft. -/
theorem norm_gaussWin (d : ℕ) : ‖gaussWin d‖ = 1 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRT.Provider.norm_gaussWin d
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRT

end

end
-- FROZEN_ANCHOR_SUFFIX_END
