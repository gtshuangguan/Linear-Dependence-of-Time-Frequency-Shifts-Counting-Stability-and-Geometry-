-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTLean.Frozen.Defs.HermiteSpan
import HRTLean.Provider.FinrankHermiteSpan

/-!
# dim V_m = m (companion of hermiteSpan)

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
-/

public section

noncomputable section

open MeasureTheory Filter Metric Real Asymptotics Topology
open scoped ComplexOrder

namespace HRT

variable {d : ℕ}

/-- Companion of `hermiteSpan` (R28): `dim V_m = m`. Proved here. -/
theorem finrank_hermiteSpan (m : ℕ) : Module.finrank ℂ (hermiteSpan m) = m :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRT.Provider.finrank_hermiteSpan m
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRT

end

end
-- FROZEN_ANCHOR_SUFFIX_END
