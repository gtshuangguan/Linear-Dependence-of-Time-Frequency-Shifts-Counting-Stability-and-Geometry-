-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTLean.Frozen.Defs.GaborSpan
import HRTLean.Provider.FivePoints

/-!
# Theorem 3.9, five shifts

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
-/

public section

noncomputable section

open MeasureTheory Filter Topology

namespace HRT

/-- Theorem 3.9, first assertion: in dimension one, any five distinct time-frequency shifts of a
nonzero `f ∈ L²(ℝ)` span a subspace of dimension at least four. -/
theorem four_le_finrank_gaborSpan (f : L2 1) (hf : f ≠ 0) (Λ : Finset (Phase 1))
    (hΛ : Λ.card = 5) : 4 ≤ Module.finrank ℂ (gaborSpan f Λ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRT.Provider.four_le_finrank_gaborSpan f hf Λ hΛ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRT

end

end
-- FROZEN_ANCHOR_SUFFIX_END
