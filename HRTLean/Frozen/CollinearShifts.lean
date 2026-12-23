-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTLean.Frozen.Defs.TfShift
import HRTLean.Provider.CollinearIndependence

/-!
# Shifts at collinear points (cited in Section 3)

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
-/

public section

noncomputable section

open MeasureTheory Filter Topology

namespace HRT

variable {d : ℕ}

/-- The second fact used for Theorem 3.9: the time-frequency shifts of a nonzero `f` at finitely
many collinear points are linearly independent. -/
theorem linearIndepOn_tfShift_of_collinear (f : L2 d) (hf : f ≠ 0) (Λ : Finset (Phase d))
    (hΛ : Collinear ℝ (Λ : Set (Phase d))) :
    LinearIndepOn ℂ (fun z => tfShift z f) (Λ : Set (Phase d)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRT.Provider.linearIndepOn_tfShift_of_collinear f hf Λ hΛ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRT

end

end
-- FROZEN_ANCHOR_SUFFIX_END
