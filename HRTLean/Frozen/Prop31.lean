-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTLean.Frozen.Defs.ProjTF
import HRTLean.Provider.Prop31

/-!
# Proposition 3.1

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
-/

public section

noncomputable section

open MeasureTheory Filter

namespace HRT

variable {d : ℕ}

/-- Proposition 3.1. -/
theorem projTF_linearIndependent (hd : 1 ≤ d) (f : L2 d) (hf : ‖f‖ = 1) {N : ℕ}
    (z : Fin N → Phase d) (hz : Function.Injective z) :
    LinearIndependent ℂ (fun i => projTF f (z i)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRT.Provider.projTF_linearIndependent hd f hf z hz
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRT

end

end
-- FROZEN_ANCHOR_SUFFIX_END
