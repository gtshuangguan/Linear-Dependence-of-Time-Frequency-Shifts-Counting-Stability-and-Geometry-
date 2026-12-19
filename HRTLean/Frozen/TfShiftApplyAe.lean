-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTLean.Frozen.Defs.TfShift
import HRTLean.Provider.TfShiftApplyAe

/-!
# Characterization of tfShift

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
-/

public section

noncomputable section

open MeasureTheory Filter

namespace HRT

variable {d : ℕ}

/-- Characterization of `tfShift`: `π(a,b) f (t) = e^{2πi b·t} f(t - a)` for a.e. `t`. -/
theorem tfShift_apply_ae (z : Phase d) (f : L2 d) :
    (tfShift z f : Rd d → ℂ) =ᵐ[volume] fun t =>
      Complex.exp (2 * Real.pi * Complex.I * (inner ℝ (WithLp.ofLp z).2 t : ℝ)) *
        f (t - (WithLp.ofLp z).1) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRT.Provider.tfShift_apply_ae z f
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRT

end

end
-- FROZEN_ANCHOR_SUFFIX_END
