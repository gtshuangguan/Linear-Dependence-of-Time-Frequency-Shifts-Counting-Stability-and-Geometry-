-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTLean.Frozen.Defs.MemH1
import HRTLean.Provider.MemH1IffLineDeriv

/-!
# H¹ by weak derivatives (companion of memH1)

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
-/

public section

noncomputable section

open MeasureTheory Filter Metric Real Asymptotics Topology
open scoped ComplexOrder

namespace HRT

variable {d : ℕ}

open scoped LineDeriv in
/-- Companion of `memH1` (R19): `f ∈ H¹` iff each first-order partial derivative `∂_j f` of `f`,
taken in the sense of tempered distributions, is (the distribution of) a function in `L²`.
This is the paper's definition by weak derivatives (l.204). -/
theorem memH1_iff_lineDeriv (f : L2 d) :
    memH1 f ↔ ∀ j : Fin d, ∃ g : L2 d,
      ∂_{EuclideanSpace.single j (1 : ℝ)} (MeasureTheory.Lp.toTemperedDistribution f) =
        MeasureTheory.Lp.toTemperedDistribution g :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRT.Provider.memH1_iff_lineDeriv f
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRT

end

end
-- FROZEN_ANCHOR_SUFFIX_END
