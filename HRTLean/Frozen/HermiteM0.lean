-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTLean.Frozen.Defs.ExceptionalSet
public import HRTLean.Frozen.Defs.HermiteSpan
public import HRTLean.Frozen.Defs.NondegMatrix
import HRTLean.Provider.HermiteM0

/-!
# M_0 = 0 for V_m (l.1405)

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
-/

public section

noncomputable section

open MeasureTheory Filter Metric Real Asymptotics Topology
open scoped ComplexOrder

namespace HRT

variable {d : ℕ}

/-- l.1405: for `m ≥ 2` and `V_m = hermiteSpan m`, `0 ∈ E(g_1,V_m)`, the map
`z ↦ π(0 + z) g_1` is differentiable at `0` (so `M_0` is not the value `fderiv` takes off
differentiability), and `M_0 = 0`, so positive definiteness can fail. -/
theorem nondegMatrix_hermiteSpan_eq_zero {m : ℕ} (hm : 2 ≤ m) :
    (0 : Phase 1) ∈ exceptionalSet (gaussWin 1) (hermiteSpan m) ∧
      DifferentiableAt ℝ (fun z : Phase 1 => tfShift (0 + z) (gaussWin 1)) 0 ∧
      nondegMatrix (gaussWin 1) (hermiteSpan m) 0 = 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRT.Provider.nondegMatrix_hermiteSpan_eq_zero hm
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRT

end

end
-- FROZEN_ANCHOR_SUFFIX_END
