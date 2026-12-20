-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTLean.Frozen.Defs.ExceptionalSet
public import HRTLean.Frozen.Defs.GaborSpan
public import HRTLean.Frozen.Defs.GaussWin
public import HRTLean.Frozen.Defs.NondegMatrix
import HRTLean.Provider.Prop55

/-!
# Proposition 5.5

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
-/

public section

noncomputable section

open MeasureTheory Filter Metric Real
open scoped ComplexOrder

namespace HRT

variable {d : ℕ}

/-- Proposition 5.5: for distinct points `Λ = {λ_1, …, λ_m}` and `V = span{π(λ_j) g_d}`,
`E(g_d,V) = Λ`, and for every `λ ∈ Λ` the map `z ↦ π(λ + z) g_d` is differentiable at `0` and
`M_λ` is positive definite. -/
theorem exceptionalSet_gaborSpan_gaussWin (hd : 1 ≤ d) (Λ : Finset (Phase d)) :
    exceptionalSet (gaussWin d) (gaborSpan (gaussWin d) Λ) = ↑Λ ∧
      ∀ w ∈ Λ, DifferentiableAt ℝ (fun z : Phase d => tfShift (w + z) (gaussWin d)) 0 ∧
        (nondegMatrix (gaussWin d) (gaborSpan (gaussWin d) Λ) w).PosDef :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRT.Provider.exceptionalSet_gaborSpan_gaussWin hd Λ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRT

end

end
-- FROZEN_ANCHOR_SUFFIX_END
