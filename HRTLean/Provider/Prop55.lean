module

public import Mathlib
public import HRTLean.Frozen.Defs.ExceptionalSet
public import HRTLean.Frozen.Defs.GaborSpan
public import HRTLean.Frozen.Defs.GaussWin
public import HRTLean.Frozen.Defs.NondegMatrix
import HRTLean.Infra.GaussProp55

/-!
# Provider for `HRT.exceptionalSet_gaborSpan_gaussWin`

Route PR-18 (`docs/DEVIATIONS.md`): `E(g_d,V) = Λ` from the coefficient bound with unequal
distances (no appeal to [HRT96]); differentiability from the explicit derivative at `0` and the
composition law; `M_w` positive definite because `D v ∈ V` would put `π(w + s v)g_d` within
`o(s)` of `V`, against the coefficient bound.
-/

public section

noncomputable section

open MeasureTheory Real Finset
open scoped ComplexConjugate

namespace HRT.Provider

open HRT

variable {d : ℕ}

/-- Proposition 5.5. -/
theorem exceptionalSet_gaborSpan_gaussWin (_hd : 1 ≤ d) (Λ : Finset (Phase d)) :
    exceptionalSet (gaussWin d) (gaborSpan (gaussWin d) Λ) = ↑Λ ∧
      ∀ w ∈ Λ, DifferentiableAt ℝ (fun z : Phase d => tfShift (w + z) (gaussWin d)) 0 ∧
        (nondegMatrix (gaussWin d) (gaborSpan (gaussWin d) Λ) w).PosDef :=
  ⟨Gauss.exceptionalSet_gaborSpan_gauss Λ, fun w hw =>
    ⟨Gauss.differentiableAt_tfShift_add w, Gauss.posDef_nondegMatrix_gauss Λ hw⟩⟩

end HRT.Provider

end

end
