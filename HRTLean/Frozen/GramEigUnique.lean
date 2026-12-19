-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTLean.Frozen.Defs.GramEig
import HRTLean.Provider.GramEigUnique

/-!
# Uniqueness for the characterization of gramEig

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
-/

public section

noncomputable section

open MeasureTheory Filter

namespace HRT

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {d : ℕ}

/-- Uniqueness for the characterization: a nonincreasing tuple over which the characteristic
polynomial of the Gram matrix splits is `gramEig v`. -/
theorem gramEig_unique {N : ℕ} (v : Fin N → H) (μ : Fin N → ℝ) (hμ : Antitone μ)
    (hchar : (Matrix.gram ℂ v).charpoly = ∏ k, (Polynomial.X - Polynomial.C ((μ k : ℝ) : ℂ))) :
    μ = gramEig v :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRT.Provider.gramEig_unique v μ hμ hchar
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRT

end

end
-- FROZEN_ANCHOR_SUFFIX_END
