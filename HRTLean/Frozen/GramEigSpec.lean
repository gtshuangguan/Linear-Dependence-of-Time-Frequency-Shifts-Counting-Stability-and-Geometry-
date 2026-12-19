-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTLean.Frozen.Defs.GramEig
import HRTLean.Provider.GramEigSpec

/-!
# Characterization of gramEig

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
-/

public section

noncomputable section

open MeasureTheory Filter

namespace HRT

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {d : ℕ}

/-- Characterization of `gramEig`: the values are nonnegative, nonincreasing, and are the
eigenvalues of the Gram matrix with multiplicity (its characteristic polynomial splits over them). -/
theorem gramEig_spec {N : ℕ} (v : Fin N → H) :
    Antitone (gramEig v) ∧ (∀ k, 0 ≤ gramEig v k) ∧
      (Matrix.gram ℂ v).charpoly = ∏ k, (Polynomial.X - Polynomial.C ((gramEig v k : ℝ) : ℂ)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRT.Provider.gramEig_spec v
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRT

end

end
-- FROZEN_ANCHOR_SUFFIX_END
