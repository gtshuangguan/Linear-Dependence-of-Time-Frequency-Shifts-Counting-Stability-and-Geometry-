-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTLean.Frozen.Defs.DecayRadius
public import HRTLean.Frozen.Defs.EffExceptionalSet
public import HRTLean.Frozen.Defs.ExceptionalSet
public import HRTLean.Frozen.Defs.GramEig
import HRTLean.Provider.Prop41

/-!
# Proposition 4.1

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
-/

public section

noncomputable section

open MeasureTheory Filter Metric

namespace HRT

variable {d : ℕ}

/-- Proposition 4.1 (`prop:localization`). `λ_min(G) = λ_m(G) = gramEig _ ⟨m - 1, _⟩`. -/
theorem effExceptionalSet_subset_iUnion_closedEBall (hd : 1 ≤ d) (f : L2 d) (hf : ‖f‖ = 1)
    {m : ℕ} (hm : 1 ≤ m) (z : Fin m → Phase d)
    (hz : LinearIndependent ℂ (fun k => tfShift (z k) f)) :
    (∀ ε : ℝ, 0 ≤ ε → ε < 1 →
      effExceptionalSet f (Submodule.span ℂ (Set.range fun k => tfShift (z k) f)) ε ⊆
        ⋃ k, closedEBall (z k) (decayRadius f (Real.sqrt
          ((1 - ε ^ 2) * gramEig (fun k => tfShift (z k) f) ⟨m - 1, by omega⟩ / m)))) ∧
    ∀ z₀ ∈ exceptionalSet f (Submodule.span ℂ (Set.range fun k => tfShift (z k) f)),
      infEDist z₀ (Set.range z) ≤ decayRadius f (Real.sqrt
        (gramEig (fun k => tfShift (z k) f) ⟨m - 1, by omega⟩ / m)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRT.Provider.effExceptionalSet_subset_iUnion_closedEBall hd f hf hm z hz
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRT

end

end
-- FROZEN_ANCHOR_SUFFIX_END
