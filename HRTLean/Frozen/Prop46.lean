-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTLean.Frozen.Defs.EffExceptionalSet
public import HRTLean.Frozen.Defs.SigmaSep
import HRTLean.Provider.Prop46

/-!
# Proposition 4.6

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
-/

public section

noncomputable section

open MeasureTheory Filter Metric

namespace HRT

variable {d : ℕ}

/-- Proposition 4.6 (`prop:hrt-equiv`). "Covered by at most `m` balls of radius `δ`": there is a
finite set of at most `m` centers whose closed balls (the paper's `B(z,r)` is closed) cover. -/
theorem tfae_linearIndependent_sigmaSep_cover (hd : 1 ≤ d) (f : L2 d) (hf : ‖f‖ = 1) {m : ℕ}
    (hm : 1 ≤ m) :
    List.TFAE
      [∀ Z : Fin (m + 1) → Phase d, Function.Injective Z →
          LinearIndependent ℂ (fun i => tfShift (Z i) f),
        ∀ δ : ℝ, 0 < δ → 0 < sigmaSep f m δ,
        ∀ δ : ℝ, 0 < δ → ∃ ε > 0, ∀ V : Submodule ℂ (L2 d), FiniteDimensional ℂ V →
          Module.finrank ℂ V ≤ m → ∃ s : Finset (Phase d), s.card ≤ m ∧
            effExceptionalSet f V ε ⊆ ⋃ x ∈ s, closedBall x δ] :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRT.Provider.tfae_linearIndependent_sigmaSep_cover hd f hf hm
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRT

end

end
-- FROZEN_ANCHOR_SUFFIX_END
