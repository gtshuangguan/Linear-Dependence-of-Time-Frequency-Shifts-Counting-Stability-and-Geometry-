-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTLean.Frozen.Defs.EffExceptionalSet
public import HRTLean.Frozen.Defs.Stft
import HRTLean.Provider.Cor49Card

/-!
# Corollary 4.9, "in particular"

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
-/

public section

noncomputable section

open MeasureTheory Filter Metric

namespace HRT

variable {d : ℕ}

/-- Corollary 4.9 (`cor:quant`), "in particular" (`N = m² + 1`): there is
`ε = ε(d, N, r, κ, δ) > 0` such that every `δ-separated` subset of
`{z : dist(π(z) f, V) ≤ ε}` has at most `m²` points. -/
theorem card_le_of_separated_subset_effExceptionalSet (hd : 1 ≤ d) {m : ℕ} (hm : 1 ≤ m)
    {κ r δ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (hr : 0 < r) (hδ : 0 < δ) :
    ∃ ε > 0, ∀ f : L2 d, ‖f‖ = 1 → (∀ w : Phase d, ‖w‖ ≤ r → κ ≤ ‖stft f f w‖) →
      ∀ V : Submodule ℂ (L2 d), FiniteDimensional ℂ V → Module.finrank ℂ V ≤ m →
      ∀ S : Finset (Phase d), (S : Set (Phase d)) ⊆ effExceptionalSet f V ε →
        (S : Set (Phase d)).Pairwise (fun x y => δ ≤ dist x y) → S.card ≤ m ^ 2 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRT.Provider.card_le_of_separated_subset_effExceptionalSet hd hm hκ0 hκ1 hr hδ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRT

end

end
-- FROZEN_ANCHOR_SUFFIX_END
