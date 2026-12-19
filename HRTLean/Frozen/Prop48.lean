-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTLean.Frozen.Defs.CountingFn
public import HRTLean.Frozen.Defs.EffExceptionalSet
import HRTLean.Provider.Prop48

/-!
# Proposition 4.8

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
-/

public section

noncomputable section

open MeasureTheory Filter Metric

namespace HRT

variable {d : ℕ}

/-- Proposition 4.8 (`prop:counting-covering`): `N_{d,f}(m)` is a positive integer and is the
least positive integer `K` such that for every `δ > 0` there is `ε > 0` with `E_ε(f,V)` covered
by at most `K` balls of radius `δ` for every `V` of dimension at most `m`. -/
theorem countingFn_eq_least_cover (hd : 1 ≤ d) (f : L2 d) (hf : ‖f‖ = 1) {m : ℕ} (hm : 1 ≤ m) :
    ∃ K : ℕ, countingFn f m = K ∧
      IsLeast {K' : ℕ | 0 < K' ∧ ∀ δ : ℝ, 0 < δ → ∃ ε > 0, ∀ V : Submodule ℂ (L2 d),
        FiniteDimensional ℂ V → Module.finrank ℂ V ≤ m → ∃ s : Finset (Phase d), s.card ≤ K' ∧
          effExceptionalSet f V ε ⊆ ⋃ x ∈ s, closedBall x δ} K :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRT.Provider.countingFn_eq_least_cover hd f hf hm
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRT

end

end
-- FROZEN_ANCHOR_SUFFIX_END
