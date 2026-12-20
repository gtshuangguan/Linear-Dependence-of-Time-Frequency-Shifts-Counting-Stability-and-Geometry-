-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTLean.Frozen.Defs.EffExceptionalSet
public import HRTLean.Frozen.Defs.GaussWin
import HRTLean.Provider.Thm43

/-!
# Theorem 4.3 (Theorem C)

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
-/

public section

noncomputable section

open MeasureTheory Filter Metric Real
open scoped ComplexOrder

namespace HRT

variable {d : ℕ}

/-- Theorem 4.3 (Theorem C): for `m ≥ 2` there is `ε₀ = ε₀(m) > 0` and, for each `d ≥ 1`,
`C = C(d,m) > 0` such that for every subspace `V` of dimension at most `m` and `0 < ε ≤ ε₀`,
`E_ε(g_d,V)` is covered by at most `m` closed balls of radius `(ε/ε₀)^{1/m}` and
`|E_ε(g_d,V)| ≤ C ε^{2d/m}`. -/
theorem effExceptionalSet_gaussWin_cover_volume {m : ℕ} (hm : 2 ≤ m) :
    ∃ ε₀ > 0, ∀ d : ℕ, 1 ≤ d → ∃ C > 0, ∀ V : Submodule ℂ (L2 d), FiniteDimensional ℂ V →
      Module.finrank ℂ V ≤ m → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        (∃ s : Finset (Phase d), s.card ≤ m ∧
          effExceptionalSet (gaussWin d) V ε ⊆ ⋃ x ∈ s, closedBall x ((ε / ε₀) ^ (1 / (m : ℝ)))) ∧
        volume (effExceptionalSet (gaussWin d) V ε) ≤
          ENNReal.ofReal (C * ε ^ (2 * d / (m : ℝ))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRT.Provider.effExceptionalSet_gaussWin_cover_volume hm
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRT

end

end
-- FROZEN_ANCHOR_SUFFIX_END
