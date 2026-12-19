module

public import Mathlib
public import HRTLean.Frozen.Defs.DecayRadius
import HRTLean.Infra.StftDecay
import HRTLean.Infra.TFShift

/-!
# Provider for `HRT.decayRadius_lt_top`
-/

public section

noncomputable section

open MeasureTheory Filter Metric

namespace HRT.Provider

open HRT

variable {d : ℕ}

/-- `R_f(t) < ∞` (§4, after the definition): for `‖f‖ = 1` and `0 < t ≤ 1` the superlevel set
`{w : |V_f f(w)| ≥ t}` is nonempty and compact. -/
theorem decayRadius_lt_top (f : L2 d) (hf : ‖f‖ = 1) {t : ℝ} (ht0 : 0 < t)
    (ht1 : t ≤ 1) :
    {w : Phase d | t ≤ ‖stft f f w‖}.Nonempty ∧ IsCompact {w : Phase d | t ≤ ‖stft f f w‖} ∧
      decayRadius f t < ⊤ := by
  have hne : {w : Phase d | t ≤ ‖stft f f w‖}.Nonempty :=
    ⟨0, by simp [stft_self_zero, hf, ht1]⟩
  have hev : ∀ᶠ w in cocompact (Phase d), ‖stft f f w‖ < t := by
    have := (tendsto_stft_cocompact f f).norm
    simpa using this.eventually (gt_mem_nhds (by simpa using ht0))
  obtain ⟨K, hK, hKsub⟩ := (Filter.hasBasis_cocompact).mem_iff.mp hev
  have hsub : {w : Phase d | t ≤ ‖stft f f w‖} ⊆ K := by
    intro w hw
    by_contra hwK
    exact (not_lt.mpr hw) (show ‖stft f f w‖ < t from hKsub hwK)
  have hcl : IsClosed {w : Phase d | t ≤ ‖stft f f w‖} :=
    isClosed_le continuous_const (continuous_stft f f).norm
  have hc : IsCompact {w : Phase d | t ≤ ‖stft f f w‖} := hK.of_isClosed_subset hcl hsub
  refine ⟨hne, hc, ?_⟩
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall 0
  refine lt_of_le_of_lt (iSup₂_le fun w hw => ?_) (ENNReal.ofReal_lt_top (r := R))
  have := hR hw
  rw [mem_closedBall, dist_zero_right] at this
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal this

end HRT.Provider

end

end
