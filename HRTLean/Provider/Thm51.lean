module

public import Mathlib
public import HRTLean.Frozen.Defs.Stft
public import HRTLean.Frozen.Defs.ExceptionalSet
public import HRTLean.Frozen.Defs.EffExceptionalSet
import HRTLean.Frozen.Thm51Loj
import HRTLean.Infra.LojasiewiczProof

/-!
# Provider for `HRT.hausdorffEDist_effExceptionalSet_le`

Route PR-23: the sealed anchor `HRT.hausdorffEDist_effExceptionalSet_le_of_lojasiewicz`
(Theorem 5.1 assuming the Łojasiewicz gradient inequality, route PR-20) applied to
`HRT.Loj.lojasiewiczGradientInequality`, the proof of that inequality from the vendored PaperLib.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Metric Real Asymptotics Topology
open scoped ComplexOrder

namespace HRT.Provider

variable {d : ℕ}

theorem hausdorffEDist_effExceptionalSet_le (hd : 1 ≤ d) {m : ℕ} (hm : 2 ≤ m) {r κ : ℝ}
    (hr : 0 < r) (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    ∃ C > 0, ∀ f : L2 d, ‖f‖ = 1 → (∀ w : Phase d, ‖w‖ ≤ r → κ ≤ ‖stft f f w‖) →
      ∀ V : Submodule ℂ (L2 d), Module.finrank ℂ V = m → (exceptionalSet f V).Nonempty →
        ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
          hausdorffEDist (exceptionalSet f V) (effExceptionalSet f V ε) ≤
            ENNReal.ofReal (C * ε ^ (1 / (m ^ 2 : ℝ))) :=
  _root_.HRT.hausdorffEDist_effExceptionalSet_le_of_lojasiewicz
    _root_.HRT.Loj.lojasiewiczGradientInequality hd hm hr hκ0 hκ1

end HRT.Provider

end

end
