module

public import Mathlib
public import HRTLean.Frozen.Defs.GaussWin
public import HRTLean.Frozen.Defs.ExceptionalSet
public import HRTLean.Frozen.Defs.EffExceptionalSet
import HRTLean.Frozen.Prop52RateLoj
import HRTLean.Infra.LojasiewiczProof

/-!
# Provider for `HRT.hausdorffEDist_effExceptionalSet_gaussWin_le`

Route PR-23: the sealed anchor `HRT.hausdorffEDist_effExceptionalSet_gaussWin_le_of_lojasiewicz`
(the Proposition 5.2 rate assuming the Łojasiewicz gradient inequality, route PR-21) applied to
`HRT.Loj.lojasiewiczGradientInequality`, the proof of that inequality from the vendored PaperLib.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Metric Real Asymptotics Topology
open scoped ComplexOrder

namespace HRT.Provider

variable {d : ℕ}

theorem hausdorffEDist_effExceptionalSet_gaussWin_le (hd : 1 ≤ d) {m : ℕ} (hm : 2 ≤ m) :
    ∃ C > 0, ∀ V : Submodule ℂ (L2 d), Module.finrank ℂ V = m →
      (exceptionalSet (gaussWin d) V).Nonempty → ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        hausdorffEDist (exceptionalSet (gaussWin d) V) (effExceptionalSet (gaussWin d) V ε) ≤
          ENNReal.ofReal (C * ε ^ (1 / (m : ℝ))) :=
  _root_.HRT.hausdorffEDist_effExceptionalSet_gaussWin_le_of_lojasiewicz
    _root_.HRT.Loj.lojasiewiczGradientInequality hd hm

end HRT.Provider

end

end
