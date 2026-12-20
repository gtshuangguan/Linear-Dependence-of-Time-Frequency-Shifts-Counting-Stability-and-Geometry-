-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTLean.Frozen.Defs.GaborSpan
public import HRTLean.Frozen.Defs.GaussWin
public import HRTLean.Frozen.Defs.NondegMatrix
public import HRTLean.Frozen.Defs.ExceptionalSet
public import HRTLean.Frozen.Defs.EffExceptionalSet
import HRTLean.Provider.GaborSpanGaussOrder

/-!
# Gaussian-shift spans: d_H of order ε and the volume asymptotics

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
-/

public section

noncomputable section

open MeasureTheory Filter Metric Real Asymptotics Topology
open scoped ComplexOrder

namespace HRT

variable {d : ℕ}

/-- For `V` spanned by `m ≥ 2` distinct Gaussian shifts `π(λ)g_d`, `λ ∈ Λ` (l.234, l.969,
l.1404): `d_H(E,E_ε)` is of order `ε` (`cε ≤ d_H ≤ Cε` for small `ε > 0`) and
`|E_ε(g_d,V)| ∼ ω_{2d} ε^{2d} ∑_{λ ∈ Λ} (det M_λ)^{-1/2}`, so `|E_ε(g_d,V)|` is of order
`ε^{2d}`. -/
theorem hausdorffEDist_volume_effExceptionalSet_gaborSpan_gaussWin (hd : 1 ≤ d)
    (Λ : Finset (Phase d)) (hΛ : 2 ≤ Λ.card) :
    (∃ c > 0, ∃ C > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ENNReal.ofReal (c * ε) ≤
          hausdorffEDist (exceptionalSet (gaussWin d) (gaborSpan (gaussWin d) Λ))
            (effExceptionalSet (gaussWin d) (gaborSpan (gaussWin d) Λ) ε) ∧
        hausdorffEDist (exceptionalSet (gaussWin d) (gaborSpan (gaussWin d) Λ))
            (effExceptionalSet (gaussWin d) (gaborSpan (gaussWin d) Λ) ε) ≤
          ENNReal.ofReal (C * ε)) ∧
    (fun ε : ℝ => (volume (effExceptionalSet (gaussWin d) (gaborSpan (gaussWin d) Λ) ε)).toReal)
      ~[𝓝[>] 0] fun ε => (volume (ball (0 : Phase d) 1)).toReal * ε ^ (2 * d) *
        ∑ w ∈ Λ, (nondegMatrix (gaussWin d) (gaborSpan (gaussWin d) Λ) w).det ^ (-(1 / 2 : ℝ)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRT.Provider.hausdorffEDist_volume_effExceptionalSet_gaborSpan_gaussWin hd Λ hΛ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRT

end

end
-- FROZEN_ANCHOR_SUFFIX_END
