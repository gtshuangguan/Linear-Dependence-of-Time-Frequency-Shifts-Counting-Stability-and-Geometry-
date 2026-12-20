-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTLean.Frozen.Defs.Ellipsoid
public import HRTLean.Frozen.Defs.MemH1
public import HRTLean.Frozen.Defs.NondegMatrix
public import HRTLean.Frozen.Defs.ExceptionalSet
public import HRTLean.Frozen.Defs.EffExceptionalSet
import HRTLean.Provider.Prop53

/-!
# Proposition 5.3 (Theorem D (2))

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
-/

public section

noncomputable section

open MeasureTheory Filter Metric Real Asymptotics Topology
open scoped ComplexOrder

namespace HRT

variable {d : ℕ}

/-- Proposition 5.3 (`prop:ellipsoid`); its first conclusion is Theorem D (2). For every
neighbourhood `U` of `0` inside a fixed ball, the rescaled sets
`ε⁻¹((E_ε ∩ (z₀ + U)) - z₀)` converge to `K_M` in Hausdorff distance and
`|E_ε ∩ (z₀ + U)| ∼ ω_{2d} (det M)^{-1/2} ε^{2d}` as `ε → 0⁺`, where `M = M_{z₀}` and
`ω_{2d}` is the volume of the unit ball of `ℝ^{2d}`. -/
theorem tendsto_hausdorffEDist_ellipsoid (hd : 1 ≤ d) (f : L2 d) (hf : ‖f‖ = 1)
    (hH1 : memH1 f) (hx : MemLp (fun x : Rd d => (‖x‖ : ℂ) * (f : Rd d → ℂ) x) 2 volume)
    {m : ℕ} (hm : 2 ≤ m) (V : Submodule ℂ (L2 d)) (hV : Module.finrank ℂ V = m)
    (z₀ : Phase d) (hz₀ : z₀ ∈ exceptionalSet f V) (hM : (nondegMatrix f V z₀).PosDef) :
    ∃ ρ > 0, ∀ U ∈ 𝓝 (0 : Phase d), U ⊆ ball 0 ρ →
      Tendsto (fun ε : ℝ => hausdorffEDist
          ((fun z => ε⁻¹ • (z - z₀)) '' (effExceptionalSet f V ε ∩ {z | z - z₀ ∈ U}))
          (ellipsoid (nondegMatrix f V z₀))) (𝓝[>] 0) (𝓝 0) ∧
      (fun ε : ℝ => (volume (effExceptionalSet f V ε ∩ {z | z - z₀ ∈ U})).toReal) ~[𝓝[>] 0]
        fun ε => (volume (ball (0 : Phase d) 1)).toReal *
          (nondegMatrix f V z₀).det ^ (-(1 / 2 : ℝ)) * ε ^ (2 * d) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRT.Provider.tendsto_hausdorffEDist_ellipsoid hd f hf hH1 hx hm V hV z₀ hz₀ hM
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRT

end

end
-- FROZEN_ANCHOR_SUFFIX_END
