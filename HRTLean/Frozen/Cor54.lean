-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTLean.Frozen.Defs.MemH1
public import HRTLean.Frozen.Defs.NondegMatrix
public import HRTLean.Frozen.Defs.ExceptionalSet
public import HRTLean.Frozen.Defs.EffExceptionalSet
import HRTLean.Provider.Cor54

/-!
# Corollary 5.4 (Theorem D (3))

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
-/

public section

noncomputable section

open MeasureTheory Filter Metric Real Asymptotics Topology
open scoped ComplexOrder

namespace HRT

variable {d : ℕ}

/-- Corollary 5.4 (`cor:total-volume`) = Theorem D (3):
`|E_ε| ∼ ω_{2d} ε^{2d} ∑_{z₀ ∈ E} (det M_{z₀})^{-1/2}` as `ε → 0⁺` (`E` is finite by
Theorem A). -/
theorem volume_effExceptionalSet_isEquivalent (hd : 1 ≤ d) (f : L2 d) (hf : ‖f‖ = 1)
    (hH1 : memH1 f) (hx : MemLp (fun x : Rd d => (‖x‖ : ℂ) * (f : Rd d → ℂ) x) 2 volume)
    {m : ℕ} (hm : 2 ≤ m) (V : Submodule ℂ (L2 d)) (hV : Module.finrank ℂ V = m)
    (hE : (exceptionalSet f V).Nonempty)
    (hM : ∀ z₀ ∈ exceptionalSet f V, (nondegMatrix f V z₀).PosDef) :
    (fun ε : ℝ => (volume (effExceptionalSet f V ε)).toReal) ~[𝓝[>] 0]
      fun ε => (volume (ball (0 : Phase d) 1)).toReal * ε ^ (2 * d) *
        ∑ᶠ z₀ ∈ exceptionalSet f V, (nondegMatrix f V z₀).det ^ (-(1 / 2 : ℝ)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRT.Provider.volume_effExceptionalSet_isEquivalent hd f hf hH1 hx hm V hV hE hM
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRT

end

end
-- FROZEN_ANCHOR_SUFFIX_END
