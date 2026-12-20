-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTLean.Frozen.Defs.GaussWin
public import HRTLean.Frozen.Defs.GramEig
public import HRTLean.Frozen.Defs.ThetaGauss
public import HRTLean.Frozen.Defs.TfShift
import HRTLean.Provider.Prop42Lower

/-!
# Proposition 4.2, (eq:gauss-k) and the "in particular" bound

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
-/

public section

noncomputable section

open MeasureTheory Filter Metric Real
open scoped ComplexOrder

namespace HRT

variable {d : ℕ}

/-- Proposition 4.2, (eq:gauss-k) and the "in particular" bound: for a `δ`-separated
configuration `Z` of `N` points and `1 ≤ k ≤ N` (here `k.val = k - 1`),
`λ_k(G_{g_d}(Z)) ≥ 1/(k Θ_{k-1}(δ))`, and `λ_k(G_{g_d}(Z)) ≥ c(k) δ^{2k-2}` for `δ ≤ 1` with
`c(k) = (k Θ_{k-1}(1))⁻¹`. -/
theorem inv_le_gramEig_gaussWin (hd : 1 ≤ d) {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (Z : Fin N → Phase d) (hZ : ∀ i j, i ≠ j → δ ≤ dist (Z i) (Z j)) (k : Fin N) :
    ((k.val + 1) * thetaGauss k δ)⁻¹ ≤ gramEig (fun i => tfShift (Z i) (gaussWin d)) k ∧
      (δ ≤ 1 → ((k.val + 1) * thetaGauss k 1)⁻¹ * δ ^ (2 * k.val) ≤
        gramEig (fun i => tfShift (Z i) (gaussWin d)) k) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRT.Provider.inv_le_gramEig_gaussWin hd hδ Z hZ k
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRT

end

end
-- FROZEN_ANCHOR_SUFFIX_END
