-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTLean.Frozen.Defs.GaussWin
public import HRTLean.Frozen.Defs.GramEig
public import HRTLean.Frozen.Defs.TfShift
import HRTLean.Provider.Prop42Order

/-!
# Proposition 4.2, (eq:gauss-order)

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
-/

public section

noncomputable section

open MeasureTheory Filter Metric Real
open scoped ComplexOrder

namespace HRT

variable {d : ℕ}

/-- Proposition 4.2, (eq:gauss-order): for `2 ≤ k ≤ N` there is `C = C(N,k) > 0` (chosen
before `d`) such that for every `0 < δ ≤ 1` some `δ`-separated configuration of `N` points has
`λ_k(G_{g_d}(Z)) ≤ C δ^{2k-2}`; hence `inf_Z λ_k(G_{g_d}(Z)) ≤ C δ^{2k-2}`. -/
theorem exists_gramEig_gaussWin_le {N k : ℕ} (hk : 2 ≤ k) (hkN : k ≤ N) :
    ∃ C > 0, ∀ d : ℕ, 1 ≤ d → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ Z : Fin N → Phase d, (∀ i j, i ≠ j → δ ≤ dist (Z i) (Z j)) ∧
        gramEig (fun i => tfShift (Z i) (gaussWin d)) ⟨k - 1, by omega⟩ ≤
          C * δ ^ (2 * k - 2) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRT.Provider.exists_gramEig_gaussWin_le hk hkN
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRT

end

end
-- FROZEN_ANCHOR_SUFFIX_END
