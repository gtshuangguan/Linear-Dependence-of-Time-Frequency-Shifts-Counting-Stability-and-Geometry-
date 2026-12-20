module

public import Mathlib
public import HRTLean.Frozen.Defs.GaussWin
public import HRTLean.Frozen.Defs.GramEig
public import HRTLean.Frozen.Defs.ThetaGauss
public import HRTLean.Frozen.Defs.TfShift
import HRTLean.Infra.GaussGram

/-!
# Provider for `HRT.inv_le_gramEig_gaussWin`

Route PR-15 (`docs/DEVIATIONS.md`): the coefficient bound `|c_i|² ≤ Θ_{N-1}(δ) ‖F‖²` comes from the
explicit Gaussian Gram formula and its moment expansion (`HRT.Gauss.norm_sq_coeff_le`) instead of
Hermite functions and the Fock space; the case `k < N` uses the Poincaré separation theorem as in
the source (`HRT.le_gramEig_of_riesz_on`). The `δ ≤ 1` bound uses `Θ_k(δ) ≤ δ^{-2k} Θ_k(1)`.
-/

public section

noncomputable section

open MeasureTheory Real Finset
open scoped ComplexConjugate

namespace HRT.Provider

open HRT

variable {d : ℕ}

theorem inv_le_gramEig_gaussWin (_hd : 1 ≤ d) {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (Z : Fin N → Phase d) (hZ : ∀ i j, i ≠ j → δ ≤ dist (Z i) (Z j)) (k : Fin N) :
    ((k.val + 1) * thetaGauss k δ)⁻¹ ≤ gramEig (fun i => tfShift (Z i) (gaussWin d)) k ∧
      (δ ≤ 1 → ((k.val + 1) * thetaGauss k 1)⁻¹ * δ ^ (2 * k.val) ≤
        gramEig (fun i => tfShift (Z i) (gaussWin d)) k) := by
  refine ⟨Gauss.inv_le_gramEig Z hδ hZ k, fun hδ1 => le_trans ?_ (Gauss.inv_le_gramEig Z hδ hZ k)⟩
  have hθ := Gauss.thetaGauss_le k hδ hδ1
  have h0 := Gauss.thetaGauss_pos k δ
  have h1 := Gauss.thetaGauss_pos k 1
  have h2 : 0 < δ ^ (2 * k.val) := by positivity
  calc ((k.val + 1) * thetaGauss k 1)⁻¹ * δ ^ (2 * k.val)
      = ((k.val + 1) * ((δ ^ (2 * k.val))⁻¹ * thetaGauss k 1))⁻¹ := by
        field_simp
    _ ≤ ((k.val + 1) * thetaGauss k δ)⁻¹ := inv_anti₀ (by positivity) (by gcongr)

end HRT.Provider

end

end
