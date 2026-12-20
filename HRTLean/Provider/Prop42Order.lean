module

public import Mathlib
public import HRTLean.Frozen.Defs.GaussWin
public import HRTLean.Frozen.Defs.GramEig
public import HRTLean.Frozen.Defs.TfShift
import HRTLean.Infra.GaussUpper

/-!
# Provider for `HRT.exists_gramEig_gaussWin_le`

Route PR-16 (`docs/DEVIATIONS.md`): the configuration `z_j = (j δ e_1, 0)` of the source, with
the upper half of Courant–Fischer on the coefficient vectors whose first `k - 1` moments vanish
(`HRT.Gauss.gramEig_lineConf_le`) in place of the Hermite span and Lemma 2.2; `C = N e^{πN²}`.
-/

public section

noncomputable section

open MeasureTheory Real Finset
open scoped ComplexConjugate

namespace HRT.Provider

open HRT

variable {d : ℕ}

/-- Proposition 4.2, (eq:gauss-order). -/
theorem exists_gramEig_gaussWin_le {N k : ℕ} (hk : 2 ≤ k) (hkN : k ≤ N) :
    ∃ C > 0, ∀ d : ℕ, 1 ≤ d → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ Z : Fin N → Phase d, (∀ i j, i ≠ j → δ ≤ dist (Z i) (Z j)) ∧
        gramEig (fun i => tfShift (Z i) (gaussWin d)) ⟨k - 1, by omega⟩ ≤
          C * δ ^ (2 * k - 2) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  exact ⟨N * Real.exp (π * N ^ 2), by positivity, fun d hd δ hδ hδ1 =>
    ⟨Gauss.lineConf hd N δ, Gauss.dist_lineConf hd hδ,
      Gauss.gramEig_lineConf_le hd (by omega) hkN hδ hδ1⟩⟩

end HRT.Provider

end

end
