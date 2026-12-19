module

public import Mathlib
public import HRTLean.Frozen.Defs.TfShift

/-!
# Provider for `HRT.tfShift_apply_ae`
-/

public section

noncomputable section

open MeasureTheory Filter

namespace HRT.Provider

open HRT

variable {d : ℕ}

/-- Characterization of `tfShift`: `π(a,b) f (t) = e^{2πi b·t} f(t - a)` for a.e. `t`. -/
theorem tfShift_apply_ae (z : Phase d) (f : L2 d) :
    (tfShift z f : Rd d → ℂ) =ᵐ[volume] fun t =>
      Complex.exp (2 * Real.pi * Complex.I * (inner ℝ (WithLp.ofLp z).2 t : ℝ)) *
        f (t - (WithLp.ofLp z).1) := by
  set a := (WithLp.ofLp z).1
  set b := (WithLp.ofLp z).2
  have hT : (translation a f : Rd d → ℂ) =ᵐ[volume] fun t => f (t - a) :=
    Lp.coeFn_compMeasurePreserving f (measurePreserving_sub_right volume a)
  filter_upwards [(memLp_character_mul b (translation a f)).coeFn_toLp, hT] with t h1 h2
  change ((memLp_character_mul b (translation a f)).toLp _ : Rd d → ℂ) t = _
  rw [h1, h2]
  rfl

end HRT.Provider

end

end
