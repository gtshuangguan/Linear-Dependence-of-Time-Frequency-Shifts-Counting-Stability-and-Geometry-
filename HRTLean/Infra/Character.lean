module

public import Mathlib
public import HRTLean.Frozen.Defs.Character
public import HRTLean.Frozen.Defs.L2

/-!
# Basic facts about the character e^{2πi b·t}

Infrastructure used by the body of `HRT.modulation`. Not a frozen anchor.
-/

public section

noncomputable section

open MeasureTheory Filter

namespace HRT

variable {d : ℕ}

theorem norm_character (b t : Rd d) : ‖character b t‖ = 1 := by
  unfold character
  rw [show (2 * Real.pi * Complex.I * ((inner ℝ b t : ℝ) : ℂ)) =
      ((2 * Real.pi * inner ℝ b t : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem continuous_character (b : Rd d) : Continuous (character b) := by
  unfold character
  fun_prop

theorem memLp_character_mul (b : Rd d) (f : L2 d) :
    MemLp (fun t => character b t * f t) 2 volume :=
  (Lp.memLp f).of_le
    ((continuous_character b).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Eventually.of_forall fun t => by simp [norm_character])

end HRT

end

end
