module

public import Mathlib
public import HRTLean.Frozen.Defs.CountingFn
public import HRTLean.Infra.Gabor
import HRTLean.Frozen.Prop39

/-!
# Values of the counting function: `N_{d,f}(1) = 1` and `N_{d,f}(m) ≥ m`

Not a frozen anchor. Source: the remarks after the definition of `N_{d,f}` (node `sec3#N1`,
L649). The source gets `N_{d,f}(m) ≥ m` from Corollary 3.6 (an independent `m`-point
configuration); here it follows by induction from the sealed Proposition 3.9
(`HRT.countingFn_superadditive`, second assertion) and `N_{d,f}(1) = 1`.
-/

public section

noncomputable section

namespace HRT

variable {d : ℕ}

/-- `N_{d,f}(1) = 1` for `f ≠ 0`. -/
theorem countingFn_one (f : L2 d) (hf : f ≠ 0) : countingFn f 1 = 1 := by
  apply le_antisymm
  · refine iSup₂_le fun Λ hΛ => ?_
    have := finiteDimensional_gaborSpan f Λ
    exact Set.encard_le_one_iff_subsingleton.2
      (exceptionalSet_subsingleton f hf (gaborSpan f Λ) hΛ.le)
  · have hdim : Module.finrank ℂ (gaborSpan f {0}) = 1 := by
      unfold gaborSpan
      rw [Finset.coe_singleton, Set.image_singleton, tfShift_zero_apply]
      exact finrank_span_singleton hf
    refine le_trans ?_ (le_iSup₂_of_le (f := fun Λ (_ : Module.finrank ℂ (gaborSpan f Λ) = 1) =>
      (exceptionalSet f (gaborSpan f Λ)).encard) {0} hdim le_rfl)
    rw [Set.one_le_encard_iff_nonempty]
    exact ⟨0, coe_subset_exceptionalSet_gaborSpan f {0} (by simp)⟩

/-- `N_{d,f}(m) ≥ m` for `m ≥ 1`. -/
theorem natCast_le_countingFn (hd : 1 ≤ d) (f : L2 d) (hf : f ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    (m : ℕ∞) ≤ countingFn f m := by
  induction m, hm using Nat.le_induction with
  | base => rw [countingFn_one f hf, Nat.cast_one]
  | succ m hm ih =>
    calc ((m + 1 : ℕ) : ℕ∞) = (m : ℕ∞) + 1 := by push_cast; rfl
      _ ≤ countingFn f m + 1 := by gcongr
      _ ≤ countingFn f (m + 1) := (HRT.countingFn_superadditive hd f hf).2 m hm

end HRT

end

end
