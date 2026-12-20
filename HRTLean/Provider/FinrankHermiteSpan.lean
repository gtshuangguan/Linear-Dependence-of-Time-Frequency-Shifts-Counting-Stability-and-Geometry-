module

public import Mathlib
public import HRTLean.Frozen.Defs.HermiteSpan
public import HRTLean.Infra.GaussSharp

/-!
# Provider for `HRT.finrank_hermiteSpan`

The proof approved with the statement (Phase 4 draft), moved here verbatim.
-/

public section

noncomputable section

open MeasureTheory Filter Metric Real Asymptotics Topology
open scoped ComplexOrder

namespace HRT.Provider

open HRT

variable {d : ℕ}

/-- Companion of `hermiteSpan` (R28): `dim V_m = m`. Proved here. -/
theorem finrank_hermiteSpan (m : ℕ) : Module.finrank ℂ (hermiteSpan m) = m := by
  have h : hermiteSpan m = Gauss.polyV m := by
    unfold hermiteSpan Gauss.polyV
    congr 1
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨k, hk, hv⟩
      refine ⟨⟨k, hk⟩, ?_⟩
      apply Lp.ext
      refine (MemLp.coeFn_toLp (Gauss.memLp_hfun k)).trans ?_
      refine Filter.EventuallyEq.trans ?_ hv.symm
      filter_upwards [Gauss.gaussWin_ae (d := 1)] with x hx
      simp [Gauss.hfun, hx]
    · rintro ⟨⟨k, hk⟩, rfl⟩
      refine ⟨k, hk, ?_⟩
      refine (MemLp.coeFn_toLp (Gauss.memLp_hfun k)).trans ?_
      filter_upwards [Gauss.gaussWin_ae (d := 1)] with x hx
      simp [Gauss.hfun, hx]
  rw [h]
  exact Gauss.finrank_polyV m

end HRT.Provider

end

end
