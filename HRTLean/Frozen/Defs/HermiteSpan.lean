module

public import Mathlib
public import HRTLean.Frozen.Defs.GaussWin

/-!
# V_m = span{h_0, …, h_{m-1}} (l.1405)

Frozen definition anchor (see `manifest/frozen-anchors.json`). Do not edit.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Metric Real Asymptotics Topology
open scoped ComplexOrder

namespace HRT

variable {d : ℕ}

/-- `V_m = span{h_0, …, h_{m-1}} ⊂ L²(ℝ)` (Remark 4.4, l.960; l.1405), written as the span of
the `L²` classes of `x ↦ x^k g_1(x)`, `0 ≤ k < m`. The spans agree because the Hermite
function `h_k` is `g_1` times a polynomial of degree exactly `k`. -/
def hermiteSpan (m : ℕ) : Submodule ℂ (L2 1) :=
  Submodule.span ℂ {v | ∃ k < m, (v : Rd 1 → ℂ) =ᵐ[volume]
    fun x => ((x 0 : ℝ) : ℂ) ^ k * (gaussWin 1 : Rd 1 → ℂ) x}

end HRT

end

end
