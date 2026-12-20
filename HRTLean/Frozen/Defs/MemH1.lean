module

public import Mathlib
public import HRTLean.Frozen.Defs.L2

/-!
# H¹(ℝ^d) (Theorem D (2))

Frozen definition anchor (see `manifest/frozen-anchors.json`). Do not edit.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Metric Real Asymptotics Topology
open scoped ComplexOrder

namespace HRT

variable {d : ℕ}

/-- `f ∈ H¹(ℝ^d)` (Theorem D (2), l.204). The paper's `H¹(ℝ^d)` is the space of `L²`
functions whose first-order weak derivatives are in `L²`. Here it is Mathlib's Sobolev
(Bessel-potential) space `H^{1,2}`: the tempered distribution of `f` satisfies
`𝓕⁻¹((1 + |ξ|²)^{1/2} 𝓕 f) ∈ L²`. -/
def memH1 (f : L2 d) : Prop :=
  TemperedDistribution.MemSobolev 1 2 (MeasureTheory.Lp.toTemperedDistribution f)

end HRT

end

end
