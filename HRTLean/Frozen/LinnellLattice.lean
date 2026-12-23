-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTLean.Frozen.Defs.TfShift
import HRTLean.Provider.LatticeIndependence

/-!
# Linnell's theorem for lattices (cited as [27] in Section 3)

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
-/

public section

noncomputable section

open MeasureTheory Filter Topology

namespace HRT

variable {d : ℕ}

/-- Linnell's theorem for lattices, cited in Section 3 as [27]: the time-frequency shifts of a
nonzero `f ∈ L²(ℝ^d)` at finitely many points of a translate `z₀ + L` of a discrete subgroup `L` of
`ℝ^{2d}` (for example a lattice) are linearly independent. -/
theorem linearIndepOn_tfShift_of_lattice (f : L2 d) (hf : f ≠ 0) (L : Submodule ℤ (Phase d))
    [DiscreteTopology L] (z₀ : Phase d) (Λ : Finset (Phase d)) (hΛ : ∀ z ∈ Λ, z - z₀ ∈ L) :
    LinearIndepOn ℂ (fun z => tfShift z f) (Λ : Set (Phase d)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRT.Provider.linearIndepOn_tfShift_of_lattice f hf L z₀ Λ hΛ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRT

end

end
-- FROZEN_ANCHOR_SUFFIX_END
