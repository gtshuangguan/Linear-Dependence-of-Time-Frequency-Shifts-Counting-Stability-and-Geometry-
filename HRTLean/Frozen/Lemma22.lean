-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTLean.Frozen.Defs.GramEig
import HRTLean.Provider.Lemma22

/-!
# Lemma 2.2

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
-/

public section

noncomputable section

open MeasureTheory Filter Metric

namespace HRT

variable {d : ℕ}

/-- Lemma 2.2 (`lem:kyfan`). -/
theorem gramEig_le_sum_infDist_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N : ℕ} (v : Fin N → H) (m : ℕ) (hm : m < N) (V : Submodule ℂ H)
    [FiniteDimensional ℂ V] (hV : Module.finrank ℂ V ≤ m) :
    gramEig v ⟨m, hm⟩ ≤ ∑ i : Fin N with m ≤ i.val, gramEig v i ∧
      ∑ i : Fin N with m ≤ i.val, gramEig v i ≤ ∑ j, infDist (v j) (V : Set H) ^ 2 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRT.Provider.gramEig_le_sum_infDist_sq v m hm V hV
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRT

end

end
-- FROZEN_ANCHOR_SUFFIX_END
