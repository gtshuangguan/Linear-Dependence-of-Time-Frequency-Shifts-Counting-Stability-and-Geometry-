-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTLean.Frozen.Defs.CountingFn
import HRTLean.Provider.FivePoints

/-!
# Theorem 3.9, the supremum over f

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
-/

public section

noncomputable section

open MeasureTheory Filter Topology

namespace HRT

/-- Theorem 3.9, last assertion, relative to the cited examples: the supremum of `N_{1,f}(3)` over
all nonzero `f ∈ L²(ℝ)` is at most `4`, and it equals `4` if and only if some nonzero `f` has four
distinct linearly dependent time-frequency shifts. The existence of such an `f` is the theorem of
[36] and [7]; it is not formalized here. -/
theorem iSup_countingFn_three :
    (⨆ (f : L2 1) (_ : f ≠ 0), countingFn f 3) ≤ 4 ∧
    ((⨆ (f : L2 1) (_ : f ≠ 0), countingFn f 3) = 4 ↔
      ∃ f : L2 1, f ≠ 0 ∧ ∃ Λ : Finset (Phase 1), Λ.card = 4 ∧
        ¬ LinearIndepOn ℂ (fun z => tfShift z f) (Λ : Set (Phase 1))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRT.Provider.iSup_countingFn_three
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRT

end

end
-- FROZEN_ANCHOR_SUFFIX_END
