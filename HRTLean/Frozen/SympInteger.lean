-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import HRTLean.Frozen.Defs.SympForm
public import HRTLean.Frozen.Defs.TfShift
import HRTLean.Provider.SympInteger

/-!
# Lemma 3.8

Frozen theorem anchor (see `manifest/frozen-anchors.json`). Only the proof body
between the proof markers may change, and only to `by exact <provider export>`.
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped Pointwise

namespace HRT

variable {d : ℕ}

/-- Lemma 3.8. -/
theorem exists_int_sympForm_eq (f : L2 d) (Λ₁ Λ₂ : Finset (Phase d))
    (hind : LinearIndepOn ℂ (fun z => tfShift z f)
      ((Λ₁ : Set (Phase d)) + (Λ₂ : Set (Phase d))))
    (z w : Phase d) (c e : Phase d → ℂ) (hc : ∀ l ∈ Λ₁, c l ≠ 0) (he : ∀ m ∈ Λ₂, e m ≠ 0)
    (hz : tfShift z f = ∑ l ∈ Λ₁, c l • tfShift l f)
    (hw : tfShift w f = ∑ m ∈ Λ₂, e m • tfShift m f)
    (l₀ m₀ : Phase d) (hl₀ : l₀ ∈ Λ₁) (hm₀ : m₀ ∈ Λ₂)
    (huniq : ∀ l ∈ Λ₁, ∀ m ∈ Λ₂, l + m = l₀ + m₀ → l = l₀ ∧ m = m₀) :
    ∃ n : ℤ, sympForm (z - l₀) (w - m₀) = n :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HRT.Provider.exists_int_sympForm_eq f Λ₁ Λ₂ hind z w c e hc he hz hw l₀ m₀ hl₀ hm₀ huniq
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HRT

end

end
-- FROZEN_ANCHOR_SUFFIX_END
