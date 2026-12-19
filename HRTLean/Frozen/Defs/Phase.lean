module

public import Mathlib
public import HRTLean.Frozen.Defs.Rd

/-!
# Phase space ℝ^{2d}

Frozen definition anchor (see `manifest/frozen-anchors.json`). Do not edit.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace HRT

variable {d : ℕ}

/-- Phase space `ℝ^{2d} = ℝ^d × ℝ^d` with the Euclidean norm. -/
abbrev Phase (d : ℕ) := WithLp 2 (Rd d × Rd d)

end HRT

end

end
