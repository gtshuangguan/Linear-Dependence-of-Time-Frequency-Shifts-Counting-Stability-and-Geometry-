module

public import Mathlib
public import HRTLean.Frozen.Defs.TfShift

/-!
# Short-time Fourier transform V_g f

Frozen definition anchor (see `manifest/frozen-anchors.json`). Do not edit.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace HRT

variable {d : ℕ}

/-- The short-time Fourier transform `V_g f (w) = ⟨f, π(w) g⟩` (paper's inner product, linear in
the first slot). In Mathlib's convention (conjugate-linear in the first slot) this is
`inner ℂ (π(w) g) f`. -/
def stft (g f : L2 d) (w : Phase d) : ℂ :=
  inner ℂ (tfShift w g) f

end HRT

end

end
