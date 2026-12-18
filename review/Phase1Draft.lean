import Mathlib

open MeasureTheory Filter

noncomputable section

namespace HRT

/-- `ℝ^d`. -/
abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- `L²(ℝ^d)` with complex values and Lebesgue measure. -/
abbrev L2 (d : ℕ) := Lp ℂ 2 (volume : Measure (Rd d))

/-- Phase space `ℝ^{2d} = ℝ^d × ℝ^d` with the Euclidean norm. -/
abbrev Phase (d : ℕ) := WithLp 2 (Rd d × Rd d)

variable {d : ℕ}

/-- The character `t ↦ e^{2πi b·t}`. -/
def character (b t : Rd d) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (inner ℝ b t : ℝ))

theorem norm_character (b t : Rd d) : ‖character b t‖ = 1 := by
  unfold character
  rw [show (2 * Real.pi * Complex.I * ((inner ℝ b t : ℝ) : ℂ)) =
      ((2 * Real.pi * inner ℝ b t : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem continuous_character (b : Rd d) : Continuous (character b) := by
  unfold character
  fun_prop

theorem memLp_character_mul (b : Rd d) (f : L2 d) :
    MemLp (fun t => character b t * f t) 2 volume :=
  (Lp.memLp f).of_le
    ((continuous_character b).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Eventually.of_forall fun t => by simp [norm_character])

/-- Modulation `M_b f (t) = e^{2πi b·t} f(t)` as a linear isometry of `L²(ℝ^d)`. -/
def modulation (b : Rd d) : L2 d →ₗᵢ[ℂ] L2 d where
  toFun f := (memLp_character_mul b f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(memLp_character_mul b (f + g)).coeFn_toLp, Lp.coeFn_add f g,
      Lp.coeFn_add ((memLp_character_mul b f).toLp _) ((memLp_character_mul b g).toLp _),
      (memLp_character_mul b f).coeFn_toLp, (memLp_character_mul b g).coeFn_toLp]
      with t h1 h2 h3 h4 h5
    rw [h1, h3, Pi.add_apply, h4, h5, h2, Pi.add_apply, mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(memLp_character_mul b (c • f)).coeFn_toLp, Lp.coeFn_smul c f,
      Lp.coeFn_smul c ((memLp_character_mul b f).toLp _),
      (memLp_character_mul b f).coeFn_toLp] with t h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h4, h2, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, mul_left_comm]
  norm_map' f := by
    change ‖(memLp_character_mul b f).toLp _‖ = ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def]
    congr 1
    exact eLpNorm_congr_norm_ae
      ((continuous_character b).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
      (Lp.aestronglyMeasurable f) (Eventually.of_forall fun t => by simp [norm_character])

/-- Translation `T_a f (t) = f(t - a)` as a linear isometry of `L²(ℝ^d)`. -/
def translation (a : Rd d) : L2 d →ₗᵢ[ℂ] L2 d :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun t => t - a) (measurePreserving_sub_right volume a)

/-- The time-frequency shift `π(a,b) f (t) = e^{2πi b·t} f(t - a)`, a linear isometry of
`L²(ℝ^d)`; here `z = (a, b)`. -/
def tfShift (z : Phase d) : L2 d →ₗᵢ[ℂ] L2 d :=
  (modulation (WithLp.ofLp z).2).comp (translation (WithLp.ofLp z).1)

/-- Characterization of `tfShift`: `π(a,b) f (t) = e^{2πi b·t} f(t - a)` for a.e. `t`. -/
theorem tfShift_apply_ae (z : Phase d) (f : L2 d) :
    (tfShift z f : Rd d → ℂ) =ᵐ[volume] fun t =>
      Complex.exp (2 * Real.pi * Complex.I * (inner ℝ (WithLp.ofLp z).2 t : ℝ)) *
        f (t - (WithLp.ofLp z).1) := by
  set a := (WithLp.ofLp z).1
  set b := (WithLp.ofLp z).2
  have hT : (translation a f : Rd d → ℂ) =ᵐ[volume] fun t => f (t - a) :=
    Lp.coeFn_compMeasurePreserving f (measurePreserving_sub_right volume a)
  filter_upwards [(memLp_character_mul b (translation a f)).coeFn_toLp, hT] with t h1 h2
  change ((memLp_character_mul b (translation a f)).toLp _ : Rd d → ℂ) t = _
  rw [h1, h2]
  rfl

/-- The short-time Fourier transform `V_g f (w) = ⟨f, π(w) g⟩` (paper's inner product, linear in
the first slot). In Mathlib's convention (conjugate-linear in the first slot) this is
`inner ℂ (π(w) g) f`. -/
def stft (g f : L2 d) (w : Phase d) : ℂ :=
  inner ℂ (tfShift w g) f

/-- The exceptional set `E(f,V) = {z ∈ ℝ^{2d} : π(z) f ∈ V}`. -/
def exceptionalSet (f : L2 d) (V : Submodule ℂ (L2 d)) : Set (Phase d) :=
  {z | tfShift z f ∈ V}

/-- `P_z`: the orthogonal projection onto `span{π(z) f}`. -/
def projTF (f : L2 d) (z : Phase d) : L2 d →L[ℂ] L2 d :=
  (ℂ ∙ tfShift z f).starProjection

/-- The span of the finite Gabor system `G(f,Λ) = {π(z) f : z ∈ Λ}`. -/
def gaborSpan (f : L2 d) (Λ : Finset (Phase d)) : Submodule ℂ (L2 d) :=
  Submodule.span ℂ ((fun z => tfShift z f) '' (Λ : Set (Phase d)))

/-- The counting function `N_{d,f}(m) = sup {#E(f,V) : Λ finite, V = span G(f,Λ), dim V = m}`,
taken in `ℕ∞`. -/
def countingFn (f : L2 d) (m : ℕ) : ℕ∞ :=
  ⨆ (Λ : Finset (Phase d)) (_ : Module.finrank ℂ (gaborSpan f Λ) = m),
    (exceptionalSet f (gaborSpan f Λ)).encard

/-- `D_N(f)`: the `N`-tuples whose time-frequency shifts of `f` are linearly dependent. -/
def dependentTuples (f : L2 d) (N : ℕ) : Set (Fin N → Phase d) :=
  {zs | ¬ LinearIndependent ℂ (fun i => tfShift (zs i) f)}

/-- Proposition 3.1. -/
theorem projTF_linearIndependent (hd : 1 ≤ d) (f : L2 d) (hf : ‖f‖ = 1) {N : ℕ}
    (z : Fin N → Phase d) (hz : Function.Injective z) :
    LinearIndependent ℂ (fun i => projTF f (z i)) := by
  sorry

/-- Theorem A (Theorem 3.5). -/
theorem exceptionalSet_encard_le (hd : 1 ≤ d) (f : L2 d) (hf : f ≠ 0)
    (V : Submodule ℂ (L2 d)) {m : ℕ} (hm : 2 ≤ m) (hV : Module.finrank ℂ V = m) :
    (exceptionalSet f V).encard ≤ ((m ^ 2 - 1 : ℕ) : ℕ∞) := by
  sorry

/-- Corollary 3.6. -/
theorem dependentTuples_isClosed_measure_zero (hd : 1 ≤ d) (f : L2 d) (hf : f ≠ 0) {N : ℕ}
    (hN : 1 ≤ N) :
    IsClosed (dependentTuples f N) ∧ volume (dependentTuples f N) = 0 ∧
      ∀ᵐ zs ∂(volume : Measure (Fin N → Phase d)),
        LinearIndependent ℂ (fun i => tfShift (zs i) f) := by
  sorry

/-- Corollary 3.8. -/
theorem ceil_sqrt_le_finrank_gaborSpan (hd : 1 ≤ d) (f : L2 d) (hf : f ≠ 0)
    (Λ : Finset (Phase d)) (hΛ : 2 ≤ Λ.card) :
    ⌈Real.sqrt ((Λ.card : ℝ) + 1)⌉₊ ≤ Module.finrank ℂ (gaborSpan f Λ) := by
  sorry

/-- Proposition 3.9. -/
theorem countingFn_superadditive (hd : 1 ≤ d) (f : L2 d) (hf : f ≠ 0) :
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → countingFn f m + countingFn f n ≤ countingFn f (m + n)) ∧
      ∀ m : ℕ, 1 ≤ m → countingFn f m + 1 ≤ countingFn f (m + 1) := by
  sorry

end HRT
