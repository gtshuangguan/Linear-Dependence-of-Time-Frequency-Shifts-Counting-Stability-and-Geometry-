module

public import Mathlib
public import HRTLean.Infra.TFShift
import HRTLean.Provider.TfShiftApplyAe

/-!
# Composition of time-frequency shifts; decay and equality case of `V_f f`

Not a frozen anchor. Used by the providers of Theorem 3.5 and later Phase 1 results.

* `tfShift_tfShift`: the composition law `π(w) π(z) = e^{-2πi ⟨b_z, a_w⟩} π(w + z)`
  (source §2.1, stated there for Weyl shifts).
* `inner_tfShift_tfShift_eq_shift`: `⟪π(z₀) f, π(w) π(z₁) f⟫ = κ e^{2πi ℓ(w)} ⟪f, π(w + z₁ - z₀) f⟫`
  with `|κ| = 1` and `ℓ` linear.
* `tendsto_stft_cocompact`: Lemma 2.1 (4), `V_g f ∈ C₀(ℝ^{2d})` (continuity is `continuous_stft`).
  The source cites [Gr01, Ch. 3]. The Lean proof is a half-period argument: for `z ≠ 0` pick
  `w` with `σ(z,w) = 1/2` and `|w| = 1/(2|z|)`; then `V_g f(z) = -V_{π(w)g} π(w)f (z)`, so
  `2|V_g f(z)| ≤ ‖g - π(w)g‖ ‖f‖ + ‖g‖ ‖f - π(w)f‖ → 0` by strong continuity.
* `norm_inner_tfShift_le` and `eq_zero_of_norm_inner_tfShift_eq`: Lemma 2.1 (2) in the form
  `|⟪f, π(w) f⟫| ≤ ‖f‖²`, with equality only at `w = 0` (for `f ≠ 0`).
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace HRT

variable {d : ℕ}

theorem norm_exp_two_pi_I_mul (x : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))‖ = 1 := by
  rw [show (2 * Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Composition law: `π(w) π(z) f = e^{-2πi ⟨b_z, a_w⟩} π(w + z) f` for `z = (a_z,b_z)`,
`w = (a_w,b_w)`. -/
theorem tfShift_tfShift (w z : Phase d) (f : L2 d) :
    tfShift w (tfShift z f) =
      Complex.exp (2 * Real.pi * Complex.I *
        ((-inner ℝ (WithLp.ofLp z).2 (WithLp.ofLp w).1 : ℝ) : ℂ)) • tfShift (w + z) f := by
  set aw := (WithLp.ofLp w).1
  have hzf := HRT.Provider.tfShift_apply_ae z f
  have hzf' := (measurePreserving_sub_right volume aw).quasiMeasurePreserving.ae_eq_comp hzf
  apply Lp.ext
  filter_upwards [HRT.Provider.tfShift_apply_ae w (tfShift z f),
    HRT.Provider.tfShift_apply_ae (w + z) f,
    Lp.coeFn_smul (Complex.exp (2 * Real.pi * Complex.I *
        ((-inner ℝ (WithLp.ofLp z).2 (WithLp.ofLp w).1 : ℝ) : ℂ))) (tfShift (w + z) f),
    hzf'] with t h1 h2 h3 h4
  rw [h3, Pi.smul_apply, h2, h1, smul_eq_mul]
  simp only [Function.comp_apply] at h4
  rw [h4]
  simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add]
  rw [show t - aw - (WithLp.ofLp z).1 = t - (aw + (WithLp.ofLp z).1) by abel]
  simp only [← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [inner_sub_right, inner_add_left]
  push_cast
  ring

/-- `⟪π(z₀) f, π(w) π(z₁) f⟫ = κ e^{2πi ℓ(w)} ⟪f, π(w + (z₁ - z₀)) f⟫` with `|κ| = 1` and `ℓ` a
continuous linear functional (both depending only on `z₀, z₁`). -/
theorem inner_tfShift_tfShift_eq_shift (z₀ z₁ : Phase d) (f : L2 d) :
    ∃ (κ : ℂ) (ℓ : Phase d →L[ℝ] ℝ), ‖κ‖ = 1 ∧ ∀ w : Phase d,
      inner ℂ (tfShift z₀ f) (tfShift w (tfShift z₁ f)) =
        κ * Complex.exp (2 * Real.pi * Complex.I * (ℓ w : ℂ)) *
          inner ℂ f (tfShift (w + (z₁ - z₀)) f) := by
  refine ⟨Complex.exp (2 * Real.pi * Complex.I *
      ((inner ℝ ((WithLp.ofLp z₁).2 - (WithLp.ofLp z₀).2) (WithLp.ofLp z₀).1 : ℝ) : ℂ)),
    (innerSL ℝ (WithLp.ofLp z₀).1).comp phaseSnd - (innerSL ℝ (WithLp.ofLp z₁).2).comp phaseFst,
    norm_exp_two_pi_I_mul _, fun w => ?_⟩
  have hℓ : ((innerSL ℝ (WithLp.ofLp z₀).1).comp phaseSnd -
      (innerSL ℝ (WithLp.ofLp z₁).2).comp phaseFst) w =
      inner ℝ (WithLp.ofLp w).2 (WithLp.ofLp z₀).1 -
        inner ℝ (WithLp.ofLp z₁).2 (WithLp.ofLp w).1 := by
    rw [real_inner_comm]
    rfl
  have h1 := tfShift_tfShift w z₁ f
  have h2 := tfShift_tfShift z₀ (w + (z₁ - z₀)) f
  rw [show z₀ + (w + (z₁ - z₀)) = w + z₁ by abel] at h2
  have h3 : tfShift (w + z₁) f =
      Complex.exp (2 * Real.pi * Complex.I *
        ((inner ℝ (WithLp.ofLp (w + (z₁ - z₀))).2 (WithLp.ofLp z₀).1 : ℝ) : ℂ)) •
        tfShift z₀ (tfShift (w + (z₁ - z₀)) f) := by
    rw [h2, smul_smul, ← Complex.exp_add]
    have h0 : 2 * Real.pi * Complex.I *
        ((inner ℝ (WithLp.ofLp (w + (z₁ - z₀))).2 (WithLp.ofLp z₀).1 : ℝ) : ℂ) +
        2 * Real.pi * Complex.I *
        ((-inner ℝ (WithLp.ofLp (w + (z₁ - z₀))).2 (WithLp.ofLp z₀).1 : ℝ) : ℂ) = 0 := by
      push_cast
      ring
    rw [h0, Complex.exp_zero, one_smul]
  rw [h1, h3, inner_smul_right, inner_smul_right, LinearIsometry.inner_map_map, hℓ]
  simp only [← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [WithLp.ofLp_add, WithLp.ofLp_sub, Prod.snd_add, Prod.snd_sub, inner_add_left,
    inner_sub_left]
  push_cast
  ring

/-- `V_g f(z) = conj(e^{2πi σ(z,w)}) V_{π(w)g} π(w)f (z)`. -/
theorem stft_eq_conj_mul_stft (g f : L2 d) (z w : Phase d) :
    stft g f z = starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (symp z w : ℂ))) *
      stft (tfShift w g) (tfShift w f) z := by
  unfold stft
  conv_lhs => rw [← (tfShift w).inner_map_map (tfShift z g) f]
  rw [tfShift_comm, inner_smul_left]

/-- `|V_g f(w)| ≤ ‖g‖ ‖f‖`. -/
theorem norm_stft_le (g f : L2 d) (w : Phase d) : ‖stft g f w‖ ≤ ‖g‖ * ‖f‖ := by
  unfold stft
  calc ‖inner ℂ (tfShift w g) f‖ ≤ ‖tfShift w g‖ * ‖f‖ := norm_inner_le_norm _ _
    _ = ‖g‖ * ‖f‖ := by rw [LinearIsometry.norm_map]

/-- The phase-space rotation `J (a,b) = (-b,a)`, with `σ(z, J z) = |z|²`. -/
@[expose] def phaseJ (z : Phase d) : Phase d :=
  WithLp.toLp 2 (-(WithLp.ofLp z).2, (WithLp.ofLp z).1)

theorem norm_phaseJ (z : Phase d) : ‖phaseJ z‖ = ‖z‖ := by
  rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
  simp [phaseJ, add_comm]

theorem symp_phaseJ (z : Phase d) : symp z (phaseJ z) = ‖z‖ ^ 2 := by
  rw [symp_apply, WithLp.prod_norm_sq_eq_of_L2]
  simp [phaseJ]

/-- Lemma 2.1 (4): `V_g f` vanishes at infinity. -/
theorem tendsto_stft_cocompact (g f : L2 d) :
    Tendsto (stft g f) (cocompact (Phase d)) (𝓝 0) := by
  set W : Phase d → Phase d := fun z => ((2 * ‖z‖ ^ 2)⁻¹ : ℝ) • phaseJ z with hWdef
  have hn : Tendsto (fun z : Phase d => ‖z‖) (cocompact (Phase d)) atTop :=
    tendsto_norm_cocompact_atTop
  have hW : Tendsto W (cocompact (Phase d)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h2 : Tendsto (fun z : Phase d => (2 * ‖z‖)⁻¹) (cocompact (Phase d)) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (hn.const_mul_atTop two_pos)
    refine h2.congr' ?_
    filter_upwards [hn.eventually_gt_atTop 0] with z hz
    rw [hWdef, norm_smul, norm_phaseJ, Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp
  have hbound : ∀ z : Phase d, z ≠ 0 → ‖stft g f z‖ ≤
      (‖g - tfShift (W z) g‖ * ‖f‖ + ‖g‖ * ‖f - tfShift (W z) f‖) / 2 := by
    intro z hz
    set w := W z
    have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
    have hsw : symp z w = 1 / 2 := by
      simp only [w, hWdef, map_smul, symp_phaseJ, smul_eq_mul]
      field_simp
    have hneg : stft g f z = -stft (tfShift w g) (tfShift w f) z := by
      rw [stft_eq_conj_mul_stft g f z w, hsw]
      have : Complex.exp (2 * Real.pi * Complex.I * (((1 / 2 : ℝ)) : ℂ)) = -1 := by
        rw [show (2 * Real.pi * Complex.I * (((1 / 2 : ℝ)) : ℂ)) = Real.pi * Complex.I by
          push_cast; ring]
        exact Complex.exp_pi_mul_I
      rw [this]
      simp
    have h2 : (2 : ℂ) * stft g f z =
        inner ℂ (tfShift z (g - tfShift w g)) f +
          inner ℂ (tfShift z (tfShift w g)) (f - tfShift w f) := by
      have := hneg
      unfold stft at this ⊢
      rw [map_sub, inner_sub_left, inner_sub_right]
      linear_combination this
    have h3 : ‖(2 : ℂ) * stft g f z‖ ≤ ‖g - tfShift w g‖ * ‖f‖ + ‖g‖ * ‖f - tfShift w f‖ := by
      rw [h2]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · calc _ ≤ ‖tfShift z (g - tfShift w g)‖ * ‖f‖ := norm_inner_le_norm _ _
          _ = _ := by rw [LinearIsometry.norm_map]
      · calc _ ≤ ‖tfShift z (tfShift w g)‖ * ‖f - tfShift w f‖ := norm_inner_le_norm _ _
          _ = _ := by rw [LinearIsometry.norm_map, LinearIsometry.norm_map]
    rw [norm_mul, Complex.norm_two] at h3
    linarith
  have hconv : ∀ h : L2 d, Tendsto (fun z => ‖h - tfShift (W z) h‖) (cocompact (Phase d)) (𝓝 0) := by
    intro h
    have := ((continuous_tfShift_apply h).tendsto 0).comp hW
    rw [tfShift_zero_apply] at this
    simpa using (this.const_sub h).norm
  have hlim : Tendsto (fun z => (‖g - tfShift (W z) g‖ * ‖f‖ + ‖g‖ * ‖f - tfShift (W z) f‖) / 2)
      (cocompact (Phase d)) (𝓝 0) := by
    simpa using (((hconv g).mul_const ‖f‖).add ((hconv f).const_mul ‖g‖)).div_const 2
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [hn.eventually_gt_atTop 0] with z hz
  exact hbound z (norm_pos_iff.1 hz)

/-- Lemma 2.1 (2), bound: `|⟪f, π(w) f⟫| ≤ ‖f‖²`. -/
theorem norm_inner_tfShift_le (f : L2 d) (w : Phase d) :
    ‖inner ℂ f (tfShift w f)‖ ≤ ‖f‖ ^ 2 := by
  calc _ ≤ ‖f‖ * ‖tfShift w f‖ := norm_inner_le_norm _ _
    _ = ‖f‖ ^ 2 := by rw [LinearIsometry.norm_map, sq]

/-- Lemma 2.1 (2), equality case: for `f ≠ 0`, `|⟪f, π(w) f⟫| = ‖f‖²` forces `w = 0`. -/
theorem eq_zero_of_norm_inner_tfShift_eq (f : L2 d) (hf : f ≠ 0) {w : Phase d}
    (h : ‖inner ℂ f (tfShift w f)‖ = ‖f‖ ^ 2) : w = 0 := by
  by_contra hw
  have hwf : tfShift w f ≠ 0 := by
    intro h0
    apply hf
    rw [← norm_eq_zero, ← LinearIsometry.norm_map (tfShift w), h0, norm_zero]
  obtain ⟨r, -, hr⟩ := (norm_inner_eq_norm_iff hf hwf).1
    (by rw [h, LinearIsometry.norm_map, sq])
  have hnf : ‖f‖ ≠ 0 := norm_ne_zero_iff.2 hf
  have hr1 : ‖r‖ = 1 := by
    have := congrArg norm hr
    rw [LinearIsometry.norm_map, norm_smul] at this
    field_simp at this
    linarith
  -- every `π(n w) f` is a unimodular multiple of `f`
  have hpow : ∀ n : ℕ, ∃ c : ℂ, ‖c‖ = 1 ∧ tfShift (n • w) f = c • f := by
    intro n
    induction n with
    | zero => exact ⟨1, by simp, by simp [tfShift_zero_apply]⟩
    | succ n ih =>
      obtain ⟨c, hc, hcf⟩ := ih
      have hcomp := tfShift_tfShift w (n • w) f
      rw [hcf, map_smul, hr, smul_smul] at hcomp
      set e := Complex.exp (2 * Real.pi * Complex.I *
        ((-inner ℝ (WithLp.ofLp (n • w)).2 (WithLp.ofLp w).1 : ℝ) : ℂ))
      have he : ‖e‖ = 1 := norm_exp_two_pi_I_mul _
      have he0 : e ≠ 0 := Complex.exp_ne_zero _
      refine ⟨e⁻¹ * (c * r), by simp [he, hc, hr1], ?_⟩
      rw [succ_nsmul', mul_smul, hcomp, smul_smul, inv_mul_cancel₀ he0, one_smul]
  have hlarge : ∀ n : ℕ, ‖stft f f (n • w)‖ = ‖f‖ ^ 2 := by
    intro n
    obtain ⟨c, hc, hcf⟩ := hpow n
    rw [stft, hcf, inner_smul_left, norm_mul, RCLike.norm_conj, hc, one_mul,
      inner_self_eq_norm_sq_to_K]
    norm_cast
    exact abs_of_nonneg (sq_nonneg _)
  have htend : Tendsto (fun n : ℕ => n • w) atTop (cocompact (Phase d)) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    simp only [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast]
    exact tendsto_natCast_atTop_atTop.atTop_mul_const (norm_pos_iff.2 hw)
  have h0 := ((tendsto_stft_cocompact f f).comp htend).norm
  rw [norm_zero] at h0
  have hpos : (0 : ℝ) < ‖f‖ ^ 2 := by positivity
  obtain ⟨n, hn⟩ := (h0.eventually (gt_mem_nhds hpos)).exists
  simp only [Function.comp_apply, hlarge] at hn
  exact lt_irrefl _ hn

end HRT

end

end
