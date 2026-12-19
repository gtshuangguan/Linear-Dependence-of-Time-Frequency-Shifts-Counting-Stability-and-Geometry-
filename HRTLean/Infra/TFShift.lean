module

public import Mathlib
public import HRTLean.Frozen.Defs.TfShift
public import HRTLean.Frozen.Defs.Stft
import HRTLean.Provider.TfShiftApplyAe

/-!
# Time-frequency shift infrastructure

Not a frozen anchor. Facts about `HRT.tfShift` used by the Phase 1 providers:

* `tfShift_zero_apply`: `π(0) f = f`;
* `tfShift_comm`: the commutation law `π(w) π(z) = e^{2πi σ(z,w)} π(z) π(w)`, where
  `σ((a,b),(a',b')) = ⟨a,b'⟩ - ⟨b,a'⟩` (source §2.1, Weyl relations);
* `continuous_tfShift_apply`: strong continuity of `z ↦ π(z) f` (standard; not in Mathlib);
* `stft_self_zero` and `continuous_stft`: Lemma 2.1 (1) and the continuity in Lemma 2.1 (4).
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

namespace HRT

variable {d : ℕ}

/-! ### The symplectic form -/

/-- The phase-space coordinates `z ↦ a` and `z ↦ b` of `z = (a, b)`, as continuous linear maps. -/
@[expose] def phaseFst : Phase d →L[ℝ] Rd d :=
  (ContinuousLinearMap.fst ℝ (Rd d) (Rd d)).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Rd d) (Rd d)).toContinuousLinearMap

/-- See `phaseFst`. -/
@[expose] def phaseSnd : Phase d →L[ℝ] Rd d :=
  (ContinuousLinearMap.snd ℝ (Rd d) (Rd d)).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Rd d) (Rd d)).toContinuousLinearMap

@[simp] theorem phaseFst_apply (w : Phase d) : phaseFst w = (WithLp.ofLp w).1 := rfl

@[simp] theorem phaseSnd_apply (w : Phase d) : phaseSnd w = (WithLp.ofLp w).2 := rfl

/-- The symplectic form `σ((a,b), ·) : (a',b') ↦ ⟨a,b'⟩ - ⟨b,a'⟩`, as a continuous linear
functional in the second argument. -/
@[expose] def symp (z : Phase d) : Phase d →L[ℝ] ℝ :=
  (innerSL ℝ (WithLp.ofLp z).1).comp phaseSnd - (innerSL ℝ (WithLp.ofLp z).2).comp phaseFst

theorem symp_apply (z w : Phase d) :
    symp z w = inner ℝ (WithLp.ofLp z).1 (WithLp.ofLp w).2 -
      inner ℝ (WithLp.ofLp z).2 (WithLp.ofLp w).1 := rfl

theorem symp_sub_left (z z' w : Phase d) : symp (z - z') w = symp z w - symp z' w := by
  simp only [symp_apply, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, inner_sub_left]
  ring

/-! ### Modulation and translation -/

theorem modulation_apply_ae (b : Rd d) (f : L2 d) :
    (modulation b f : Rd d → ℂ) =ᵐ[volume] fun t => character b t * f t :=
  (memLp_character_mul b f).coeFn_toLp

theorem continuous_character_left (t : Rd d) : Continuous fun b : Rd d => character b t := by
  unfold character
  fun_prop

/-- Strong continuity of modulation: `b ↦ M_b g` is continuous, by dominated convergence. -/
theorem continuous_modulation_apply (g : L2 d) : Continuous fun b : Rd d => modulation b g := by
  rw [continuous_iff_continuousAt]
  intro b₀
  have hg := Lp.aestronglyMeasurable g
  -- `I b = ⟪M_b g, M_{b₀} g⟫` is continuous.
  have hI : Continuous fun b : Rd d => inner ℂ (modulation b g) (modulation b₀ g) := by
    have heq : (fun b : Rd d => inner ℂ (modulation b g) (modulation b₀ g)) =
        fun b => ∫ t, starRingEnd ℂ (character b t * g t) * (character b₀ t * g t) := by
      funext b
      rw [MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [modulation_apply_ae b g, modulation_apply_ae b₀ g] with t h1 h2
      rw [h1, h2, RCLike.inner_apply']
    rw [heq]
    refine continuous_of_dominated (bound := fun t => ‖g t‖ ^ 2) (fun b => ?_) (fun b => ?_)
      ?_ ?_
    · exact (Complex.continuous_conj.comp_aestronglyMeasurable
        ((continuous_character b).aestronglyMeasurable.mul hg)).mul
        ((continuous_character b₀).aestronglyMeasurable.mul hg)
    · refine Eventually.of_forall fun t => le_of_eq ?_
      simp only [norm_mul, Complex.norm_conj, norm_character, one_mul]
      ring
    · exact (memLp_two_iff_integrable_sq_norm hg).1 (Lp.memLp g)
    · refine Eventually.of_forall fun t => ?_
      exact (Complex.continuous_conj.comp
        ((continuous_character_left t).mul continuous_const)).mul continuous_const
  -- `‖M_b g - M_{b₀} g‖² = 2‖g‖² - 2 Re I b`, which tends to `0`.
  have hnorm : ∀ b : Rd d, ‖modulation b g - modulation b₀ g‖ ^ 2 =
      ‖g‖ ^ 2 - 2 * RCLike.re (inner ℂ (modulation b g) (modulation b₀ g)) + ‖g‖ ^ 2 := by
    intro b
    rw [@norm_sub_sq ℂ, LinearIsometry.norm_map, LinearIsometry.norm_map]
  have hlim : Tendsto (fun b : Rd d => ‖modulation b g - modulation b₀ g‖ ^ 2) (𝓝 b₀) (𝓝 0) := by
    have hc : Continuous fun b : Rd d =>
        ‖g‖ ^ 2 - 2 * RCLike.re (inner ℂ (modulation b g) (modulation b₀ g)) + ‖g‖ ^ 2 := by
      have := RCLike.continuous_re.comp hI
      fun_prop
    have h0 := hc.tendsto b₀
    rw [← hnorm b₀, sub_self, norm_zero, zero_pow two_ne_zero] at h0
    simpa only [hnorm] using h0
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have := (Real.continuous_sqrt.tendsto 0).comp hlim
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using this

/-- Needed by Mathlib's continuous `DomAddAct` action on `Lp`; local so that it never enters a
later elaborated statement. -/
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩

/-- Translation agrees with the domain action of `Rd d` on `L²`. -/
theorem translation_eq_vadd (a : Rd d) (f : L2 d) :
    translation a f = DomAddAct.mk (-a) +ᵥ f := by
  have hT : (translation a f : Rd d → ℂ) =ᵐ[volume] fun t => f (t - a) :=
    Lp.coeFn_compMeasurePreserving f (measurePreserving_sub_right volume a)
  apply Lp.ext
  filter_upwards [hT, DomAddAct.vadd_Lp_ae_eq (DomAddAct.mk (-a)) f] with t h1 h2
  rw [h1, h2, Equiv.symm_apply_apply, vadd_eq_add, neg_add_eq_sub]

/-- Strong continuity of translation: `a ↦ T_a f` is continuous. -/
theorem continuous_translation_apply (f : L2 d) : Continuous fun a : Rd d => translation a f := by
  simp_rw [translation_eq_vadd]
  exact (DomAddAct.continuous_mk.comp continuous_neg).vadd continuous_const

/-! ### Time-frequency shifts -/

theorem tfShift_apply (z : Phase d) (f : L2 d) :
    tfShift z f = modulation (WithLp.ofLp z).2 (translation (WithLp.ofLp z).1 f) := rfl

theorem tfShift_zero_apply (f : L2 d) : tfShift 0 f = f := by
  apply Lp.ext
  filter_upwards [HRT.Provider.tfShift_apply_ae 0 f] with t ht
  rw [ht]
  simp

/-- Strong continuity of time-frequency shifts: `z ↦ π(z) f` is continuous. -/
theorem continuous_tfShift_apply (f : L2 d) : Continuous fun z : Phase d => tfShift z f := by
  rw [continuous_iff_continuousAt]
  intro z₀
  set a₀ := (WithLp.ofLp z₀).1
  set b₀ := (WithLp.ofLp z₀).2
  set g := translation a₀ f
  have h1 : Tendsto (fun z : Phase d => ‖translation (WithLp.ofLp z).1 f - g‖) (𝓝 z₀) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1
      (((continuous_translation_apply f).comp phaseFst.continuous).tendsto z₀)
  have h2 : Tendsto (fun z : Phase d => ‖modulation (WithLp.ofLp z).2 g - modulation b₀ g‖)
      (𝓝 z₀) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1
      (((continuous_modulation_apply g).comp phaseSnd.continuous).tendsto z₀)
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun z => ?_) (by simpa using h1.add h2)
  rw [tfShift_apply, tfShift_apply]
  set a := (WithLp.ofLp z).1
  set b := (WithLp.ofLp z).2
  calc ‖modulation b (translation a f) - modulation b₀ g‖
      = ‖(modulation b (translation a f) - modulation b g) +
          (modulation b g - modulation b₀ g)‖ := by
        rw [sub_add_sub_cancel]
    _ ≤ ‖modulation b (translation a f) - modulation b g‖ +
          ‖modulation b g - modulation b₀ g‖ := norm_add_le _ _
    _ = ‖translation a f - g‖ + ‖modulation b g - modulation b₀ g‖ := by
        rw [← map_sub, LinearIsometry.norm_map]

/-- Commutation law: `π(w) π(z) f = e^{2πi σ(z,w)} π(z) π(w) f`. -/
theorem tfShift_comm (z w : Phase d) (f : L2 d) :
    tfShift w (tfShift z f) =
      Complex.exp (2 * Real.pi * Complex.I * (symp z w : ℂ)) • tfShift z (tfShift w f) := by
  set a := (WithLp.ofLp z).1
  set b := (WithLp.ofLp z).2
  set a' := (WithLp.ofLp w).1
  set b' := (WithLp.ofLp w).2
  have hzf := HRT.Provider.tfShift_apply_ae z f
  have hwf := HRT.Provider.tfShift_apply_ae w f
  have hzf' := (measurePreserving_sub_right volume a').quasiMeasurePreserving.ae_eq_comp hzf
  have hwf' := (measurePreserving_sub_right volume a).quasiMeasurePreserving.ae_eq_comp hwf
  apply Lp.ext
  filter_upwards [HRT.Provider.tfShift_apply_ae w (tfShift z f),
    HRT.Provider.tfShift_apply_ae z (tfShift w f), Lp.coeFn_smul
      (Complex.exp (2 * Real.pi * Complex.I * (symp z w : ℂ))) (tfShift z (tfShift w f)),
    hzf', hwf'] with t h1 h2 h3 h4 h5
  rw [h3, Pi.smul_apply, h2, h1, smul_eq_mul]
  simp only [Function.comp_apply] at h4 h5
  rw [h4, h5, show t - a - a' = t - a' - a by abel]
  simp only [← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [symp_apply, inner_sub_right, inner_sub_right, real_inner_comm a b']
  push_cast
  ring

/-- `⟪π(z) f, π(w) π(z) f⟫ = e^{2πi σ(z,w)} ⟪f, π(w) f⟫`. -/
theorem inner_tfShift_tfShift_tfShift (z w : Phase d) (f : L2 d) :
    inner ℂ (tfShift z f) (tfShift w (tfShift z f)) =
      Complex.exp (2 * Real.pi * Complex.I * (symp z w : ℂ)) * inner ℂ f (tfShift w f) := by
  rw [tfShift_comm, inner_smul_right, LinearIsometry.inner_map_map]

/-! ### Lemma 2.1 (1) and the continuity in Lemma 2.1 (4) -/

/-- Lemma 2.1 (1): `V_f f(0) = ‖f‖²`. -/
theorem stft_self_zero (f : L2 d) : stft f f 0 = ((‖f‖ ^ 2 : ℝ) : ℂ) := by
  rw [stft, tfShift_zero_apply, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- Continuity part of Lemma 2.1 (4): `V_g f` is continuous on phase space. -/
theorem continuous_stft (g f : L2 d) : Continuous (stft g f) :=
  (continuous_tfShift_apply g).inner continuous_const

end HRT

end

end
