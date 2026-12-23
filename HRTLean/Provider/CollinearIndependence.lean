module

public import Mathlib
public import HRTLean.Infra.ExpPoly
public import HRTLean.Provider.LatticeIndependence
public import HRTLean.Infra.TFShiftDeriv
import HRTLean.Provider.TfShiftApplyAe

/-!
# Time-frequency shifts at collinear points

The time-frequency shifts of a nonzero `f ∈ L²(ℝ^d)` at finitely many collinear points of `ℝ^{2d}`
are linearly independent. A chirp turns the shifts along a line into translations or modulations;
the Fourier transform turns translations into modulations; and a nonzero exponential sum in
`⟨b, x⟩` vanishes only on a null set.
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped FourierTransform

namespace HRT

variable {d : ℕ}

/-- The exponential `e(x) = e^{2πi x}`. -/
@[expose] def ee (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

theorem ee_add (x y : ℝ) : ee (x + y) = ee x * ee y := by
  simp only [ee, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem ee_ne_zero (x : ℝ) : ee x ≠ 0 := Complex.exp_ne_zero _

theorem norm_ee (x : ℝ) : ‖ee x‖ = 1 := norm_exp_two_pi_I_mul x

theorem continuous_ee : Continuous ee := by
  unfold ee
  fun_prop

theorem ee_eq_one_iff {x : ℝ} : ee x = 1 ↔ ∃ n : ℤ, x = n := by
  rw [ee, Complex.exp_eq_one_iff]
  refine exists_congr fun n => ?_
  have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  constructor
  · intro h
    have : (x : ℂ) * (2 * Real.pi * Complex.I) = n * (2 * Real.pi * Complex.I) := by
      rw [← h]
      ring
    exact_mod_cast mul_right_cancel₀ hne this
  · rintro rfl
    push_cast
    ring

/-- A nontrivial exponential sum on `ℝ` is not identically zero. -/
theorem exists_expSum_ne_zero {T : Finset ℝ} (hT : T.Nonempty) {c : ℝ → ℂ}
    (hc : ∀ t ∈ T, c t ≠ 0) : ∃ s : ℝ, ∑ t ∈ T, c t * ee (t * s) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  let χ : ℝ → (Multiplicative ℝ →* ℂ) := fun t =>
    { toFun := fun s => ee (t * s.toAdd)
      map_one' := by simp [ee]
      map_mul' := fun s s' => by rw [toAdd_mul, mul_add, ee_add] }
  have hχ : Function.Injective χ := by
    intro t t' h
    rw [← sub_eq_zero]
    apply eq_zero_of_forall_mul_mem_int
    intro r
    have h1 : ee (t * r) = ee (t' * r) := DFunLike.congr_fun h (Multiplicative.ofAdd r)
    have h2 : ee (r * (t - t')) = 1 := by
      have h3 : ee (t * r) = ee (r * (t - t')) * ee (t' * r) := by
        rw [← ee_add]
        congr 1
        ring
      rw [h1] at h3
      exact (mul_eq_right₀ (ee_ne_zero _)).1 h3.symm
    exact ee_eq_one_iff.1 h2
  have hli := (linearIndependent_monoidHom (Multiplicative ℝ) ℂ).comp χ hχ
  rw [linearIndependent_iff'] at hli
  obtain ⟨t, ht⟩ := hT
  refine hc t ht (hli T c ?_ t ht)
  funext s
  simpa [χ, Finset.sum_apply] using hcon s.toAdd

/-- If a nontrivial exponential sum in `⟨b, x⟩`, `b ≠ 0`, annihilates `h ∈ L²(ℝ^d)`, then
`h = 0`. -/
theorem eq_zero_of_expSum_mul {b : Rd d} (hb : b ≠ 0) {T : Finset ℝ} (hT : T.Nonempty)
    {c : ℝ → ℂ} (hc : ∀ t ∈ T, c t ≠ 0) {h : L2 d}
    (H : ∀ᵐ x ∂(volume : Measure (Rd d)), (∑ t ∈ T, c t * ee (t * inner ℝ b x)) * h x = 0) :
    h = 0 := by
  obtain ⟨s₀, hs₀⟩ := exists_expSum_ne_zero hT hc
  have han : AnalyticOnNhd ℝ (fun s : ℝ => ∑ t ∈ T, c t * ee (t * s)) Set.univ := by
    intro s _
    refine Finset.analyticAt_fun_sum T fun t _ => ?_
    have h1 : AnalyticAt ℂ (fun u : ℂ => c t * Complex.exp (2 * Real.pi * Complex.I * u))
        ((t * s : ℝ) : ℂ) := by
      fun_prop
    have h2 : AnalyticAt ℝ (fun s : ℝ => ((t * s : ℝ) : ℂ)) s :=
      (Complex.ofRealCLM.comp (ContinuousLinearMap.mul ℝ ℝ t)).analyticAt s
    exact AnalyticAt.comp (f := fun s : ℝ => ((t * s : ℝ) : ℂ)) (x := s)
      (h1.restrictScalars (𝕜 := ℝ)) h2
  have hcod := han.preimage_zero_mem_codiscrete hs₀
  have hae : ∀ᵐ s : ℝ, s ∈ {s : ℝ | ∑ t ∈ T, c t * ee (t * s) ≠ 0} := by
    have := ae_restrict_le_codiscreteWithin (μ := (volume : Measure ℝ)) MeasurableSet.univ hcod
    rwa [Measure.restrict_univ] at this
  have hmeas : MeasurableSet {s : ℝ | ∑ t ∈ T, c t * ee (t * s) ≠ 0} := by
    refine (isOpen_ne_fun ?_ continuous_const).measurableSet
    exact continuous_finsetSum _ fun t _ =>
      continuous_const.mul (continuous_ee.comp (continuous_const.mul continuous_id))
  have hsurj : Function.Surjective (innerₗ (Rd d) b) := by
    refine LinearMap.surjective fun h0 => hb ?_
    have := LinearMap.congr_fun h0 b
    simpa using this
  have hae' := (ae_comp_linearMap_mem_iff (innerₗ (Rd d) b) volume volume hsurj hmeas).2 hae
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [H, hae'] with x hx hx'
  exact (mul_eq_zero.1 hx).resolve_left hx'

/-- The coefficient function of a finite sum of `L²` functions, almost everywhere. -/
theorem coeFn_finset_sum_smul {ι : Type*} (T : Finset ι) (c : ι → ℂ) (g : ι → L2 d) :
    ((∑ t ∈ T, c t • g t : L2 d) : Rd d → ℂ) =ᵐ[volume] fun x => ∑ t ∈ T, c t * g t x := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero _ _ _
  | insert t T ht ih =>
    rw [Finset.sum_insert ht]
    filter_upwards [Lp.coeFn_add (c t • g t) (∑ t ∈ T, c t • g t), Lp.coeFn_smul (c t) (g t), ih]
      with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, Finset.sum_insert ht, Pi.smul_apply, smul_eq_mul]

theorem character_eq_ee (b x : Rd d) : character b x = ee (inner ℝ b x) := by
  rw [character, ee]

/-- No nontrivial relation between translates along a line. -/
theorem eq_zero_of_translation_relation {a : Rd d} (ha : a ≠ 0) {T : Finset ℝ} (hT : T.Nonempty)
    {c : ℝ → ℂ} (hc : ∀ t ∈ T, c t ≠ 0) {g : L2 d}
    (H : ∑ t ∈ T, c t • translation (t • a) g = 0) : g = 0 := by
  have h1 : ∑ t ∈ T, c t • modulation (-(t • a)) (𝓕 g) = 0 := by
    have h2 := congrArg (FourierTransform.fourierCLM ℂ (L2 d)) H
    rw [map_sum, map_zero] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_smul]
    congr 1
    exact (HRT.Shape.fourier_translation (t • a) g).symm
  have h3 : 𝓕 g = 0 := by
    refine eq_zero_of_expSum_mul (neg_ne_zero.2 ha) hT hc ?_
    have h4 := coeFn_finset_sum_smul T c fun t => modulation (-(t • a)) (𝓕 g)
    have h5 : ∀ᵐ x ∂(volume : Measure (Rd d)), ∀ t ∈ T,
        (modulation (-(t • a)) (𝓕 g) : Rd d → ℂ) x = character (-(t • a)) x * (𝓕 g : L2 d) x :=
      (Finset.eventually_all T).2 fun t _ => modulation_apply_ae _ _
    rw [h1] at h4
    filter_upwards [h4, h5, Lp.coeFn_zero ℂ 2 (volume : Measure (Rd d))] with x hx hx' hx0
    rw [hx0, Pi.zero_apply] at hx
    rw [Finset.sum_mul, hx]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [hx' t ht, character_eq_ee, ← mul_assoc, ← smul_neg, real_inner_smul_left]
  rw [← FourierTransform.fourierInv_fourier_eq (F := L2 d) g, h3]
  exact map_zero (FourierTransform.fourierInvCLM ℂ (L2 d))

/-- No nontrivial relation between time-frequency shifts at points of a line through `0`. -/
theorem eq_zero_of_line_relation {v : Phase d} (hv : v ≠ 0) {T : Finset ℝ} (hT : T.Nonempty)
    {c : ℝ → ℂ} (hc : ∀ t ∈ T, c t ≠ 0) {f : L2 d}
    (H : ∑ t ∈ T, c t • tfShift (t • v) f = 0) : f = 0 := by
  set a := (WithLp.ofLp v).1 with ha_def
  set b := (WithLp.ofLp v).2 with hb_def
  -- the relation, pointwise
  have hpt : ∀ᵐ x ∂(volume : Measure (Rd d)),
      ∑ t ∈ T, c t * (ee (t * inner ℝ b x) * f (x - t • a)) = 0 := by
    have h4 := coeFn_finset_sum_smul T c fun t => tfShift (t • v) f
    have h5 : ∀ᵐ x ∂(volume : Measure (Rd d)), ∀ t ∈ T,
        (tfShift (t • v) f : Rd d → ℂ) x = ee (t * inner ℝ b x) * f (x - t • a) := by
      refine (Finset.eventually_all T).2 fun t _ => ?_
      filter_upwards [HRT.Provider.tfShift_apply_ae (t • v) f] with x hx
      rw [hx, ee, hb_def, ha_def, ← real_inner_smul_left]
      rfl
    rw [H] at h4
    filter_upwards [h4, h5, Lp.coeFn_zero ℂ 2 (volume : Measure (Rd d))] with x hx hx' hx0
    rw [hx0, Pi.zero_apply] at hx
    rw [hx]
    exact Finset.sum_congr rfl fun t ht => by rw [hx' t ht]
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by
      intro hb
      apply hv
      exact WithLp.ofLp_injective 2 (Prod.ext ha hb)
    refine eq_zero_of_expSum_mul hb hT hc ?_
    filter_upwards [hpt] with x hx
    rw [← hx, Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ => by simp [ha, mul_assoc]
  · -- the chirp
    let l : Rd d → ℝ := fun x => inner ℝ a x / ‖a‖ ^ 2
    let α : ℝ := inner ℝ b a / 2
    let q : Rd d → ℝ := fun x => -l x * inner ℝ b x + α * l x ^ 2
    have hna : ‖a‖ ^ 2 ≠ 0 := by positivity
    have hl : ∀ (t : ℝ) (x : Rd d), l (x - t • a) = l x - t := by
      intro t x
      simp only [l, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp
    have hq : ∀ (t : ℝ) (x : Rd d), q (x - t • a) + α * t ^ 2 = q x + t * inner ℝ b x := by
      intro t x
      simp only [q, hl]
      simp only [inner_sub_right, real_inner_smul_right, α]
      ring
    have hqc : Continuous q := by
      simp only [q, l]
      fun_prop
    have hmem : MemLp (fun x => ee (q x) * f x) 2 (volume : Measure (Rd d)) := by
      refine (Lp.memLp f).of_le
        ((continuous_ee.comp hqc).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
        (Eventually.of_forall fun x => ?_)
      rw [norm_mul, norm_ee, one_mul]
    set g : L2 d := hmem.toLp _ with hg_def
    have hg : g = 0 := by
      refine eq_zero_of_translation_relation (c := fun t => c t * ee (α * t ^ 2)) ha hT
        (fun t ht => mul_ne_zero (hc t ht) (ee_ne_zero _)) ?_
      rw [Lp.eq_zero_iff_ae_eq_zero]
      have h5 : ∀ᵐ x ∂(volume : Measure (Rd d)), ∀ t ∈ T,
          (translation (t • a) g : Rd d → ℂ) x = ee (q (x - t • a)) * f (x - t • a) := by
        refine (Finset.eventually_all T).2 fun t _ => ?_
        filter_upwards [HRT.Moyal.translation_apply_ae (t • a) g,
          (measurePreserving_sub_right volume (t • a)).quasiMeasurePreserving.ae_eq_comp
            hmem.coeFn_toLp] with x hx hx'
        rw [hx]
        exact hx'
      filter_upwards [coeFn_finset_sum_smul T (fun t => c t * ee (α * t ^ 2))
        fun t => translation (t • a) g, h5, hpt] with x h1 h2 h3
      rw [h1, Pi.zero_apply]
      calc ∑ t ∈ T, c t * ee (α * t ^ 2) * translation (t • a) g x
          = ∑ t ∈ T, ee (q x) * (c t * (ee (t * inner ℝ b x) * f (x - t • a))) := by
            refine Finset.sum_congr rfl fun t ht => ?_
            rw [h2 t ht]
            have : ee (q (x - t • a)) * ee (α * t ^ 2) = ee (q x) * ee (t * inner ℝ b x) := by
              rw [← ee_add, hq t x, ee_add]
            linear_combination c t * f (x - t • a) * this
        _ = 0 := by rw [← Finset.mul_sum, h3, mul_zero]
    rw [Lp.eq_zero_iff_ae_eq_zero]
    have h6 := hmem.coeFn_toLp
    rw [← hg_def, hg] at h6
    filter_upwards [h6, Lp.coeFn_zero ℂ 2 (volume : Measure (Rd d))] with x hx hx0
    rw [hx0] at hx
    exact (mul_eq_zero.1 hx.symm).resolve_left (ee_ne_zero _)

namespace Provider

/-- The time-frequency shifts of a nonzero `f` at finitely many collinear points are linearly
independent, in every dimension. -/
theorem linearIndepOn_tfShift_of_collinear (f : L2 d) (hf : f ≠ 0) (Λ : Finset (Phase d))
    (hΛ : Collinear ℝ (Λ : Set (Phase d))) :
    LinearIndepOn ℂ (fun z => tfShift z f) (Λ : Set (Phase d)) := by
  classical
  refine linearIndepOn_of_forall_relation fun S hS hne c hc hrel => ?_
  obtain ⟨p₀, v, hpv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).1 hΛ
  obtain ⟨c', hc', hrel'⟩ := exists_translated_relation hc hrel p₀
  have hS' : ∀ s ∈ S.image (· - p₀), ∃ r : ℝ, r • v = s := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨r, hr⟩ := hpv t (hS ht)
    refine ⟨r, ?_⟩
    simp only [vadd_eq_add] at hr
    exact eq_sub_of_add_eq hr.symm
  by_cases hv : v = 0
  · refine false_of_lattice_relation f hf ⊥ (hne.image _) (fun s hs => ?_) hc' hrel'
    obtain ⟨r, rfl⟩ := hS' s hs
    simp [hv]
  · have hinj : Function.Injective fun r : ℝ => r • v := smul_left_injective ℝ hv
    have himg : (S.image (· - p₀)) =
        ((S.image (· - p₀)).preimage (fun r : ℝ => r • v) hinj.injOn).image fun r => r • v := by
      ext s
      constructor
      · intro hs
        obtain ⟨r, rfl⟩ := hS' s hs
        exact Finset.mem_image.2 ⟨r, Finset.mem_preimage.2 hs, rfl⟩
      · intro hs
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hs
        exact (Finset.mem_preimage (f := fun r : ℝ => r • v)).1 hr
    set T := (S.image (· - p₀)).preimage (fun r : ℝ => r • v) hinj.injOn with hT
    refine hf (eq_zero_of_line_relation hv (T := T) (c := fun r => c' (r • v)) ?_ ?_ ?_)
    · rw [← Finset.image_nonempty (f := fun r : ℝ => r • v), ← himg]
      exact hne.image _
    · intro t ht
      exact hc' _ ((Finset.mem_preimage (f := fun r : ℝ => r • v)).1 ht)
    · rw [← hrel', himg, Finset.sum_image hinj.injOn]

end Provider

end HRT

end

end
