module

public import Mathlib
public import HRTLean.Infra.Gabor
public import HRTLean.Infra.Moyal
public import HRTLean.Infra.RelationGrowth

/-!
# Time-frequency shifts along a discrete subgroup

An elementary proof of the case of Linnell's theorem used in Section 3 of the paper: the
time-frequency shifts of a nonzero `f ∈ L²(ℝ^d)` at finitely many points of a translate of a
discrete subgroup of `ℝ^{2d}` are linearly independent.
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace HRT

variable {d : ℕ}

/-- Phase space is torsion-free, hence has unique sums. -/
instance instUniqueSumsPhase : UniqueSums (Phase d) := by
  let _ : Module ℚ (Phase d) := Module.compHom (Phase d) (algebraMap ℚ ℝ)
  infer_instance

/-- The bicharacter `e(w, z) = e^{-2πi ⟨b_z, a_w⟩}` of the composition law of time-frequency
shifts. -/
@[expose] def cocyc (w z : Phase d) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    ((-inner ℝ (WithLp.ofLp z).2 (WithLp.ofLp w).1 : ℝ) : ℂ))

theorem tfShift_tfShift' (w z : Phase d) (f : L2 d) :
    tfShift w (tfShift z f) = cocyc w z • tfShift (w + z) f :=
  tfShift_tfShift w z f

theorem norm_cocyc (w z : Phase d) : ‖cocyc w z‖ = 1 := norm_exp_two_pi_I_mul _

theorem cocyc_ne_zero (w z : Phase d) : cocyc w z ≠ 0 := Complex.exp_ne_zero _

theorem cocyc_add_left (w w' z : Phase d) : cocyc (w + w') z = cocyc w z * cocyc w' z := by
  simp only [cocyc, ← Complex.exp_add, WithLp.ofLp_add, Prod.fst_add, inner_add_right]
  congr 1
  push_cast
  ring

theorem cocyc_add_right (w z z' : Phase d) : cocyc w (z + z') = cocyc w z * cocyc w z' := by
  simp only [cocyc, ← Complex.exp_add, WithLp.ofLp_add, Prod.snd_add, inner_add_left]
  congr 1
  push_cast
  ring

/-- `|V_f f|²` is integrable on phase space. -/
theorem integrable_norm_stft_sq (g f : L2 d) :
    Integrable (fun z : Phase d => ‖stft g f z‖ ^ 2) volume := by
  have h := (WithLp.volume_preserving_ofLp (Rd d) (Rd d)).integrable_comp_of_integrable
    (Moyal.integrable_norm_V_sq g f)
  exact h

/-- Along almost every translate of a discrete subgroup `L`, `V_f f` is square summable; in
particular there is a translate through a point where `V_f f` does not vanish. -/
theorem exists_translate_summable (f : L2 d) (hf : f ≠ 0) (L : Submodule ℤ (Phase d))
    [DiscreteTopology L] :
    ∃ (z : Phase d) (N : ℝ), stft f f z ≠ 0 ∧
      ∀ F : Finset (Phase d), (∀ μ ∈ F, μ ∈ L) → ∑ μ ∈ F, ‖stft f f (z + μ)‖ ^ 2 ≤ N := by
  classical
  have hsc : SecondCountableTopology L :=
    TopologicalSpace.Subtype.secondCountableTopology (L : Set (Phase d))
  have hcount : Countable L := countable_of_Lindelof_of_discrete
  -- a neighbourhood of `0` with disjoint translates
  obtain ⟨W, hW, hWL⟩ : ∃ W ∈ 𝓝 (0 : Phase d), ∀ x ∈ W, x ∈ L → x = 0 := by
    have h0 : ({0} : Set L) ∈ 𝓝 (0 : L) := (isOpen_discrete _).mem_nhds rfl
    rw [nhds_subtype_eq_comap, Filter.mem_comap] at h0
    obtain ⟨W, hW, hsub⟩ := h0
    refine ⟨W, by simpa using hW, fun x hx hxL => ?_⟩
    have : (⟨x, hxL⟩ : L) ∈ ({0} : Set L) := hsub hx
    simpa using this
  have hsubcont : Tendsto (fun p : Phase d × Phase d => p.1 - p.2) (𝓝 (0, 0)) (𝓝 0) := by
    have : Continuous fun p : Phase d × Phase d => p.1 - p.2 := by fun_prop
    simpa using this.tendsto (0, 0)
  have hpre := hsubcont hW
  rw [nhds_prod_eq, Filter.mem_map, Filter.mem_prod_self_iff] at hpre
  obtain ⟨U₁, hU₁, hU₁W⟩ := hpre
  have hne : ∀ᶠ z in 𝓝 (0 : Phase d), stft f f z ≠ 0 := by
    refine (continuous_stft f f).continuousAt.eventually_ne ?_
    rw [stft_self_zero]
    exact_mod_cast (pow_pos (norm_pos_iff.2 hf) 2).ne'
  obtain ⟨U, hUsub, hUo, hU0⟩ := mem_nhds_iff.1 (Filter.inter_mem hU₁ hne)
  set φ : Phase d → ℝ≥0∞ := fun z => ENNReal.ofReal (‖stft f f z‖ ^ 2)
  have hφm : Measurable φ :=
    ((continuous_stft f f).norm.pow 2).measurable.ennreal_ofReal
  have hint : ∫⁻ z in U, ∑' μ : L, φ (z + μ) ≤ ∫⁻ z, φ z := by
    rw [lintegral_tsum (f := fun (μ : L) z => φ (z + μ))
      fun μ => (hφm.comp (measurable_add_const (μ : Phase d))).aemeasurable]
    have h1 : ∀ μ : L, ∫⁻ z in U, φ (z + μ) = ∫⁻ z in (· + (μ : Phase d)) '' U, φ z := by
      intro μ
      have hmp := measurePreserving_add_right (volume : Measure (Phase d)) (μ : Phase d)
      rw [← hmp.setLIntegral_comp_emb (MeasurableEquiv.addRight (μ : Phase d)).measurableEmbedding]
    simp only [h1]
    rw [← lintegral_iUnion (fun μ : L =>
      (isOpenMap_add_right (μ : Phase d) U hUo).measurableSet) ?_ φ]
    · exact setLIntegral_le_lintegral _ _
    · intro μ ν hμν
      rw [Function.onFun, Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
      apply hμν
      have h2 : y - x ∈ W := hU₁W (Set.mk_mem_prod (hUsub hy).1 (hUsub hx).1)
      have h3 : y - x = (μ : Phase d) - ν := by
        have hxy' : y + (ν : Phase d) = x + μ := hxy
        rw [sub_eq_sub_iff_add_eq_add, hxy', add_comm]
      have h4 := hWL _ h2 (h3 ▸ L.sub_mem μ.2 ν.2)
      rw [h3, sub_eq_zero] at h4
      exact Subtype.ext h4
  have hfin : ∫⁻ z, φ z ≠ ∞ := (integrable_norm_stft_sq f f).lintegral_lt_top.ne
  have hae := ae_lt_top' (μ := volume.restrict U)
    (AEMeasurable.tsum fun μ : L => (hφm.comp (measurable_add_const _)).aemeasurable)
    (ne_top_of_le_ne_top hfin hint)
  have hUpos : volume U ≠ 0 := (hUo.measure_pos volume ⟨0, hU0⟩).ne'
  have hNe : (ae (volume.restrict U)).NeBot := by
    rw [ae_neBot]
    simpa [Measure.restrict_eq_zero] using hUpos
  obtain ⟨z, hz, hzU⟩ := (hae.and (ae_restrict_mem hUo.measurableSet)).exists
  refine ⟨z, (∑' μ : L, φ (z + μ)).toReal, (hUsub hzU).2, fun F hF => ?_⟩
  have h5 : ENNReal.ofReal (∑ μ ∈ F, ‖stft f f (z + μ)‖ ^ 2) ≤ ∑' μ : L, φ (z + μ) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    calc ∑ μ ∈ F, ENNReal.ofReal (‖stft f f (z + μ)‖ ^ 2)
        = ∑ μ ∈ F.subtype (· ∈ L), φ (z + (μ : Phase d)) := by
          rw [Finset.sum_subtype_of_mem (f := fun μ => φ (z + μ)) hF]
      _ ≤ _ := sum_le_tsum _
  exact (ENNReal.ofReal_le_iff_le_toReal hz.ne).1 h5

/-- A nontrivial relation between time-frequency shifts along a discrete subgroup is impossible. -/
theorem false_of_lattice_relation (f : L2 d) (hf : f ≠ 0) (L : Submodule ℤ (Phase d))
    [DiscreteTopology L] {S : Finset (Phase d)} (hS : S.Nonempty) (hSL : ∀ s ∈ S, s ∈ L)
    {c : Phase d → ℂ} (hc : ∀ s ∈ S, c s ≠ 0) (hrel : ∑ s ∈ S, c s • tfShift s f = 0) :
    False := by
  classical
  obtain ⟨z, N, hz, hN⟩ := exists_translate_summable f hf L
  -- the relation, tested against `f` after a time-frequency shift
  have hrel' : ∀ w : Phase d, ∑ s ∈ S, starRingEnd ℂ (c s * cocyc w s) * stft f f (w + s) = 0 := by
    intro w
    have h1 : tfShift w (∑ s ∈ S, c s • tfShift s f) = 0 := by rw [hrel, map_zero]
    rw [map_sum] at h1
    have h2 := congrArg (fun g => inner ℂ g f) h1
    simp only [inner_zero_left, sum_inner, map_smul, tfShift_tfShift', smul_smul,
      inner_smul_left] at h2
    exact h2
  let a : Phase d → ℂ := fun μ => if μ ∈ L then stft f f (z + μ) else 0
  have ha := eq_zero_of_twisted_relation (S := S) hS
    (c := fun s => starRingEnd ℂ (c s * cocyc z s))
    (fun s hs => by
      simpa using ⟨hc s hs, cocyc_ne_zero z s⟩)
    (e := fun w s => starRingEnd ℂ (cocyc w s)) (fun w s => by simp [norm_cocyc])
    (fun x y z => by rw [cocyc_add_left, map_mul]) (fun x y z => by rw [cocyc_add_right, map_mul])
    (a := a) (N := N) (fun F => by
      calc ∑ μ ∈ F, ‖a μ‖ ^ 2 = ∑ μ ∈ F.filter (· ∈ L), ‖stft f f (z + μ)‖ ^ 2 := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun μ _ => ?_
            simp only [a]
            split_ifs <;> simp
        _ ≤ N := hN _ fun μ hμ => (Finset.mem_filter.1 hμ).2)
    (fun μ => by
      by_cases hμ : μ ∈ L
      · rw [← hrel' (z + μ)]
        refine Finset.sum_congr rfl fun s hs => ?_
        simp only [a, L.add_mem hμ (hSL s hs), ↓reduceIte, cocyc_add_left, map_mul, add_assoc]
        ring
      · refine Finset.sum_eq_zero fun s hs => ?_
        have : μ + s ∉ L := fun h => hμ (by simpa using L.sub_mem h (hSL s hs))
        simp [a, this]) 0
  simp only [a, L.zero_mem, ↓reduceIte, add_zero] at ha
  exact hz ha

/-- A finite family of shifts is independent as soon as no relation with nonzero coefficients on a
nonempty subset exists. -/
theorem linearIndepOn_of_forall_relation {f : L2 d} {Λ : Finset (Phase d)}
    (h : ∀ S ⊆ Λ, S.Nonempty → ∀ c : Phase d → ℂ, (∀ s ∈ S, c s ≠ 0) →
      ∑ s ∈ S, c s • tfShift s f ≠ 0) :
    LinearIndepOn ℂ (fun z => tfShift z f) (Λ : Set (Phase d)) := by
  classical
  rw [linearIndepOn_finset_iff]
  intro c hc
  by_contra hcon
  push Not at hcon
  obtain ⟨s, hs, hcs⟩ := hcon
  refine h (Λ.filter fun s => c s ≠ 0) (Finset.filter_subset _ _)
    ⟨s, by simp [hs, hcs]⟩ c (fun t ht => (Finset.mem_filter.1 ht).2) ?_
  rw [← hc]
  refine Finset.sum_filter_of_ne fun t _ ht h0 => ht ?_
  simp [h0]

/-- Translating the index set of a relation. -/
theorem exists_translated_relation {f : L2 d} {S : Finset (Phase d)} {c : Phase d → ℂ}
    (hc : ∀ s ∈ S, c s ≠ 0) (hrel : ∑ s ∈ S, c s • tfShift s f = 0) (z₀ : Phase d) :
    ∃ c' : Phase d → ℂ, (∀ s ∈ S.image (· - z₀), c' s ≠ 0) ∧
      ∑ s ∈ S.image (· - z₀), c' s • tfShift s f = 0 := by
  classical
  refine ⟨fun s => c (s + z₀) * cocyc (-z₀) (s + z₀), ?_, ?_⟩
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
    simpa using ⟨hc t ht, cocyc_ne_zero _ _⟩
  · rw [Finset.sum_image fun x _ y _ h => by simpa using h]
    have h1 : tfShift (-z₀) (∑ s ∈ S, c s • tfShift s f) = 0 := by rw [hrel, map_zero]
    rw [map_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [map_smul, tfShift_tfShift', smul_smul, sub_add_cancel, neg_add_eq_sub]

namespace Provider

/-- Linnell's theorem for lattices (cited as [27] in Section 3), in every dimension: the
time-frequency shifts of a nonzero `f` at finitely many points of a translate of a discrete
subgroup of phase space are linearly independent. -/
theorem linearIndepOn_tfShift_of_lattice (f : L2 d) (hf : f ≠ 0) (L : Submodule ℤ (Phase d))
    [DiscreteTopology L] (z₀ : Phase d) (Λ : Finset (Phase d)) (hΛ : ∀ z ∈ Λ, z - z₀ ∈ L) :
    LinearIndepOn ℂ (fun z => tfShift z f) (Λ : Set (Phase d)) := by
  classical
  refine linearIndepOn_of_forall_relation fun S hS hne c hc hrel => ?_
  obtain ⟨c', hc', hrel'⟩ := exists_translated_relation hc hrel z₀
  refine false_of_lattice_relation f hf L (hne.image _) ?_ hc' hrel'
  intro s hs
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
  exact hΛ t (hS ht)

end Provider

end HRT

end

end
