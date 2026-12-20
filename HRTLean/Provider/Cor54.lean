module

public import Mathlib
public import HRTLean.Frozen.Defs.MemH1
public import HRTLean.Frozen.Defs.NondegMatrix
public import HRTLean.Frozen.Defs.ExceptionalSet
public import HRTLean.Frozen.Defs.EffExceptionalSet
public import HRTLean.Frozen.Thm35
public import HRTLean.Infra.ExcDist
public import HRTLean.Provider.Prop53

/-!
# Provider for `HRT.volume_effExceptionalSet_isEquivalent` (Corollary 5.4)

Source route (l.1376-1396), Lean route PR-19. `E(f, V)` is finite (Theorem A); for small `ε`,
`E_ε` is the disjoint union of its parts near each `z₀ ∈ E`
(`HRT.ExcDist.eventually_effExceptionalSet_subset`), and Proposition 5.3 at each `z₀` gives the
volume asymptotics of each part; a finite sum of asymptotic equivalences with nonnegative
right-hand sides is an asymptotic equivalence (`isEquivalent_finset_sum`).
-/

@[expose] public section

noncomputable section

open HRT.ExcDist

namespace HRT.Shape

open MeasureTheory Metric Filter Topology Asymptotics Module

variable {d : ℕ}

theorem isEquivalent_finset_sum {ι : Type*} (s : Finset ι) {l : Filter ℝ} (u v : ι → ℝ → ℝ)
    (h : ∀ i ∈ s, u i ~[l] v i) (hv : ∀ i ∈ s, ∀ᶠ x in l, 0 ≤ v i x) :
    (fun x => ∑ i ∈ s, u i x) ~[l] fun x => ∑ i ∈ s, v i x := by
  unfold IsEquivalent
  have e : ((fun x => ∑ i ∈ s, u i x) - fun x => ∑ i ∈ s, v i x) =
      fun x => ∑ i ∈ s, (u i x - v i x) := by
    funext x; simp [Finset.sum_sub_distrib]
  rw [e]
  have hall : ∀ᶠ x in l, ∀ j ∈ s, 0 ≤ v j x := (Filter.eventually_all_finset s).2 hv
  refine IsLittleO.fun_sum (A := fun i x => u i x - v i x) fun i hi => ?_
  have hO : (v i) =O[l] (fun x => ∑ j ∈ s, v j x) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [hall] with x hx
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hx i hi),
      abs_of_nonneg (Finset.sum_nonneg hx)]
    exact Finset.single_le_sum hx hi
  exact (h i hi).isLittleO.trans_isBigO hO

theorem setOf_sub_mem_ball (z₀ : Phase d) (r : ℝ) :
    {z | z - z₀ ∈ ball (0 : Phase d) r} = ball z₀ r := by
  ext z; simp [dist_eq_norm]

/-- Corollary 5.4, assuming only differentiability of the shift map at each exceptional point. -/
theorem cor54_of_differentiableAt (hd : 1 ≤ d) (f : L2 d) (hf : ‖f‖ = 1)
    {m : ℕ} (hm : 2 ≤ m) (V : Submodule ℂ (L2 d)) (hV : Module.finrank ℂ V = m)
    (hE : (exceptionalSet f V).Nonempty)
    (hdiff : ∀ z₀ ∈ exceptionalSet f V,
      DifferentiableAt ℝ (fun w : Phase d => tfShift (z₀ + w) f) 0)
    (hM : ∀ z₀ ∈ exceptionalSet f V, (nondegMatrix f V z₀).PosDef) :
    (fun ε : ℝ => (volume (effExceptionalSet f V ε)).toReal) ~[𝓝[>] 0]
      fun ε => (volume (ball (0 : Phase d) 1)).toReal * ε ^ (2 * d) *
        ∑ᶠ z₀ ∈ exceptionalSet f V, (nondegMatrix f V z₀).det ^ (-(1 / 2 : ℝ)) := by
  have : FiniteDimensional ℂ V := Module.finite_of_finrank_pos (by omega)
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hf
    exact zero_ne_one hf
  have hfin : (exceptionalSet f V).Finite :=
    Set.finite_of_encard_le_coe (_root_.HRT.exceptionalSet_encard_le hd f hf0 V hm hV)
  set E := hfin.toFinset with hEdef
  have hEne : E.Nonempty := by
    obtain ⟨z, hz⟩ := hE
    exact ⟨z, hfin.mem_toFinset.2 hz⟩
  have hloc : ∀ z₀ ∈ exceptionalSet f V, ∃ ρ > 0, ∀ U ∈ 𝓝 (0 : Phase d), U ⊆ ball 0 ρ →
      (fun ε : ℝ => (volume (effExceptionalSet f V ε ∩ {z | z - z₀ ∈ U})).toReal) ~[𝓝[>] 0]
        fun ε => (volume (ball (0 : Phase d) 1)).toReal *
          (nondegMatrix f V z₀).det ^ (-(1 / 2 : ℝ)) * ε ^ (2 * d) := fun z₀ hz₀ => by
    obtain ⟨ρ, hρ, h⟩ := prop53_of_differentiableAt f hm V hV z₀ hz₀ (hdiff z₀ hz₀) (hM z₀ hz₀)
    exact ⟨ρ, hρ, fun U hU hUρ => (h U hU hUρ).2⟩
  choose! ρ hρpos hρ using hloc
  obtain ⟨r₁, hr₁, hr₁ρ⟩ : ∃ r₁ > 0, ∀ z₀ ∈ E, r₁ ≤ ρ z₀ :=
    ⟨E.inf' hEne ρ, (Finset.lt_inf'_iff _).2 fun z₀ hz₀ => hρpos z₀ (hfin.mem_toFinset.1 hz₀),
      fun z₀ hz₀ => Finset.inf'_le _ hz₀⟩
  obtain ⟨r₂, hr₂, hr₂s⟩ : ∃ r₂ > 0, ∀ a ∈ E, ∀ b ∈ E, a ≠ b → 2 * r₂ ≤ dist a b := by
    set P := (E ×ˢ E).filter (fun p => p.1 ≠ p.2) with hPdef
    have hmemP : ∀ a ∈ E, ∀ b ∈ E, a ≠ b → (a, b) ∈ P := fun a ha b hb hab =>
      Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, hb⟩, hab⟩
    rcases P.eq_empty_or_nonempty with hP | hP
    · refine ⟨1, one_pos, fun a ha b hb hab => ?_⟩
      have := hmemP a ha b hb hab
      rw [hP] at this
      simp at this
    · have hpos : 0 < P.inf' hP (fun p => dist p.1 p.2) :=
        (Finset.lt_inf'_iff _).2 fun p hp => dist_pos.2 (Finset.mem_filter.1 hp).2
      refine ⟨P.inf' hP (fun p => dist p.1 p.2) / 2, by positivity, fun a ha b hb hab => ?_⟩
      have := Finset.inf'_le (fun p : Phase d × Phase d => dist p.1 p.2) (hmemP a ha b hb hab)
      linarith
  set r := min r₁ r₂ with hrdef
  have hr : 0 < r := lt_min hr₁ hr₂
  set U : Set (Phase d) := ball 0 r with hUdef
  have hU : U ∈ 𝓝 (0 : Phase d) := ball_mem_nhds 0 hr
  have hUρ : ∀ z₀ ∈ E, U ⊆ ball 0 (ρ z₀) := fun z₀ hz₀ =>
    ball_subset_ball ((min_le_left _ _).trans (hr₁ρ z₀ hz₀))
  set W := ⋃ z₀ ∈ E, {z | z - z₀ ∈ U} with hWdef
  have hWo : IsOpen W := isOpen_biUnion fun z₀ _ => by
    rw [hUdef, setOf_sub_mem_ball]; exact isOpen_ball
  have hEW : exceptionalSet f V ⊆ W := fun z hz =>
    Set.mem_biUnion (hfin.mem_toFinset.2 hz) (by simp [hUdef, hr])
  have hev := eventually_effExceptionalSet_subset f hf V hWo hEW
  have hclosed : ∀ ε, IsClosed (effExceptionalSet f V ε) := fun ε =>
    isClosed_le ((continuous_infDist_pt _).comp (continuous_tfShift_apply f)) continuous_const
  have hdecomp : (fun ε : ℝ => ∑ z₀ ∈ E,
      (volume (effExceptionalSet f V ε ∩ {z | z - z₀ ∈ U})).toReal) =ᶠ[𝓝[>] 0]
      fun ε => (volume (effExceptionalSet f V ε)).toReal := by
    filter_upwards [hev] with ε hε
    have hset : effExceptionalSet f V ε =
        ⋃ z₀ ∈ E, (effExceptionalSet f V ε ∩ {z | z - z₀ ∈ U}) := by
      ext z
      constructor
      · intro hz
        obtain ⟨z₀, hz₀, hzz⟩ := Set.mem_iUnion₂.1 (hε hz)
        exact Set.mem_iUnion₂.2 ⟨z₀, hz₀, hz, hzz⟩
      · intro hz
        obtain ⟨z₀, -, hz, -⟩ := Set.mem_iUnion₂.1 hz
        exact hz
    have hdisj : Set.PairwiseDisjoint (↑E : Set (Phase d))
        fun z₀ => effExceptionalSet f V ε ∩ {z | z - z₀ ∈ U} := by
      intro a ha b hb hab
      refine Set.disjoint_left.2 fun z hza hzb => ?_
      have h1 : dist z a < r := by
        have := hza.2; simpa [hUdef, dist_eq_norm] using this
      have h2 : dist z b < r := by
        have := hzb.2; simpa [hUdef, dist_eq_norm] using this
      have h3 := hr₂s a ha b hb hab
      have h4 := dist_triangle_left a b z
      have : r ≤ r₂ := min_le_right _ _
      linarith
    have hmeas : ∀ z₀ ∈ E, MeasurableSet (effExceptionalSet f V ε ∩ {z | z - z₀ ∈ U}) := by
      intro z₀ _
      refine (hclosed ε).measurableSet.inter ?_
      rw [hUdef, setOf_sub_mem_ball]
      exact measurableSet_ball
    have hfin' : ∀ z₀ ∈ E, volume (effExceptionalSet f V ε ∩ {z | z - z₀ ∈ U}) ≠ ⊤ := by
      intro z₀ _
      refine (lt_of_le_of_lt (measure_mono Set.inter_subset_right) ?_).ne
      rw [hUdef, setOf_sub_mem_ball]
      exact measure_ball_lt_top
    have hvol : volume (effExceptionalSet f V ε) =
        ∑ z₀ ∈ E, volume (effExceptionalSet f V ε ∩ {z | z - z₀ ∈ U}) := by
      conv_lhs => rw [hset]
      exact measure_biUnion_finset hdisj hmeas
    rw [hvol, ENNReal.toReal_sum hfin']
  have hsum := isEquivalent_finset_sum E
    (fun z₀ ε => (volume (effExceptionalSet f V ε ∩ {z | z - z₀ ∈ U})).toReal)
    (fun z₀ ε => (volume (ball (0 : Phase d) 1)).toReal *
      (nondegMatrix f V z₀).det ^ (-(1 / 2 : ℝ)) * ε ^ (2 * d))
    (fun z₀ hz₀ => hρ z₀ (hfin.mem_toFinset.1 hz₀) U hU (hUρ z₀ hz₀))
    (fun z₀ hz₀ => by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε : 0 < ε := hε
      have := (hM z₀ (hfin.mem_toFinset.1 hz₀)).det_pos
      positivity)
  refine (hsum.congr_left hdecomp).congr_right (Eventually.of_forall fun ε => ?_)
  simp only
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, ← hEdef, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z₀ _ => ?_
  ring

end HRT.Shape

namespace HRT.Provider

open MeasureTheory Metric Filter Topology Asymptotics

variable {d : ℕ}

/-- Corollary 5.4 (`cor:volume`), route PR-19. -/
theorem volume_effExceptionalSet_isEquivalent (hd : 1 ≤ d) (f : L2 d) (hf : ‖f‖ = 1)
    (hH1 : memH1 f) (hx : MemLp (fun x : Rd d => (‖x‖ : ℂ) * (f : Rd d → ℂ) x) 2 volume)
    {m : ℕ} (hm : 2 ≤ m) (V : Submodule ℂ (L2 d)) (hV : Module.finrank ℂ V = m)
    (hE : (exceptionalSet f V).Nonempty)
    (hM : ∀ z₀ ∈ exceptionalSet f V, (nondegMatrix f V z₀).PosDef) :
    (fun ε : ℝ => (volume (effExceptionalSet f V ε)).toReal) ~[𝓝[>] 0]
      fun ε => (volume (ball (0 : Phase d) 1)).toReal * ε ^ (2 * d) *
        ∑ᶠ z₀ ∈ exceptionalSet f V, (nondegMatrix f V z₀).det ^ (-(1 / 2 : ℝ)) :=
  HRT.Shape.cor54_of_differentiableAt hd f hf hm V hV hE
    (fun z₀ _ => HRT.Shape.differentiableAt_tfShift_add_of_memSobolev f hH1 hx z₀) hM

end HRT.Provider


end

end
