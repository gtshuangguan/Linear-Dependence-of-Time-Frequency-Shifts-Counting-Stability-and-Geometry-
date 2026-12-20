module

public import Mathlib
public import HRTLean.Frozen.Defs.CountingFn
public import HRTLean.Frozen.Defs.EffExceptionalSet
import HRTLean.Frozen.Prop39
import HRTLean.Frozen.Thm35
import HRTLean.Infra.CountingFn
import HRTLean.Infra.Gabor
import HRTLean.Infra.Packing
import HRTLean.Infra.TFShift
import HRTLean.Provider.Prop46

/-!
# Provider for `HRT.countingFn_eq_least_cover` (Proposition 4.8)

Source route (L1051-L1103): if the covering by `K = N_{d,f}(m)` balls fails, `δ`-separated
configurations `Z^{(k)}` of `K + 1` points with `λ_{m+1}(G_f(Z^{(k)})) → 0` (Lemma 2.2) have, by
the compactness Lemma 4.5, a block-diagonal Gram limit of rank `∑ r_ℓ ≤ m`, and superadditivity
of `N_{d,f}` (Proposition 3.9) gives `K + 1 ≤ N_{d,f}(m) = K`. Minimality: `K` points of some
`E(f,V)` need `K` small balls.

Lean route (PR-12): no sequences, block limits or eigenvalues. `exists_spanning_riesz` shows, by
strong induction on the index set as in Proposition 4.6 (route PR-11), that every `δ`-separated
configuration on `A` has a subset `S` whose shifts have a uniform Riesz constant `η` and with
`#A ≤ N_{d,f}(#S)`. For configurations in a ball (after translation) this is compactness with a
finite subcover: at each configuration a maximal independent subset spans the others
(`exists_spanning_subset`), and its Riesz bound persists nearby (`eventually_riesz`). Far-apart
groups combine by `riesz_of_split` and superadditivity. Shifts within `2ε` of `V` with Riesz
constant `η > 4 (K+1) ε²` give `#S` independent vectors of `V`. Lemma 2.2 is not used.
-/

public section

noncomputable section

open MeasureTheory Filter Metric Topology

namespace HRT.Provider

open HRT

section Riesz
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A linearly independent finite family has a positive Riesz constant. -/
theorem exists_riesz_of_li {ι : Type*} (S : Finset ι) (v : ι → H)
    (h : ∀ c : ι → ℂ, ∑ i ∈ S, c i • v i = 0 → ∀ i ∈ S, c i = 0) :
    ∃ η > 0, ∀ c : ι → ℂ, η * ∑ i ∈ S, ‖c i‖ ^ 2 ≤ ‖∑ i ∈ S, c i • v i‖ ^ 2 := by
  classical
  set C : Set (ι → ℂ) := (Set.univ.pi fun i => if i ∈ S then closedBall 0 1 else {0}) ∩
    {c | ∑ i ∈ S, ‖c i‖ ^ 2 = 1}
  have hC : IsCompact C := by
    refine (isCompact_univ_pi fun i => ?_).inter_right ?_
    · split_ifs
      · exact isCompact_closedBall _ _
      · exact isCompact_singleton
    · exact isClosed_eq (continuous_finsetSum _ fun i _ => (continuous_apply i).norm.pow 2)
        continuous_const
  set F : (ι → ℂ) → ℝ := fun c => ‖∑ i ∈ S, c i • v i‖ ^ 2
  have hF : Continuous F :=
    (continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const).norm.pow 2
  have hpos : ∀ c ∈ C, 0 < F c := by
    intro c hc
    refine lt_of_le_of_ne (by positivity) (fun h0 => ?_)
    have h0' : ∑ i ∈ S, c i • v i = 0 := by
      have : ‖∑ i ∈ S, c i • v i‖ ^ 2 = 0 := h0.symm
      simpa using this
    have := h c h0'
    have h1 : ∑ i ∈ S, ‖c i‖ ^ 2 = 0 := Finset.sum_eq_zero fun i hi => by simp [this i hi]
    rw [hc.2] at h1
    exact one_ne_zero h1
  obtain ⟨η, hη, hηF⟩ : ∃ η > 0, ∀ c ∈ C, η ≤ F c := by
    by_cases hne : C.Nonempty
    · obtain ⟨c, hc, hmin⟩ := hC.exists_isMinOn hne hF.continuousOn
      exact ⟨F c, hpos c hc, fun q hq => hmin hq⟩
    · exact ⟨1, one_pos, fun c hc => absurd ⟨c, hc⟩ hne⟩
  refine ⟨η, hη, fun c => ?_⟩
  set T := ∑ i ∈ S, ‖c i‖ ^ 2
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => by positivity
  rcases hT0.eq_or_lt with hT | hT
  · rw [← hT, mul_zero]; positivity
  set s := Real.sqrt T
  have hs : 0 < s := Real.sqrt_pos.2 hT
  have hs2 : s ^ 2 = T := Real.sq_sqrt hT0
  set c' : ι → ℂ := fun i => if i ∈ S then c i / (s : ℂ) else 0
  have hsum : ∑ i ∈ S, c' i • v i = (s⁻¹ : ℂ) • ∑ i ∈ S, c i • v i := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i hi => by
      simp only [c', hi, ↓reduceIte, smul_smul, div_eq_inv_mul]
  have hmem : c' ∈ C := by
    refine ⟨fun i _ => ?_, ?_⟩
    · by_cases hi : i ∈ S
      · simp only [c', hi, ↓reduceIte, mem_closedBall_zero_iff, norm_div, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hs]
        rw [div_le_one hs]
        have h1 : ‖c i‖ ^ 2 ≤ T :=
          Finset.single_le_sum (f := fun i => ‖c i‖ ^ 2) (fun _ _ => by positivity) hi
        calc ‖c i‖ = Real.sqrt (‖c i‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ s := Real.sqrt_le_sqrt h1
      · simp [c', hi]
    · show ∑ i ∈ S, ‖c' i‖ ^ 2 = 1
      have h1 : ∀ i ∈ S, ‖c' i‖ ^ 2 = ‖c i‖ ^ 2 / s ^ 2 := fun i hi => by
        simp only [c', hi, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hs, div_pow]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_div, hs2, div_self hT.ne']
  have := hηF _ hmem
  simp only [F, hsum, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs,
    mul_pow, inv_pow, hs2] at this
  rw [← hs2] at this ⊢
  have hs2pos : 0 < s ^ 2 := by positivity
  rw [inv_mul_eq_div, le_div_iff₀ hs2pos] at this
  linarith

/-- Coefficient independence on `S` gives `LinearIndependent` of the subtype family. -/
theorem linearIndependent_subtype_of {ι : Type*} (S : Finset ι) (v : ι → H)
    (h : ∀ c : ι → ℂ, ∑ i ∈ S, c i • v i = 0 → ∀ i ∈ S, c i = 0) :
    LinearIndependent ℂ (fun i : S => v i) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  set c : ι → ℂ := fun j => if hj : j ∈ S then g ⟨j, hj⟩ else 0
  have hc : ∑ j ∈ S, c j • v j = 0 := by
    rw [← hg, ← Finset.sum_coe_sort S]
    exact Finset.sum_congr rfl fun j _ => by simp [c, j.2]
  have := h c hc i i.2
  simpa [c, i.2] using this

end Riesz

variable {d : ℕ}

/-- A Riesz bound persists, with a quarter of the constant, near a configuration. -/
theorem eventually_riesz {ι : Type*} (S : Finset ι) (f : L2 d) (Z₀ : ι → Phase d)
    {η : ℝ} (hη : 0 < η)
    (h : ∀ c : ι → ℂ, η * ∑ i ∈ S, ‖c i‖ ^ 2 ≤ ‖∑ i ∈ S, c i • tfShift (Z₀ i) f‖ ^ 2) :
    ∀ᶠ Z in 𝓝 Z₀, ∀ c : ι → ℂ,
      η / 4 * ∑ i ∈ S, ‖c i‖ ^ 2 ≤ ‖∑ i ∈ S, c i • tfShift (Z i) f‖ ^ 2 := by
  set τ : (ι → Phase d) → ℝ := fun Z => ∑ i ∈ S, ‖tfShift (Z i) f - tfShift (Z₀ i) f‖ ^ 2
  have hτ : Continuous τ := continuous_finsetSum _ fun i _ =>
    (((continuous_tfShift_apply f).comp (continuous_apply i)).sub continuous_const).norm.pow 2
  have hτ0 : τ Z₀ < η / 4 := by simp only [τ, sub_self, norm_zero]; simp; positivity
  filter_upwards [hτ.continuousAt.eventually_lt continuousAt_const hτ0] with Z hZ c
  set x := ∑ i ∈ S, c i • tfShift (Z i) f
  set x₀ := ∑ i ∈ S, c i • tfShift (Z₀ i) f
  set T := ∑ i ∈ S, ‖c i‖ ^ 2
  have hdiff : ‖x₀ - x‖ ^ 2 ≤ T * τ Z := by
    have h1 : ‖x₀ - x‖ ≤ ∑ i ∈ S, ‖c i‖ * ‖tfShift (Z i) f - tfShift (Z₀ i) f‖ := by
      rw [show x₀ - x = ∑ i ∈ S, (-c i) • (tfShift (Z i) f - tfShift (Z₀ i) f) by
        simp only [x₀, x, ← Finset.sum_sub_distrib, smul_sub, neg_smul, sub_neg_eq_add]
        exact Finset.sum_congr rfl fun i _ => by abel]
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
      rw [norm_smul, norm_neg]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq S (fun i => ‖c i‖)
      (fun i => ‖tfShift (Z i) f - tfShift (Z₀ i) f‖)
    have h0 : 0 ≤ ∑ i ∈ S, ‖c i‖ * ‖tfShift (Z i) f - tfShift (Z₀ i) f‖ :=
      Finset.sum_nonneg fun _ _ => by positivity
    calc ‖x₀ - x‖ ^ 2 ≤ (∑ i ∈ S, ‖c i‖ * ‖tfShift (Z i) f - tfShift (Z₀ i) f‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ T * τ Z := h2
  have htri : ‖x₀‖ ≤ ‖x‖ + ‖x₀ - x‖ := by
    calc ‖x₀‖ = ‖x + (x₀ - x)‖ := by rw [add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => by positivity
  have hx0 := h c
  have hn1 : 0 ≤ ‖x‖ := norm_nonneg _
  have hn2 : 0 ≤ ‖x₀ - x‖ := norm_nonneg _
  have hsq : ‖x₀‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖x₀ - x‖ ^ 2 := by
    nlinarith [sq_nonneg (‖x‖ - ‖x₀ - x‖), norm_nonneg x₀]
  have hτT : T * τ Z ≤ T * (η / 4) := mul_le_mul_of_nonneg_left hZ.le hT
  nlinarith

/-- At one configuration: a subset `S ⊆ A` whose shifts are independent, with `#A ≤ N_{d,f}(#S)`.
In the proof `S` is a maximal independent subset, so its shifts span those of `A` and the points of
`A` lie in `E(f, span)`; the conclusion records only independence and the counting bound. -/
theorem exists_spanning_subset {ι : Type*} (f : L2 d) (hf : f ≠ 0) (A : Finset ι)
    (Z : ι → Phase d) (hZ : Set.InjOn Z A) :
    ∃ S ⊆ A, (A.Nonempty → S.Nonempty) ∧
      (∀ c : ι → ℂ, ∑ i ∈ S, c i • tfShift (Z i) f = 0 → ∀ i ∈ S, c i = 0) ∧
      (A.card : ℕ∞) ≤ countingFn f S.card := by
  classical
  set v : ι → L2 d := fun i => tfShift (Z i) f
  set LI : Finset ι → Prop := fun S => ∀ c : ι → ℂ, ∑ i ∈ S, c i • v i = 0 → ∀ i ∈ S, c i = 0
  have hne : (A.powerset.filter LI).Nonempty := ⟨∅, Finset.mem_filter.2
    ⟨Finset.empty_mem_powerset A, fun c _ i hi => absurd hi (Finset.notMem_empty i)⟩⟩
  obtain ⟨S, hSmem, hSmax⟩ := Finset.exists_max_image (A.powerset.filter LI) Finset.card hne
  obtain ⟨hSA, hSLI⟩ := Finset.mem_filter.1 hSmem
  rw [Finset.mem_powerset] at hSA
  set W : Submodule ℂ (L2 d) := Submodule.span ℂ (Set.range (fun i : S => v i))
  -- every shift of `A` lies in the span of those of `S`
  have hspan : ∀ j ∈ A, v j ∈ W := by
    intro j hj
    by_contra hjW
    have hjS : j ∉ S := fun h => hjW (Submodule.subset_span ⟨⟨j, h⟩, rfl⟩)
    have hLI : LI (insert j S) := by
      intro c hc i hi
      rw [Finset.sum_insert hjS] at hc
      have hcj : c j = 0 := by
        by_contra hcj
        apply hjW
        have hsumW : ∑ i ∈ S, c i • v i ∈ W := Submodule.sum_mem _ fun i hi =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
        have hvj : v j = (c j)⁻¹ • (-(∑ i ∈ S, c i • v i)) := by
          rw [← eq_neg_iff_add_eq_zero.mpr hc, smul_smul, inv_mul_cancel₀ hcj, one_smul]
        rw [hvj]
        exact W.smul_mem _ (W.neg_mem hsumW)
      rw [hcj, zero_smul, zero_add] at hc
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact hcj
      · exact hSLI c hc i hi
    have := hSmax (insert j S) (Finset.mem_filter.2
      ⟨Finset.mem_powerset.2 (Finset.insert_subset hj hSA), hLI⟩)
    rw [Finset.card_insert_of_notMem hjS] at this
    omega
  refine ⟨S, hSA, fun ⟨j, hj⟩ => ?_, hSLI, ?_⟩
  · by_contra hS
    rw [Finset.not_nonempty_iff_eq_empty] at hS
    have h0 := hspan j hj
    have hW : W = ⊥ := by
      simp only [W, Submodule.span_eq_bot, Set.mem_range]
      rintro _ ⟨⟨i, hi⟩, rfl⟩
      rw [hS] at hi
      exact absurd hi (Finset.notMem_empty i)
    rw [hW, Submodule.mem_bot] at h0
    exact tfShift_ne_zero (Z j) hf h0
  · set Λ : Finset (Phase d) := A.image Z
    have hWΛ : gaborSpan f Λ = W := by
      apply le_antisymm
      · refine Submodule.span_le.2 ?_
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hz
        exact hspan j hj
      · refine Submodule.span_le.2 ?_
        rintro _ ⟨i, rfl⟩
        exact Submodule.subset_span ⟨Z i, Finset.mem_coe.2 (Finset.mem_image_of_mem Z (hSA i.2)),
          rfl⟩
    have hrank : Module.finrank ℂ (gaborSpan f Λ) = S.card := by
      rw [hWΛ, finrank_span_eq_card (linearIndependent_subtype_of S v hSLI), Fintype.card_coe]
    have hcard : A.card = Λ.card := (Finset.card_image_of_injOn hZ).symm
    calc (A.card : ℕ∞) = (Λ : Set (Phase d)).encard := by
          rw [hcard, Set.encard_coe_eq_coe_finsetCard]
      _ ≤ (exceptionalSet f (gaborSpan f Λ)).encard :=
          Set.encard_le_encard (coe_subset_exceptionalSet_gaborSpan f Λ)
      _ ≤ countingFn f S.card :=
          le_iSup₂ (f := fun Λ (_ : Module.finrank ℂ (gaborSpan f Λ) = S.card) =>
            (exceptionalSet f (gaborSpan f Λ)).encard) Λ hrank

/-- The bounded case, by compactness: a uniform `η` such that every separated configuration on `A`
inside `closedBall 0 R` has a nonempty subset `S ⊆ A` (when `A` is nonempty) with Riesz constant
`η` and `#A ≤ N_{d,f}(#S)`. `S` comes from `exists_spanning_subset` at a nearby configuration, so it
need not span at `Z` itself. -/
theorem exists_spanning_riesz_bounded {ι : Type*} (f : L2 d) (hf : f ≠ 0)
    (A : Finset ι) {δ : ℝ} (hδ : 0 < δ) (R : ℝ) :
    ∃ η > 0, ∀ Z : ι → Phase d, (∀ i ∈ A, ∀ j ∈ A, i ≠ j → δ ≤ dist (Z i) (Z j)) →
      (∀ i ∈ A, ‖Z i‖ ≤ R) → ∃ S ⊆ A, (A.Nonempty → S.Nonempty) ∧
        (∀ c : ι → ℂ, η * ∑ i ∈ S, ‖c i‖ ^ 2 ≤ ‖∑ i ∈ S, c i • tfShift (Z i) f‖ ^ 2) ∧
        (A.card : ℕ∞) ≤ countingFn f S.card := by
  classical
  set K : Set (ι → Phase d) := (Set.univ.pi fun i => if i ∈ A then closedBall 0 R else {0}) ∩
    {Z | ∀ i ∈ A, ∀ j ∈ A, i ≠ j → δ ≤ dist (Z i) (Z j)}
  have hK : IsCompact K := by
    refine (isCompact_univ_pi fun i => ?_).inter_right ?_
    · split_ifs
      · exact isCompact_closedBall _ _
      · exact isCompact_singleton
    · simp only [Set.ofPred_forall]
      refine isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun j =>
        isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
      exact isClosed_le continuous_const ((continuous_apply i).dist (continuous_apply j))
  have hloc : ∀ Z₀ ∈ K, ∃ S ⊆ A, (A.Nonempty → S.Nonempty) ∧
      (A.card : ℕ∞) ≤ countingFn f S.card ∧ ∃ η > 0, ∃ U ∈ 𝓝 Z₀, ∀ Z ∈ U, ∀ c : ι → ℂ,
        η * ∑ i ∈ S, ‖c i‖ ^ 2 ≤ ‖∑ i ∈ S, c i • tfShift (Z i) f‖ ^ 2 := by
    intro Z₀ hZ₀
    have hinj : Set.InjOn Z₀ A := by
      intro i hi j hj hij
      by_contra hne
      have := hZ₀.2 i hi j hj hne
      rw [hij, dist_self] at this
      linarith
    obtain ⟨S, hSA, hSne, hSLI, hScard⟩ := exists_spanning_subset f hf A Z₀ hinj
    obtain ⟨η, hη, hR⟩ := exists_riesz_of_li S (fun i => tfShift (Z₀ i) f) hSLI
    exact ⟨S, hSA, hSne, hScard, η / 4, by positivity, _, eventually_riesz S f Z₀ hη hR,
      fun Z hZ => hZ⟩
  choose! S hSA hSne hScard η hη U hU hRU using hloc
  obtain ⟨t, htK, hcover⟩ := hK.elim_nhds_subcover U hU
  obtain ⟨η₀, hη₀, hη₀t⟩ := exists_pos_forall_mem t
    (fun x η' => ∀ Z ∈ U x, ∀ c : ι → ℂ,
      η' * ∑ i ∈ S x, ‖c i‖ ^ 2 ≤ ‖∑ i ∈ S x, c i • tfShift (Z i) f‖ ^ 2)
    (fun x a b hab hP Z hZ c => (mul_le_mul_of_nonneg_right hab
      (Finset.sum_nonneg fun _ _ => by positivity)).trans (hP Z hZ c))
    (fun x hx => ⟨η x, hη x (htK x hx), hRU x (htK x hx)⟩)
  refine ⟨η₀, hη₀, fun Z hsep hR => ?_⟩
  set Z' : ι → Phase d := fun i => if i ∈ A then Z i else 0
  have hZ' : Z' ∈ K := by
    refine ⟨fun i _ => ?_, fun i hi j hj hij => ?_⟩
    · by_cases hi : i ∈ A
      · simp only [Z', hi, ↓reduceIte, mem_closedBall_zero_iff]; exact hR i hi
      · simp [Z', hi]
    · simp only [Z', hi, hj, ↓reduceIte]; exact hsep i hi j hj hij
  obtain ⟨x, hxt, hZx⟩ := Set.mem_iUnion₂.1 (hcover hZ')
  have hxK := htK x hxt
  refine ⟨S x, hSA x hxK, hSne x hxK, fun c => ?_, hScard x hxK⟩
  have := hη₀t x hxt Z' hZx c
  have heq : ∑ i ∈ S x, c i • tfShift (Z' i) f = ∑ i ∈ S x, c i • tfShift (Z i) f :=
    Finset.sum_congr rfl fun i hi => by simp [Z', hSA x hxK hi]
  rwa [heq] at this

/-- `N_{d,f}` is monotone on `m ≥ 1`. -/
theorem countingFn_mono (hd : 1 ≤ d) (f : L2 d) (hf : f ≠ 0) {a b : ℕ} (ha : 1 ≤ a)
    (hab : a ≤ b) : countingFn f a ≤ countingFn f b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
    exact ih.trans (le_self_add.trans ((HRT.countingFn_superadditive hd f hf).2 b (ha.trans hab)))

/-- `N_{d,f}(m)` is finite for `m ≥ 1` (Theorem 3.5 for `m ≥ 2`, `N_{d,f}(1) = 1`). -/
theorem countingFn_ne_top (hd : 1 ≤ d) (f : L2 d) (hf : f ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    countingFn f m ≠ ⊤ := by
  rcases Nat.lt_or_ge m 2 with h | h
  · obtain rfl : m = 1 := by omega
    rw [countingFn_one f hf]
    exact ENat.one_ne_top
  · refine ne_top_of_le_ne_top (ENat.natCast_ne_top (m ^ 2 - 1)) (iSup₂_le fun Λ hΛ => ?_)
    have := finiteDimensional_gaborSpan f Λ
    exact HRT.exceptionalSet_encard_le hd f hf (gaborSpan f Λ) h hΛ

/-- Uniform version over all separated configurations on `A` (route PR-12): a subset `S ⊆ A` with
a Riesz constant `η` and `#A ≤ N_{d,f}(#S)`. Strong induction on `A`: compactness after
translation when all points are within `n ρ` of one of them; otherwise a gap splits `A` into two
far groups, the Riesz bounds combine (`riesz_of_split`) and `N_{d,f}` is superadditive. -/
theorem exists_spanning_riesz (hd : 1 ≤ d) (f : L2 d) (hf : f ≠ 0) {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (A : Finset (Fin n)) :
    ∃ η > 0, ∀ Z : Fin n → Phase d, (∀ i ∈ A, ∀ j ∈ A, i ≠ j → δ ≤ dist (Z i) (Z j)) →
      ∃ S ⊆ A, (A.Nonempty → S.Nonempty) ∧
        (∀ c : Fin n → ℂ, η * ∑ i ∈ S, ‖c i‖ ^ 2 ≤ ‖∑ i ∈ S, c i • tfShift (Z i) f‖ ^ 2) ∧
        (A.card : ℕ∞) ≤ countingFn f S.card := by
  classical
  induction A using Finset.strongInduction with
  | H A ih =>
  rcases A.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · exact ⟨1, one_pos, fun Z _ => ⟨∅, Finset.empty_subset _, fun h => absurd h (by simp),
      fun c => by simp, by simp⟩⟩
  obtain ⟨η', hη', hB⟩ := exists_pos_forall_mem A.ssubsets
    (fun B η => ∀ Z : Fin n → Phase d, (∀ i ∈ B, ∀ j ∈ B, i ≠ j → δ ≤ dist (Z i) (Z j)) →
      ∃ S ⊆ B, (B.Nonempty → S.Nonempty) ∧
        (∀ c : Fin n → ℂ, η * ∑ i ∈ S, ‖c i‖ ^ 2 ≤ ‖∑ i ∈ S, c i • tfShift (Z i) f‖ ^ 2) ∧
        (B.card : ℕ∞) ≤ countingFn f S.card)
    (fun B a b hab hP Z hZ => by
      obtain ⟨S, h1, h2, h3, h4⟩ := hP Z hZ
      exact ⟨S, h1, h2, fun c => (mul_le_mul_of_nonneg_right hab
        (Finset.sum_nonneg fun _ _ => by positivity)).trans (h3 c), h4⟩)
    (fun B hB => ih B (Finset.mem_ssubsets.1 hB))
  have hn : 0 < n := Fin.pos i₀
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  set ε := η' / (2 * (n : ℝ))
  have hε : 0 < ε := by positivity
  obtain ⟨ρ, hρ, hdecay⟩ := exists_norm_inner_tfShift_le f hε
  obtain ⟨ηc, hηc, hbdd⟩ := exists_spanning_riesz_bounded f hf A hδ ((n : ℝ) * ρ)
  refine ⟨min ηc (η' / 2), lt_min hηc (by positivity), fun Z hsep => ?_⟩
  have hcard : ∀ B : Finset (Fin n), B.card ≤ n := fun B => by
    simpa using Finset.card_le_univ B
  by_cases hfar : ∃ i₁ ∈ A, (n : ℝ) * ρ < ‖Z i₁ - Z i₀‖
  · obtain ⟨i₁, hi₁, hfar⟩ := hfar
    set r : Fin n → ℝ := fun i => ‖Z i - Z i₀‖
    obtain ⟨t, ht0, ht1, hgap⟩ := exists_gap A r hi₀ hi₁ (by simp [r]) hρ (hcard A) hfar
    set A₁ := A.filter (fun i => r i ≤ t)
    set A₂ := A.filter (fun i => ¬ r i ≤ t)
    have hA₁ : A₁ ⊂ A := Finset.filter_ssubset.2 ⟨i₁, hi₁, by linarith⟩
    have hA₂ : A₂ ⊂ A := Finset.filter_ssubset.2 ⟨i₀, hi₀, by simp [r]; linarith⟩
    have hA₁ne : A₁.Nonempty := ⟨i₀, Finset.mem_filter.2 ⟨hi₀, by simp [r]; linarith⟩⟩
    have hA₂ne : A₂.Nonempty := ⟨i₁, Finset.mem_filter.2 ⟨hi₁, by linarith⟩⟩
    have hsub : ∀ B ⊆ A, ∀ i ∈ B, ∀ j ∈ B, i ≠ j → δ ≤ dist (Z i) (Z j) :=
      fun B hBA i hi j hj hij => hsep i (hBA hi) j (hBA hj) hij
    obtain ⟨S₁, hS₁A, hS₁ne, hS₁R, hS₁c⟩ :=
      hB A₁ (Finset.mem_ssubsets.2 hA₁) Z (hsub A₁ hA₁.subset)
    obtain ⟨S₂, hS₂A, hS₂ne, hS₂R, hS₂c⟩ :=
      hB A₂ (Finset.mem_ssubsets.2 hA₂) Z (hsub A₂ hA₂.subset)
    have hx : ∀ i ∈ S₁, ∀ j ∈ S₂,
        ‖inner ℂ (tfShift (Z i) f) (tfShift (Z j) f)‖ ≤ ε := by
      intro i hi j hj
      rw [norm_inner_tfShift_tfShift_eq]
      refine hdecay _ ?_
      have hri : r i ≤ t := (Finset.mem_filter.1 (hS₁A hi)).2
      have hrj : t + ρ < r j := by
        rcases hgap j (Finset.mem_filter.1 (hS₂A hj)).1 with h | h
        · exact absurd h (Finset.mem_filter.1 (hS₂A hj)).2
        · exact h
      have htri : r j ≤ ‖Z j - Z i‖ + r i := by
        simp only [r]
        calc ‖Z j - Z i₀‖ = ‖(Z j - Z i) + (Z i - Z i₀)‖ := by rw [sub_add_sub_cancel]
          _ ≤ _ := norm_add_le _ _
      linarith
    have hdisjA : Disjoint A₁ A₂ := Finset.disjoint_filter_filter_not _ _ _
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_of_subset_left hS₁A
      (Finset.disjoint_of_subset_right hS₂A hdisjA)
    refine ⟨S₁ ∪ S₂, Finset.union_subset (hS₁A.trans hA₁.subset) (hS₂A.trans hA₂.subset),
      fun _ => (hS₁ne hA₁ne).mono Finset.subset_union_left, fun c => ?_, ?_⟩
    · have key := riesz_of_split S₁ S₂ hdisj (fun i => tfShift (Z i) f) c n (hcard S₁)
        (hcard S₂) hε.le (hS₁R c) (hS₂R c) hx
      have hNε : (n : ℝ) * ε = η' / 2 := by simp only [ε]; field_simp
      rw [hNε, show η' - η' / 2 = η' / 2 by ring] at key
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _)
        (Finset.sum_nonneg fun _ _ => by positivity)).trans key
    · have h1 : 1 ≤ S₁.card := Finset.card_pos.2 (hS₁ne hA₁ne)
      have h2 : 1 ≤ S₂.card := Finset.card_pos.2 (hS₂ne hA₂ne)
      rw [Finset.card_union_of_disjoint hdisj]
      calc (A.card : ℕ∞) = (A₁.card : ℕ∞) + A₂.card := by
            rw [← Nat.cast_add, ← Finset.card_union_of_disjoint hdisjA,
              Finset.filter_union_filter_not_eq]
        _ ≤ countingFn f S₁.card + countingFn f S₂.card := add_le_add hS₁c hS₂c
        _ ≤ countingFn f (S₁.card + S₂.card) :=
            (HRT.countingFn_superadditive hd f hf).1 _ _ h1 h2
  · push Not at hfar
    have hsep' : ∀ i ∈ A, ∀ j ∈ A, i ≠ j →
        δ ≤ dist ((fun i => Z i - Z i₀) i) ((fun i => Z i - Z i₀) j) := by
      intro i hi j hj hij
      simp only [dist_sub_right]
      exact hsep i hi j hj hij
    obtain ⟨S, hSA, hSne, hSR, hSc⟩ := hbdd (fun i => Z i - Z i₀) hsep' hfar
    refine ⟨S, hSA, hSne, fun c => ?_, hSc⟩
    obtain ⟨c', hc', heq⟩ := exists_norm_sum_tfShift_sub S Z (Z i₀) f c
    have := hSR c'
    simp only [hc'] at this
    rw [heq]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (Finset.sum_nonneg fun _ _ => by positivity)).trans this

/-- `m + 1` points at mutual distance `≥ D` are not covered by `m` closed balls of radius `D/3`. -/
theorem card_lt_of_cover {k : ℕ} (Z : Fin (k + 1) → Phase d) {D : ℝ}
    (hD : ∀ i j, i ≠ j → D ≤ dist (Z i) (Z j)) (hD0 : 0 < D) (s : Finset (Phase d))
    (hcov : ∀ i, ∃ x ∈ s, Z i ∈ closedBall x (D / 3)) : k < s.card := by
  classical
  by_contra hs
  push Not at hs
  choose g hgs hg using hcov
  obtain ⟨i, -, j, -, hij, hgij⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.univ) (t := s) (by simpa using Nat.lt_succ_of_le hs) (fun i _ => hgs i)
  have h1 := hg i
  have h2 := hg j
  rw [mem_closedBall] at h1 h2
  rw [hgij] at h1
  have := (dist_triangle_right (Z i) (Z j) (g j)).trans (add_le_add h1 h2)
  have := hD i j hij
  linarith

/-- Proposition 4.8 (`prop:counting-covering`). `K = N_{d,f}(m)` is finite
(`countingFn_ne_top`) and positive (`N_{d,f}(m) ≥ m`). Covering: a `δ`-separated set of `K + 1`
points of `E_ε(f,V)` would have a subset `S` with Riesz constant `η` and `K + 1 ≤ N_{d,f}(#S)`
(`exists_spanning_riesz`); points of `V` within `2ε` of its shifts are then independent, so
`#S ≤ dim V ≤ m` and `K + 1 ≤ N_{d,f}(m) = K`; a maximal separated subset gives the cover.
Least: if `K' < K`, some `Λ` has `#E(f, span G(f,Λ)) > K'`, and `K' + 1` of those points cannot be
covered by `K'` balls of a third of their minimal distance (L1100-L1102). -/
theorem countingFn_eq_least_cover (hd : 1 ≤ d) (f : L2 d) (hf : ‖f‖ = 1) {m : ℕ} (hm : 1 ≤ m) :
    ∃ K : ℕ, countingFn f m = K ∧
      IsLeast {K' : ℕ | 0 < K' ∧ ∀ δ : ℝ, 0 < δ → ∃ ε > 0, ∀ V : Submodule ℂ (L2 d),
        FiniteDimensional ℂ V → Module.finrank ℂ V ≤ m → ∃ s : Finset (Phase d), s.card ≤ K' ∧
          effExceptionalSet f V ε ⊆ ⋃ x ∈ s, closedBall x δ} K := by
  classical
  have hf0 : f ≠ 0 := fun h => by simp [h] at hf
  set K := (countingFn f m).toNat
  have hK : countingFn f m = K := (ENat.natCast_toNat (countingFn_ne_top hd f hf0 hm)).symm
  refine ⟨K, hK, ⟨?_, ?_⟩, ?_⟩
  · -- `0 < K`
    have := natCast_le_countingFn hd f hf0 m hm
    rw [hK] at this
    have : m ≤ K := by exact_mod_cast this
    omega
  · -- the covering property with `K` balls
    intro δ hδ
    obtain ⟨η, hη, hR⟩ := exists_spanning_riesz hd f hf0 hδ (Finset.univ : Finset (Fin (K + 1)))
    have hK1 : (0 : ℝ) < K + 1 := by positivity
    set ε := Real.sqrt (η / (8 * (K + 1)))
    have hε : 0 < ε := Real.sqrt_pos.2 (by positivity)
    have hε2 : 4 * (K + 1) * ε ^ 2 = η / 2 := by
      simp only [ε]; rw [Real.sq_sqrt (by positivity)]; field_simp; ring
    refine ⟨ε, hε, fun V hV hdim => ?_⟩
    have hsep_card : ∀ t : Finset (Phase d), (t : Set (Phase d)) ⊆ effExceptionalSet f V ε →
        (t : Set (Phase d)).Pairwise (fun x y => δ ≤ dist x y) → t.card ≤ K := by
      intro t ht hsep
      by_contra hcard
      obtain ⟨Z, hZinj, hZt⟩ := exists_injective_fin_of_le_card t (n := K + 1) (by omega)
      have hZsep : ∀ i ∈ (Finset.univ : Finset (Fin (K + 1))), ∀ j ∈ Finset.univ, i ≠ j →
          δ ≤ dist (Z i) (Z j) := fun i _ j _ hij => hsep (hZt i) (hZt j) (hZinj.ne hij)
      obtain ⟨S, -, hSne, hSR, hSc⟩ := hR Z hZsep
      have hS1 : 1 ≤ S.card := Finset.card_pos.2 (hSne Finset.univ_nonempty)
      -- nearby points of `V`
      have hp : ∀ i, ∃ p ∈ V, dist (tfShift (Z i) f) p < 2 * ε := by
        intro i
        have h1 : infDist (tfShift (Z i) f) (V : Set (L2 d)) < 2 * ε :=
          lt_of_le_of_lt (ht (hZt i)) (by linarith)
        obtain ⟨p, hpV, hp⟩ := (infDist_lt_iff ⟨0, V.zero_mem⟩).1 h1
        exact ⟨p, hpV, hp⟩
      choose p hpV hpd using hp
      set v' : Fin (K + 1) → V := fun i => ⟨p i, hpV i⟩
      have hLI : ∀ c : Fin (K + 1) → ℂ, ∑ i ∈ S, c i • v' i = 0 → ∀ i ∈ S, c i = 0 := by
        intro c hc
        have hc' : ∑ i ∈ S, c i • p i = 0 := by
          have := congrArg Subtype.val hc
          simpa [v'] using this
        have hdiff : ∑ i ∈ S, c i • tfShift (Z i) f =
            ∑ i ∈ S, c i • (tfShift (Z i) f - p i) := by
          simp only [smul_sub, Finset.sum_sub_distrib, hc', sub_zero]
        have hnorm : ‖∑ i ∈ S, c i • tfShift (Z i) f‖ ≤ ∑ i ∈ S, ‖c i‖ * (2 * ε) := by
          rw [hdiff]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact (hpd i).le)
            (norm_nonneg _)
        have hCS : (∑ i ∈ S, ‖c i‖) ^ 2 ≤ S.card * ∑ i ∈ S, ‖c i‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq
        have hSK : (S.card : ℝ) ≤ K + 1 := by
          have := Finset.card_le_univ S
          simp only [Fintype.card_fin] at this
          exact_mod_cast this
        set T := ∑ i ∈ S, ‖c i‖ ^ 2
        have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => by positivity
        have h1 := hSR c
        have h2 : ‖∑ i ∈ S, c i • tfShift (Z i) f‖ ^ 2 ≤ (∑ i ∈ S, ‖c i‖) ^ 2 * (4 * ε ^ 2) := by
          rw [← Finset.sum_mul] at hnorm
          calc _ ≤ ((∑ i ∈ S, ‖c i‖) * (2 * ε)) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hnorm 2
            _ = _ := by ring
        have h3 : (∑ i ∈ S, ‖c i‖) ^ 2 * (4 * ε ^ 2) ≤ (K + 1) * T * (4 * ε ^ 2) := by
          have : (∑ i ∈ S, ‖c i‖) ^ 2 ≤ (K + 1) * T :=
            hCS.trans (mul_le_mul_of_nonneg_right hSK hT)
          exact mul_le_mul_of_nonneg_right this (by positivity)
        have hT0 : T = 0 := by
          have h5 := h1.trans (h2.trans h3)
          rw [show ((K : ℝ) + 1) * T * (4 * ε ^ 2) = 4 * (K + 1) * ε ^ 2 * T by ring, hε2] at h5
          have h6 : T ≤ 0 :=
            le_of_mul_le_mul_left (by linarith : η / 2 * T ≤ η / 2 * 0) (by positivity)
          exact le_antisymm h6 hT
        intro i hi
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 hT0 i hi
        simpa using this
      have hSV : S.card ≤ m := by
        have := (linearIndependent_subtype_of S v' hLI).fintype_card_le_finrank
        rw [Fintype.card_coe] at this
        exact this.trans hdim
      rw [Finset.card_univ, Fintype.card_fin] at hSc
      have := hSc.trans (countingFn_mono hd f hf0 hS1 hSV)
      rw [hK] at this
      have : K + 1 ≤ K := by exact_mod_cast this
      omega
    obtain ⟨s, hs, -, hcov⟩ :=
      exists_finset_cover_of_separated_card_le (effExceptionalSet f V ε) hδ.le K hsep_card
    exact ⟨s, hs, hcov⟩
  · -- `K` is the least such number
    rintro K' ⟨-, hK'⟩
    by_contra hlt
    push Not at hlt
    have h1 : (K' : ℕ∞) < countingFn f m := by rw [hK]; exact_mod_cast hlt
    obtain ⟨Λ, hΛ⟩ := lt_iSup_iff.1 h1
    obtain ⟨hΛm, hΛE⟩ := lt_iSup_iff.1 hΛ
    obtain ⟨t, htE, htcard⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hΛE)
    have htfin : t.Finite := Set.finite_of_encard_eq_coe htcard
    have htcard' : htfin.toFinset.card = K' + 1 := by
      have : (htfin.toFinset.card : ℕ∞) = K' + 1 := by
        rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset, htcard]
      exact_mod_cast this
    obtain ⟨Z, hZinj, hZt⟩ := exists_injective_fin_of_le_card htfin.toFinset (n := K' + 1)
      htcard'.ge
    obtain ⟨D, hD0, hD⟩ := exists_pos_le_dist Z hZinj
    obtain ⟨ε, hε, hcov⟩ := hK' (D / 3) (by positivity)
    have hfin := finiteDimensional_gaborSpan f Λ
    obtain ⟨s, hs, hsub⟩ := hcov (gaborSpan f Λ) hfin hΛm.le
    have hmem : ∀ i, ∃ x ∈ s, Z i ∈ closedBall x (D / 3) := by
      intro i
      have hZE : tfShift (Z i) f ∈ (gaborSpan f Λ : Set (L2 d)) :=
        htE (htfin.mem_toFinset.1 (hZt i))
      have hi : Z i ∈ effExceptionalSet f (gaborSpan f Λ) ε := by
        show infDist (tfShift (Z i) f) (gaborSpan f Λ : Set (L2 d)) ≤ ε
        rw [infDist_zero_of_mem hZE]
        exact hε.le
      simpa using hsub hi
    have := card_lt_of_cover Z hD hD0 s hmem
    omega

end HRT.Provider

end

end
