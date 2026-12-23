module

public import Mathlib
public import HRTLean.Provider.EssCounting

/-!
# The twelve-point and the four-point configurations with `ϑ = 2^{1/3}`
-/

public section

noncomputable section

open MeasureTheory Filter Topology

namespace HRT

/-! ### Arithmetic of `2^{1/3}` -/

theorem cbrt_two_pow : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

theorem irrational_of_cube_eq_two {x : ℝ} (hx : x ^ 3 = 2) : Irrational x := by
  refine irrational_nrt_of_notint_nrt 3 2 (by exact_mod_cast hx) ?_ (by norm_num)
  rintro ⟨y, rfl⟩
  have h : y ^ 3 = 2 := by exact_mod_cast hx
  rcases le_or_gt y 1 with h1 | h1
  · nlinarith [sq_nonneg y, sq_nonneg (y - 1), sq_nonneg (y + 1)]
  · nlinarith [sq_nonneg y, sq_nonneg (y - 1), sq_nonneg (y + 1)]

/-- `1, ϑ, ϑ²` are linearly independent over `ℚ` if `ϑ³ = 2`. -/
theorem rat_combination_cube_root {x : ℝ} (hx : x ^ 3 = 2) {a b c : ℚ}
    (h : (a : ℝ) + b * x + c * x ^ 2 = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have hirr := irrational_of_cube_eq_two hx
  have hlin : ∀ p q : ℚ, (p : ℝ) + q * x = 0 → p = 0 ∧ q = 0 := by
    intro p q hpq
    have hq : q = 0 := by
      by_contra hq
      refine hirr ⟨-p / q, ?_⟩
      have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
      push_cast
      field_simp
      linarith
    refine ⟨?_, hq⟩
    rw [hq, Rat.cast_zero, zero_mul, add_zero] at hpq
    exact_mod_cast hpq
  -- multiply by `x` and eliminate `x ^ 2`
  have h2 : (2 : ℝ) * c + a * x + b * x ^ 2 = 0 := by linear_combination x * h - c * hx
  obtain ⟨h3, h4⟩ := hlin (a * b - 2 * c ^ 2) (b ^ 2 - a * c) (by
    push_cast
    linear_combination (b : ℝ) * h - c * h2)
  have h5 : b ^ 3 = 2 * c ^ 3 := by linear_combination b * h4 + c * h3
  have hc : c = 0 := by
    by_contra hc
    have h6 : ((b / c : ℚ) : ℝ) ^ 3 = 2 := by
      have : (b / c) ^ 3 = 2 := by
        rw [div_pow, h5]
        field_simp
      exact_mod_cast this
    exact irrational_of_cube_eq_two h6 ⟨b / c, rfl⟩
  have hb : b = 0 := by
    rw [hc] at h5
    simpa using h5
  rw [hb, hc] at h
  exact ⟨by simpa using h, hb, hc⟩

/-! ### Coordinates in `ℝ²` -/

theorem phasePt_fst (x y : ℝ) : (WithLp.ofLp (phasePt x y)).1 0 = x := by simp [phasePt]

theorem phasePt_snd (x y : ℝ) : (WithLp.ofLp (phasePt x y)).2 0 = y := by simp [phasePt]

theorem phase_ext {z w : Phase 1} (h1 : (WithLp.ofLp z).1 0 = (WithLp.ofLp w).1 0)
    (h2 : (WithLp.ofLp z).2 0 = (WithLp.ofLp w).2 0) : z = w := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · ext i
    rw [Subsingleton.elim i 0]
    exact h1
  · ext i
    rw [Subsingleton.elim i 0]
    exact h2

theorem phasePt_add (x y x' y' : ℝ) :
    phasePt x y + phasePt x' y' = phasePt (x + x') (y + y') := by
  apply phase_ext <;> simp [phasePt]

theorem sympForm_coord (z w : Phase 1) : sympForm z w =
    (WithLp.ofLp z).1 0 * (WithLp.ofLp w).2 0 - (WithLp.ofLp z).2 0 * (WithLp.ofLp w).1 0 := by
  simp [sympForm, PiLp.inner_apply, mul_comm]

/-- The linear functional `(x, y) ↦ α x + β y` on `ℝ²`. -/
def coordFun (α β : ℝ) : Phase 1 →ₗ[ℝ] ℝ where
  toFun z := α * (WithLp.ofLp z).1 0 + β * (WithLp.ofLp z).2 0
  map_add' z w := by simp; ring
  map_smul' r z := by simp; ring

theorem coordFun_phasePt (α β x y : ℝ) : coordFun α β (phasePt x y) = α * x + β * y := by
  simp [coordFun, phasePt]

/-- A point of `S` at which a linear functional has a strict maximum over `S` is a vertex of the
convex hull of `S`. -/
theorem mem_extremePoints_convexHull_of_lt {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}
    {x : E} (hx : x ∈ S) (φ : E →ₗ[ℝ] ℝ) (h : ∀ y ∈ S, y ≠ x → φ y < φ x) :
    x ∈ (convexHull ℝ S).extremePoints ℝ := by
  have hconv : Convex ℝ {y | y = x ∨ φ y < φ x} := by
    rw [convex_iff_forall_pos]
    rintro y hy z hz a b ha hb hab
    have key : ∀ u, (u = x ∨ φ u < φ x) → φ u ≤ φ x := by
      rintro u (rfl | hu)
      · exact le_rfl
      · exact hu.le
    have h1 : φ (a • y + b • z) = a * φ y + b * φ z := by simp
    have h2 : φ x = a * φ x + b * φ x := by rw [← add_mul, hab, one_mul]
    rcases hy with rfl | hy
    · rcases hz with rfl | hz
      · exact Or.inl (Convex.combo_self hab _)
      · right
        rw [h1]
        nlinarith
    · right
      have := key z hz
      rw [h1]
      nlinarith
  have hsub : convexHull ℝ S ⊆ {y | y = x ∨ φ y < φ x} := by
    refine convexHull_min (fun y hy => ?_) hconv
    by_cases hyx : y = x
    · exact Or.inl hyx
    · exact Or.inr (h y hy hyx)
  refine mem_extremePoints.2 ⟨subset_convexHull ℝ S hx, fun y hy z hz hyz => ?_⟩
  obtain ⟨a, b, ha, hb, hab, hxy⟩ := hyz
  have h1 : φ x = a * φ y + b * φ z := by rw [← hxy]; simp
  have h2 : φ x = a * φ x + b * φ x := by rw [← add_mul, hab, one_mul]
  rcases hsub hy with rfl | hy'
  · rcases hsub hz with rfl | hz'
    · exact ⟨rfl, rfl⟩
    · nlinarith
  · have h3 : φ z ≤ φ x := by
      rcases hsub hz with rfl | hz'
      · exact le_rfl
      · exact hz'.le
    nlinarith

/-! ### The twelve-point configuration -/

section Twelve

variable (x : ℝ)

/-- The point `ζ + (m, n/2)` with `ζ = (ϑ - 1, (ϑ² - 1)/2)`. -/
def zetaPt (p : ℤ × ℤ) : Phase 1 := phasePt (x - 1 + p.1) ((x ^ 2 - 1) / 2 + p.2 / 2)

theorem coordFun_zetaPt (α β : ℝ) (p : ℤ × ℤ) : coordFun α β (zetaPt x p) =
    coordFun α β (zetaPt x 0) + (α * p.1 + β * p.2 / 2) := by
  simp only [zetaPt, coordFun_phasePt, Prod.fst_zero, Prod.snd_zero, Int.cast_zero]
  ring

/-- If an index `p ∈ I` strictly maximizes an integral linear functional over `I`, then `ζ + p` is a
vertex. -/
theorem zetaPt_mem_extremePoints {I : Finset (ℤ × ℤ)} {p : ℤ × ℤ} (hp : p ∈ I) (α β : ℤ)
    (h : ∀ q ∈ I, q ≠ p → α * q.1 + β * q.2 < α * p.1 + β * p.2) :
    zetaPt x p ∈ (convexHull ℝ (zetaPt x '' (I : Set (ℤ × ℤ)))).extremePoints ℝ := by
  refine mem_extremePoints_convexHull_of_lt ⟨p, hp, rfl⟩ (coordFun α (2 * β)) ?_
  rintro _ ⟨q, hq, rfl⟩ hne
  have hqp : q ≠ p := fun h => hne (by rw [h])
  have h1 := h q hq hqp
  have h2 : (α * q.1 + β * q.2 : ℝ) < α * p.1 + β * p.2 := by exact_mod_cast h1
  rw [coordFun_zetaPt, coordFun_zetaPt x _ _ p]
  linarith

end Twelve

/-- The arithmetic of the twelve-point configuration: `ω(ζ + λ, w) ∈ ℤ` for the four vertices forces
`w = 0`. -/
theorem eq_zero_of_vertices_integral {x : ℝ} (hx : x ^ 3 = 2) {w : Phase 1}
    (h : ∀ p ∈ ({(0, -4), (0, 1), (-1, 2), (-1, -3)} : Finset (ℤ × ℤ)),
      ∃ n : ℤ, sympForm (0 - zetaPt x p) w = n) : w = 0 := by
  obtain ⟨n₁, h₁⟩ := h (0, -4) (by simp)
  obtain ⟨n₂, h₂⟩ := h (0, 1) (by simp)
  obtain ⟨n₃, h₃⟩ := h (-1, 2) (by simp)
  have hform : ∀ p : ℤ × ℤ, sympForm (0 - zetaPt x p) w =
      -((x - 1 + p.1) * (WithLp.ofLp w).2 0 -
        ((x ^ 2 - 1) / 2 + p.2 / 2) * (WithLp.ofLp w).1 0) := by
    intro p
    rw [sympForm_sub_left, sympForm_coord (zetaPt x p), zetaPt, phasePt_fst, phasePt_snd]
    simp [sympForm]
  rw [hform] at h₁ h₂ h₃
  push_cast at h₁ h₂ h₃
  have hw₁ : (WithLp.ofLp w).1 0 = ((2 * (n₂ - n₁) / 5 : ℚ) : ℝ) := by
    push_cast
    linear_combination (2 / 5 : ℝ) * h₂ - (2 / 5 : ℝ) * h₁
  have hw₂ : (WithLp.ofLp w).2 0 = ((n₃ - n₂ - (n₂ - n₁) / 5 : ℚ) : ℝ) := by
    push_cast
    push_cast at hw₁
    linear_combination h₃ - h₂ - (1 / 2 : ℝ) * hw₁
  set a : ℚ := 2 * (n₂ - n₁) / 5
  set b : ℚ := n₃ - n₂ - (n₂ - n₁) / 5
  rw [hw₁, hw₂] at h₂
  obtain ⟨-, hb, ha⟩ := rat_combination_cube_root hx (a := b - n₂) (b := -b) (c := a / 2) (by
    push_cast
    linear_combination h₂)
  apply phase_ext
  · rw [hw₁, show a = 0 by linarith]
    simp
  · rw [hw₂, show b = 0 by linarith]
    simp

namespace Provider

/-- The application of Proposition 3.10 to the twelve-point configuration, for every index set `I`
between the four vertices and the lattice points of their convex hull. -/
theorem essExceptionalSet_twelvePoint_of_subset (f : L2 1) (hf : f ≠ 0) (I : Finset (ℤ × ℤ))
    (hI : {(0, -4), (0, 1), (-1, 2), (-1, -3)} ⊆ I)
    (hI' : I ⊆ {0} ×ˢ Finset.Icc (-4) 1 ∪ {-1} ×ˢ Finset.Icc (-3) 2)
    (Λ : Finset (Phase 1))
    (hΛ : (Λ : Set (Phase 1)) = zetaPt ((2 : ℝ) ^ (1 / 3 : ℝ)) '' (I : Set (ℤ × ℤ)))
    (h0 : 0 ∈ essExceptionalSet f Λ) :
    essExceptionalSet f Λ = {0} := by
  set x : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)
  have hx : x ^ 3 = 2 := cbrt_two_pow
  have hpair : ∀ s t : ℝ, s • phasePt 1 0 + t • phasePt 0 (1 / 2) = 0 → s = 0 ∧ t = 0 := by
    intro s t hst
    have h1 := congrArg (coordFun 1 0) hst
    have h2 := congrArg (coordFun 0 1) hst
    simp only [map_add, map_smul, coordFun_phasePt, smul_eq_mul, map_zero] at h1 h2
    constructor <;> linarith
  have := discreteTopology_span_pair hpair
  refine essExceptionalSet_eq_singleton f hf
    (Submodule.span ℤ {phasePt 1 0, phasePt 0 (1 / 2)}) (zetaPt x 0) Λ ?_ 0 h0 ?_
  · intro l hl
    have hl' : l ∈ (Λ : Set (Phase 1)) := hl
    rw [hΛ] at hl'
    obtain ⟨p, -, rfl⟩ := hl'
    have h1 : zetaPt x p - zetaPt x 0 = p.1 • phasePt 1 0 + p.2 • phasePt 0 (1 / 2) := by
      apply phase_ext
      · simp [zetaPt, phasePt]
      · simp [zetaPt, phasePt]
        ring
    rw [h1]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · intro w hw
    refine eq_zero_of_vertices_integral hx fun p hp => hw _ ?_
    rw [hΛ]
    have hbox : ∀ q ∈ I, (q.1 = 0 ∧ -4 ≤ q.2 ∧ q.2 ≤ 1) ∨ (q.1 = -1 ∧ -3 ≤ q.2 ∧ q.2 ≤ 2) := by
      intro q hq
      have := hI' hq
      simp only [Finset.mem_union, Finset.mem_product, Finset.mem_singleton, Finset.mem_Icc] at this
      exact this
    have hpI := hI hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · refine zetaPt_mem_extremePoints x hpI 0 (-1) fun q hq hne => ?_
      have := hbox q hq
      have hne' : ¬ (q.1 = 0 ∧ q.2 = -4) := fun h => hne (Prod.ext h.1 h.2)
      simp only
      omega
    · refine zetaPt_mem_extremePoints x hpI 2 1 fun q hq hne => ?_
      have := hbox q hq
      have hne' : ¬ (q.1 = 0 ∧ q.2 = 1) := fun h => hne (Prod.ext h.1 h.2)
      simp only
      omega
    · refine zetaPt_mem_extremePoints x hpI 0 1 fun q hq hne => ?_
      have := hbox q hq
      have hne' : ¬ (q.1 = -1 ∧ q.2 = 2) := fun h => hne (Prod.ext h.1 h.2)
      simp only
      omega
    · refine zetaPt_mem_extremePoints x hpI (-2) (-1) fun q hq hne => ?_
      have := hbox q hq
      have hne' : ¬ (q.1 = -1 ∧ q.2 = -3) := fun h => hne (Prod.ext h.1 h.2)
      simp only
      omega

/-- The application of Proposition 3.10 to the twelve-point configuration of [13]. -/
theorem essExceptionalSet_twelvePoint (f : L2 1) (hf : f ≠ 0) (Λ : Finset (Phase 1))
    (hΛ : (Λ : Set (Phase 1)) = (fun p : ℤ × ℤ =>
      phasePt ((2 : ℝ) ^ (1 / 3 : ℝ) - 1 + p.1)
        ((((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 2 - 1) / 2 + p.2 / 2)) ''
        {(0, -4), (0, -2), (0, -1), (0, 0), (0, 1),
          (-1, -3), (-1, -2), (-1, -1), (-1, 0), (-1, 1), (-1, 2)})
    (h0 : 0 ∈ essExceptionalSet f Λ) :
    essExceptionalSet f Λ = {0} := by
  refine essExceptionalSet_twelvePoint_of_subset f hf
    {(0, -4), (0, -2), (0, -1), (0, 0), (0, 1),
      (-1, -3), (-1, -2), (-1, -1), (-1, 0), (-1, 1), (-1, 2)} (by decide) (by decide) Λ ?_ h0
  rw [hΛ]
  simp only [Finset.coe_insert, Finset.coe_singleton]
  rfl

/-- Example 6.2, relative to `0 ∈ E(g,V)`. -/
theorem exceptionalSet_fourPoint (g : L2 1) (hg : g ≠ 0) (p₁ p₂ p₃ : Phase 1)
    (hp₁ : p₁ = phasePt ((2 : ℝ) ^ (1 / 3 : ℝ) - 1) ((((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 2 - 1) / 2))
    (hp₂ : p₂ = p₁ + phasePt 1 0) (hp₃ : p₃ = p₁ + phasePt 0 (1 / 2)) (Λ : Finset (Phase 1))
    (hΛ : (Λ : Set (Phase 1)) = {p₁, p₂, p₃}) (h0 : 0 ∈ exceptionalSet g (gaborSpan g Λ)) :
    Module.finrank ℂ (gaborSpan g Λ) = 3 ∧ exceptionalSet g (gaborSpan g Λ) = {0, p₁, p₂, p₃} ∧
      essExceptionalSet g Λ = {0} ∧ countingFn g 3 = 4 := by
  classical
  have hx : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 2 := cbrt_two_pow
  set x : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)
  have hirr := irrational_of_cube_eq_two hx
  have hx0 : x ≠ 0 := by
    intro h
    rw [h] at hx
    norm_num at hx
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.2 hirr.ne_one
  have h1 : (WithLp.ofLp p₁).1 0 = x - 1 := by rw [hp₁, phasePt_fst]
  have h2 : (WithLp.ofLp p₂).1 0 = x := by
    rw [hp₂, hp₁, phasePt_add, phasePt_fst]
    ring
  have h3 : (WithLp.ofLp p₃).1 0 = x - 1 := by rw [hp₃, hp₁, phasePt_add, phasePt_fst, add_zero]
  have h12 : p₁ ≠ p₂ := by
    intro h
    rw [h, h2] at h1
    linarith
  have h23 : p₂ ≠ p₃ := by
    intro h
    rw [h, h3] at h2
    linarith
  have h13 : p₁ ≠ p₃ := by
    intro h
    have h4 := congrArg (fun z : Phase 1 => (WithLp.ofLp z).2 0) h
    simp only [hp₃, hp₁, phasePt_add, phasePt_snd] at h4
    linarith
  have hz : ∀ p : Phase 1, (WithLp.ofLp p).1 0 ≠ 0 → (0 : Phase 1) ≠ p := by
    rintro p hp rfl
    exact hp (by simp)
  have hΛ' : Λ = {p₁, p₂, p₃} := by
    apply Finset.coe_injective
    rw [hΛ]
    simp
  have hcard : Λ.card = 3 := Finset.card_eq_three.2 ⟨p₁, p₂, p₃, h12, h13, h23, hΛ'⟩
  have h0Λ : (0 : Phase 1) ∉ Λ := by
    rw [hΛ']
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hz _ (h1 ▸ hx1), hz _ (h2 ▸ hx0), hz _ (h3 ▸ hx1)⟩
  have hdep : ¬ LinearIndepOn ℂ (fun z => tfShift z g)
      ((insert 0 Λ : Finset (Phase 1)) : Set (Phase 1)) := by
    rw [Finset.coe_insert]
    exact fun h => ((linearIndepOn_insert (by simpa using h0Λ)).1 h).2 h0
  have hcard' : (insert (0 : Phase 1) Λ).card = 4 := by
    rw [Finset.card_insert_of_notMem h0Λ, hcard]
  have hE : exceptionalSet g (gaborSpan g Λ) = insert 0 (Λ : Set (Phase 1)) := by
    rw [exceptionalSet_of_four_dependent g hg _ hcard' hdep Λ (Finset.subset_insert _ _) hcard,
      Finset.coe_insert]
  refine ⟨?_, by rw [hE, hΛ], ?_, (countingFn_three g hg).1 ⟨_, hcard', hdep⟩⟩
  · rw [← hcard, ← linearIndepOn_iff_finrank_gaborSpan]
    exact linearIndepOn_tfShift_of_card_le_three g hg Λ hcard.le
  · rw [← (exceptionalSet_diff_of_card_eq_three g hg Λ hcard).2, hE]
    ext z
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Finset.mem_coe, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | hz, hz'⟩
      · rfl
      · exact absurd hz hz'
    · rintro rfl
      exact ⟨Or.inl rfl, h0Λ⟩

end Provider

end HRT

end

end
