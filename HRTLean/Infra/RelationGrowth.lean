module

public import Mathlib.Algebra.Group.UniqueProds.VectorSpace
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Growth of iterated sumsets and linear relations

Elementary replacement for the results of Linnell used in Section 3 of the paper: relation vectors
of a twisted convolution equation are linearly independent, iterated sumsets grow polynomially, and
a square-summable solution of a twisted convolution equation vanishes.
-/

public section

open Finset
open scoped Pointwise

namespace HRT

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Relation vectors are independent: if `∑_{μ ∈ T, s ∈ S, μ + s = v} c μ q μ s = 0` for every `v`,
where all `q μ s ≠ 0` and `S` is nonempty, then `c` vanishes on `T`. -/
theorem relation_injective [UniqueSums G] {T S : Finset G} (hS : S.Nonempty) {q : G → G → ℂ}
    (hq : ∀ μ ∈ T, ∀ s ∈ S, q μ s ≠ 0) {c : G → ℂ}
    (h : ∀ v ∈ T + S, ∑ μ ∈ T, ∑ s ∈ S, (if μ + s = v then c μ * q μ s else 0) = 0) :
    ∀ μ ∈ T, c μ = 0 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨μ₁, hμ₁, hc₁⟩ := hcon
  have hT' : (T.filter fun μ => c μ ≠ 0).Nonempty := ⟨μ₁, by simp [hμ₁, hc₁]⟩
  obtain ⟨t₀, ht₀, s₀, hs₀, hu⟩ := UniqueSums.uniqueAdd_of_nonempty hT' hS
  rw [Finset.mem_filter] at ht₀
  have h0 := h (t₀ + s₀) (Finset.add_mem_add ht₀.1 hs₀)
  rw [Finset.sum_eq_single_of_mem t₀ ht₀.1, Finset.sum_eq_single_of_mem s₀ hs₀] at h0
  · simp only [↓reduceIte] at h0
    exact mul_ne_zero ht₀.2 (hq _ ht₀.1 _ hs₀) h0
  · intro s _ hs
    rw [ite_eq_right]
    simpa using hs
  · intro μ hμ hne
    refine Finset.sum_eq_zero fun s hs => ?_
    split_ifs with heq
    · by_cases hcμ : c μ = 0
      · simp [hcμ]
      · exact absurd (hu (Finset.mem_filter.2 ⟨hμ, hcμ⟩) hs heq).1 hne
    · rfl

/-- If `Φ` is a family of vectors indexed by `T + S` satisfying the relations
`∑_{s ∈ S} q μ s • Φ (μ + s) = 0`, `μ ∈ T`, then its span has dimension at most `#(T+S) - #T`. -/
theorem finrank_span_add_card_le [UniqueSums G] {E : Type*} [AddCommGroup E] [Module ℂ E]
    {T S : Finset G} (hS : S.Nonempty) {q : G → G → ℂ} (hq : ∀ μ ∈ T, ∀ s ∈ S, q μ s ≠ 0)
    {Φ : G → E} (h : ∀ μ ∈ T, ∑ s ∈ S, q μ s • Φ (μ + s) = 0) :
    Module.finrank ℂ (Submodule.span ℂ (Φ '' ((T + S : Finset G) : Set G))) + T.card
      ≤ (T + S).card := by
  classical
  let A : ((T + S : Finset G) → ℂ) →ₗ[ℂ] E := Fintype.linearCombination ℂ fun v => Φ v
  let R : (T → ℂ) →ₗ[ℂ] ((T + S : Finset G) → ℂ) :=
    { toFun := fun c v => ∑ μ : T, ∑ s ∈ S, if (μ : G) + s = v then c μ * q μ s else 0
      map_add' := by
        intro x y
        funext v
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun s _ => ?_
        split_ifs <;> ring
      map_smul' := by
        intro r x
        funext v
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
        refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun s _ => ?_
        split_ifs <;> ring }
  have hR : Function.Injective R := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have key := relation_injective (T := T) (S := S) hS hq
      (c := fun μ => if hμ : μ ∈ T then c ⟨μ, hμ⟩ else 0) (by
        intro v hv
        have h1 := congrFun hc ⟨v, hv⟩
        simp only [R, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h1
        refine Eq.trans ?_ h1
        rw [← Finset.sum_coe_sort T]
        refine Finset.sum_congr rfl fun μ _ => ?_
        simp)
    funext μ
    simpa using key μ μ.2
  have hAR : LinearMap.range R ≤ LinearMap.ker A := by
    rintro _ ⟨c, rfl⟩
    rw [LinearMap.mem_ker]
    simp only [A, Fintype.linearCombination_apply, R, LinearMap.coe_mk, AddHom.coe_mk,
      Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun μ _ => ?_
    rw [Finset.sum_comm]
    have : ∀ s ∈ S, ∑ v : (T + S : Finset G),
        (if (μ : G) + s = v then c μ * q μ s else 0) • Φ v = c μ • q μ s • Φ (μ + s) := by
      intro s hs
      rw [Finset.sum_eq_single_of_mem ⟨μ + s, Finset.add_mem_add μ.2 hs⟩ (Finset.mem_univ _)]
      · simp [mul_smul]
      · intro v _ hv
        rw [ite_eq_right, zero_smul]
        intro h'
        exact hv (Subtype.ext h'.symm)
    rw [Finset.sum_congr rfl this, ← Finset.smul_sum, h μ μ.2, smul_zero]
  have h1 := LinearMap.finrank_range_add_finrank_ker A
  have h2 : T.card ≤ Module.finrank ℂ (LinearMap.ker A) := by
    calc T.card = Module.finrank ℂ (T → ℂ) := by simp
      _ = Module.finrank ℂ (LinearMap.range R) := (LinearMap.finrank_range_of_inj hR).symm
      _ ≤ _ := Submodule.finrank_mono hAR
  have h3 : LinearMap.range A = Submodule.span ℂ (Φ '' ((T + S : Finset G) : Set G)) := by
    simp only [A, Fintype.range_linearCombination]
    congr 1
    ext x
    simp only [Set.mem_range, Subtype.exists, exists_prop, Set.mem_image, Finset.mem_coe]
  rw [h3] at h1
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h1
  omega

/-- Iterated sumsets grow polynomially: `#(n • S) ≤ (n + 1) ^ #S`. -/
theorem card_nsmul_le_pow (S : Finset G) (n : ℕ) : (n • S).card ≤ (n + 1) ^ S.card := by
  classical
  have hsub : n • S ⊆ (Fintype.piFinset fun _ : S => Finset.range (n + 1)).image
      fun k => ∑ s : S, k s • (s : G) := by
    induction n with
    | zero =>
      intro x hx
      rw [zero_nsmul, Finset.mem_zero] at hx
      refine Finset.mem_image.2 ⟨fun _ => 0, by simp, ?_⟩
      rw [hx]
      simp
    | succ n ih =>
      intro x hx
      rw [succ_nsmul, Finset.mem_add] at hx
      obtain ⟨y, hy, s, hs, rfl⟩ := hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (ih hy)
      rw [Fintype.mem_piFinset] at hk
      refine Finset.mem_image.2 ⟨k + Pi.single ⟨s, hs⟩ 1, ?_, ?_⟩
      · rw [Fintype.mem_piFinset]
        intro a
        have := hk a
        simp only [Finset.mem_range, Pi.add_apply, Pi.single_apply] at this ⊢
        split_ifs <;> omega
      · simp [add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul]
  calc (n • S).card ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le
    _ = (n + 1) ^ S.card := by simp

/-- Polynomial growth excludes a uniform exponential growth rate of the iterated sumsets. -/
theorem not_forall_card_nsmul_le (S : Finset G) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ¬ ∀ n : ℕ, ((n • S).card : ℝ) ≤ r * ((n + 1) • S).card := by
  intro h
  have h1 : ∀ n : ℕ, (1 : ℝ) ≤ r ^ n * (n • S).card := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc (1 : ℝ) ≤ r ^ n * (n • S).card := ih
        _ ≤ r ^ n * (r * ((n + 1) • S).card) :=
            mul_le_mul_of_nonneg_left (h n) (pow_nonneg hr0 n)
        _ = _ := by ring
  have h2 : ∀ n : ℕ, r ≤ ((n + 1 : ℕ) : ℝ) ^ S.card * r ^ (n + 1) := by
    intro n
    have h3 : ((n • S).card : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ S.card := by
      exact_mod_cast card_nsmul_le_pow S n
    calc r = r * 1 := (mul_one r).symm
      _ ≤ r * (r ^ n * (n • S).card) := mul_le_mul_of_nonneg_left (h1 n) hr0
      _ ≤ r * (r ^ n * ((n + 1 : ℕ) : ℝ) ^ S.card) := by gcongr
      _ = _ := by ring
  have hlim := (tendsto_pow_const_mul_const_pow_of_abs_lt_one S.card
    (by rwa [abs_of_nonneg hr0] : |r| < 1)).comp (Filter.tendsto_add_atTop_nat 1)
  have hr : r ≤ 0 := ge_of_tendsto' hlim h2
  have := h1 1
  have hr' : r = 0 := le_antisymm hr hr0
  simp [hr'] at this
  linarith

/-- A family `u i ∈ ℂ^ι` with large diagonal entries and bounded norms spans a space of dimension
comparable with `#ι`. -/
theorem sq_mul_card_le_finrank_span {ι : Type*} [Fintype ι]
    (u : ι → EuclideanSpace ℂ ι) {α N : ℝ} (hα : 0 ≤ α) (hdiag : ∀ i, α ≤ ‖u i i‖)
    (hnorm : ∀ i, ‖u i‖ ^ 2 ≤ N) :
    α ^ 2 * Fintype.card ι ≤ N * Module.finrank ℂ (Submodule.span ℂ (Set.range u)) := by
  classical
  set U := Submodule.span ℂ (Set.range u) with hU
  let b := stdOrthonormalBasis ℂ U
  have hb : ∀ k, ∑ i, ‖(b k : EuclideanSpace ℂ ι) i‖ ^ 2 = 1 := by
    intro k
    rw [← EuclideanSpace.norm_sq_eq, Submodule.norm_coe, b.orthonormal.1 k, one_pow]
  have hentry : ∀ i, α ^ 2 ≤ N * ∑ k, ‖(b k : EuclideanSpace ℂ ι) i‖ ^ 2 := by
    intro i
    let x : U := ⟨u i, Submodule.subset_span ⟨i, rfl⟩⟩
    have hx : ∑ k, inner ℂ (b k) x • (b k : EuclideanSpace ℂ ι) = u i := by
      have := congrArg (Subtype.val) (b.sum_repr x)
      simpa [OrthonormalBasis.repr_apply_apply, x] using this
    have hx' : u i i = ∑ k, inner ℂ (b k) x * (b k : EuclideanSpace ℂ ι) i := by
      conv_lhs => rw [← hx]
      simp
    have hns : ∑ k, ‖inner ℂ (b k) x‖ ^ 2 = ‖u i‖ ^ 2 := b.sum_sq_norm_inner_right x
    calc α ^ 2 ≤ ‖u i i‖ ^ 2 := pow_le_pow_left₀ hα (hdiag i) 2
      _ ≤ (∑ k, ‖inner ℂ (b k) x‖ * ‖(b k : EuclideanSpace ℂ ι) i‖) ^ 2 := by
          refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          rw [hx']
          exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ => norm_mul _ _)
      _ ≤ (∑ k, ‖inner ℂ (b k) x‖ ^ 2) * ∑ k, ‖(b k : EuclideanSpace ℂ ι) i‖ ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ _ := by
          rw [hns]
          exact mul_le_mul_of_nonneg_right (hnorm i) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  calc α ^ 2 * Fintype.card ι = ∑ _i : ι, α ^ 2 := by simp [mul_comm]
    _ ≤ ∑ i, N * ∑ k, ‖(b k : EuclideanSpace ℂ ι) i‖ ^ 2 := Finset.sum_le_sum fun i _ => hentry i
    _ = N * ∑ k, ∑ i, ‖(b k : EuclideanSpace ℂ ι) i‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ = _ := by simp [hb]

/-- A square-summable solution of a twisted convolution equation on a torsion-free group vanishes.
Here `e` is a unimodular bicharacter. -/
theorem eq_zero_of_twisted_relation [UniqueSums G] {S : Finset G} (hS : S.Nonempty) {c : G → ℂ}
    (hc : ∀ s ∈ S, c s ≠ 0) {e : G → G → ℂ} (he : ∀ x y, ‖e x y‖ = 1)
    (hel : ∀ x y z, e (x + y) z = e x z * e y z) (her : ∀ x y z, e x (y + z) = e x y * e x z)
    {a : G → ℂ} {N : ℝ} (hN : ∀ F : Finset G, ∑ μ ∈ F, ‖a μ‖ ^ 2 ≤ N)
    (hrel : ∀ μ, ∑ s ∈ S, c s * e μ s * a (μ + s) = 0) (μ₀ : G) : a μ₀ = 0 := by
  classical
  by_contra ha
  have he0 : ∀ x y, e x y ≠ 0 := fun x y h => by simpa [h] using he x y
  set α := ‖a μ₀‖ with hαdef
  have hα : 0 < α := norm_pos_iff.2 ha
  have hαN : α ^ 2 ≤ N := by simpa using hN {μ₀}
  have hNpos : 0 < N := lt_of_lt_of_le (by positivity) hαN
  -- twisted translates
  let b : G → G → ℂ := fun ν μ => (e ν μ)⁻¹ * a (μ - ν)
  have hb : ∀ ν μ, ∑ s ∈ S, c s * e μ s * b ν (μ + s) = 0 := by
    intro ν μ
    have h1 : ∀ s ∈ S, c s * e μ s * b ν (μ + s) =
        (e ν μ)⁻¹ * (c s * e (μ - ν) s * a (μ - ν + s)) := by
      intro s _
      have h2 : e μ s = e (μ - ν) s * e ν s := by rw [← hel, sub_add_cancel]
      have h3 : μ + s - ν = μ - ν + s := by abel
      simp only [b, h3, her, h2]
      have := he0 ν s
      field_simp
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, hrel, mul_zero]
  refine not_forall_card_nsmul_le S (r := 1 - α ^ 2 / N) ?_ ?_ ?_
  · rw [sub_nonneg, div_le_one hNpos]
    exact hαN
  · have : 0 < α ^ 2 / N := by positivity
    linarith
  intro n
  rw [succ_nsmul]
  set T := n • S
  let Φ : G → EuclideanSpace ℂ (T + S : Finset G) := fun v => WithLp.toLp 2 fun v' => b (v' - μ₀) v
  have h1 := finrank_span_add_card_le (T := T) (S := S) hS (q := fun μ s => c s * e μ s)
    (fun μ _ s hs => mul_ne_zero (hc s hs) (he0 _ _)) (Φ := Φ) (by
      intro μ _
      ext v'
      simpa [Φ] using hb (v' - μ₀) μ)
  have h2 := sq_mul_card_le_finrank_span (fun v : (T + S : Finset G) => Φ v) hα.le (N := N) (by
      intro v
      simp only [Φ, b, sub_sub_cancel, norm_mul, norm_inv, he, inv_one, one_mul]
      exact le_rfl) (by
      intro v
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Φ, b, norm_mul, norm_inv, he, inv_one, one_mul]
      have hinj : Set.InjOn (fun v' : G => (v : G) - (v' - μ₀)) (T + S : Finset G) := by
        intro x _ y _ hxy
        simpa using hxy
      calc ∑ v' : (T + S : Finset G), ‖a ((v : G) - (v' - μ₀))‖ ^ 2
          = ∑ v' ∈ T + S, ‖a ((v : G) - (v' - μ₀))‖ ^ 2 :=
            Finset.sum_coe_sort (T + S) fun v' => ‖a ((v : G) - (v' - μ₀))‖ ^ 2
        _ = ∑ x ∈ (T + S).image fun v' => (v : G) - (v' - μ₀), ‖a x‖ ^ 2 :=
            (Finset.sum_image (f := fun x => ‖a x‖ ^ 2) hinj).symm
        _ ≤ N := hN _)
  have h3 : Set.range (fun v : (T + S : Finset G) => Φ v) = Φ '' ((T + S : Finset G) : Set G) := by
    ext x
    simp only [Set.mem_range, Subtype.exists, exists_prop, Set.mem_image, Finset.mem_coe]
  rw [h3, Fintype.card_coe] at h2
  have h4 : (Module.finrank ℂ (Submodule.span ℂ (Φ '' ((T + S : Finset G) : Set G))) : ℝ) +
      T.card ≤ (T + S).card := by exact_mod_cast h1
  have h5 : α ^ 2 / N * (T + S).card ≤
      Module.finrank ℂ (Submodule.span ℂ (Φ '' ((T + S : Finset G) : Set G))) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hNpos]
    linarith
  linarith

end HRT

end
