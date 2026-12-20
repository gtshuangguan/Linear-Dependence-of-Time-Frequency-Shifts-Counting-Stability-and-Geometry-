module

public import Mathlib
public import HRTLean.Infra.GaussGram

/-!
# Upper bounds for Gram eigenvalues of Gaussian shifts

Not a frozen anchor. The upper half of Courant–Fischer and the collinear configuration
`z_j = (j δ e_1, 0)` with the moment-kernel bound `λ_k ≤ N e^{πN²} δ^{2k-2}` (route PR-16 in
`docs/DEVIATIONS.md`). Used by the provider of Proposition 4.2, (eq:gauss-order).
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Finset
open scoped ComplexConjugate

namespace HRT

variable {d : ℕ}

section Upper
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Courant–Fischer, upper half: if `‖∑ c_j v_j‖² ≤ η ∑ |c_j|²` on the kernel of a linear map
into a space of dimension at most `k`, then `λ_{k+1}(G) ≤ η`. -/
theorem gramEig_le_of_bound_on {N : ℕ} (v : Fin N → H) (k : Fin N) {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι ≤ k.val) (Φ : (Fin N → ℂ) →ₗ[ℂ] (ι → ℂ)) {η : ℝ}
    (h : ∀ c : Fin N → ℂ, Φ c = 0 → ‖∑ j, c j • v j‖ ^ 2 ≤ η * ∑ j, ‖c j‖ ^ 2) :
    gramEig v k ≤ η := by
  classical
  set hA := Matrix.isHermitian_gram ℂ v
  set u := hA.eigenvectorBasis
  set σ : Fin N → Fin N := fun m => (Fintype.equivOfCardEq (Fintype.card_fin _))
    (Fin.cast (Fintype.card_fin N).symm m) with hσ
  have hlam : ∀ m, hA.eigenvalues (σ m) = gramEig v m := by
    intro m; simp [σ, gramEig, Matrix.IsHermitian.eigenvalues]
  have hσinj : Function.Injective σ := by
    intro a b hab
    simpa [σ] using hab
  let Ψ : EuclideanSpace ℂ (Fin N) →ₗ[ℂ] (ι → ℂ) × ({m : Fin N // k < m} → ℂ) :=
    LinearMap.prod
      (Φ ∘ₗ
        { toFun := fun X j => X j
          map_add' := fun X Y => by ext j; simp
          map_smul' := fun a X => by ext j; simp })
      { toFun := fun X m => inner ℂ (u (σ m)) X
        map_add' := fun X Y => by ext m; simp [inner_add_right]
        map_smul' := fun a X => by ext m; simp [inner_smul_right] }
  have hdim : Module.finrank ℂ ((ι → ℂ) × ({m : Fin N // k < m} → ℂ)) <
      Module.finrank ℂ (EuclideanSpace ℂ (Fin N)) := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, finrank_euclideanSpace_fin]
    have h1 : Fintype.card {m : Fin N // k < m} = N - 1 - k.val := by
      rw [Fintype.card_subtype, Finset.filter_lt_eq_Ioi, Fin.card_Ioi]
    have := k.isLt
    omega
  obtain ⟨X, hXker, hX0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt hdim)
  have h0 : Ψ X = 0 := LinearMap.mem_ker.1 hXker
  have hΦ : Φ (fun j => X j) = 0 := by
    have := congrArg Prod.fst h0
    simpa [Ψ] using this
  have hk0 : ∀ m, k < m → inner ℂ (u (σ m)) X = 0 := by
    intro m hm
    have := congrFun (congrArg Prod.snd h0) ⟨m, hm⟩
    simpa [Ψ] using this
  set α : Fin N → ℂ := fun l => inner ℂ (u l) X with hα
  have hXj : ∀ j, X j = ∑ l, α l * u l j := by
    intro j
    conv_lhs => rw [← u.sum_repr' X]
    simp [α]
  have hsum : ∑ j, X j • v j = ∑ l, α l • ∑ j, u l j • v j := by
    simp_rw [hXj, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
  have key : ∀ g : Fin N → H, (∀ l l', inner ℂ (g l) (g l') =
      if l = l' then ((hA.eigenvalues l : ℝ) : ℂ) else 0) →
      ‖∑ l, α l • g l‖ ^ 2 = ∑ l, ‖α l‖ ^ 2 * hA.eigenvalues l := by
    intro g hgg
    have hC : inner ℂ (∑ l, α l • g l) (∑ l, α l • g l) =
        ∑ l, ((‖α l‖ ^ 2 * hA.eigenvalues l : ℝ) : ℂ) := by
      simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right, hgg]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_eq_single l (fun l' _ hl' => by simp [Ne.symm hl']) (by simp)]
      simp only [↓reduceIte]
      push_cast
      rw [← Complex.conj_mul']
      ring
    have := congrArg RCLike.re hC
    simpa only [map_sum, inner_self_eq_norm_sq, RCLike.re_to_complex, Complex.ofReal_re]
      using this
  have hnorm : ‖∑ j, X j • v j‖ ^ 2 = ∑ l, ‖α l‖ ^ 2 * hA.eigenvalues l := by
    rw [hsum]
    exact key _ fun l l' => Provider.inner_sum_eigenvectorBasis_smul v l l'
  have hpars : ∑ l, ‖α l‖ ^ 2 = ∑ j, ‖X j‖ ^ 2 := by
    rw [← EuclideanSpace.norm_sq_eq]
    exact u.sum_sq_norm_inner_right X
  have hσbij : Function.Bijective σ := (Finite.injective_iff_bijective).1 hσinj
  have hge : gramEig v k * ∑ l, ‖α l‖ ^ 2 ≤ ∑ l, ‖α l‖ ^ 2 * hA.eigenvalues l := by
    rw [← Function.Bijective.sum_comp hσbij (fun l => ‖α l‖ ^ 2 * hA.eigenvalues l),
      ← Function.Bijective.sum_comp hσbij (fun l => ‖α l‖ ^ 2), Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    rw [hlam m]
    by_cases hm : k < m
    · simp [α, hk0 m hm]
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left ((gramEig_spec v).1 (not_lt.1 hm)) (by positivity)
  have hpos : 0 < ∑ j, ‖X j‖ ^ 2 := by
    rw [← EuclideanSpace.norm_sq_eq]
    exact pow_pos (norm_pos_iff.2 hX0) 2
  have hmain := h (fun j => X j) hΦ
  rw [← hnorm] at hge
  rw [hpars] at hge
  exact le_of_mul_le_mul_right (hge.trans hmain) hpos

end Upper

namespace Gauss

variable {N : ℕ}

theorem hasSum_mom (W : Fin N → Fin d → ℂ) (c : Fin N → ℂ) {Q : ℝ}
    (hQ : (Q : ℂ) = ∑ i, ∑ j, conj (c i) * c j * Complex.exp (π * herm (W i) (W j))) :
    HasSum (fun n : ℕ => π ^ n / n.factorial * ∑ κ : Fin n → Fin d, ‖mom W c κ‖ ^ 2) Q := by
  have hs : HasSum (fun n : ℕ => ((π ^ n / n.factorial *
      ∑ κ : Fin n → Fin d, ‖mom W c κ‖ ^ 2 : ℝ) : ℂ)) (Q : ℂ) := by
    rw [hQ]
    have h1 : ∀ i j, HasSum (fun n : ℕ => conj (c i) * c j *
        ((π * herm (W i) (W j)) ^ n / n.factorial))
        (conj (c i) * c j * Complex.exp (π * herm (W i) (W j))) := by
      intro i j
      rw [Complex.exp_eq_exp_ℂ]
      exact (NormedSpace.expSeries_div_hasSum_exp (π * herm (W i) (W j))).mul_left _
    have h2 := hasSum_sum fun i (_ : i ∈ univ) => hasSum_sum fun j (_ : j ∈ univ) => h1 i j
    convert h2 using 1
    funext n
    rw [Complex.ofReal_mul, sum_norm_mom_sq, Fintype.card_fin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  exact Complex.hasSum_ofReal.1 hs

theorem sum_norm_mom_sq_le (ι : Type*) [Fintype ι] [DecidableEq ι] (W : Fin N → Fin d → ℂ)
    (c : Fin N → ℂ) :
    ∑ κ : ι → Fin d, ‖mom W c κ‖ ^ 2 ≤
      (∑ j, ‖c j‖ ^ 2) * ∑ j, nsq (W j) ^ Fintype.card ι := by
  have h1 : ∀ κ : ι → Fin d, ‖mom W c κ‖ ^ 2 ≤
      (∑ j, ‖c j‖ ^ 2) * ∑ j, ∏ t, ‖W j (κ t)‖ ^ 2 := by
    intro κ
    have := norm_sum_mul_le (Fin N) c (fun j => ∏ t, W j (κ t))
    calc ‖mom W c κ‖ ^ 2 ≤ (√(∑ j, ‖c j‖ ^ 2) * √(∑ j, ‖∏ t, W j (κ t)‖ ^ 2)) ^ 2 := by
          rw [mom]; gcongr
      _ = (∑ j, ‖c j‖ ^ 2) * ∑ j, ∏ t, ‖W j (κ t)‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          simp_rw [norm_prod, Finset.prod_pow]
  have hpow : ∀ g : Fin d → ℝ, ∑ κ : ι → Fin d, ∏ t, g (κ t) = (∑ l, g l) ^ Fintype.card ι := by
    intro g
    rw [← Fintype.prod_sum (fun (_ : ι) l => g l), Finset.prod_const, Finset.card_univ]
  calc ∑ κ : ι → Fin d, ‖mom W c κ‖ ^ 2 ≤
        ∑ κ : ι → Fin d, (∑ j, ‖c j‖ ^ 2) * ∑ j, ∏ t, ‖W j (κ t)‖ ^ 2 :=
        Finset.sum_le_sum fun κ _ => h1 κ
    _ = (∑ j, ‖c j‖ ^ 2) * ∑ j, nsq (W j) ^ Fintype.card ι := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [nsq]
        exact hpow fun l => ‖W j l‖ ^ 2

/-- The collinear configuration `z_j = (j δ e_0, 0)`, `j = 0, …, N - 1`. -/
def lineConf (hd : 1 ≤ d) (N : ℕ) (δ : ℝ) (j : Fin N) : Phase d :=
  WithLp.toLp 2 (EuclideanSpace.single (⟨0, hd⟩ : Fin d) ((j : ℝ) * δ), 0)

theorem cpx_lineConf (hd : 1 ≤ d) (δ : ℝ) (j : Fin N) (l : Fin d) :
    cpx (lineConf hd N δ j) l = if l = ⟨0, hd⟩ then (((j : ℝ) * δ : ℝ) : ℂ) else 0 := by
  by_cases hl : l = ⟨0, hd⟩
  · subst hl; simp [cpx, lineConf]
  · simp [cpx, lineConf, hl]

theorem gph_lineConf (hd : 1 ≤ d) (δ : ℝ) (j : Fin N) : gph (lineConf hd N δ j) = 1 := by
  simp [gph, lineConf]

theorem norm_sq_lineConf (hd : 1 ≤ d) (δ : ℝ) (j : Fin N) :
    ‖lineConf hd N δ j‖ ^ 2 = ((j : ℝ) * δ) ^ 2 := by
  rw [norm_sq_phase]
  rw [Finset.sum_eq_single (⟨0, hd⟩ : Fin d)]
  · simp [lineConf]
  · intro l _ hl; simp [lineConf, hl]
  · simp

theorem dist_lineConf (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    ∀ i j : Fin N, i ≠ j → δ ≤ dist (lineConf hd N δ i) (lineConf hd N δ j) := by
  intro i j hij
  have h2 : dist (lineConf hd N δ i) (lineConf hd N δ j) ^ 2 = (((i : ℝ) - j) * δ) ^ 2 := by
    rw [dist_eq_norm, norm_sq_phase]
    rw [Finset.sum_eq_single (⟨0, hd⟩ : Fin d)]
    · simp [lineConf]; ring
    · intro l _ hl; simp [lineConf, hl]
    · simp
  have h3 : 1 ≤ ((i : ℝ) - j) ^ 2 := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · have : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h
      nlinarith
    · have : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast h
      nlinarith
  have h4 : δ ^ 2 ≤ dist (lineConf hd N δ i) (lineConf hd N δ j) ^ 2 := by
    rw [h2, mul_pow]; nlinarith [sq_nonneg δ]
  exact (pow_le_pow_iff_left₀ hδ.le dist_nonneg two_ne_zero).1 h4

theorem gramEig_lineConf_le (hd : 1 ≤ d) {k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    gramEig (fun i => tfShift (lineConf hd N δ i) (gaussWin d)) ⟨k - 1, by omega⟩ ≤
      (N * Real.exp (π * N ^ 2)) * δ ^ (2 * k - 2) := by
  classical
  set Z := lineConf hd N δ with hZ
  set i0 : Fin d := ⟨0, hd⟩ with hi0
  set e : Fin N → ℂ := fun j => gph (Z j) * ((Real.exp (-(π / 2) * ‖Z j‖ ^ 2) : ℝ) : ℂ) with he
  let Φ : (Fin N → ℂ) →ₗ[ℂ] (Fin (k - 1) → ℂ) :=
    { toFun := fun c n => ∑ j, c j * (e j * cpx (Z j) i0 ^ n.val)
      map_add' := fun a b => by ext n; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r a => by ext n; simp [Finset.mul_sum, mul_assoc] }
  refine gramEig_le_of_bound_on _ _ (ι := Fin (k - 1)) (by simp) Φ fun c hc => ?_
  have hdco : ∀ j, dco Z c j = c j * e j := fun j => by simp [dco, e, mul_assoc]
  have hmom0 : ∀ n, n < k - 1 → ∀ κ : Fin n → Fin d,
      mom (fun j => cpx (Z j)) (dco Z c) κ = 0 := by
    intro n hn κ
    by_cases hκ : ∀ t, κ t = i0
    · have := congrFun hc ⟨n, hn⟩
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
      rw [mom, ← this]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hdco, Finset.prod_congr rfl (fun t _ => by rw [hκ t]), Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      ring
    · push Not at hκ
      obtain ⟨t, ht⟩ := hκ
      rw [mom]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Finset.prod_eq_zero (Finset.mem_univ t) (by simp [Z, cpx_lineConf, ← hi0, ht]),
        mul_zero]
  have hQ := norm_sq_sum_eq Z c
  have hs := hasSum_mom (fun j => cpx (Z j)) (dco Z c) hQ
  set A := ∑ j, ‖dco Z c j‖ ^ 2 with hAdef
  have hA0 : 0 ≤ A := by positivity
  have hA : A ≤ ∑ j, ‖c j‖ ^ 2 := Finset.sum_le_sum fun j _ => by
    rw [hdco, norm_mul, mul_pow]
    have he1 : ‖e j‖ ≤ 1 := by
      simp only [e, Z, gph_lineConf, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos, sq_nonneg ‖lineConf hd N δ j‖])
    have : ‖e j‖ ^ 2 ≤ 1 := by
      calc ‖e j‖ ^ 2 ≤ 1 ^ 2 := by gcongr
        _ = 1 := one_pow 2
    calc ‖c j‖ ^ 2 * ‖e j‖ ^ 2 ≤ ‖c j‖ ^ 2 * 1 := by gcongr
      _ = ‖c j‖ ^ 2 := mul_one _
  have hNpos : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hg : HasSum (fun n : ℕ => A * N * δ ^ (2 * k - 2) * ((π * N ^ 2) ^ n / n.factorial))
      (A * N * δ ^ (2 * k - 2) * Real.exp (π * N ^ 2)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (π * (N : ℝ) ^ 2)).mul_left _
  have hterm : ∀ n : ℕ, π ^ n / n.factorial *
      ∑ κ : Fin n → Fin d, ‖mom (fun j => cpx (Z j)) (dco Z c) κ‖ ^ 2 ≤
      A * N * δ ^ (2 * k - 2) * ((π * N ^ 2) ^ n / n.factorial) := by
    intro n
    by_cases hn : n < k - 1
    · rw [Finset.sum_eq_zero (fun κ _ => by rw [hmom0 n hn κ, norm_zero]; ring), mul_zero]
      positivity
    · have hb := sum_norm_mom_sq_le (Fin n) (fun j => cpx (Z j)) (dco Z c)
      rw [Fintype.card_fin] at hb
      have hns : ∀ j : Fin N, nsq (cpx (Z j)) ^ n ≤ (N : ℝ) ^ (2 * n) * δ ^ (2 * k - 2) := by
        intro j
        rw [nsq_cpx, norm_sq_lineConf]
        have hj : (j : ℝ) ≤ N := by exact_mod_cast j.isLt.le
        have hδn : (δ ^ 2) ^ n ≤ δ ^ (2 * k - 2) := by
          rw [← pow_mul]; exact pow_le_pow_of_le_one hδ.le hδ1 (by omega)
        calc (((j : ℝ) * δ) ^ 2) ^ n = ((j : ℝ) ^ 2) ^ n * (δ ^ 2) ^ n := by ring
          _ ≤ ((N : ℝ) ^ 2) ^ n * δ ^ (2 * k - 2) := by gcongr
          _ = (N : ℝ) ^ (2 * n) * δ ^ (2 * k - 2) := by ring
      have hsum : ∑ j, nsq (cpx (Z j)) ^ n ≤ N * ((N : ℝ) ^ (2 * n) * δ ^ (2 * k - 2)) := by
        calc ∑ j, nsq (cpx (Z j)) ^ n ≤ ∑ _j : Fin N, ((N : ℝ) ^ (2 * n) * δ ^ (2 * k - 2)) :=
              Finset.sum_le_sum fun j _ => hns j
          _ = N * ((N : ℝ) ^ (2 * n) * δ ^ (2 * k - 2)) := by simp
      calc π ^ n / n.factorial *
            ∑ κ : Fin n → Fin d, ‖mom (fun j => cpx (Z j)) (dco Z c) κ‖ ^ 2 ≤
            π ^ n / n.factorial * (A * (N * ((N : ℝ) ^ (2 * n) * δ ^ (2 * k - 2)))) := by
            gcongr
            exact hb.trans (mul_le_mul_of_nonneg_left hsum hA0)
        _ = A * N * δ ^ (2 * k - 2) * ((π * N ^ 2) ^ n / n.factorial) := by ring
  have hle := hasSum_le hterm hs hg
  calc ‖∑ j, c j • tfShift (Z j) (gaussWin d)‖ ^ 2 ≤
        A * N * δ ^ (2 * k - 2) * Real.exp (π * N ^ 2) := hle
    _ ≤ (∑ j, ‖c j‖ ^ 2) * N * δ ^ (2 * k - 2) * Real.exp (π * N ^ 2) := by gcongr
    _ = N * Real.exp (π * N ^ 2) * δ ^ (2 * k - 2) * ∑ j, ‖c j‖ ^ 2 := by ring

end Gauss

end HRT

end

end
