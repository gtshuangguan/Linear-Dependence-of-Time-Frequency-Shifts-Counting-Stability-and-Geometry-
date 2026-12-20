module

public import Mathlib
public import HRTLean.Frozen.Defs.GaussWin
public import HRTLean.Frozen.Defs.GramEig
public import HRTLean.Frozen.Defs.ThetaGauss
public import HRTLean.Frozen.Defs.TfShift
public import HRTLean.Frozen.GramEigSpec
public import HRTLean.Frozen.TfShiftApplyAe
public import HRTLean.Provider.Lemma22
public import HRTLean.Provider.Prop46

/-!
# Gram matrices of Gaussian time-frequency shifts

Not a frozen anchor. The explicit Gaussian inner product `⟨π(w)g_d, π(z)g_d⟩`, the moment
expansion of `‖∑ c_j π(z_j) g_d‖²`, the coefficient bound `|c_i|² ≤ Θ_{N-1}(δ) ‖∑ c_j π(z_j) g_d‖²`
and the lower half of the Poincaré separation theorem (route PR-15 in `docs/DEVIATIONS.md`).
Used by the providers of Proposition 4.2, Theorem 4.3 and Proposition 5.5.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Finset
open scoped ComplexConjugate

namespace HRT

variable {d : ℕ}

namespace Gauss

/-- The Gaussian `x ↦ 2^{d/4} e^{-π|x|²}` as a function. -/
def gfun (d : ℕ) (x : Rd d) : ℂ := (((2 : ℝ) ^ ((d : ℝ) / 4) * Real.exp (-π * ‖x‖ ^ 2) : ℝ) : ℂ)

theorem gaussWin_ae : (gaussWin d : Rd d → ℂ) =ᵐ[volume] gfun d := MemLp.coeFn_toLp _

/-- The complex coordinates `Z_l = a_l + i b_l` of `z = (a, b)`. -/
def cpx (z : Phase d) (l : Fin d) : ℂ :=
  ((WithLp.ofLp z).1 l : ℂ) + ((WithLp.ofLp z).2 l : ℂ) * Complex.I

/-- The phase `u(z) = e^{iπ a·b}`. -/
def gph (z : Phase d) : ℂ :=
  Complex.exp (π * Complex.I * (inner ℝ (WithLp.ofLp z).1 (WithLp.ofLp z).2 : ℝ))

theorem norm_sq_phase (z : Phase d) :
    ‖z‖ ^ 2 = ∑ l, (((WithLp.ofLp z).1 l) ^ 2 + ((WithLp.ofLp z).2 l) ^ 2) := by
  rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← Finset.sum_add_distrib]
  simp [sq_abs]

/-- Linear coefficients of the Gaussian integrand. -/
def gC (z w : Phase d) (l : Fin d) : ℂ :=
  2 * π * (((WithLp.ofLp z).1 l + (WithLp.ofLp w).1 l : ℝ) : ℂ) +
    2 * π * Complex.I * (((WithLp.ofLp w).2 l - (WithLp.ofLp z).2 l : ℝ) : ℂ)

/-- Constant term of the Gaussian integrand. -/
def gD (z w : Phase d) : ℂ :=
  -(π : ℂ) * ∑ l, ((((WithLp.ofLp z).1 l) ^ 2 + ((WithLp.ofLp w).1 l) ^ 2 : ℝ) : ℂ)

theorem pointwise (z w : Phase d) (t : Rd d) :
    conj (Complex.exp (2 * π * Complex.I * (inner ℝ (WithLp.ofLp z).2 t : ℝ)) *
        gfun d (t - (WithLp.ofLp z).1)) *
      (Complex.exp (2 * π * Complex.I * (inner ℝ (WithLp.ofLp w).2 t : ℝ)) *
        gfun d (t - (WithLp.ofLp w).1)) =
    (((2 : ℝ) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
      Complex.exp (-(2 * π : ℂ) * ∑ l, ((t l : ℝ) : ℂ) ^ 2 + ∑ l, gC z w l * (t l : ℂ) +
        gD z w) := by
  simp only [gC, gD]
  have hc : ((2 : ℝ) ^ ((d : ℝ) / 4)) * ((2 : ℝ) ^ ((d : ℝ) / 4)) = (2 : ℝ) ^ ((d : ℝ) / 2) := by
    rw [← Real.rpow_add (by norm_num)]; ring_nf
  simp only [gfun, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.ofReal_mul,
    Complex.ofReal_exp]
  rw [show ∀ A B C D E F : ℂ, A * (B * C) * (D * (E * F)) = (B * E) * (A * C * D * F) by
    intros; ring, ← Complex.ofReal_mul, hc]
  congr 1
  simp only [← Complex.exp_add]
  congr 1
  simp only [Complex.conj_I, map_ofNat]
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, dotProduct, star_trivial]
  push_cast
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring_nf

theorem integral_gauss_eq (z w : Phase d) :
    inner ℂ (tfShift z (gaussWin d)) (tfShift w (gaussWin d)) =
      (((2 : ℝ) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
        ((∫ v : Fin d → ℝ, Complex.exp (-(2 * π : ℂ) * ∑ l, ((v l : ℝ) : ℂ) ^ 2 +
          ∑ l, gC z w l * (v l : ℂ))) * Complex.exp (gD z w)) := by
  have hgz : (fun t => gaussWin d (t - (WithLp.ofLp z).1)) =ᵐ[volume]
      fun t => gfun d (t - (WithLp.ofLp z).1) :=
    (measurePreserving_sub_right volume _).quasiMeasurePreserving.ae_eq_comp gaussWin_ae
  have hgw : (fun t => gaussWin d (t - (WithLp.ofLp w).1)) =ᵐ[volume]
      fun t => gfun d (t - (WithLp.ofLp w).1) :=
    (measurePreserving_sub_right volume _).quasiMeasurePreserving.ae_eq_comp gaussWin_ae
  rw [L2.inner_def]
  have hI : ∫ t, inner ℂ (tfShift z (gaussWin d) t) (tfShift w (gaussWin d) t) =
      ∫ t : Rd d, (((2 : ℝ) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
        (Complex.exp (-(2 * π : ℂ) * ∑ l, ((t l : ℝ) : ℂ) ^ 2 + ∑ l, gC z w l * (t l : ℂ)) *
          Complex.exp (gD z w)) := by
    refine integral_congr_ae ?_
    filter_upwards [tfShift_apply_ae z (gaussWin d), tfShift_apply_ae w (gaussWin d), hgz, hgw]
      with t h1 h2 h3 h4
    rw [h1, h2, RCLike.inner_apply', h3, h4, pointwise, Complex.exp_add]
  rw [hI, integral_const_mul, integral_mul_const]
  congr 2
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]

theorem inner_tfShift_gaussWin (z w : Phase d) :
    inner ℂ (tfShift z (gaussWin d)) (tfShift w (gaussWin d)) =
      conj (gph z) * gph w * Complex.exp (-((π / 2 : ℝ) : ℂ) * ((‖z‖ ^ 2 + ‖w‖ ^ 2 : ℝ) : ℂ) +
        (π : ℂ) * ∑ l, conj (cpx z l) * cpx w l) := by
  rw [integral_gauss_eq, GaussianFourier.integral_cexp_neg_mul_sum_add (by simp [Real.pi_pos])]
  have h1 : (((2 : ℝ) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
      ((π : ℂ) / (2 * π)) ^ ((Fintype.card (Fin d) : ℂ) / 2) = 1 := by
    rw [show (π : ℂ) / (2 * π) = ((1 / 2 : ℝ) : ℂ) by
      push_cast; field_simp [Complex.ofReal_ne_zero.2 Real.pi_ne_zero]]
    rw [Fintype.card_fin, show ((d : ℂ) / 2) = (((d : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by norm_num), ← Complex.ofReal_mul, ← Real.mul_rpow (by norm_num)
      (by norm_num)]
    norm_num
  rw [← mul_assoc, ← mul_assoc, h1, one_mul, gph, gph, ← Complex.exp_conj, ← Complex.exp_add,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, cpx, map_add, gC, gD,
    norm_sq_phase, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

end Gauss

namespace Gauss

variable {N : ℕ}

/-- `⟨U, V⟩ = ∑_l conj(U_l) V_l` on `ℂ^d`. -/
def herm (U V : Fin d → ℂ) : ℂ := ∑ l, conj (U l) * V l

/-- Moments `∑_j d_j ∏_{t ∈ ι} W_j(κ t)`. -/
def mom {ι : Type*} [Fintype ι] (W : Fin N → Fin d → ℂ) (c : Fin N → ℂ) (κ : ι → Fin d) : ℂ :=
  ∑ j, c j * ∏ t, W j (κ t)

theorem herm_self (U : Fin d → ℂ) : herm U U = ((∑ l, ‖U l‖ ^ 2 : ℝ) : ℂ) := by
  simp only [herm, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Complex.conj_mul', Complex.ofReal_pow]

theorem sum_conj_mom_mul (ι : Type*) [Fintype ι] [DecidableEq ι] (W : Fin N → Fin d → ℂ)
    (c : Fin N → ℂ) :
    ∑ κ : ι → Fin d, conj (mom W c κ) * mom W c κ =
      ∑ i, ∑ j, conj (c i) * c j * herm (W i) (W j) ^ Fintype.card ι := by
  have h : ∀ i j, ∑ κ : ι → Fin d, (∏ t, conj (W i (κ t))) * ∏ t, W j (κ t) =
      herm (W i) (W j) ^ Fintype.card ι := by
    intro i j
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (_ : ι) l => conj (W i l) * W j l)]
    simp [herm, Finset.prod_const, Finset.card_univ]
  simp only [mom, map_sum, map_mul, map_prod, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← h i j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  ring

theorem sum_norm_mom_sq (ι : Type*) [Fintype ι] [DecidableEq ι] (W : Fin N → Fin d → ℂ)
    (c : Fin N → ℂ) :
    ((∑ κ : ι → Fin d, ‖mom W c κ‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, conj (c i) * c j * herm (W i) (W j) ^ Fintype.card ι := by
  rw [← sum_conj_mom_mul, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [Complex.conj_mul', Complex.ofReal_pow]

/-- The exponential series bound: partial sums of `∑ π^n/n! M_n` are at most the total. -/
theorem sum_le_of_eq_exp (W : Fin N → Fin d → ℂ) (c : Fin N → ℂ) {Q : ℝ}
    (hQ : (Q : ℂ) = ∑ i, ∑ j, conj (c i) * c j * Complex.exp (π * herm (W i) (W j))) (K : ℕ) :
    ∑ n ∈ range (K + 1), π ^ n / n.factorial *
      ∑ κ : Fin n → Fin d, ‖mom W c κ‖ ^ 2 ≤ Q := by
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
  have hr : HasSum (fun n : ℕ => π ^ n / n.factorial *
      ∑ κ : Fin n → Fin d, ‖mom W c κ‖ ^ 2) Q := by
    exact Complex.hasSum_ofReal.1 hs
  exact sum_le_hasSum _ (fun n _ => by positivity) hr

/-- Squared norm of a coordinate vector. -/
def nsq (U : Fin d → ℂ) : ℝ := ∑ l, ‖U l‖ ^ 2

/-- Coefficients of `∏_{k ∈ S} ⟨W_k, η⟩ / |W_k|²` in the monomials `∏_{t ∈ S} η(κ t)`. -/
def tcoef (W : Fin N → Fin d → ℂ) (S : Finset (Fin N)) (κ : S → Fin d) : ℂ :=
  ∏ t : S, conj (W t (κ t)) / (nsq (W t) : ℂ)

theorem prod_one_sub_eq (W : Fin N → Fin d → ℂ) (K : Finset (Fin N)) (η : Fin d → ℂ) :
    ∏ k ∈ K, (1 - herm (W k) η / (nsq (W k) : ℂ)) =
      ∑ S ∈ K.powerset, (-1) ^ S.card * ∑ κ : S → Fin d, tcoef W S κ * ∏ t : S, η (κ t) := by
  rw [show (∏ k ∈ K, (1 - herm (W k) η / (nsq (W k) : ℂ))) =
      ∏ k ∈ K, (-(herm (W k) η / (nsq (W k) : ℂ)) + 1) by
    refine Finset.prod_congr rfl fun k _ => by ring, Finset.prod_add_one]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.prod_neg, ← Finset.prod_coe_sort S]
  congr 1
  simp only [herm, Finset.sum_div]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [tcoef, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  ring

theorem herm_self_eq (U : Fin d → ℂ) : herm U U = (nsq U : ℂ) := herm_self U

/-- The interpolation identity `c_i = ∑_j c_j p_i(W_j)` with
`p_i(η) = ∏_{k ≠ i} (1 - ⟨W_k,η⟩/|W_k|²)`. -/
theorem coeff_eq_sum (W : Fin N → Fin d → ℂ) (c : Fin N → ℂ) (i : Fin N) (hWi : W i = 0)
    (hW : ∀ j, j ≠ i → 0 < nsq (W j)) :
    c i = ∑ j, c j * ∏ k ∈ univ.erase i, (1 - herm (W k) (W j) / (nsq (W k) : ℂ)) := by
  rw [Finset.sum_eq_single i]
  · rw [Finset.prod_eq_one, mul_one]
    intro k _
    simp [hWi, herm]
  · intro j _ hji
    rw [Finset.prod_eq_zero (i := j) (Finset.mem_erase.2 ⟨hji, Finset.mem_univ _⟩), mul_zero]
    rw [herm_self_eq, div_self (by exact_mod_cast (hW j hji).ne'), sub_self]
  · simp

theorem coeff_eq_sum_mom (W : Fin N → Fin d → ℂ) (c : Fin N → ℂ) (i : Fin N) (hWi : W i = 0)
    (hW : ∀ j, j ≠ i → 0 < nsq (W j)) :
    c i = ∑ S ∈ (univ.erase i).powerset, (-1) ^ S.card *
      ∑ κ : S → Fin d, tcoef W S κ * mom W c κ := by
  rw [coeff_eq_sum W c i hWi hW]
  simp_rw [prod_one_sub_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp_rw [mom, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun κ _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem sum_norm_tcoef_sq (W : Fin N → Fin d → ℂ) (S : Finset (Fin N))
    (hW : ∀ t ∈ S, 0 < nsq (W t)) :
    ∑ κ : S → Fin d, ‖tcoef W S κ‖ ^ 2 = ∏ t : S, (nsq (W t))⁻¹ := by
  simp_rw [tcoef, norm_prod, ← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun (t : S) l => ‖conj (W t l) / (nsq (W t) : ℂ)‖ ^ 2)]
  refine Finset.prod_congr rfl fun t _ => ?_
  have ht := hW t t.2
  simp_rw [norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos ht, div_pow, ← Finset.sum_div]
  rw [show ∑ l, ‖W t l‖ ^ 2 = nsq (W t) from rfl]
  field_simp

theorem norm_sum_mul_le (ι : Type*) [Fintype ι] (a b : ι → ℂ) :
    ‖∑ κ, a κ * b κ‖ ≤ √(∑ κ, ‖a κ‖ ^ 2) * √(∑ κ, ‖b κ‖ ^ 2) := by
  refine (norm_sum_le _ _).trans ?_
  simp_rw [norm_mul]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- The key bound `|c_i|² ≤ Θ_{N-1}(δ) Q`. -/
theorem norm_sq_le_theta (W : Fin N → Fin d → ℂ) (c : Fin N → ℂ) (i : Fin N) (hWi : W i = 0)
    {δ : ℝ} (hδ : 0 < δ) (hW : ∀ j, j ≠ i → δ ^ 2 ≤ nsq (W j)) {Q : ℝ}
    (hQ : (Q : ℂ) = ∑ i, ∑ j, conj (c i) * c j * Complex.exp (π * herm (W i) (W j))) :
    ‖c i‖ ^ 2 ≤ thetaGauss (N - 1) δ * Q := by
  classical
  have hW0 : ∀ j, j ≠ i → 0 < nsq (W j) := fun j hj =>
    (by positivity : 0 < δ ^ 2).trans_le (hW j hj)
  set K := univ.erase i with hK
  have hKc : K.card = N - 1 := by rw [hK, Finset.card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_fin]
  set M : ℕ → ℝ := fun n => ∑ κ : Fin n → Fin d, ‖mom W c κ‖ ^ 2 with hM
  have hM0 : ∀ n, 0 ≤ M n := fun n => by positivity
  -- step: each term
  have hterm : ∀ S ∈ K.powerset, ‖(-1 : ℂ) ^ S.card * ∑ κ : S → Fin d, tcoef W S κ * mom W c κ‖
      ≤ (1 / δ) ^ S.card * √(M S.card) := by
    intro S hS
    have hSK : ∀ t ∈ S, t ≠ i := fun t ht => (Finset.mem_erase.1 (Finset.mem_powerset.1 hS ht)).1
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    refine (norm_sum_mul_le _ _ _).trans ?_
    gcongr
    · rw [sum_norm_tcoef_sq W S fun t ht => hW0 t (hSK t ht)]
      have hp : √(∏ _t : S, (δ ^ 2)⁻¹) = (1 / δ) ^ S.card := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe,
          show ((δ ^ 2)⁻¹) ^ S.card = ((1 / δ) ^ S.card) ^ 2 by
            field_simp; ring,
          Real.sqrt_sq (by positivity)]
      rw [← hp]
      gcongr
      · exact fun t _ => inv_nonneg.2 (hW0 _ (hSK _ t.2)).le
      · exact hW _ (hSK _ (Subtype.prop _))
    · apply le_of_eq
      have h1 := sum_norm_mom_sq (↥S) W c
      have h2 := sum_norm_mom_sq (Fin S.card) W c
      rw [Fintype.card_coe] at h1
      rw [Fintype.card_fin] at h2
      exact_mod_cast h1.trans h2.symm
  have hci : ‖c i‖ ≤ ∑ n ∈ range (N - 1 + 1), ((N - 1).choose n : ℝ) * ((1 / δ) ^ n * √(M n)) := by
    rw [coeff_eq_sum_mom W c i hWi hW0]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans (le_of_eq ?_))
    rw [Finset.sum_powerset_apply_card (fun n => (1 / δ) ^ n * √(M n)), hKc]
    simp [nsmul_eq_mul]
  have hcs : ∑ n ∈ range (N - 1 + 1), ((N - 1).choose n : ℝ) * ((1 / δ) ^ n * √(M n)) ≤
      √(thetaGauss (N - 1) δ) * √(∑ n ∈ range (N - 1 + 1), π ^ n / n.factorial * M n) := by
    have := Real.sum_mul_le_sqrt_mul_sqrt (range (N - 1 + 1))
      (fun n => ((N - 1).choose n : ℝ) * (1 / δ) ^ n * √(n.factorial / π ^ n))
      (fun n => √(π ^ n / n.factorial * M n))
    have e1 : ∑ n ∈ range (N - 1 + 1), ((N - 1).choose n : ℝ) * ((1 / δ) ^ n * √(M n)) =
        ∑ n ∈ range (N - 1 + 1), ((N - 1).choose n : ℝ) * (1 / δ) ^ n *
          √(n.factorial / π ^ n) * √(π ^ n / n.factorial * M n) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [mul_assoc _ (√_), ← Real.sqrt_mul (by positivity), ← mul_assoc (_ / _),
        div_mul_div_cancel₀ (by positivity), div_self (by positivity), one_mul]
      ring
    have e2 : ∑ n ∈ range (N - 1 + 1), (((N - 1).choose n : ℝ) * (1 / δ) ^ n *
        √(n.factorial / π ^ n)) ^ 2 = thetaGauss (N - 1) δ := by
      rw [thetaGauss]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hp : ((1 / δ) ^ n) ^ 2 = 1 / δ ^ (2 * n) := by rw [← pow_mul, one_div_pow, mul_comm]
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), hp]
      field_simp
    have e3 : ∑ n ∈ range (N - 1 + 1), (√(π ^ n / n.factorial * M n)) ^ 2 =
        ∑ n ∈ range (N - 1 + 1), π ^ n / n.factorial * M n := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Real.sq_sqrt (by have := hM0 n; positivity)]
    rw [e1, ← e2, ← e3]
    exact this
  have hQle := sum_le_of_eq_exp W c hQ (N - 1)
  have hQ0 : 0 ≤ Q := le_trans (Finset.sum_nonneg fun n _ => by have := hM0 n; positivity) hQle
  have hth : 0 ≤ thetaGauss (N - 1) δ := Finset.sum_nonneg fun n _ => by positivity
  have h := hci.trans (hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hQle)
    (Real.sqrt_nonneg _)))
  rw [← Real.sqrt_mul hth] at h
  calc ‖c i‖ ^ 2 ≤ (√(thetaGauss (N - 1) δ * Q)) ^ 2 := by gcongr
    _ = thetaGauss (N - 1) δ * Q := Real.sq_sqrt (by positivity)

end Gauss

section Inter
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Interlacing (Poincaré separation, lower half): a Riesz bound `η ∑ |c_j|² ≤ ‖∑ c_j v_j‖²` on
the coefficient vectors supported on a set `S` of `k + 1` indices gives `η ≤ λ_{k+1}(G)`. -/
theorem le_gramEig_of_riesz_on {N : ℕ} (v : Fin N → H) (k : Fin N) (S : Finset (Fin N))
    (hS : S.card = k.val + 1) {η : ℝ}
    (h : ∀ c : Fin N → ℂ, (∀ j, j ∉ S → c j = 0) → η * ∑ j, ‖c j‖ ^ 2 ≤ ‖∑ j, c j • v j‖ ^ 2) :
    η ≤ gramEig v k := by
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
  -- the linear map whose kernel we use
  let Φ : EuclideanSpace ℂ (Fin N) →ₗ[ℂ] ({m : Fin N // m < k} → ℂ) × ({j : Fin N // j ∉ S} → ℂ) :=
    LinearMap.prod
      { toFun := fun X m => inner ℂ (u (σ m)) X
        map_add' := fun X Y => by ext m; simp [inner_add_right]
        map_smul' := fun a X => by ext m; simp [inner_smul_right] }
      { toFun := fun X j => X j
        map_add' := fun X Y => by ext j; simp
        map_smul' := fun a X => by ext j; simp }
  have hdim : Module.finrank ℂ (({m : Fin N // m < k} → ℂ) × ({j : Fin N // j ∉ S} → ℂ)) <
      Module.finrank ℂ (EuclideanSpace ℂ (Fin N)) := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, finrank_euclideanSpace_fin]
    have h1 : Fintype.card {m : Fin N // m < k} = k.val := by
      rw [Fintype.card_subtype, Finset.filter_gt_eq_Iio, Fin.card_Iio]
    have h2 : Fintype.card {j : Fin N // j ∉ S} = N - (k.val + 1) := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, hS, Fintype.card_fin]
    have := k.isLt
    omega
  obtain ⟨X, hXker, hX0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt hdim)
  have hk0 : ∀ m, m < k → inner ℂ (u (σ m)) X = 0 := by
    intro m hm
    have h0 : Φ X = 0 := LinearMap.mem_ker.1 hXker
    have := congrFun (congrArg Prod.fst h0) ⟨m, hm⟩
    simpa [Φ] using this
  have hS0 : ∀ j, j ∉ S → X j = 0 := by
    intro j hj
    have h0 : Φ X = 0 := LinearMap.mem_ker.1 hXker
    have := congrFun (congrArg Prod.snd h0) ⟨j, hj⟩
    simpa [Φ] using this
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
      rw [Finset.sum_eq_single l (fun l' _ hl' => by rw [ite_eq_right (Ne.symm hl')]; ring)
        (by simp)]
      rw [ite_eq_left rfl]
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
  have hle : ∑ l, ‖α l‖ ^ 2 * hA.eigenvalues l ≤ gramEig v k * ∑ l, ‖α l‖ ^ 2 := by
    rw [← Function.Bijective.sum_comp hσbij (fun l => ‖α l‖ ^ 2 * hA.eigenvalues l),
      ← Function.Bijective.sum_comp hσbij (fun l => ‖α l‖ ^ 2), Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    rw [hlam m]
    by_cases hm : m < k
    · simp [α, hk0 m hm]
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right ((gramEig_spec v).1 (not_lt.1 hm)) (by positivity)
  have hpos : 0 < ∑ j, ‖X j‖ ^ 2 := by
    rw [← EuclideanSpace.norm_sq_eq]
    exact pow_pos (norm_pos_iff.2 hX0) 2
  have hmain := h (fun j => X j) hS0
  rw [hnorm] at hmain
  rw [hpars] at hle
  exact le_of_mul_le_mul_right (hmain.trans hle) hpos

end Inter

namespace Gauss

/-- Coefficients `d_j = c_j u(z_j) e^{-π|z_j|²/2}`. -/
def dco {N : ℕ} (Z : Fin N → Phase d) (c : Fin N → ℂ) (j : Fin N) : ℂ :=
  c j * gph (Z j) * ((Real.exp (-(π / 2) * ‖Z j‖ ^ 2) : ℝ) : ℂ)

theorem norm_sq_sum_eq {N : ℕ} (Z : Fin N → Phase d) (c : Fin N → ℂ) :
    ((‖∑ j, c j • tfShift (Z j) (gaussWin d)‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, conj (dco Z c i) * dco Z c j *
        Complex.exp (π * herm (cpx (Z i)) (cpx (Z j))) := by
  have hF : inner ℂ (∑ j, c j • tfShift (Z j) (gaussWin d))
      (∑ j, c j • tfShift (Z j) (gaussWin d)) =
      ∑ i, ∑ j, conj (dco Z c i) * dco Z c j *
        Complex.exp (π * herm (cpx (Z i)) (cpx (Z j))) := by
    simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right, inner_tfShift_gaussWin]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [dco, map_mul, Complex.conj_ofReal, herm]
    rw [show (-((π / 2 : ℝ) : ℂ) * ((‖Z i‖ ^ 2 + ‖Z j‖ ^ 2 : ℝ) : ℂ) +
        (π : ℂ) * ∑ l, conj (cpx (Z i) l) * cpx (Z j) l) =
        ((-(π / 2) * ‖Z i‖ ^ 2 : ℝ) : ℂ) + ((-(π / 2) * ‖Z j‖ ^ 2 : ℝ) : ℂ) +
          (π : ℂ) * ∑ l, conj (cpx (Z i) l) * cpx (Z j) l by push_cast; ring,
      Complex.exp_add, Complex.exp_add, ← Complex.ofReal_exp, ← Complex.ofReal_exp]
    ring
  rw [← hF]
  apply Complex.ext
  · simp only [Complex.ofReal_re]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  · simp only [Complex.ofReal_im]
    exact (inner_self_im (𝕜 := ℂ) _).symm

theorem nsq_cpx (w : Phase d) : nsq (cpx w) = ‖w‖ ^ 2 := by
  rw [nsq, norm_sq_phase]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [cpx, Complex.sq_norm, Complex.normSq_add_mul_I]

end Gauss

namespace Gauss

theorem cpx_zero : cpx (0 : Phase d) = 0 := by
  funext l; simp [cpx]

theorem gph_zero : gph (0 : Phase d) = 1 := by
  simp [gph]

theorem thetaGauss_pos (k : ℕ) (δ : ℝ) : 0 < thetaGauss k δ := by
  rw [thetaGauss, Finset.sum_range_succ']
  refine add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun n _ => ?_) (by simp)
  have : 0 ≤ δ ^ (2 * (n + 1)) := by rw [pow_mul]; positivity
  positivity

/-- `|c_i|² ≤ Θ_{N-1}(δ) ‖∑ c_j π(z_j) g_d‖²` for a `δ`-separated configuration. -/
theorem norm_sq_coeff_le {N : ℕ} (Z : Fin N → Phase d) {δ : ℝ} (hδ : 0 < δ)
    (hZ : ∀ i j, i ≠ j → δ ≤ dist (Z i) (Z j)) (c : Fin N → ℂ) (i : Fin N) :
    ‖c i‖ ^ 2 ≤ thetaGauss (N - 1) δ * ‖∑ j, c j • tfShift (Z j) (gaussWin d)‖ ^ 2 := by
  obtain ⟨c', hc', hF⟩ := Provider.exists_norm_sum_tfShift_sub univ Z (Z i) (gaussWin d) c
  have hb := norm_sq_le_theta (fun j => cpx (Z j - Z i)) (dco (fun j => Z j - Z i) c') i
    (by simp [cpx_zero]) hδ (fun j hj => by
      rw [nsq_cpx, ← dist_eq_norm]
      exact pow_le_pow_left₀ hδ.le (hZ j i hj) 2)
    (norm_sq_sum_eq (fun j => Z j - Z i) c')
  have hdi : ‖dco (fun j => Z j - Z i) c' i‖ = ‖c i‖ := by
    simp [dco, gph_zero, hc']
  rw [hdi] at hb
  simpa only [hF] using hb

theorem riesz_gauss {N : ℕ} (Z : Fin N → Phase d) {δ : ℝ} (hδ : 0 < δ)
    (hZ : ∀ i j, i ≠ j → δ ≤ dist (Z i) (Z j)) (c : Fin N → ℂ) :
    (N * thetaGauss (N - 1) δ)⁻¹ * ∑ j, ‖c j‖ ^ 2 ≤
      ‖∑ j, c j • tfShift (Z j) (gaussWin d)‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp
  have hpos : 0 < (N : ℝ) * thetaGauss (N - 1) δ :=
    mul_pos (by exact_mod_cast hN) (thetaGauss_pos _ _)
  rw [inv_mul_le_iff₀ hpos]
  calc ∑ j, ‖c j‖ ^ 2 ≤ ∑ _j : Fin N, thetaGauss (N - 1) δ *
        ‖∑ j, c j • tfShift (Z j) (gaussWin d)‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => norm_sq_coeff_le Z hδ hZ c i
    _ = _ := by simp [Finset.sum_const, mul_assoc]

/-- Proposition 4.2 (eq:gauss-k). -/
theorem inv_le_gramEig {N : ℕ} (Z : Fin N → Phase d) {δ : ℝ} (hδ : 0 < δ)
    (hZ : ∀ i j, i ≠ j → δ ≤ dist (Z i) (Z j)) (k : Fin N) :
    ((k.val + 1) * thetaGauss k δ)⁻¹ ≤ gramEig (fun i => tfShift (Z i) (gaussWin d)) k := by
  classical
  have hk : k.val + 1 ≤ N := k.isLt
  set e : Fin (k.val + 1) ↪ Fin N := Fin.castLEEmb hk
  refine le_gramEig_of_riesz_on _ k (univ.map e) (by simp) fun c hc => ?_
  have hsub : ∀ f : Fin N → ℝ, (∀ j, j ∉ univ.map e → f j = 0) →
      ∑ j, f j = ∑ t, f (e t) := by
    intro f hf
    rw [← Finset.sum_map univ e f]
    exact (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => hf j hj).symm
  have hsubH : ∑ j, c j • tfShift (Z j) (gaussWin d) =
      ∑ t, c (e t) • tfShift (Z (e t)) (gaussWin d) := by
    rw [← Finset.sum_map univ e (fun j => c j • tfShift (Z j) (gaussWin d))]
    exact (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by simp [hc j hj]).symm
  rw [hsub _ fun j hj => by simp [hc j hj], hsubH]
  have := riesz_gauss (fun t => Z (e t)) hδ
    (fun i j hij => hZ _ _ (fun h => hij (e.injective h))) (fun t => c (e t))
  simpa using this

end Gauss

namespace Gauss

theorem thetaGauss_le (k : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    thetaGauss k δ ≤ (δ ^ (2 * k))⁻¹ * thetaGauss k 1 := by
  rw [thetaGauss, thetaGauss, Finset.mul_sum]
  refine Finset.sum_le_sum fun ℓ hℓ => ?_
  have hℓk : ℓ ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hℓ)
  have h1 : δ ^ (2 * k) ≤ δ ^ (2 * ℓ) := pow_le_pow_of_le_one hδ.le hδ1 (by omega)
  have h2 : 0 < δ ^ (2 * k) := by positivity
  simp only [one_pow, mul_one]
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, ← mul_assoc, mul_comm (δ ^ (2 * k))⁻¹]
  gcongr

end Gauss

end HRT

end

end
