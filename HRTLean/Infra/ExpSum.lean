module

public import Mathlib

/-!
# Lower bound for exponential sums with separated frequencies (core of Theorem 3.3)

Not a frozen anchor. Used by the provider of Theorem 3.3 (`thm:gram-projections`).

`expSum_lower_bound`: for `δ`-separated `ν_1, …, ν_N ∈ ℝ^n` and `c ∈ ℂ^N`,
`∫_{[-s,s]^n} |∑ c_k e^{2πi⟪ν_k, x⟫}|² dx ≥
(1/N) (2s/(N+1)²)^n (1 + √n N/(4sδ))^{-2(N-1)} ∑ |c_k|²`.
This is the paper's bound for `‖F‖²_{L²(Q)}` (L431-L494) with `s = r/√(2d)`, `n = 2d`.

Source route: the cutoff `φ(w) = ∏ cos^N(π w_ℓ/(2s))` on `Q`, the test functions
`ψ_i = e_{ν_i} ∏_{j≠i} (I + D_{e_ij}/|ν_i - ν_j|) φ` and integration by parts.

Lean (no derivatives in several variables): on `Q`, `φ = ∑_q A_q e^{-2πi⟪Ξ_q, x⟫}` (binomial
expansion, `gk_zero_eq_cos`), and `conj ψ_i` is defined directly by its expansion
`psibar = e_{-ν_i} ∑_q A_q m_i(Ξ_q) e_{-Ξ_q}` with the multiplier polynomial `m_i` (`mpoly`). The
identity `∫_Q F · psibar_i = c_i ∫_Q φ` reduces, by the product structure of `Q`, to the
one-variable identity `λ_η(k+1) = η λ_η(k)` (`lam1_succ`): the fundamental theorem of calculus
on `[-s, s]`, with vanishing boundary terms because `∑_q (-1)^q C(N,q) p(q) = 0` for `deg p < N`
(`alternating_sum_choose_pow`). The bounds `∫ φ ≥ (2s/(N+1))^n` (`integral_cos_pow_ge`, via
`cos(πt/(2s)) ≥ 1 - |t|/s`) and `|psibar_i| ≤ (1 + √n N/(4sδ))^{N-1}` (`norm_psibar_le`) are the
source's, and Cauchy–Schwarz on `Q` finishes as in the source. This formulation of the test
functions is part (b) of route PR-14 in `docs/DEVIATIONS.md`.
-/

public section

noncomputable section

open Real Complex MeasureTheory Finset

namespace HRT.ExpSum

/-- Binomial weights `a_q = 2^{-N} C(N,q)`. -/
noncomputable def bw (N q : ℕ) : ℝ := (N.choose q : ℝ) / 2 ^ N

/-- Frequencies `ξ_q = (N - 2q)/(4s)` of `cos^N(π t / (2s))`. -/
noncomputable def bf (N : ℕ) (s : ℝ) (q : ℕ) : ℝ := ((N : ℝ) - 2 * q) / (4 * s)

/-- `g_k(t) = ∑_{q ≤ N} a_q ξ_q^k e^{-2πi ξ_q t}`. -/
noncomputable def gk (N : ℕ) (s : ℝ) (k : ℕ) (t : ℝ) : ℂ :=
  ∑ q ∈ range (N + 1), ((bw N q * bf N s q ^ k : ℝ) : ℂ) *
    Complex.exp (-(2 * π * I * ((bf N s q * t : ℝ) : ℂ)))

theorem alternating_sum_choose_pow {N k : ℕ} (hk : k < N) (y : ℝ) :
    ∑ q ∈ range (N + 1), ((-1 : ℝ) ^ q * N.choose q) * (y + q) ^ k = 0 := by
  have h := congrFun (fwdDiff_iter_pow_eq_zero_of_lt (R := ℝ) hk) y
  rw [fwdDiff_iter_eq_sum_shift] at h
  simp only [Pi.zero_apply, nsmul_eq_mul, mul_one, zsmul_eq_mul] at h
  have h' : ∑ q ∈ range (N + 1), ((-1 : ℝ) ^ q * N.choose q) * (y + q) ^ k =
      (-1) ^ N * ∑ q ∈ range (N + 1),
        (((-1 : ℤ) ^ (N - q) * N.choose q : ℤ) : ℝ) * (y + q) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hqN : q ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    push_cast
    have : ((-1 : ℝ) ^ N) * (-1) ^ (N - q) = (-1) ^ q := by
      rw [← pow_add]
      have : N + (N - q) = q + 2 * (N - q) := by omega
      rw [this, pow_add, pow_mul]
      simp
    rw [← this]
    ring
  rw [h', h, mul_zero]

theorem gk_boundary {N : ℕ} {s : ℝ} (hs : s ≠ 0) {k : ℕ} (hk : k < N) (σ : ℝ)
    (hσ : σ = 1 ∨ σ = -1) : gk N s k (σ * s) = 0 := by
  have hterm : ∀ q : ℕ, bw N q * bf N s q ^ k =
      ((-2) ^ k / (2 ^ N * (4 * s) ^ k)) * (N.choose q * (-(N : ℝ) / 2 + q) ^ k) := fun q => by
    unfold bw bf
    rw [div_pow, show ((N : ℝ) - 2 * q) = (-2) * (-(N : ℝ) / 2 + q) by ring, mul_pow]
    field_simp
  have hsig : Complex.exp ((σ * π : ℝ) * I) = -1 := by
    rcases hσ with rfl | rfl
    · simp
    · push_cast
      rw [show (-1 : ℂ) * π * I = -(π * I) by ring, Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
  have hexp : ∀ q : ℕ, Complex.exp (-(2 * π * I * ((bf N s q * (σ * s) : ℝ) : ℂ))) =
      Complex.exp (-(σ * π * N / 2 : ℝ) * I) * (-1 : ℂ) ^ q := by
    intro q
    rw [← hsig, ← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1
    unfold bf
    push_cast
    field_simp
    ring
  have h0 : ∑ q ∈ range (N + 1), ((-1 : ℂ) ^ q * N.choose q) * (-(N : ℂ) / 2 + q) ^ k = 0 := by
    exact_mod_cast alternating_sum_choose_pow hk (-(N : ℝ) / 2)
  unfold gk
  simp_rw [hexp, hterm]
  calc _ = Complex.exp (-(σ * π * N / 2 : ℝ) * I) * (((-2) ^ k / (2 ^ N * (4 * s) ^ k) : ℝ) : ℂ) *
        ∑ q ∈ range (N + 1), ((-1 : ℂ) ^ q * N.choose q) * (-(N : ℂ) / 2 + q) ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          push_cast
          ring
    _ = 0 := by rw [h0, mul_zero]

theorem hasDerivAt_gk (N : ℕ) (s : ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (gk N s k) (-(2 * π * I) * gk N s (k + 1) t) t := by
  unfold gk
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro q _
  have h1 : HasDerivAt (fun t : ℝ => -(2 * π * I * ((bf N s q * t : ℝ) : ℂ)))
      (-(2 * π * I * (bf N s q : ℂ))) t := by
    have := ((hasDerivAt_id (t : ℝ)).ofReal_comp).const_mul (bf N s q : ℂ)
    have := this.const_mul (2 * π * I)
    convert this.neg using 1
    · ext t; simp
    · simp
  have h2 := (h1.cexp).const_mul ((bw N q * bf N s q ^ k : ℝ) : ℂ)
  convert h2 using 1
  push_cast
  ring

/-- `J₁(ζ) = ∫_{-s}^{s} e^{2πi ζ t} dt`. -/
noncomputable def J1 (s ζ : ℝ) : ℂ := ∫ t in -s..s, Complex.exp (2 * π * I * ((ζ * t : ℝ) : ℂ))

/-- `λ_η(k) = ∑_q a_q ξ_q^k J₁(η - ξ_q)`. -/
noncomputable def lam1 (N : ℕ) (s η : ℝ) (k : ℕ) : ℂ :=
  ∑ q ∈ range (N + 1), ((bw N q * bf N s q ^ k : ℝ) : ℂ) * J1 s (η - bf N s q)

theorem continuous_gk (N : ℕ) (s : ℝ) (k : ℕ) : Continuous (gk N s k) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_gk N s k t).continuousAt

theorem lam1_eq_integral (N : ℕ) (s η : ℝ) (k : ℕ) :
    lam1 N s η k = ∫ t in -s..s, Complex.exp (2 * π * I * ((η * t : ℝ) : ℂ)) * gk N s k t := by
  unfold lam1 J1 gk
  simp_rw [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun q _ => ?_
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    ext t
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  · intro q _
    apply Continuous.intervalIntegrable
    fun_prop

theorem lam1_succ {N : ℕ} {s : ℝ} (hs : s ≠ 0) (η : ℝ) {k : ℕ} (hk : k < N) :
    lam1 N s η (k + 1) = η * lam1 N s η k := by
  rw [lam1_eq_integral, lam1_eq_integral]
  set e : ℝ → ℂ := fun t => Complex.exp (2 * π * I * ((η * t : ℝ) : ℂ))
  have he : ∀ t, HasDerivAt e (2 * π * I * η * e t) t := fun t => by
    have := (((hasDerivAt_id t).ofReal_comp).const_mul (2 * π * I * (η : ℂ))).cexp
    convert this using 1
    · ext t; simp [e]; ring_nf
    · simp [e]; ring_nf
  have hderiv : ∀ t ∈ Set.uIcc (-s) s, HasDerivAt (fun t => e t * gk N s k t)
      (2 * π * I * η * (e t * gk N s k t) - 2 * π * I * (e t * gk N s (k + 1) t)) t := by
    intro t _
    convert (he t).mul (hasDerivAt_gk N s k t) using 1
    ring
  have hcont : Continuous fun t => 2 * π * I * η * (e t * gk N s k t) -
      2 * π * I * (e t * gk N s (k + 1) t) := by
    have := continuous_gk N s k
    have := continuous_gk N s (k + 1)
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable (-s) s)
  have hb1 : gk N s k s = 0 := by simpa using gk_boundary hs hk 1 (Or.inl rfl)
  have hb2 : gk N s k (-s) = 0 := by simpa using gk_boundary hs hk (-1) (Or.inr rfl)
  rw [hb1, hb2, mul_zero, mul_zero, sub_zero] at hftc
  have hi1 : IntervalIntegrable (fun t => e t * gk N s k t) volume (-s) s := by
    have := continuous_gk N s k
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hi2 : IntervalIntegrable (fun t => e t * gk N s (k + 1) t) volume (-s) s := by
    have := continuous_gk N s (k + 1)
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_sub (hi1.const_mul _) (hi2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
  have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have := sub_eq_zero.mp hftc
  rw [mul_assoc] at this
  exact (mul_left_cancel₀ h2pi this).symm

theorem lam1_eq_pow {N : ℕ} {s : ℝ} (hs : s ≠ 0) (η : ℝ) {k : ℕ} (hk : k ≤ N) :
    lam1 N s η k = η ^ k * lam1 N s η 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [lam1_succ hs η (by omega), ih (by omega)]
    ring

section Multi

variable {n : ℕ}

/-- The cube `[-s, s]^n` in coordinates. -/
@[expose] def cube (n : ℕ) (s : ℝ) : Set (Fin n → ℝ) := Set.univ.pi fun _ => Set.Icc (-s) s

/-- `x ↦ e^{2πi ⟪ζ, x⟫}`. -/
@[expose] noncomputable def ex (ζ : EuclideanSpace ℝ (Fin n)) (x : Fin n → ℝ) : ℂ :=
  Complex.exp (2 * π * I * ((inner ℝ ζ (WithLp.toLp 2 x) : ℝ) : ℂ))

theorem inner_toLp (ζ : EuclideanSpace ℝ (Fin n)) (x : Fin n → ℝ) :
    inner ℝ ζ (WithLp.toLp 2 x) = ∑ ℓ, ζ ℓ * x ℓ := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  simp [mul_comm]

theorem ex_eq_prod (ζ : EuclideanSpace ℝ (Fin n)) (x : Fin n → ℝ) :
    ex ζ x = ∏ ℓ, Complex.exp (2 * π * I * ((ζ ℓ * x ℓ : ℝ) : ℂ)) := by
  rw [ex, inner_toLp, ← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum]

theorem integral_cube_prod {s : ℝ} (hs : 0 ≤ s) (h : Fin n → ℝ → ℂ) :
    ∫ x in cube n s, ∏ ℓ, h ℓ (x ℓ) = ∏ ℓ, ∫ t in -s..s, h ℓ t := by
  rw [cube, volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]
  refine Finset.prod_congr rfl fun ℓ _ => ?_
  rw [intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]

/-- `J(ζ) = ∫_{[-s,s]^n} e^{2πi⟪ζ,x⟫} dx`. -/
noncomputable def Jn (s : ℝ) (ζ : EuclideanSpace ℝ (Fin n)) : ℂ := ∫ x in cube n s, ex ζ x

theorem Jn_eq_prod {s : ℝ} (hs : 0 ≤ s) (ζ : EuclideanSpace ℝ (Fin n)) :
    Jn s ζ = ∏ ℓ, J1 s (ζ ℓ) := by
  rw [Jn]
  simp_rw [ex_eq_prod]
  exact integral_cube_prod hs (fun ℓ t => Complex.exp (2 * π * I * ((ζ ℓ * t : ℝ) : ℂ)))

/-- Multi-indices `q ∈ {0,…,N}^n`. -/
def mIdx (n N : ℕ) : Finset (Fin n → ℕ) := Fintype.piFinset fun _ => range (N + 1)

/-- `A_q = ∏ a_{q_ℓ}`. -/
noncomputable def Aw (N : ℕ) (q : Fin n → ℕ) : ℝ := ∏ ℓ, bw N (q ℓ)

/-- `Ξ_q = (ξ_{q_ℓ})_ℓ`. -/
noncomputable def Xi (N : ℕ) (s : ℝ) (q : Fin n → ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun ℓ => bf N s (q ℓ)

/-- `Λ_η(g) = ∑_q A_q g(Ξ_q) J(η - Ξ_q)`. -/
noncomputable def Lam (N : ℕ) (s : ℝ) (η : EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → ℝ) : ℂ :=
  ∑ q ∈ mIdx n N, ((Aw N q * g (Xi N s q) : ℝ) : ℂ) * Jn s (η - Xi N s q)

theorem Lam_monomial {N : ℕ} {s : ℝ} (hs : 0 ≤ s) (η : EuclideanSpace ℝ (Fin n))
    (α : Fin n → ℕ) :
    Lam N s η (fun ξ => ∏ ℓ, ξ ℓ ^ α ℓ) = ∏ ℓ, lam1 N s (η ℓ) (α ℓ) := by
  classical
  simp only [lam1]
  rw [Finset.prod_univ_sum, Lam, mIdx]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Jn_eq_prod hs, Aw, ← Finset.prod_mul_distrib]
  push_cast
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ℓ _ => ?_
  simp [Xi]

theorem Lam_add {N : ℕ} {s : ℝ} (η : EuclideanSpace ℝ (Fin n)) {ι : Type*} (t : Finset ι)
    (g : ι → EuclideanSpace ℝ (Fin n) → ℝ) :
    Lam N s η (fun ξ => ∑ i ∈ t, g i ξ) = ∑ i ∈ t, Lam N s η (g i) := by
  simp only [Lam, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem Lam_smul {N : ℕ} {s : ℝ} (η : EuclideanSpace ℝ (Fin n)) (a : ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    Lam N s η (fun ξ => a * g ξ) = a * Lam N s η g := by
  simp only [Lam, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  push_cast
  ring

theorem Lam_poly {N : ℕ} {s : ℝ} (hs : 0 < s) (η : EuclideanSpace ℝ (Fin n))
    (p : MvPolynomial (Fin n) ℝ) (hp : ∀ v ∈ p.support, ∀ ℓ, v ℓ ≤ N) :
    Lam N s η (fun ξ => MvPolynomial.eval (fun ℓ => ξ ℓ) p) =
      (MvPolynomial.eval (fun ℓ => η ℓ) p : ℂ) * Lam N s η (fun _ => 1) := by
  have hmono : ∀ v ∈ p.support, Lam N s η (fun ξ => MvPolynomial.eval (fun ℓ => ξ ℓ)
      (MvPolynomial.monomial v (p.coeff v))) =
      (MvPolynomial.eval (fun ℓ => η ℓ) (MvPolynomial.monomial v (p.coeff v)) : ℂ) *
        Lam N s η (fun _ => 1) := by
    intro v hv
    have hv' : ∀ ξ : EuclideanSpace ℝ (Fin n), (v.prod fun ℓ e => ξ ℓ ^ e) = ∏ ℓ, ξ ℓ ^ v ℓ :=
      fun ξ => Finsupp.prod_fintype _ _ (fun _ => pow_zero _)
    simp only [MvPolynomial.eval_monomial]
    simp_rw [hv']
    rw [Lam_smul, Lam_monomial hs.le]
    have h1 : Lam N s η (fun _ => (1 : ℝ)) = ∏ ℓ, lam1 N s (η ℓ) 0 := by
      have := Lam_monomial (N := N) hs.le η (fun _ => 0)
      simpa using this
    rw [h1]
    have h2 : ∀ ℓ, lam1 N s (η ℓ) (v ℓ) = (η ℓ : ℂ) ^ v ℓ * lam1 N s (η ℓ) 0 := fun ℓ =>
      lam1_eq_pow hs.ne' _ (hp v hv ℓ)
    simp_rw [h2, Finset.prod_mul_distrib]
    push_cast
    ring
  conv_lhs => rw [MvPolynomial.as_sum p]
  simp only [map_sum]
  rw [Lam_add, Finset.sum_congr rfl hmono, ← Finset.sum_mul]
  conv_rhs => rw [MvPolynomial.as_sum p]
  simp only [map_sum, Complex.ofReal_sum]

end Multi

section Poly

variable {n N : ℕ}

theorem inner_euclid (a ξ : EuclideanSpace ℝ (Fin n)) : inner ℝ a ξ = ∑ ℓ, a ℓ * ξ ℓ := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  simp [mul_comm]

/-- The multiplier `m_i(ξ) = ∏_{j ≠ i} (1 + ⟪ν_i - ν_j, ξ⟫ / |ν_i - ν_j|²)` as a polynomial. -/
noncomputable def mpoly (ν : Fin N → EuclideanSpace ℝ (Fin n)) (i : Fin N) :
    MvPolynomial (Fin n) ℝ :=
  ∏ j ∈ univ.erase i, (1 + ∑ ℓ, MvPolynomial.C ((ν i - ν j) ℓ / ‖ν i - ν j‖ ^ 2) *
    MvPolynomial.X ℓ)

theorem eval_mpoly (ν : Fin N → EuclideanSpace ℝ (Fin n)) (i : Fin N)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    MvPolynomial.eval (fun ℓ => ξ ℓ) (mpoly ν i) =
      ∏ j ∈ univ.erase i, (1 + inner ℝ (ν i - ν j) ξ / ‖ν i - ν j‖ ^ 2) := by
  simp only [mpoly, map_prod, map_add, map_one, map_sum, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [inner_euclid, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  ring

theorem mpoly_degree (ν : Fin N → EuclideanSpace ℝ (Fin n)) (i : Fin N) :
    ∀ v ∈ (mpoly ν i).support, ∀ ℓ, v ℓ ≤ N := by
  intro v hv ℓ
  refine (MvPolynomial.monomial_le_degreeOf ℓ hv).trans
    ((MvPolynomial.degreeOf_le_totalDegree _ ℓ).trans ?_)
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  have h1 : ∀ j ∈ univ.erase i, (1 + ∑ ℓ, MvPolynomial.C ((ν i - ν j) ℓ / ‖ν i - ν j‖ ^ 2) *
      (MvPolynomial.X ℓ : MvPolynomial (Fin n) ℝ)).totalDegree ≤ 1 := by
    intro j _
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · simp
    · refine MvPolynomial.totalDegree_finsetSum_le fun ℓ _ => ?_
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      simp [MvPolynomial.totalDegree_X]
  refine (Finset.sum_le_sum h1).trans ?_
  simp

theorem eval_mpoly_sub (ν : Fin N → EuclideanSpace ℝ (Fin n)) (hν : Function.Injective ν)
    (i k : Fin N) :
    MvPolynomial.eval (fun ℓ => (ν k - ν i) ℓ) (mpoly ν i) = if k = i then 1 else 0 := by
  rw [eval_mpoly]
  split_ifs with hki
  · subst hki
    simp
  · apply Finset.prod_eq_zero (i := k) (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ _⟩)
    have hne : ν i - ν k ≠ 0 := sub_ne_zero.mpr (hν.ne (Ne.symm hki))
    have hn : ‖ν i - ν k‖ ^ 2 ≠ 0 := by positivity
    rw [show ν k - ν i = -(ν i - ν k) by abel, inner_neg_right, real_inner_self_eq_norm_sq]
    field_simp
    ring

theorem abs_eval_mpoly_le (ν : Fin N → EuclideanSpace ℝ (Fin n)) {δ : ℝ} (hδ : 0 < δ)
    (hν : ∀ i j, i ≠ j → δ ≤ dist (ν i) (ν j)) (i : Fin N) {K : ℝ} (hK : 0 ≤ K)
    (ξ : EuclideanSpace ℝ (Fin n)) (hξ : ‖ξ‖ ≤ K) :
    |MvPolynomial.eval (fun ℓ => ξ ℓ) (mpoly ν i)| ≤ (1 + K / δ) ^ (N - 1) := by
  rw [eval_mpoly, Finset.abs_prod]
  have hcard : (univ.erase i).card = N - 1 := by simp
  rw [← hcard, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) (fun j hj => ?_)
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  have hd : δ ≤ ‖ν i - ν j‖ := by rw [← dist_eq_norm]; exact hν i j (Ne.symm hji)
  have hpos : 0 < ‖ν i - ν j‖ := lt_of_lt_of_le hδ hd
  refine (abs_add_le _ _).trans ?_
  rw [abs_one, abs_div, abs_of_pos (by positivity : 0 < ‖ν i - ν j‖ ^ 2)]
  gcongr 1 + ?_
  calc |inner ℝ (ν i - ν j) ξ| / ‖ν i - ν j‖ ^ 2 ≤ ‖ν i - ν j‖ * ‖ξ‖ / ‖ν i - ν j‖ ^ 2 := by
        gcongr
        exact abs_real_inner_le_norm _ _
    _ = ‖ξ‖ / ‖ν i - ν j‖ := by field_simp
    _ ≤ K / δ := by
        gcongr

end Poly

theorem gk_zero_eq_cos (N : ℕ) {s : ℝ} (hs : s ≠ 0) (t : ℝ) :
    gk N s 0 t = ((Real.cos (π * t / (2 * s)) ^ N : ℝ) : ℂ) := by
  have hcos : ((Real.cos (π * t / (2 * s)) : ℝ) : ℂ) =
      (Complex.exp ((π * t / (2 * s) : ℝ) * I) +
        Complex.exp (-((π * t / (2 * s) : ℝ) * I))) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
    ring_nf
  push_cast [hcos]
  rw [div_pow, add_pow, Finset.sum_div]
  unfold gk bw
  refine Finset.sum_congr rfl fun q hq => ?_
  have hqN : q ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
  rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add]
  have : Complex.exp (-(2 * π * I * ((bf N s q * t : ℝ) : ℂ))) =
      Complex.exp (q * ((π * t / (2 * s) : ℝ) * I) +
        (N - q : ℕ) * (-((π * t / (2 * s) : ℝ) * I))) := by
    congr 1
    unfold bf
    push_cast [Nat.cast_sub hqN]
    field_simp
    ring
  rw [this]
  push_cast
  ring

theorem one_sub_le_cos {s t : ℝ} (hs : 0 < s) (ht0 : 0 ≤ t) (hts : t ≤ s) :
    1 - t / s ≤ Real.cos (π * t / (2 * s)) := by
  have hx0 : 0 ≤ π / 2 - π * t / (2 * s) := by
    rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_pos]
  have hx1 : π / 2 - π * t / (2 * s) ≤ π / 2 := by
    have : 0 ≤ π * t / (2 * s) := by positivity
    linarith
  have h := Real.mul_le_sin hx0 hx1
  rw [Real.sin_pi_div_two_sub] at h
  convert h using 1
  field_simp

theorem integral_one_sub_pow {s : ℝ} (hs : 0 < s) (N : ℕ) :
    ∫ t in (0 : ℝ)..s, (1 - t / s) ^ N = s / (N + 1) := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) s,
      HasDerivAt (fun t => -(s / (N + 1)) * (1 - t / s) ^ (N + 1))
      ((1 - t / s) ^ N) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => 1 - t / s) (-(1 / s)) t := by
      simpa using ((hasDerivAt_id t).div_const s).const_sub 1
    convert (h1.pow (N + 1)).const_mul (-(s / (N + 1))) using 1
    field_simp
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [div_self hs.ne']

theorem integral_cos_pow_ge {s : ℝ} (hs : 0 < s) (N : ℕ) :
    2 * s / (N + 1) ≤ ∫ t in -s..s, Real.cos (π * t / (2 * s)) ^ N := by
  have hc : Continuous fun t : ℝ => Real.cos (π * t / (2 * s)) ^ N := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have hneg : ∫ t in -s..0, Real.cos (π * t / (2 * s)) ^ N =
      ∫ t in (0 : ℝ)..s, Real.cos (π * t / (2 * s)) ^ N := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := s)
      (fun t => Real.cos (π * t / (2 * s)) ^ N)
    simp only [neg_zero] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [show π * -t / (2 * s) = -(π * t / (2 * s)) by ring, Real.cos_neg]
  rw [hneg]
  have hle : s / (N + 1) ≤ ∫ t in (0 : ℝ)..s, Real.cos (π * t / (2 * s)) ^ N := by
    refine (integral_one_sub_pow hs N).symm.le.trans ?_
    refine intervalIntegral.integral_mono_on hs.le (Continuous.intervalIntegrable (by fun_prop) _ _)
      (hc.intervalIntegrable _ _) fun t ht => ?_
    have h1 : 0 ≤ 1 - t / s := by
      rw [sub_nonneg, div_le_one hs]; exact ht.2
    exact pow_le_pow_left₀ h1 (one_sub_le_cos hs ht.1 ht.2) N
  rw [show 2 * s / (N + 1) = s / (N + 1) + s / (N + 1) by ring]
  exact add_le_add hle hle

section Assemble

variable {n N : ℕ}

theorem ex_mul (a b : EuclideanSpace ℝ (Fin n)) (x : Fin n → ℝ) :
    ex a x * ex b x = ex (a + b) x := by
  simp only [ex, ← Complex.exp_add, inner_add_left]
  congr 1
  push_cast
  ring

theorem norm_ex (ζ : EuclideanSpace ℝ (Fin n)) (x : Fin n → ℝ) : ‖ex ζ x‖ = 1 := by
  rw [ex, Complex.norm_exp]
  simp

theorem continuous_ex (ζ : EuclideanSpace ℝ (Fin n)) : Continuous (ex ζ) := by
  unfold ex
  have : Continuous fun x : Fin n → ℝ => inner ℝ ζ (WithLp.toLp 2 x) :=
    continuous_const.inner (PiLp.continuous_toLp 2 _)
  fun_prop

theorem isCompact_cube (s : ℝ) : IsCompact (cube n s) :=
  isCompact_univ_pi fun _ => isCompact_Icc

theorem integrableOn_cube {s : ℝ} {E : Type*} [NormedAddCommGroup E] {g : (Fin n → ℝ) → E}
    (hg : Continuous g) : IntegrableOn g (cube n s) :=
  hg.continuousOn.integrableOn_compact (isCompact_cube s)

theorem measureReal_cube {s : ℝ} (hs : 0 ≤ s) : volume.real (cube n s) = (2 * s) ^ n := by
  rw [measureReal_def, cube, Set.pi_univ_Icc, Real.volume_Icc_pi]
  simp only [sub_neg_eq_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith), two_mul]

theorem sum_Aw (N : ℕ) : ∑ q ∈ mIdx n N, Aw N q = 1 := by
  classical
  simp only [mIdx, Aw]
  rw [← Finset.prod_univ_sum (fun _ => range (N + 1)) (fun _ q => bw N q)]
  have : ∑ q ∈ range (N + 1), bw N q = 1 := by
    simp only [bw, ← Finset.sum_div]
    rw [← Nat.cast_sum, Nat.sum_range_choose]
    push_cast
    exact div_self (by positivity)
  simp [this]

theorem Aw_nonneg (N : ℕ) (q : Fin n → ℕ) : 0 ≤ Aw N q :=
  Finset.prod_nonneg fun _ _ => by unfold bw; positivity

theorem norm_Xi_le {s : ℝ} (hs : 0 < s) {q : Fin n → ℕ} (hq : q ∈ mIdx n N) :
    ‖Xi N s q‖ ≤ Real.sqrt n * N / (4 * s) := by
  rw [EuclideanSpace.norm_eq]
  have hb : ∀ ℓ, ‖(Xi N s q) ℓ‖ ^ 2 ≤ (N / (4 * s)) ^ 2 := by
    intro ℓ
    have hqℓ : q ℓ ≤ N := by
      have := Fintype.mem_piFinset.mp hq ℓ
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp this)
    simp only [Xi, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs, bf]
    rw [div_pow, div_pow]
    have h1 : ((N : ℝ) - 2 * q ℓ) ^ 2 ≤ (N : ℝ) ^ 2 := by
      have : (q ℓ : ℝ) ≤ N := by exact_mod_cast hqℓ
      have : (0 : ℝ) ≤ q ℓ := by positivity
      nlinarith
    exact div_le_div_of_nonneg_right h1 (by positivity)
  calc Real.sqrt (∑ ℓ, ‖(Xi N s q) ℓ‖ ^ 2) ≤ Real.sqrt (∑ _ℓ : Fin n, (N / (4 * s)) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun ℓ _ => hb ℓ)
    _ = Real.sqrt n * N / (4 * s) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
        ring

/-- The exponential sum `F(x) = ∑_k c_k e^{2πi⟪ν_k, x⟫}`. -/
@[expose] noncomputable def Fsum (c : Fin N → ℂ) (ν : Fin N → EuclideanSpace ℝ (Fin n))
    (x : Fin n → ℝ) : ℂ := ∑ k, c k * ex (ν k) x

/-- `conj ψ_i` on the cube: `e^{-2πi⟪ν_i, x⟫} ∑_q A_q m_i(Ξ_q) e^{-2πi⟪Ξ_q, x⟫}`. -/
noncomputable def psibar (s : ℝ) (ν : Fin N → EuclideanSpace ℝ (Fin n)) (i : Fin N)
    (x : Fin n → ℝ) : ℂ :=
  ∑ q ∈ mIdx n N, ((Aw N q * MvPolynomial.eval (fun ℓ => (Xi N s q) ℓ) (mpoly ν i) : ℝ) : ℂ) *
    ex (-(ν i + Xi N s q)) x

theorem integral_Fsum_mul_psibar {s : ℝ} (hs : 0 < s) (c : Fin N → ℂ)
    (ν : Fin N → EuclideanSpace ℝ (Fin n)) (hν : Function.Injective ν) (i : Fin N) :
    ∫ x in cube n s, Fsum c ν x * psibar s ν i x =
      c i * Lam N s (0 : EuclideanSpace ℝ (Fin n)) (fun _ => 1) := by
  have hint : ∀ ζ : EuclideanSpace ℝ (Fin n), Integrable (ex ζ) (volume.restrict (cube n s)) :=
    fun ζ => integrableOn_cube (continuous_ex ζ)
  have hexp : ∀ x, Fsum c ν x * psibar s ν i x = ∑ k, ∑ q ∈ mIdx n N,
      (c k * ((Aw N q * MvPolynomial.eval (fun ℓ => (Xi N s q) ℓ) (mpoly ν i) : ℝ) : ℂ)) *
        ex (ν k - ν i - Xi N s q) x := by
    intro x
    rw [Fsum, psibar, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [show ν k - ν i - Xi N s q = ν k + -(ν i + Xi N s q) by abel, ← ex_mul]
    ring
  simp_rw [hexp]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun q _ => (hint _).const_mul _]
  have hk : ∀ k, ∫ x in cube n s, ∑ q ∈ mIdx n N,
      (c k * ((Aw N q * MvPolynomial.eval (fun ℓ => (Xi N s q) ℓ) (mpoly ν i) : ℝ) : ℂ)) *
        ex (ν k - ν i - Xi N s q) x =
      c k * Lam N s (ν k - ν i) (fun ξ => MvPolynomial.eval (fun ℓ => ξ ℓ) (mpoly ν i)) := by
    intro k
    rw [integral_finsetSum _ fun q _ => (hint _).const_mul _, Lam, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [integral_const_mul, Jn, mul_assoc]
  simp_rw [hk]
  simp_rw [Lam_poly hs _ _ (mpoly_degree ν i), eval_mpoly_sub ν hν]
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
  simp

theorem norm_psibar_le {s : ℝ} (hs : 0 < s) (ν : Fin N → EuclideanSpace ℝ (Fin n)) {δ : ℝ}
    (hδ : 0 < δ) (hν : ∀ i j, i ≠ j → δ ≤ dist (ν i) (ν j)) (i : Fin N) (x : Fin n → ℝ) :
    ‖psibar s ν i x‖ ≤ (1 + Real.sqrt n * N / (4 * s) / δ) ^ (N - 1) := by
  rw [psibar]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ q ∈ mIdx n N, ‖((Aw N q * MvPolynomial.eval (fun ℓ => (Xi N s q) ℓ) (mpoly ν i) : ℝ) : ℂ) *
        ex (-(ν i + Xi N s q)) x‖
      ≤ ∑ q ∈ mIdx n N, Aw N q * (1 + Real.sqrt n * N / (4 * s) / δ) ^ (N - 1) := by
        refine Finset.sum_le_sum fun q hq => ?_
        rw [norm_mul, norm_ex, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Aw_nonneg N q)]
        gcongr
        · exact Aw_nonneg N q
        · exact abs_eval_mpoly_le ν hδ hν i (by positivity) _ (norm_Xi_le hs hq)
    _ = (1 + Real.sqrt n * N / (4 * s) / δ) ^ (N - 1) := by
        rw [← Finset.sum_mul, sum_Aw, one_mul]

theorem Lam_zero_one {s : ℝ} (hs : 0 < s) :
    Lam N s (0 : EuclideanSpace ℝ (Fin n)) (fun _ => 1) =
      (((∫ t in -s..s, Real.cos (π * t / (2 * s)) ^ N) ^ n : ℝ) : ℂ) := by
  have h := Lam_monomial (N := N) hs.le (0 : EuclideanSpace ℝ (Fin n)) (fun _ => 0)
  simp only [pow_zero, Finset.prod_const_one] at h
  rw [h]
  have h0 : lam1 N s 0 0 = ((∫ t in -s..s, Real.cos (π * t / (2 * s)) ^ N : ℝ) : ℂ) := by
    rw [lam1_eq_integral, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
    exact gk_zero_eq_cos N hs.ne' t
  simp only [PiLp.zero_apply, h0, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  push_cast
  rfl

end Assemble

section Final

variable {n N : ℕ}

theorem sq_integral_cube_le {s : ℝ} (hs : 0 < s) {g : (Fin n → ℝ) → ℝ} (hg : Continuous g) :
    (∫ x in cube n s, g x) ^ 2 ≤ (2 * s) ^ n * ∫ x in cube n s, g x ^ 2 := by
  set V := volume.real (cube n s)
  have hV : V = (2 * s) ^ n := measureReal_cube hs.le
  have hVpos : 0 < V := by rw [hV]; positivity
  set a := ∫ x in cube n s, g x
  set b := ∫ x in cube n s, g x ^ 2
  have h0 : 0 ≤ ∫ x in cube n s, (g x - a / V) ^ 2 :=
    setIntegral_nonneg_of_ae_restrict (by
      refine Filter.Eventually.of_forall fun x => ?_
      positivity) |>.trans_eq rfl
  have hexp : ∫ x in cube n s, (g x - a / V) ^ 2 = b - a ^ 2 / V := by
    have e : ∀ x, (g x - a / V) ^ 2 = g x ^ 2 - 2 * (a / V) * g x + (a / V) ^ 2 := fun x => by ring
    simp_rw [e]
    have hg2 : IntegrableOn (fun x => g x ^ 2) (cube n s) := integrableOn_cube (hg.pow 2)
    have hg1 : IntegrableOn (fun x => 2 * (a / V) * g x) (cube n s) :=
      integrableOn_cube (continuous_const.mul hg)
    have hsub : IntegrableOn (fun x => g x ^ 2 - 2 * (a / V) * g x) (cube n s) := hg2.sub hg1
    have hc : IntegrableOn (fun _ => (a / V) ^ 2) (cube n s) := integrableOn_cube continuous_const
    rw [integral_add hsub hc, integral_sub hg2 hg1, integral_const_mul, setIntegral_const,
      smul_eq_mul]
    change b - 2 * (a / V) * a + V * (a / V) ^ 2 = b - a ^ 2 / V
    field_simp
    ring
  rw [hexp] at h0
  rw [← hV]
  have : a ^ 2 / V ≤ b := by linarith
  rwa [div_le_iff₀ hVpos, mul_comm] at this

/-- Lower bound for exponential sums with `δ`-separated frequencies on the cube `[-s,s]^n`
(the core of Theorem 3.3). -/
theorem expSum_lower_bound (hN : 1 ≤ N) {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    (ν : Fin N → EuclideanSpace ℝ (Fin n)) (hν : ∀ i j, i ≠ j → δ ≤ dist (ν i) (ν j))
    (c : Fin N → ℂ) :
    1 / N * (2 * s / ((N : ℝ) + 1) ^ 2) ^ n /
        (1 + Real.sqrt n * N / (4 * s) / δ) ^ (2 * (N - 1)) * ∑ j, ‖c j‖ ^ 2 ≤
      ∫ x in cube n s, ‖Fsum c ν x‖ ^ 2 := by
  have hinj : Function.Injective ν := fun i j hij => by
    by_contra hne
    have := hν i j hne
    rw [hij, dist_self] at this
    linarith
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖c j‖ ^ 2)
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hsum : ∑ j, ‖c j‖ ^ 2 ≤ N * ‖c i‖ ^ 2 := by
    calc ∑ j, ‖c j‖ ^ 2 ≤ ∑ _j : Fin N, ‖c i‖ ^ 2 := Finset.sum_le_sum fun j _ => hi j (by simp)
      _ = N * ‖c i‖ ^ 2 := by simp
  set L := ∫ t in -s..s, Real.cos (π * t / (2 * s)) ^ N
  have hL : 2 * s / (N + 1) ≤ L := integral_cos_pow_ge hs N
  have hP : 0 < 2 * s / ((N : ℝ) + 1) := by positivity
  set M := (1 + Real.sqrt n * N / (4 * s) / δ) ^ (N - 1)
  have hM : 0 < M := by positivity
  set B := ∫ x in cube n s, ‖Fsum c ν x‖ ^ 2
  have hFc : Continuous (Fsum c ν) := by
    unfold Fsum
    have := fun k => continuous_ex (ν k)
    fun_prop
  have hψc : Continuous (psibar s ν i) := by
    unfold psibar
    have := fun q : Fin n → ℕ => continuous_ex (-(ν i + Xi N s q))
    fun_prop
  -- duality
  have hdual : ‖c i‖ * L ^ n ≤ M * ∫ x in cube n s, ‖Fsum c ν x‖ := by
    have h1 := integral_Fsum_mul_psibar hs c ν hinj i
    rw [Lam_zero_one hs] at h1
    have h2 : ‖c i‖ * L ^ n = ‖∫ x in cube n s, Fsum c ν x * psibar s ν i x‖ := by
      rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg (hP.le.trans hL) n)]
    rw [h2]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    have hi1 : IntegrableOn (fun x => ‖Fsum c ν x * psibar s ν i x‖) (cube n s) :=
      integrableOn_cube (by fun_prop)
    have hi2 : IntegrableOn (fun x => M * ‖Fsum c ν x‖) (cube n s) :=
      integrableOn_cube (by fun_prop)
    refine setIntegral_mono_on hi1 hi2 (MeasurableSet.univ_pi fun _ =>
        measurableSet_Icc) fun x _ => ?_
    rw [norm_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (norm_psibar_le hs ν hδ hν i x) (norm_nonneg _)
  have hcs := sq_integral_cube_le hs (g := fun x => ‖Fsum c ν x‖) (by fun_prop)
  -- combine
  have hkey : ‖c i‖ ^ 2 * (L ^ n) ^ 2 ≤ M ^ 2 * ((2 * s) ^ n * B) := by
    have h0 : 0 ≤ ‖c i‖ * L ^ n := by
      have : 0 ≤ L := hP.le.trans hL
      positivity
    calc ‖c i‖ ^ 2 * (L ^ n) ^ 2 = (‖c i‖ * L ^ n) ^ 2 := by ring
      _ ≤ (M * ∫ x in cube n s, ‖Fsum c ν x‖) ^ 2 := pow_le_pow_left₀ h0 hdual 2
      _ = M ^ 2 * (∫ x in cube n s, ‖Fsum c ν x‖) ^ 2 := by ring
      _ ≤ M ^ 2 * ((2 * s) ^ n * B) := by gcongr
  have hPL : (2 * s / ((N : ℝ) + 1)) ^ n ≤ L ^ n := pow_le_pow_left₀ hP.le hL n
  have hM2 : (1 + Real.sqrt n * N / (4 * s) / δ) ^ (2 * (N - 1)) = M ^ 2 := by
    rw [show 2 * (N - 1) = (N - 1) * 2 by ring, pow_mul]
  rw [hM2]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h2s : (0 : ℝ) < (2 * s) ^ n := by positivity
  set P := 2 * s / ((N : ℝ) + 1)
  have hfac : (2 * s / ((N : ℝ) + 1) ^ 2) ^ n = (P ^ n) ^ 2 / (2 * s) ^ n := by
    rw [show 2 * s / ((N : ℝ) + 1) ^ 2 = P ^ 2 / (2 * s) by
      simp only [P]; field_simp]
    rw [div_pow, ← pow_mul, ← pow_mul, mul_comm 2 n]
  have hPL2 : (P ^ n) ^ 2 ≤ (L ^ n) ^ 2 := pow_le_pow_left₀ (by positivity) hPL 2
  have hci : (∑ j, ‖c j‖ ^ 2) / N ≤ ‖c i‖ ^ 2 := by
    rw [div_le_iff₀ hNpos]; linarith
  have h1 : 1 / N * (2 * s / ((N : ℝ) + 1) ^ 2) ^ n / M ^ 2 * ∑ j, ‖c j‖ ^ 2 ≤
      ‖c i‖ ^ 2 * (L ^ n) ^ 2 / ((2 * s) ^ n * M ^ 2) := by
    rw [hfac]
    calc 1 / N * ((P ^ n) ^ 2 / (2 * s) ^ n) / M ^ 2 * ∑ j, ‖c j‖ ^ 2 =
          (∑ j, ‖c j‖ ^ 2) / N * (P ^ n) ^ 2 / ((2 * s) ^ n * M ^ 2) := by
          field_simp
      _ ≤ ‖c i‖ ^ 2 * (L ^ n) ^ 2 / ((2 * s) ^ n * M ^ 2) := by
          gcongr
  have h2 : ‖c i‖ ^ 2 * (L ^ n) ^ 2 / ((2 * s) ^ n * M ^ 2) ≤ B := by
    rw [div_le_iff₀ (by positivity)]
    linarith [hkey]
  exact h1.trans h2

end Final

end HRT.ExpSum

end

end
