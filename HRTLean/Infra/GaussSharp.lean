module

public import Mathlib
public import HRTLean.Frozen.Defs.EffExceptionalSet
public import HRTLean.Infra.GaussGram

/-!
# Taylor approximation of Gaussian shifts in d = 1

Not a frozen anchor. `V_m = span{t^ℓ g_1 : ℓ < m}` has dimension `m`, and the Taylor polynomial of
`e^{2π(a+ib)t}` gives `dist(π(z)g_1, V_m)² ≤ K (2π|z|)^{2m}` for `|z| ≤ 1` (route PR-17 in
`docs/DEVIATIONS.md`). Used by the provider of the sharpness part of Theorem 4.3.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Finset
open scoped ComplexConjugate

namespace HRT

variable {d : ℕ}

section Sharp
open Metric

namespace Gauss

theorem coeFn_finset_sum {ι : Type*} (s : Finset ι) (f : ι → L2 d) :
    ((∑ i ∈ s, f i : L2 d) : Rd d → ℂ) =ᵐ[volume] fun t => ∑ i ∈ s, (f i : Rd d → ℂ) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℂ 2 (volume : Measure (Rd d))
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with t h1 h2
    rw [h1, Pi.add_apply, h2]

theorem norm_sq_eq_integral (f : L2 d) : ‖f‖ ^ 2 = ∫ t, ‖(f : Rd d → ℂ) t‖ ^ 2 := by
  have h2 : (∫ t, inner ℂ ((f : Rd d → ℂ) t) ((f : Rd d → ℂ) t)) =
      ((∫ t, ‖(f : Rd d → ℂ) t‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only
    rw [RCLike.inner_apply', Complex.conj_mul']
    push_cast
    rfl
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def, h2]
  simp

theorem integrable_gauss_pi : Integrable (fun t : Rd d => Real.exp (-π * ‖t‖ ^ 2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Rd d)
    (b := (π : ℂ)) (by simp [Real.pi_pos]) 0 0).norm
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [zero_mul, add_zero, Complex.norm_exp]
  congr 1
  simp only [neg_mul, Complex.neg_re, ← Complex.ofReal_pow]
  norm_cast

/-- The dominating function `(1 + |t|)^p e^{c|t|} e^{-2π|t|²}`. -/
def domF (p : ℕ) (c : ℝ) (t : Rd d) : ℝ :=
  (1 + ‖t‖) ^ p * Real.exp (c * ‖t‖) * Real.exp (-2 * π * ‖t‖ ^ 2)

theorem domF_nonneg (p : ℕ) (c : ℝ) (t : Rd d) : 0 ≤ domF p c t := by
  unfold domF; positivity

theorem integrable_dom (p : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun t : Rd d => domF p c t) := by
  unfold domF
  set C := (p.factorial : ℝ) * Real.exp (1 + (1 + c) ^ 2 / (4 * π)) with hC
  refine (integrable_gauss_pi.const_mul C).mono' (by fun_prop) (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  set r := ‖t‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg t
  have h1 : (1 + r) ^ p ≤ p.factorial * Real.exp (1 + r) := by
    have := Real.pow_div_factorial_le_exp (x := 1 + r) (by positivity) p
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  have h2 : 1 + r + c * r + (-2 * π * r ^ 2) ≤ 1 + (1 + c) ^ 2 / (4 * π) + (-π * r ^ 2) := by
    have : (1 + c) * r ≤ (1 + c) ^ 2 / (4 * π) + π * r ^ 2 := by
      rw [div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (2 * π * r - (1 + c)), Real.pi_pos]
    linarith
  calc (1 + r) ^ p * Real.exp (c * r) * Real.exp (-2 * π * r ^ 2)
      ≤ p.factorial * Real.exp (1 + r) * Real.exp (c * r) * Real.exp (-2 * π * r ^ 2) := by
        gcongr
    _ = p.factorial * Real.exp (1 + r + c * r + (-2 * π * r ^ 2)) := by
        simp only [Real.exp_add]; ring
    _ ≤ p.factorial * Real.exp (1 + (1 + c) ^ 2 / (4 * π) + (-π * r ^ 2)) := by gcongr
    _ = C * Real.exp (-π * r ^ 2) := by rw [Real.exp_add, hC]; ring

theorem norm_rd_one (t : Rd 1) : ‖t‖ = |t 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

theorem norm_gfun_one_sq_le (t : Rd 1) : ‖gfun 1 t‖ ^ 2 ≤ 4 * Real.exp (-2 * π * ‖t‖ ^ 2) := by
  have h2 : (2 : ℝ) ^ (((1 : ℕ) : ℝ) / 4) ≤ 2 := by
    calc (2 : ℝ) ^ (((1 : ℕ) : ℝ) / 4) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  rw [gfun, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow]
  calc ((2 : ℝ) ^ (((1 : ℕ) : ℝ) / 4)) ^ 2 * Real.exp (-π * ‖t‖ ^ 2) ^ 2
      ≤ 2 ^ 2 * Real.exp (-π * ‖t‖ ^ 2) ^ 2 := by gcongr
    _ = 4 * Real.exp (-2 * π * ‖t‖ ^ 2) := by
        rw [sq (Real.exp _), ← Real.exp_add]; ring_nf

/-- `t ↦ t^ℓ g_1(t)`. -/
def hfun (ℓ : ℕ) (t : Rd 1) : ℂ := ((t 0 : ℝ) : ℂ) ^ ℓ * gfun 1 t

theorem memLp_hfun (ℓ : ℕ) : MemLp (hfun ℓ) 2 volume := by
  have hc : Continuous (hfun ℓ) := by unfold hfun gfun; fun_prop
  refine (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2 ?_
  refine ((integrable_dom (d := 1) (2 * ℓ) le_rfl).const_mul 4).mono'
    (by fun_prop) (ae_of_all _ fun t => ?_)
  simp only [domF, zero_mul, Real.exp_zero, mul_one]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hfun, norm_mul, mul_pow, norm_pow,
    Complex.norm_real, Real.norm_eq_abs]
  have h1 : (|t 0| ^ ℓ) ^ 2 ≤ (1 + ‖t‖) ^ (2 * ℓ) := by
    calc (|t 0| ^ ℓ) ^ 2 = |t 0| ^ (2 * ℓ) := by ring
      _ ≤ (1 + ‖t‖) ^ (2 * ℓ) := by
          gcongr
          rw [norm_rd_one]; linarith
  calc (|t 0| ^ ℓ) ^ 2 * ‖gfun 1 t‖ ^ 2 ≤
      (1 + ‖t‖) ^ (2 * ℓ) * (4 * Real.exp (-2 * π * ‖t‖ ^ 2)) :=
        mul_le_mul h1 (norm_gfun_one_sq_le t) (by positivity) (by positivity)
    _ = 4 * ((1 + ‖t‖) ^ (2 * ℓ) * Real.exp (-2 * π * ‖t‖ ^ 2)) := by ring

def hL (ℓ : ℕ) : L2 1 := (memLp_hfun ℓ).toLp

/-- `V = span{t^ℓ g_1 : ℓ < m}`. -/
def polyV (m : ℕ) : Submodule ℂ (L2 1) := Submodule.span ℂ (Set.range fun ℓ : Fin m => hL ℓ)

theorem linearIndependent_hL (m : ℕ) : LinearIndependent ℂ (fun ℓ : Fin m => hL ℓ) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc ℓ
  have hae : ∀ᵐ t ∂(volume : Measure (Rd 1)),
      ∑ i : Fin m, c i * ((t 0 : ℝ) : ℂ) ^ (i : ℕ) = 0 := by
    have h1 := coeFn_finset_sum (d := 1) Finset.univ (fun i : Fin m => c i • hL i)
    rw [hc] at h1
    filter_upwards [h1, Lp.coeFn_zero ℂ 2 (volume : Measure (Rd 1)),
      ae_all_iff.2 (fun i : Fin m => Lp.coeFn_smul (c i) (hL i)),
      ae_all_iff.2 (fun i : Fin m => MemLp.coeFn_toLp (memLp_hfun i))] with t h1 h0 hs hh
    have h3 : ∑ i : Fin m, c i * hfun i t = 0 := by
      rw [show (0 : ℂ) = (0 : Rd 1 → ℂ) t from rfl, ← h0, h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hs i, Pi.smul_apply, smul_eq_mul]
      rw [show hL i = (memLp_hfun i).toLp from rfl, hh i]
    have hg : gfun 1 t ≠ 0 := by
      rw [gfun]; exact_mod_cast (by positivity : (0 : ℝ) < _).ne'
    simp only [hfun, ← mul_assoc, ← Finset.sum_mul] at h3
    exact (mul_eq_zero.1 h3).resolve_right hg
  set P : Polynomial ℂ := ∑ i : Fin m, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ) with hPdef
  have hPeval : ∀ x : ℂ, P.eval x = ∑ i : Fin m, c i * x ^ (i : ℕ) := by
    intro x; simp [P, Polynomial.eval_finsetSum]
  have hP : P = 0 := by
    by_contra hP0
    have hS : Set.Finite {x : ℝ | P.eval (x : ℂ) = 0} := by
      refine (P.roots.toFinset.finite_toSet.preimage
        (Complex.ofReal_injective.injOn)).subset ?_
      intro x hx
      simp only [Set.mem_setOf_eq] at hx
      simp [Polynomial.mem_roots hP0, hx]
    have hinj : Function.Injective (fun t : Rd 1 => t 0) := by
      intro s t hst
      ext i
      rw [Fin.fin_one_eq_zero i]
      exact hst
    have hfin : Set.Finite {t : Rd 1 | P.eval ((t 0 : ℝ) : ℂ) = 0} :=
      hS.preimage (f := fun t : Rd 1 => t 0) hinj.injOn
    have hnull : volume {t : Rd 1 | P.eval ((t 0 : ℝ) : ℂ) = 0} = 0 := hfin.measure_zero _
    have hae' : ∀ᵐ t ∂(volume : Measure (Rd 1)), P.eval ((t 0 : ℝ) : ℂ) = 0 := by
      filter_upwards [hae] with t ht; rw [hPeval]; exact ht
    have huniv : volume (Set.univ : Set (Rd 1)) = 0 := by
      have h := measure_union_null hnull (ae_iff.1 hae')
      refine measure_mono_null (fun t _ => ?_) h
      by_cases ht : P.eval ((t 0 : ℝ) : ℂ) = 0
      · exact Or.inl ht
      · exact Or.inr ht
    exact (measure_ball_pos volume (0 : Rd 1) one_pos).ne'
      (measure_mono_null (Set.subset_univ _) huniv)
  have := congrArg (fun q : Polynomial ℂ => q.coeff (ℓ : ℕ)) hP
  simpa [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Fin.val_inj] using this

theorem finrank_polyV (m : ℕ) : Module.finrank ℂ (polyV m) = m := by
  rw [polyV, finrank_span_eq_card (linearIndependent_hL m), Fintype.card_fin]

theorem tfShift_gaussWin_one_ae (z : Phase 1) :
    (tfShift z (gaussWin 1) : Rd 1 → ℂ) =ᵐ[volume] fun t =>
      ((Real.exp (-π * ((WithLp.ofLp z).1 0) ^ 2) : ℝ) : ℂ) *
        Complex.exp (2 * π * cpx z 0 * ((t 0 : ℝ) : ℂ)) * gfun 1 t := by
  have hgz : (fun t => gaussWin 1 (t - (WithLp.ofLp z).1)) =ᵐ[volume]
      fun t => gfun 1 (t - (WithLp.ofLp z).1) :=
    (measurePreserving_sub_right volume _).quasiMeasurePreserving.ae_eq_comp gaussWin_ae
  filter_upwards [tfShift_apply_ae z (gaussWin 1), hgz] with t h1 h2
  rw [h1, h2]
  have key : ∀ (c A B C D E : ℂ), A + B = C + D + E →
      Complex.exp A * (c * Complex.exp B) =
        Complex.exp C * Complex.exp D * (c * Complex.exp E) := by
    intro c A B C D E h
    rw [mul_left_comm, ← Complex.exp_add, h, Complex.exp_add, Complex.exp_add]
    ring
  simp only [gfun, Complex.ofReal_mul, Complex.ofReal_exp]
  apply key
  have hn : ∀ s : Rd 1, ‖s‖ ^ 2 = (s 0) ^ 2 := fun s => by rw [norm_rd_one, sq_abs]
  have hi : inner ℝ (WithLp.ofLp z).2 t = (WithLp.ofLp z).2 0 * t 0 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one, mul_comm]
  rw [hi, hn, hn]
  simp only [cpx, PiLp.sub_apply]
  push_cast
  ring

/-- The Taylor approximant `e^{-π a²} ∑_{ℓ < m} (2π W)^ℓ / ℓ! · t^ℓ g_1` in `V`. -/
def vz (m : ℕ) (z : Phase 1) : L2 1 :=
  ∑ ℓ : Fin m, (((Real.exp (-π * ((WithLp.ofLp z).1 0) ^ 2) : ℝ) : ℂ) *
    (2 * π * cpx z 0) ^ (ℓ : ℕ) / ((ℓ : ℕ).factorial : ℂ)) • hL ℓ

theorem vz_mem (m : ℕ) (z : Phase 1) : vz m z ∈ polyV m :=
  Submodule.sum_mem _ fun ℓ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨ℓ, rfl⟩)

theorem norm_cpx_one (z : Phase 1) : ‖cpx z 0‖ = ‖z‖ := by
  have h := nsq_cpx z
  rw [nsq, Fin.sum_univ_one] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

/-- The constant `K = 4 ∫ (1+|t|)^{2m} e^{4π|t|} e^{-2π|t|²} + 1`. -/
def sharpK (m : ℕ) : ℝ := 4 * (∫ t : Rd 1, domF (2 * m) (4 * π) t) + 1

theorem sharpK_pos (m : ℕ) : 0 < sharpK m := by
  unfold sharpK
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
    (integral_nonneg fun t => domF_nonneg _ _ t)) one_pos

theorem norm_sub_vz_sq_le (m : ℕ) (z : Phase 1) (hz : ‖z‖ ≤ 1) :
    ‖tfShift z (gaussWin 1) - vz m z‖ ^ 2 ≤ (2 * π * ‖z‖) ^ (2 * m) * sharpK m := by
  set e : ℝ := Real.exp (-π * ((WithLp.ofLp z).1 0) ^ 2) with he
  set W := cpx z 0 with hW
  have hdiff : (⇑(tfShift z (gaussWin 1) - vz m z) : Rd 1 → ℂ) =ᵐ[volume] fun t =>
      (e : ℂ) * (Complex.exp (2 * π * W * ((t 0 : ℝ) : ℂ)) -
        ∑ n ∈ range m, (2 * π * W * ((t 0 : ℝ) : ℂ)) ^ n / (n.factorial : ℂ)) * gfun 1 t := by
    filter_upwards [Lp.coeFn_sub (tfShift z (gaussWin 1)) (vz m z), tfShift_gaussWin_one_ae z,
      coeFn_finset_sum (d := 1) Finset.univ (fun ℓ : Fin m => ((e : ℂ) *
        (2 * π * W) ^ (ℓ : ℕ) / ((ℓ : ℕ).factorial : ℂ)) • hL ℓ),
      ae_all_iff.2 (fun ℓ : Fin m => Lp.coeFn_smul ((e : ℂ) *
        (2 * π * W) ^ (ℓ : ℕ) / ((ℓ : ℕ).factorial : ℂ)) (hL ℓ)),
      ae_all_iff.2 (fun ℓ : Fin m => MemLp.coeFn_toLp (memLp_hfun ℓ))] with t h1 h2 h3 h4 h5
    rw [h1, Pi.sub_apply, h2, vz, h3]
    have hs : ∑ n ∈ range m, (2 * π * W * ((t 0 : ℝ) : ℂ)) ^ n / (n.factorial : ℂ) =
        ∑ ℓ : Fin m, (2 * π * W * ((t 0 : ℝ) : ℂ)) ^ (ℓ : ℕ) / ((ℓ : ℕ).factorial : ℂ) :=
      (Fin.sum_univ_eq_sum_range (fun n => (2 * π * W * ((t 0 : ℝ) : ℂ)) ^ n /
        (n.factorial : ℂ)) m).symm
    rw [hs, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [h4 ℓ, Pi.smul_apply, smul_eq_mul, show hL ℓ = (memLp_hfun ℓ).toLp from rfl, h5 ℓ, hfun]
    ring
  have he1 : e ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos, sq_nonneg ((WithLp.ofLp z).1 0)])
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have hWn : ‖W‖ = ‖z‖ := norm_cpx_one z
  have hbound : ∀ t : Rd 1, ‖(e : ℂ) * (Complex.exp (2 * π * W * ((t 0 : ℝ) : ℂ)) -
      ∑ n ∈ range m, (2 * π * W * ((t 0 : ℝ) : ℂ)) ^ n / (n.factorial : ℂ)) * gfun 1 t‖ ^ 2 ≤
      (2 * π * ‖z‖) ^ (2 * m) * (4 * domF (2 * m) (4 * π) t) := by
    intro t
    unfold domF
    set u : ℂ := 2 * π * W * ((t 0 : ℝ) : ℂ) with hu
    have hun : ‖u‖ = 2 * π * ‖z‖ * ‖t‖ := by
      rw [hu, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, hWn,
        norm_rd_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      norm_num
    have hR := Complex.norm_exp_sub_sum_le_norm_mul_exp u m
    have hun1 : ‖u‖ ≤ 2 * π * ‖t‖ := by
      rw [hun]
      calc 2 * π * ‖z‖ * ‖t‖ = (2 * π * ‖t‖) * ‖z‖ := by ring
        _ ≤ (2 * π * ‖t‖) * 1 := mul_le_mul_of_nonneg_left hz (by positivity)
        _ = 2 * π * ‖t‖ := mul_one _
    have hg := norm_gfun_one_sq_le t
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg he0]
    have hA : ‖Complex.exp u - ∑ n ∈ range m, u ^ n / (n.factorial : ℂ)‖ ^ 2 ≤
        (2 * π * ‖z‖) ^ (2 * m) * ((1 + ‖t‖) ^ (2 * m) * Real.exp (4 * π * ‖t‖)) := by
      calc ‖Complex.exp u - ∑ n ∈ range m, u ^ n / (n.factorial : ℂ)‖ ^ 2
          ≤ (‖u‖ ^ m * Real.exp ‖u‖) ^ 2 := by gcongr
        _ = (2 * π * ‖z‖) ^ (2 * m) * (‖t‖ ^ (2 * m) * Real.exp (2 * ‖u‖)) := by
            rw [mul_pow, ← Real.exp_nat_mul, hun]; push_cast; ring
        _ ≤ (2 * π * ‖z‖) ^ (2 * m) * ((1 + ‖t‖) ^ (2 * m) * Real.exp (4 * π * ‖t‖)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul
              (pow_le_pow_left₀ (norm_nonneg t) (by linarith [norm_nonneg t]) _)
              (Real.exp_le_exp.2 (by linarith)) (by positivity) (by positivity)) (by positivity)
    calc (e * ‖Complex.exp u - ∑ n ∈ range m, u ^ n / (n.factorial : ℂ)‖ * ‖gfun 1 t‖) ^ 2
        = e ^ 2 * ‖Complex.exp u - ∑ n ∈ range m, u ^ n / (n.factorial : ℂ)‖ ^ 2 *
            ‖gfun 1 t‖ ^ 2 := by ring
      _ ≤ 1 * ((2 * π * ‖z‖) ^ (2 * m) * ((1 + ‖t‖) ^ (2 * m) * Real.exp (4 * π * ‖t‖))) *
            (4 * Real.exp (-2 * π * ‖t‖ ^ 2)) := by
          gcongr
          · nlinarith
      _ = (2 * π * ‖z‖) ^ (2 * m) * (4 * ((1 + ‖t‖) ^ (2 * m) * Real.exp (4 * π * ‖t‖) *
            Real.exp (-2 * π * ‖t‖ ^ 2))) := by ring
  have hdiff2 : (fun t => ‖(⇑(tfShift z (gaussWin 1) - vz m z) : Rd 1 → ℂ) t‖ ^ 2) =ᵐ[volume]
      fun t => ‖(e : ℂ) * (Complex.exp (2 * π * W * ((t 0 : ℝ) : ℂ)) -
        ∑ n ∈ range m, (2 * π * W * ((t 0 : ℝ) : ℂ)) ^ n / (n.factorial : ℂ)) * gfun 1 t‖ ^ 2 :=
    hdiff.mono fun t ht => by simp only [ht]
  rw [norm_sq_eq_integral, integral_congr_ae hdiff2]
  have hint :=
    ((integrable_dom (d := 1) (2 * m) (c := 4 * π) (by positivity)).const_mul 4).const_mul
    ((2 * π * ‖z‖) ^ (2 * m))
  calc ∫ t, ‖(e : ℂ) * (Complex.exp (2 * π * W * ((t 0 : ℝ) : ℂ)) -
        ∑ n ∈ range m, (2 * π * W * ((t 0 : ℝ) : ℂ)) ^ n / (n.factorial : ℂ)) * gfun 1 t‖ ^ 2
      ≤ ∫ t : Rd 1, (2 * π * ‖z‖) ^ (2 * m) * (4 * domF (2 * m) (4 * π) t) :=
        integral_mono_of_nonneg (ae_of_all _ fun t => by positivity) hint
          (ae_of_all _ fun t => hbound t)
    _ = (2 * π * ‖z‖) ^ (2 * m) * (sharpK m - 1) := by
        rw [integral_const_mul, integral_const_mul, sharpK]; ring
    _ ≤ (2 * π * ‖z‖) ^ (2 * m) * sharpK m := by
        gcongr; linarith

end Gauss

end Sharp

end HRT

end

end
