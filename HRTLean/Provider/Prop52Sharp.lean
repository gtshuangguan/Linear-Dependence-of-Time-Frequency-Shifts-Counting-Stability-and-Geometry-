module

public import Mathlib
public import HRTLean.Frozen.Defs.GaussWin
public import HRTLean.Frozen.Defs.ExceptionalSet
public import HRTLean.Frozen.Defs.EffExceptionalSet
public import HRTLean.Frozen.NormGaussWin
public import HRTLean.Frozen.TfShiftApplyAe
public import HRTLean.Frozen.Thm35
public import HRTLean.Infra.GaussGram
public import HRTLean.Infra.GaussSharp
public import HRTLean.Infra.GaussProp55

/-!
# Provider for `HRT.exists_le_hausdorffEDist_effExceptionalSet_gaussWin` (Prop 5.2, sharpness)

Source route (l.1305), Lean route PR-22. Witness `V_m = span{t_0^ℓ g_d : ℓ < m}` (`polyVD`,
dimension `m` by continuity and the finiteness of polynomial roots). For `z = (s e_0, 0)`,
`π(z) g_d = e^{2πs t_0 - πs²} g_d`, and the Taylor polynomial of degree `m - 1` of `e^{2πs t_0}`
times `g_d` lies in `V_m`, so `dist(π(z) g_d, V_m) ≤ K |s|^m` for `|s| ≤ 1`
(`norm_sub_vzD_sq_le`). Hence `(ρ e_0, 0) ∈ E_ε` with `ρ = (ε/K)^{1/m}`; `E(g_d, V_m)` is finite
(Theorem A) and contains `0`, so `dist((ρ e_0, 0), E) ≥ ρ` for small `ε`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Real Finset

namespace HRT.Shape.Sharp

open HRT.Gauss

variable {d : ℕ}

/-- `t ↦ t_i^ℓ g_d(t)`. -/
def hfunD (i : Fin d) (ℓ : ℕ) (t : Rd d) : ℂ := ((t i : ℝ) : ℂ) ^ ℓ * gfun d t

theorem memLp_hfunD (i : Fin d) (ℓ : ℕ) : MemLp (hfunD i ℓ) 2 volume := by
  have hc : Continuous (hfunD i ℓ) := by unfold hfunD gfun; fun_prop
  refine (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2 ?_
  refine ((integrable_dom (d := d) (2 * ℓ) le_rfl).const_mul
    (((2 : ℝ) ^ ((d : ℝ) / 4)) ^ 2)).mono' (by fun_prop) (ae_of_all _ fun t => ?_)
  simp only [domF, zero_mul, Real.exp_zero, mul_one]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hfunD, norm_mul, mul_pow, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, norm_gfun_sq]
  have h0 : |t i| ≤ ‖t‖ := by
    have := PiLp.norm_apply_le t i
    rwa [Real.norm_eq_abs] at this
  have h1 : (|t i| ^ ℓ) ^ 2 ≤ (1 + ‖t‖) ^ (2 * ℓ) := by
    calc (|t i| ^ ℓ) ^ 2 = |t i| ^ (2 * ℓ) := by ring
      _ ≤ (1 + ‖t‖) ^ (2 * ℓ) := by gcongr; linarith
  calc (|t i| ^ ℓ) ^ 2 * (((2 : ℝ) ^ ((d : ℝ) / 4)) ^ 2 * Real.exp (-2 * π * ‖t‖ ^ 2))
      ≤ (1 + ‖t‖) ^ (2 * ℓ) * (((2 : ℝ) ^ ((d : ℝ) / 4)) ^ 2 *
          Real.exp (-2 * π * ‖t‖ ^ 2)) := by gcongr
    _ = _ := by ring

def hLD (i : Fin d) (ℓ : ℕ) : L2 d := (memLp_hfunD i ℓ).toLp

/-- `V = span{t_i^ℓ g_d : ℓ < m}`. -/
def polyVD (i : Fin d) (m : ℕ) : Submodule ℂ (L2 d) :=
  Submodule.span ℂ (Set.range fun ℓ : Fin m => hLD i ℓ)

theorem linearIndependent_hLD (i : Fin d) (m : ℕ) :
    LinearIndependent ℂ (fun ℓ : Fin m => hLD i ℓ) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc ℓ
  have hae : (fun t : Rd d => (∑ k : Fin m, c k * ((t i : ℝ) : ℂ) ^ (k : ℕ)) * gfun d t)
      =ᵐ[volume] fun _ => (0 : ℂ) := by
    have h1 := coeFn_finset_sum (d := d) Finset.univ (fun k : Fin m => c k • hLD i k)
    rw [hc] at h1
    filter_upwards [h1, Lp.coeFn_zero ℂ 2 (volume : Measure (Rd d)),
      ae_all_iff.2 (fun k : Fin m => Lp.coeFn_smul (c k) (hLD i k)),
      ae_all_iff.2 (fun k : Fin m => MemLp.coeFn_toLp (memLp_hfunD i k))] with t h1 h0 hs hh
    have h3 : ∑ k : Fin m, c k * hfunD i k t = 0 := by
      rw [show (0 : ℂ) = (0 : Rd d → ℂ) t from rfl, ← h0, h1]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hs k, Pi.smul_apply, smul_eq_mul]
      rw [show hLD i k = (memLp_hfunD i k).toLp from rfl, hh k]
    simpa [hfunD, ← mul_assoc, ← Finset.sum_mul] using h3
  have hcont : Continuous (fun t : Rd d =>
      (∑ k : Fin m, c k * ((t i : ℝ) : ℂ) ^ (k : ℕ)) * gfun d t) := by
    unfold gfun; fun_prop
  have heq := (hcont.ae_eq_iff_eq volume continuous_const).1 hae
  have hroot : ∀ r : ℝ, ∑ k : Fin m, c k * (r : ℂ) ^ (k : ℕ) = 0 := by
    intro r
    have h := congrFun heq (EuclideanSpace.single i r)
    have hg : gfun d (EuclideanSpace.single i r) ≠ 0 := by
      rw [gfun]; exact_mod_cast (by positivity : (0 : ℝ) < _).ne'
    have h' := (mul_eq_zero.1 h).resolve_right hg
    simpa using h'
  set P : Polynomial ℂ := ∑ k : Fin m, Polynomial.C (c k) * Polynomial.X ^ (k : ℕ) with hPdef
  have hPeval : ∀ x : ℂ, P.eval x = ∑ k : Fin m, c k * x ^ (k : ℕ) := by
    intro x; simp [P, Polynomial.eval_finsetSum]
  have hP : P = 0 := by
    by_contra hP0
    have hS : Set.Finite (Set.univ : Set ℝ) := by
      refine (P.roots.toFinset.finite_toSet.preimage
        (Complex.ofReal_injective.injOn)).subset ?_
      intro x _
      simp [Polynomial.mem_roots hP0, hPeval, hroot x]
    exact Set.infinite_univ hS
  have := congrArg (fun q : Polynomial ℂ => q.coeff (ℓ : ℕ)) hP
  simpa [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Fin.val_inj] using this

theorem finrank_polyVD (i : Fin d) (m : ℕ) : Module.finrank ℂ (polyVD i m) = m := by
  rw [polyVD, finrank_span_eq_card (linearIndependent_hLD i m), Fintype.card_fin]

/-- The phase-space point `(s e_i, 0)`. -/
def axisPt (i : Fin d) (s : ℝ) : Phase d := WithLp.toLp 2 (EuclideanSpace.single i s, 0)

theorem norm_axisPt (i : Fin d) (s : ℝ) : ‖axisPt i s‖ = |s| := by
  have h := WithLp.prod_norm_sq_eq_of_L2 (axisPt i s)
  have h2 : ‖axisPt i s‖ ^ 2 = |s| ^ 2 := by
    rw [h]; simp [axisPt, EuclideanSpace.single, PiLp.norm_single, sq_abs]
  exact (pow_left_inj₀ (norm_nonneg _) (abs_nonneg _) two_ne_zero).1 h2

theorem tfShift_axisPt_ae (i : Fin d) (s : ℝ) :
    (tfShift (axisPt i s) (gaussWin d) : Rd d → ℂ) =ᵐ[volume] fun t =>
      ((Real.exp (-π * s ^ 2) : ℝ) : ℂ) * Complex.exp (((2 * π * s * t i : ℝ) : ℂ)) *
        gfun d t := by
  have hgz : (fun t => gaussWin d (t - EuclideanSpace.single i s)) =ᵐ[volume]
      fun t => gfun d (t - EuclideanSpace.single i s) :=
    (measurePreserving_sub_right volume _).quasiMeasurePreserving.ae_eq_comp gaussWin_ae
  filter_upwards [_root_.HRT.tfShift_apply_ae (axisPt i s) (gaussWin d), hgz] with t h1 h2
  rw [h1]
  simp only [axisPt, inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
  rw [h2]
  simp only [gfun, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  congr 1
  have hn : ‖t - EuclideanSpace.single i s‖ ^ 2 = ‖t‖ ^ 2 - 2 * (s * t i) + s ^ 2 := by
    rw [norm_sub_sq_real, EuclideanSpace.inner_single_right, EuclideanSpace.single,
      PiLp.norm_single, Real.norm_eq_abs, sq_abs]
    simp
  rw [hn, show -π * (‖t‖ ^ 2 - 2 * (s * t i) + s ^ 2) =
      -π * s ^ 2 + 2 * π * s * t i + -π * ‖t‖ ^ 2 by ring, Real.exp_add, Real.exp_add]
  ring

/-- The Taylor approximant `e^{-π s²} ∑_{ℓ < m} (2π s)^ℓ / ℓ! · t_i^ℓ g_d` in `V`. -/
def vzD (i : Fin d) (m : ℕ) (s : ℝ) : L2 d :=
  ∑ ℓ : Fin m, (((Real.exp (-π * s ^ 2) : ℝ) : ℂ) *
    ((2 * π * s : ℝ) : ℂ) ^ (ℓ : ℕ) / ((ℓ : ℕ).factorial : ℂ)) • hLD i ℓ

theorem vzD_mem (i : Fin d) (m : ℕ) (s : ℝ) : vzD i m s ∈ polyVD i m :=
  Submodule.sum_mem _ fun ℓ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨ℓ, rfl⟩)

/-- The constant `K = 2^{d/2} ∫ (1+|t|)^{2m} e^{4π|t|} e^{-2π|t|²} + 1`. -/
def sharpKD (d m : ℕ) : ℝ :=
  ((2 : ℝ) ^ ((d : ℝ) / 4)) ^ 2 * (∫ t : Rd d, domF (2 * m) (4 * π) t) + 1

theorem sharpKD_pos (d m : ℕ) : 0 < sharpKD d m := by
  unfold sharpKD
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by positivity)
    (integral_nonneg fun t => domF_nonneg _ _ t)) one_pos

theorem norm_sub_vzD_sq_le (i : Fin d) (m : ℕ) {s : ℝ} (hs : |s| ≤ 1) :
    ‖tfShift (axisPt i s) (gaussWin d) - vzD i m s‖ ^ 2 ≤
      (2 * π * |s|) ^ (2 * m) * sharpKD d m := by
  set e : ℝ := Real.exp (-π * s ^ 2) with he
  have hdiff : (⇑(tfShift (axisPt i s) (gaussWin d) - vzD i m s) : Rd d → ℂ) =ᵐ[volume] fun t =>
      (e : ℂ) * (Complex.exp (((2 * π * s * t i : ℝ) : ℂ)) -
        ∑ n ∈ range m, (((2 * π * s * t i : ℝ) : ℂ)) ^ n / (n.factorial : ℂ)) * gfun d t := by
    filter_upwards [Lp.coeFn_sub (tfShift (axisPt i s) (gaussWin d)) (vzD i m s),
      tfShift_axisPt_ae i s,
      coeFn_finset_sum (d := d) Finset.univ (fun ℓ : Fin m => ((e : ℂ) *
        ((2 * π * s : ℝ) : ℂ) ^ (ℓ : ℕ) / ((ℓ : ℕ).factorial : ℂ)) • hLD i ℓ),
      ae_all_iff.2 (fun ℓ : Fin m => Lp.coeFn_smul ((e : ℂ) *
        ((2 * π * s : ℝ) : ℂ) ^ (ℓ : ℕ) / ((ℓ : ℕ).factorial : ℂ)) (hLD i ℓ)),
      ae_all_iff.2 (fun ℓ : Fin m => MemLp.coeFn_toLp (memLp_hfunD i ℓ))] with t h1 h2 h3 h4 h5
    rw [h1, Pi.sub_apply, h2, vzD, h3]
    have hsum : ∑ n ∈ range m, (((2 * π * s * t i : ℝ) : ℂ)) ^ n / (n.factorial : ℂ) =
        ∑ ℓ : Fin m, (((2 * π * s * t i : ℝ) : ℂ)) ^ (ℓ : ℕ) / ((ℓ : ℕ).factorial : ℂ) :=
      (Fin.sum_univ_eq_sum_range (fun n => (((2 * π * s * t i : ℝ) : ℂ)) ^ n /
        (n.factorial : ℂ)) m).symm
    rw [hsum, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [h4 ℓ, Pi.smul_apply, smul_eq_mul, show hLD i ℓ = (memLp_hfunD i ℓ).toLp from rfl, h5 ℓ,
      hfunD]
    push_cast
    ring
  have he1 : e ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos, sq_nonneg s])
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have hbound : ∀ t : Rd d, ‖(e : ℂ) * (Complex.exp (((2 * π * s * t i : ℝ) : ℂ)) -
      ∑ n ∈ range m, (((2 * π * s * t i : ℝ) : ℂ)) ^ n / (n.factorial : ℂ)) * gfun d t‖ ^ 2 ≤
      (2 * π * |s|) ^ (2 * m) * (((2 : ℝ) ^ ((d : ℝ) / 4)) ^ 2 * domF (2 * m) (4 * π) t) := by
    intro t
    unfold domF
    set u : ℂ := ((2 * π * s * t i : ℝ) : ℂ) with hu
    have hti : |t i| ≤ ‖t‖ := by
      have := PiLp.norm_apply_le t i
      rwa [Real.norm_eq_abs] at this
    have hun : ‖u‖ = 2 * π * |s| * |t i| := by
      rw [hu, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_pos Real.pi_pos]
      norm_num
    have hR := Complex.norm_exp_sub_sum_le_norm_mul_exp u m
    have hun1 : ‖u‖ ≤ 2 * π * ‖t‖ := by
      rw [hun]
      have : |s| * |t i| ≤ 1 * ‖t‖ :=
        mul_le_mul hs hti (abs_nonneg _) zero_le_one
      nlinarith [Real.pi_pos]
    have hg : ‖gfun d t‖ ^ 2 = ((2 : ℝ) ^ ((d : ℝ) / 4)) ^ 2 * Real.exp (-2 * π * ‖t‖ ^ 2) :=
      norm_gfun_sq t
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg he0]
    have hA : ‖Complex.exp u - ∑ n ∈ range m, u ^ n / (n.factorial : ℂ)‖ ^ 2 ≤
        (2 * π * |s|) ^ (2 * m) * ((1 + ‖t‖) ^ (2 * m) * Real.exp (4 * π * ‖t‖)) := by
      calc ‖Complex.exp u - ∑ n ∈ range m, u ^ n / (n.factorial : ℂ)‖ ^ 2
          ≤ (‖u‖ ^ m * Real.exp ‖u‖) ^ 2 := by gcongr
        _ = (2 * π * |s|) ^ (2 * m) * (|t i| ^ (2 * m) * Real.exp (2 * ‖u‖)) := by
            rw [mul_pow, ← Real.exp_natCast_mul, hun]; push_cast; ring
        _ ≤ (2 * π * |s|) ^ (2 * m) * ((1 + ‖t‖) ^ (2 * m) * Real.exp (4 * π * ‖t‖)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul
              (pow_le_pow_left₀ (abs_nonneg _) (by linarith [norm_nonneg t]) _)
              (Real.exp_le_exp.2 (by linarith)) (by positivity) (by positivity)) (by positivity)
    calc (e * ‖Complex.exp u - ∑ n ∈ range m, u ^ n / (n.factorial : ℂ)‖ * ‖gfun d t‖) ^ 2
        = e ^ 2 * ‖Complex.exp u - ∑ n ∈ range m, u ^ n / (n.factorial : ℂ)‖ ^ 2 *
            ‖gfun d t‖ ^ 2 := by ring
      _ ≤ 1 * ((2 * π * |s|) ^ (2 * m) * ((1 + ‖t‖) ^ (2 * m) * Real.exp (4 * π * ‖t‖))) *
            (((2 : ℝ) ^ ((d : ℝ) / 4)) ^ 2 * Real.exp (-2 * π * ‖t‖ ^ 2)) := by
          rw [← hg]
          gcongr
          nlinarith
      _ = (2 * π * |s|) ^ (2 * m) * (((2 : ℝ) ^ ((d : ℝ) / 4)) ^ 2 *
            ((1 + ‖t‖) ^ (2 * m) * Real.exp (4 * π * ‖t‖) * Real.exp (-2 * π * ‖t‖ ^ 2))) := by
          ring
  have hdiff2 : (fun t => ‖(⇑(tfShift (axisPt i s) (gaussWin d) - vzD i m s) : Rd d → ℂ) t‖ ^ 2)
      =ᵐ[volume] fun t => ‖(e : ℂ) * (Complex.exp (((2 * π * s * t i : ℝ) : ℂ)) -
        ∑ n ∈ range m, (((2 * π * s * t i : ℝ) : ℂ)) ^ n / (n.factorial : ℂ)) * gfun d t‖ ^ 2 :=
    hdiff.mono fun t ht => by simp only [ht]
  rw [norm_sq_eq_integral, integral_congr_ae hdiff2]
  have hint :=
    ((integrable_dom (d := d) (2 * m) (c := 4 * π) (by positivity)).const_mul
      (((2 : ℝ) ^ ((d : ℝ) / 4)) ^ 2)).const_mul ((2 * π * |s|) ^ (2 * m))
  calc ∫ t, ‖(e : ℂ) * (Complex.exp (((2 * π * s * t i : ℝ) : ℂ)) -
        ∑ n ∈ range m, (((2 * π * s * t i : ℝ) : ℂ)) ^ n / (n.factorial : ℂ)) * gfun d t‖ ^ 2
      ≤ ∫ t : Rd d, (2 * π * |s|) ^ (2 * m) *
          (((2 : ℝ) ^ ((d : ℝ) / 4)) ^ 2 * domF (2 * m) (4 * π) t) :=
        integral_mono_of_nonneg (ae_of_all _ fun t => by positivity) hint
          (ae_of_all _ fun t => hbound t)
    _ = (2 * π * |s|) ^ (2 * m) * (sharpKD d m - 1) := by
        rw [integral_const_mul, integral_const_mul, sharpKD]; ring
    _ ≤ (2 * π * |s|) ^ (2 * m) * sharpKD d m := by
        gcongr; linarith

theorem infDist_tfShift_axisPt_le (i : Fin d) (m : ℕ) {s : ℝ} (hs : |s| ≤ 1) :
    infDist (tfShift (axisPt i s) (gaussWin d)) (polyVD i m : Set (L2 d)) ≤
      (2 * π) ^ m * √(sharpKD d m) * |s| ^ m := by
  refine (infDist_le_dist_of_mem (vzD_mem i m s)).trans ?_
  rw [dist_eq_norm]
  have h := norm_sub_vzD_sq_le i m hs
  have hK := sharpKD_pos d m
  calc ‖tfShift (axisPt i s) (gaussWin d) - vzD i m s‖
      = √(‖tfShift (axisPt i s) (gaussWin d) - vzD i m s‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √((2 * π * |s|) ^ (2 * m) * sharpKD d m) := Real.sqrt_le_sqrt h
    _ = (2 * π) ^ m * √(sharpKD d m) * |s| ^ m := by
        rw [Real.sqrt_mul (by positivity),
          show (2 * π * |s|) ^ (2 * m) = ((2 * π * |s|) ^ m) ^ 2 by ring,
          Real.sqrt_sq (by positivity)]
        ring

/-- Sharpness of the exponent `1/m`: the statement of the frozen anchor, proved here. -/
theorem sharp (hd : 1 ≤ d) {m : ℕ} (hm : 2 ≤ m) :
    ∃ V : Submodule ℂ (L2 d), FiniteDimensional ℂ V ∧ Module.finrank ℂ V = m ∧
      (exceptionalSet (gaussWin d) V).Nonempty ∧ ∃ c > 0, ∃ ε₁ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₁ →
        ENNReal.ofReal (c * ε ^ (1 / (m : ℝ))) ≤
          hausdorffEDist (exceptionalSet (gaussWin d) V) (effExceptionalSet (gaussWin d) V ε) := by
  set i : Fin d := ⟨0, hd⟩
  set V := polyVD i m with hVdef
  have hfr : Module.finrank ℂ V = m := finrank_polyVD i m
  have : FiniteDimensional ℂ V := Module.finite_of_finrank_pos (by omega)
  have hg : ‖gaussWin d‖ = 1 := _root_.HRT.norm_gaussWin d
  have hg0 : gaussWin d ≠ 0 := by
    rintro h
    rw [h, norm_zero] at hg
    exact zero_ne_one hg
  have hgV : gaussWin d ∈ V := by
    have hm0 : 0 < m := by omega
    have hmem : hLD i 0 ∈ V := Submodule.subset_span ⟨⟨0, hm0⟩, rfl⟩
    have heq : hLD i 0 = gaussWin d := by
      apply Lp.ext
      filter_upwards [(memLp_hfunD i 0).coeFn_toLp, gaussWin_ae (d := d)] with t h1 h2
      rw [show hLD i 0 = (memLp_hfunD i 0).toLp from rfl, h1, h2, hfunD, pow_zero, one_mul]
    rw [← heq]
    exact hmem
  have h0E : (0 : Phase d) ∈ exceptionalSet (gaussWin d) V := by
    show tfShift 0 (gaussWin d) ∈ V
    rw [tfShift_zero_apply]
    exact hgV
  have hfin : (exceptionalSet (gaussWin d) V).Finite :=
    Set.finite_of_encard_le_coe (_root_.HRT.exceptionalSet_encard_le hd (gaussWin d) hg0 V hm hfr)
  obtain ⟨δ, hδ, hδE⟩ :
      ∃ δ > 0, ∀ y ∈ exceptionalSet (gaussWin d) V, y ≠ 0 → δ ≤ ‖y‖ := by
    set P := hfin.toFinset.filter (fun y => y ≠ 0) with hPdef
    rcases P.eq_empty_or_nonempty with hP | hP
    · refine ⟨1, one_pos, fun y hy hy0 => ?_⟩
      have : y ∈ P := Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 hy, hy0⟩
      rw [hP] at this
      simp at this
    · exact ⟨P.inf' hP (fun y => ‖y‖),
        (Finset.lt_inf'_iff _).2 fun y hy => norm_pos_iff.2 (Finset.mem_filter.1 hy).2,
        fun y hy hy0 => Finset.inf'_le _ (Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 hy, hy0⟩)⟩
  set A := (2 * π) ^ m * √(sharpKD d m) with hAdef
  have hA : 0 < A := by
    have := sharpKD_pos d m
    positivity
  set b := min 1 (δ / 2) with hbdef
  have hb : 0 < b := lt_min one_pos (by positivity)
  refine ⟨V, inferInstance, hfr, ⟨0, h0E⟩, (A ^ (1 / (m : ℝ)))⁻¹, by positivity, A * b ^ m,
    by positivity, fun ε hε hε₁ => ?_⟩
  set s := (ε / A) ^ (1 / (m : ℝ)) with hsdef
  have hs0 : 0 ≤ s := by positivity
  have hsm : s ^ m = ε / A := by
    rw [hsdef, one_div, Real.rpow_inv_natCast_pow (by positivity) (by omega)]
  have hsb : s < b := by
    have h1 : ε / A < b ^ m := by
      rw [div_lt_iff₀ hA]
      linarith [mul_comm A (b ^ m)]
    exact lt_of_pow_lt_pow_left₀ m hb.le (by rw [hsm]; exact h1)
  have hs1 : |s| ≤ 1 := by
    rw [abs_of_nonneg hs0]
    exact hsb.le.trans (min_le_left _ _)
  have hsδ : s < δ / 2 := hsb.trans_le (min_le_right _ _)
  set z := axisPt i s with hzdef
  have hz : z ∈ effExceptionalSet (gaussWin d) V ε := by
    show infDist (tfShift z (gaussWin d)) (V : Set (L2 d)) ≤ ε
    refine (infDist_tfShift_axisPt_le i m hs1).trans (le_of_eq ?_)
    rw [abs_of_nonneg hs0, hsm, ← hAdef]
    field_simp
  have hzn : ‖z‖ = s := by rw [hzdef, norm_axisPt, abs_of_nonneg hs0]
  have hcs : (A ^ (1 / (m : ℝ)))⁻¹ * ε ^ (1 / (m : ℝ)) = s := by
    rw [hsdef, Real.div_rpow hε.le hA.le, inv_mul_eq_div]
  rw [hcs]
  refine le_trans ?_ ((infEDist_le_hausdorffEDist_of_mem hz).trans_eq hausdorffEDist_comm)
  refine le_infEDist.2 fun y hy => ?_
  rw [edist_dist]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases hy0 : y = 0
  · rw [hy0, dist_zero_right, hzn]
  · have h1 := hδE y hy hy0
    have h2 := norm_sub_norm_le y z
    rw [dist_comm, dist_eq_norm]
    linarith

end HRT.Shape.Sharp

namespace HRT.Provider

open MeasureTheory Metric

variable {d : ℕ}

/-- Proposition 5.2 (`prop:gauss-hausdorff`), sharpness of the exponent `1/m`, route PR-22. -/
theorem exists_le_hausdorffEDist_effExceptionalSet_gaussWin (hd : 1 ≤ d) {m : ℕ}
    (hm : 2 ≤ m) :
    ∃ V : Submodule ℂ (L2 d), FiniteDimensional ℂ V ∧ Module.finrank ℂ V = m ∧
      (exceptionalSet (gaussWin d) V).Nonempty ∧ ∃ c > 0, ∃ ε₁ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₁ →
        ENNReal.ofReal (c * ε ^ (1 / (m : ℝ))) ≤
          hausdorffEDist (exceptionalSet (gaussWin d) V) (effExceptionalSet (gaussWin d) V ε) :=
  HRT.Shape.Sharp.sharp hd hm

end HRT.Provider


end

end
