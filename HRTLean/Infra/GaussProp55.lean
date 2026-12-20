module

public import Mathlib
public import HRTLean.Frozen.Defs.ExceptionalSet
public import HRTLean.Frozen.Defs.GaborSpan
public import HRTLean.Frozen.Defs.NondegMatrix
public import HRTLean.Infra.GaussGram
public import HRTLean.Infra.GaussSharp
public import HRTLean.Infra.StftDecay
public import HRTLean.Infra.TFShift

/-!
# Gabor spans of the Gaussian: exceptional set and first-order behaviour

Not a frozen anchor. The coefficient bound with unequal distances, `π(z)g_d ∉ span{π(λ)g_d}` for
`z ∉ Λ`, the derivative of `z ↦ π(w + z)g_d` with a second-order remainder bound, and positive
definiteness of `M_w` (route PR-18 in `docs/DEVIATIONS.md`). Used by the provider of
Proposition 5.5.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Finset
open scoped ComplexConjugate

namespace HRT

variable {d : ℕ}

section Prop55
open Metric

namespace Gauss

variable {N : ℕ}

theorem sum_norm_mom_sq_le_fact (W : Fin N → Fin d → ℂ) (c : Fin N → ℂ) {Q : ℝ}
    (hQ : (Q : ℂ) = ∑ i, ∑ j, conj (c i) * c j * Complex.exp (π * herm (W i) (W j))) (n : ℕ) :
    ∑ κ : Fin n → Fin d, ‖mom W c κ‖ ^ 2 ≤ n.factorial * Q := by
  have h := sum_le_of_eq_exp W c hQ n
  have hterm : π ^ n / n.factorial * ∑ κ : Fin n → Fin d, ‖mom W c κ‖ ^ 2 ≤ Q :=
    le_trans (Finset.single_le_sum (f := fun k => π ^ k / k.factorial *
      ∑ κ : Fin k → Fin d, ‖mom W c κ‖ ^ 2) (fun k _ => by positivity)
      (Finset.self_mem_range_succ n)) h
  have hπ : 1 ≤ π ^ n := one_le_pow₀ (by linarith [Real.pi_gt_three])
  set M := ∑ κ : Fin n → Fin d, ‖mom W c κ‖ ^ 2
  have hM : 0 ≤ M := by positivity
  have hf : (0 : ℝ) < n.factorial := by positivity
  calc M ≤ π ^ n * M := le_mul_of_one_le_left hM hπ
    _ = n.factorial * (π ^ n / n.factorial * M) := by field_simp
    _ ≤ n.factorial * Q := by gcongr

/-- Coefficient bound with distances to the other points kept separate:
`|c_i|² ≤ 4^{N-1} N! ∏_j max(1, |W_j|^{-2}) Q`. -/
theorem norm_sq_le_gen (W : Fin N → Fin d → ℂ) (c : Fin N → ℂ) (i : Fin N) (hWi : W i = 0)
    (hW : ∀ j, j ≠ i → 0 < nsq (W j)) {Q : ℝ}
    (hQ : (Q : ℂ) = ∑ i, ∑ j, conj (c i) * c j * Complex.exp (π * herm (W i) (W j))) :
    ‖c i‖ ^ 2 ≤ 4 ^ (N - 1) * N.factorial * (∏ j, max 1 (nsq (W j))⁻¹) * Q := by
  classical
  set K := univ.erase i with hK
  have hKc : K.card = N - 1 := by rw [hK, Finset.card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_fin]
  have hPK : ∏ j ∈ K, max 1 (nsq (W j))⁻¹ = ∏ j, max 1 (nsq (W j))⁻¹ :=
    Finset.prod_erase _ (by simp [hWi, nsq])
  set P := ∏ j ∈ K, max 1 (nsq (W j))⁻¹ with hP
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun j _ => le_trans zero_le_one (le_max_left _ _)
  have hQ0 : 0 ≤ Q := le_trans (by positivity) (sum_le_of_eq_exp W c hQ 0)
  have hSP : ∀ S ∈ K.powerset, ∏ t : S, (nsq (W t))⁻¹ ≤ P := by
    intro S hS
    rw [Finset.prod_coe_sort S (fun t => (nsq (W t))⁻¹)]
    have hn : ∀ t, 0 ≤ (nsq (W t))⁻¹ := fun t =>
      inv_nonneg.2 (Finset.sum_nonneg fun l _ => by positivity)
    calc ∏ t ∈ S, (nsq (W t))⁻¹ ≤ ∏ t ∈ S, max 1 (nsq (W t))⁻¹ :=
          Finset.prod_le_prod₀ (fun t _ => hn t) (fun t _ => le_max_right _ _)
      _ ≤ ∏ t ∈ K, max 1 (nsq (W t))⁻¹ :=
          Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.mem_powerset.1 hS)
            (fun t _ => le_trans zero_le_one (le_max_left _ _)) (fun t _ _ => le_max_left _ _)
  have hterm : ∀ S ∈ K.powerset, ‖(-1 : ℂ) ^ S.card * ∑ κ : S → Fin d, tcoef W S κ * mom W c κ‖
      ≤ √P * √(N.factorial * Q) := by
    intro S hS
    have hSK : ∀ t ∈ S, t ≠ i := fun t ht => (Finset.mem_erase.1 (Finset.mem_powerset.1 hS ht)).1
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    refine (norm_sum_mul_le _ _ _).trans ?_
    gcongr
    · rw [sum_norm_tcoef_sq W S fun t ht => hW t (hSK t ht)]
      exact hSP S hS
    · have h1 := sum_norm_mom_sq (↥S) W c
      have h2 := sum_norm_mom_sq (Fin S.card) W c
      rw [Fintype.card_coe] at h1
      rw [Fintype.card_fin] at h2
      have h3 : ∑ κ : S → Fin d, ‖mom W c κ‖ ^ 2 = ∑ κ : Fin S.card → Fin d, ‖mom W c κ‖ ^ 2 := by
        exact_mod_cast h1.trans h2.symm
      rw [h3]
      refine (sum_norm_mom_sq_le_fact W c hQ S.card).trans ?_
      have hSc : S.card ≤ N := by
        have := Finset.card_le_card (Finset.mem_powerset.1 hS); omega
      gcongr
  have hci : ‖c i‖ ≤ 2 ^ (N - 1) * (√P * √(N.factorial * Q)) := by
    rw [coeff_eq_sum_mom W c i hWi hW]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_powerset, hKc, nsmul_eq_mul]
    norm_num
  rw [← hPK]
  calc ‖c i‖ ^ 2 ≤ (2 ^ (N - 1) * (√P * √(N.factorial * Q))) ^ 2 := by gcongr
    _ = 4 ^ (N - 1) * N.factorial * P * Q := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hP0, Real.sq_sqrt (by positivity), ← pow_mul,
          mul_comm (N - 1) 2, pow_mul]
        norm_num
        ring

theorem norm_sq_coeff_le_gen {N : ℕ} (Z : Fin N → Phase d) (c : Fin N → ℂ) (i : Fin N)
    (hZ : ∀ j, j ≠ i → Z j ≠ Z i) :
    ‖c i‖ ^ 2 ≤ 4 ^ (N - 1) * N.factorial *
      (∏ j, max 1 (dist (Z j) (Z i) ^ 2)⁻¹) *
        ‖∑ j, c j • tfShift (Z j) (gaussWin d)‖ ^ 2 := by
  obtain ⟨c', hc', hF⟩ := Provider.exists_norm_sum_tfShift_sub univ Z (Z i) (gaussWin d) c
  have hb := norm_sq_le_gen (fun j => cpx (Z j - Z i)) (dco (fun j => Z j - Z i) c') i
    (by simp [cpx_zero]) (fun j hj => by
      rw [nsq_cpx]; exact pow_pos (norm_pos_iff.2 (sub_ne_zero.2 (hZ j hj))) 2)
    (norm_sq_sum_eq (fun j => Z j - Z i) c')
  have hdi : ‖dco (fun j => Z j - Z i) c' i‖ = ‖c i‖ := by
    simp [dco, gph_zero, hc']
  rw [hdi] at hb
  simp only [nsq_cpx, ← dist_eq_norm] at hb
  simpa only [hF] using hb

/-- `π(z) g_d ∉ span{π(λ) g_d : λ ∈ Λ}` for `z ∉ Λ`. -/
theorem tfShift_notMem_gaborSpan (Λ : Finset (Phase d)) {z : Phase d} (hz : z ∉ Λ) :
    tfShift z (gaussWin d) ∉ gaborSpan (gaussWin d) Λ := by
  classical
  intro hmem
  obtain ⟨a, ha⟩ := (Fintype.mem_span_image_iff_exists_fun ℂ).1 hmem
  set n := Λ.card
  set e : Fin n ≃ ↥(Λ : Set (Phase d)) := Λ.equivFin.symm with he
  set Z : Fin (n + 1) → Phase d := Fin.cons z (fun k => ((e k : ↥(Λ : Set (Phase d))) : Phase d))
  set c : Fin (n + 1) → ℂ := Fin.cons 1 (fun k => -a (e k))
  have hsum : ∑ j, c j • tfShift (Z j) (gaussWin d) = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [Z, c, Fin.cons_zero, Fin.cons_succ, one_smul, neg_smul, Finset.sum_neg_distrib]
    rw [e.sum_comp (fun i => a i • tfShift (i : Phase d) (gaussWin d)), ha, add_neg_cancel]
  have hZ : ∀ j, j ≠ 0 → Z j ≠ Z 0 := by
    intro j hj
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hj
    simp only [Z, Fin.cons_zero, Fin.cons_succ]
    intro h
    exact hz (h ▸ (e k).2)
  have h := norm_sq_coeff_le_gen Z c 0 hZ
  rw [hsum, norm_zero] at h
  have h1 : (1 : ℝ) ≤ 0 := by simpa [c] using h
  linarith

theorem exceptionalSet_gaborSpan_gauss (Λ : Finset (Phase d)) :
    exceptionalSet (gaussWin d) (gaborSpan (gaussWin d) Λ) = ↑Λ := by
  ext z
  simp only [exceptionalSet, Set.mem_ofPred_eq, Finset.mem_coe]
  constructor
  · intro hz
    by_contra h
    exact tfShift_notMem_gaborSpan Λ h hz
  · intro hz
    exact Submodule.subset_span ⟨z, hz, rfl⟩

end Gauss

end Prop55


section Prop55B
open Metric

namespace Gauss

theorem tfShift_gaussWin_ae (z : Phase d) :
    (tfShift z (gaussWin d) : Rd d → ℂ) =ᵐ[volume] fun t =>
      ((Real.exp (-π * ‖(WithLp.ofLp z).1‖ ^ 2) : ℝ) : ℂ) *
        Complex.exp (2 * π * (((inner ℝ (WithLp.ofLp z).1 t : ℝ) : ℂ) +
          ((inner ℝ (WithLp.ofLp z).2 t : ℝ) : ℂ) * Complex.I)) * gfun d t := by
  have hgz : (fun t => gaussWin d (t - (WithLp.ofLp z).1)) =ᵐ[volume]
      fun t => gfun d (t - (WithLp.ofLp z).1) :=
    (measurePreserving_sub_right volume _).quasiMeasurePreserving.ae_eq_comp gaussWin_ae
  filter_upwards [tfShift_apply_ae z (gaussWin d), hgz] with t h1 h2
  rw [h1, h2]
  have key : ∀ (c A B C D E : ℂ), A + B = C + D + E →
      Complex.exp A * (c * Complex.exp B) =
        Complex.exp C * Complex.exp D * (c * Complex.exp E) := by
    intro c A B C D E h
    rw [mul_left_comm, ← Complex.exp_add, h, Complex.exp_add, Complex.exp_add]
    ring
  simp only [gfun, Complex.ofReal_mul, Complex.ofReal_exp]
  apply key
  rw [norm_sub_sq_real, real_inner_comm (WithLp.ofLp z).1 t]
  push_cast
  ring

theorem norm_gfun_sq (t : Rd d) :
    ‖gfun d t‖ ^ 2 = ((2 : ℝ) ^ ((d : ℝ) / 4)) ^ 2 * Real.exp (-2 * π * ‖t‖ ^ 2) := by
  rw [gfun, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow,
    sq (Real.exp _), ← Real.exp_add]
  ring_nf

/-- `t ↦ t_l g_d(t)`. -/
def xfun (l : Fin d) (t : Rd d) : ℂ := ((t l : ℝ) : ℂ) * gfun d t

theorem memLp_xfun (l : Fin d) : MemLp (xfun l) 2 volume := by
  have hc : Continuous (xfun (d := d) l) := by unfold xfun gfun; fun_prop
  refine (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2 ?_
  refine ((integrable_dom (d := d) 2 (c := 0)).const_mul
    (((2 : ℝ) ^ ((d : ℝ) / 4)) ^ 2)).mono' (by fun_prop) (ae_of_all _ fun t => ?_)
  simp only [domF, zero_mul, Real.exp_zero, mul_one]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), xfun, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, norm_gfun_sq]
  have h0 : |t l| ≤ ‖t‖ := by
    have := PiLp.norm_apply_le t l
    rwa [Real.norm_eq_abs] at this
  have h1 : |t l| ^ 2 ≤ (1 + ‖t‖) ^ 2 := by
    gcongr
    linarith
  calc |t l| ^ 2 * (((2 : ℝ) ^ ((d : ℝ) / 4)) ^ 2 * Real.exp (-2 * π * ‖t‖ ^ 2))
      ≤ (1 + ‖t‖) ^ 2 * (((2 : ℝ) ^ ((d : ℝ) / 4)) ^ 2 * Real.exp (-2 * π * ‖t‖ ^ 2)) := by
        gcongr
    _ = ((2 : ℝ) ^ ((d : ℝ) / 4)) ^ 2 * ((1 + ‖t‖) ^ 2 * Real.exp (-2 * π * ‖t‖ ^ 2)) := by
        ring

def xg (l : Fin d) : L2 d := (memLp_xfun l).toLp

theorem sum_cpx_mul (h : Phase d) (t : Rd d) :
    ∑ l, cpx h l * ((t l : ℝ) : ℂ) = ((inner ℝ (WithLp.ofLp h).1 t : ℝ) : ℂ) +
      ((inner ℝ (WithLp.ofLp h).2 t : ℝ) : ℂ) * Complex.I := by
  simp only [cpx, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

/-- The real-linear coordinate `z ↦ a_l + i b_l`. -/
def cpxCLM (l : Fin d) : Phase d →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp ((EuclideanSpace.proj l).comp phaseFst) +
    Complex.I • Complex.ofRealCLM.comp ((EuclideanSpace.proj l).comp phaseSnd)

theorem cpxCLM_apply (l : Fin d) (h : Phase d) : cpxCLM l h = cpx h l := by
  simp [cpxCLM, cpx, mul_comm]

/-- The derivative `D₀ h = 2π (∑_l (a_l + i b_l) t_l) g_d` of `z ↦ π(z) g_d` at `0`. -/
def D0 : Phase d →L[ℝ] L2 d := ∑ l, (cpxCLM l).smulRight ((2 * π : ℂ) • xg l)

theorem coeFn_D0 (h : Phase d) :
    ((D0 h : L2 d) : Rd d → ℂ) =ᵐ[volume] fun t =>
      (2 * π : ℂ) * (∑ l, cpx h l * ((t l : ℝ) : ℂ)) * gfun d t := by
  have hD : D0 h = ∑ l, ((2 * π : ℂ) * cpx h l) • xg l := by
    rw [D0, sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ContinuousLinearMap.smulRight_apply, cpxCLM_apply, smul_smul, mul_comm]
  rw [hD]
  filter_upwards [coeFn_finset_sum (d := d) Finset.univ (fun l => ((2 * π : ℂ) * cpx h l) • xg l),
    ae_all_iff.2 (fun l : Fin d => Lp.coeFn_smul ((2 * π : ℂ) * cpx h l) (xg l)),
    ae_all_iff.2 (fun l : Fin d => MemLp.coeFn_toLp (memLp_xfun l))] with t h1 h2 h3
  rw [h1, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h2 l, Pi.smul_apply, smul_eq_mul, show xg l = (memLp_xfun l).toLp from rfl, h3 l, xfun]
  ring

/-- The constant of the second-order remainder. -/
def Krem (d : ℕ) : ℝ :=
  (4 * π ^ 2 * Real.exp π + π) ^ 2 * ((2 : ℝ) ^ ((d : ℝ) / 4)) ^ 2 *
    ∫ t : Rd d, domF 4 (4 * π) t

theorem norm_rem_sq_le (h : Phase d) (hh : ‖h‖ ≤ 1) :
    ‖tfShift h (gaussWin d) - gaussWin d - D0 h‖ ^ 2 ≤ ‖h‖ ^ 4 * Krem d := by
  set a := (WithLp.ofLp h).1 with ha
  set b := (WithLp.ofLp h).2 with hb
  set s := ‖h‖ with hs
  set K₀ : ℝ := 4 * π ^ 2 * Real.exp π + π with hK₀
  set c2 : ℝ := ((2 : ℝ) ^ ((d : ℝ) / 4)) ^ 2 with hc2
  have hs0 : 0 ≤ s := norm_nonneg h
  have hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = s ^ 2 := by
    rw [hs, WithLp.prod_norm_sq_eq_of_L2]
    rfl
  set F : Rd d → ℂ := fun t =>
    (((Real.exp (-π * ‖a‖ ^ 2) : ℝ) : ℂ) *
      Complex.exp (2 * π * (((inner ℝ a t : ℝ) : ℂ) + ((inner ℝ b t : ℝ) : ℂ) * Complex.I)) - 1 -
      (2 * π : ℂ) * (((inner ℝ a t : ℝ) : ℂ) + ((inner ℝ b t : ℝ) : ℂ) * Complex.I)) *
      gfun d t with hF
  have hdiff : (⇑(tfShift h (gaussWin d) - gaussWin d - D0 h) : Rd d → ℂ) =ᵐ[volume] F := by
    filter_upwards [Lp.coeFn_sub (tfShift h (gaussWin d) - gaussWin d) (D0 h),
      Lp.coeFn_sub (tfShift h (gaussWin d)) (gaussWin d), tfShift_gaussWin_ae h, gaussWin_ae,
      coeFn_D0 h] with t h1 h2 h3 h4 h5
    rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, h4, h5, sum_cpx_mul, hF]
    ring
  have hbound : ∀ t, ‖F t‖ ^ 2 ≤ s ^ 4 * (K₀ ^ 2 * c2 * domF 4 (4 * π) t) := by
    intro t
    set r := ‖t‖ with hr
    have hr0 : 0 ≤ r := norm_nonneg t
    set W : ℂ := ((inner ℝ a t : ℝ) : ℂ) + ((inner ℝ b t : ℝ) : ℂ) * Complex.I with hW
    have hWn : ‖W‖ ≤ s * r := by
      have h1 : (inner ℝ a t) ^ 2 ≤ ‖a‖ ^ 2 * r ^ 2 := by
        rw [← sq_abs, ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm a t) 2
      have h2 : (inner ℝ b t) ^ 2 ≤ ‖b‖ ^ 2 * r ^ 2 := by
        rw [← sq_abs, ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm b t) 2
      have h3 : ‖W‖ ^ 2 ≤ (s * r) ^ 2 := by
        rw [hW, Complex.sq_norm, Complex.normSq_add_mul_I, mul_pow, ← hab]
        linarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h3
    have ha2 : ‖a‖ ^ 2 ≤ s ^ 2 := by linarith [sq_nonneg ‖b‖]
    set u : ℂ := (2 * π : ℂ) * W - ((π * ‖a‖ ^ 2 : ℝ) : ℂ) with hu
    have hun : ‖u‖ ≤ s * (π * (2 * r + 1)) := by
      calc ‖u‖ ≤ ‖(2 * π : ℂ) * W‖ + ‖((π * ‖a‖ ^ 2 : ℝ) : ℂ)‖ := norm_sub_le _ _
        _ = 2 * π * ‖W‖ + π * ‖a‖ ^ 2 := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            norm_num [abs_of_pos Real.pi_pos]
        _ ≤ 2 * π * (s * r) + π * s ^ 2 := by gcongr
        _ ≤ 2 * π * (s * r) + π * s := by
            gcongr; exact pow_le_of_le_one hs0 hh two_ne_zero
        _ = s * (π * (2 * r + 1)) := by ring
    set L := π * (2 * r + 1) with hL
    have hL0 : 0 ≤ L := by positivity
    have huL : ‖u‖ ≤ L := hun.trans (mul_le_of_le_one_left hL0 hh)
    have hX : (((Real.exp (-π * ‖a‖ ^ 2) : ℝ) : ℂ) * Complex.exp (2 * π * W) - 1 -
        (2 * π : ℂ) * W) = (Complex.exp u - ∑ n ∈ range 2, u ^ n / (n.factorial : ℂ)) -
          ((π * ‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one,
        Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, zero_add]
      rw [hu]
      push_cast
      ring_nf
    have hXn : ‖(((Real.exp (-π * ‖a‖ ^ 2) : ℝ) : ℂ) * Complex.exp (2 * π * W) - 1 -
        (2 * π : ℂ) * W)‖ ≤ s ^ 2 * (K₀ * ((1 + r) ^ 2 * Real.exp (2 * π * r))) := by
      rw [hX]
      have hR := Complex.norm_exp_sub_sum_le_norm_mul_exp u 2
      have he : Real.exp ‖u‖ ≤ Real.exp π * Real.exp (2 * π * r) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
      have hpa : ‖((π * ‖a‖ ^ 2 : ℝ) : ℂ)‖ ≤ π * s ^ 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        gcongr
      have hu2 : ‖u‖ ^ 2 ≤ s ^ 2 * (4 * π ^ 2 * (1 + r) ^ 2) := by
        calc ‖u‖ ^ 2 ≤ (s * (π * (2 * r + 1))) ^ 2 := by gcongr
          _ ≤ s ^ 2 * (4 * π ^ 2 * (1 + r) ^ 2) := by
              rw [mul_pow]; gcongr
              exact (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
                (by linarith : 2 * r + 1 ≤ 2 * (1 + r)) Real.pi_pos.le) 2).trans_eq (by ring)
      have h1 : 1 ≤ (1 + r) ^ 2 * Real.exp (2 * π * r) := by
        have := Real.one_le_exp (by positivity : 0 ≤ 2 * π * r)
        exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) this
      calc ‖(Complex.exp u - ∑ n ∈ range 2, u ^ n / (n.factorial : ℂ)) -
            ((π * ‖a‖ ^ 2 : ℝ) : ℂ)‖
          ≤ ‖u‖ ^ 2 * Real.exp ‖u‖ + π * s ^ 2 := (norm_sub_le _ _).trans (add_le_add hR hpa)
        _ ≤ s ^ 2 * (4 * π ^ 2 * (1 + r) ^ 2) * (Real.exp π * Real.exp (2 * π * r)) +
            π * s ^ 2 * ((1 + r) ^ 2 * Real.exp (2 * π * r)) :=
            add_le_add (mul_le_mul hu2 he (by positivity) (by positivity))
              (le_mul_of_one_le_right (by positivity) h1)
        _ = s ^ 2 * (K₀ * ((1 + r) ^ 2 * Real.exp (2 * π * r))) := by rw [hK₀]; ring
    have hg := norm_gfun_sq (d := d) t
    calc ‖F t‖ ^ 2 = ‖(((Real.exp (-π * ‖a‖ ^ 2) : ℝ) : ℂ) * Complex.exp (2 * π * W) - 1 -
          (2 * π : ℂ) * W)‖ ^ 2 * ‖gfun d t‖ ^ 2 := by
          simp only [hF, ← hW, norm_mul, mul_pow]
      _ ≤ (s ^ 2 * (K₀ * ((1 + r) ^ 2 * Real.exp (2 * π * r)))) ^ 2 *
          (c2 * Real.exp (-2 * π * r ^ 2)) := by
          rw [hg]; gcongr
      _ = s ^ 4 * (K₀ ^ 2 * c2 * domF 4 (4 * π) t) := by
          have he2 : Real.exp (4 * π * r) = Real.exp (2 * π * r) ^ 2 := by
            rw [sq, ← Real.exp_add]; ring_nf
          simp only [domF, ← hr, he2]
          ring
  have hdiff2 : (fun t => ‖(⇑(tfShift h (gaussWin d) - gaussWin d - D0 h) : Rd d → ℂ) t‖ ^ 2)
      =ᵐ[volume] fun t => ‖F t‖ ^ 2 := hdiff.mono fun t ht => by simp only [ht]
  rw [norm_sq_eq_integral, integral_congr_ae hdiff2]
  have hint := ((integrable_dom (d := d) 4 (c := 4 * π)).const_mul
    (K₀ ^ 2 * c2)).const_mul (s ^ 4)
  calc ∫ t, ‖F t‖ ^ 2 ≤ ∫ t, s ^ 4 * (K₀ ^ 2 * c2 * domF 4 (4 * π) t) :=
        integral_mono_of_nonneg (ae_of_all _ fun t => by positivity) hint (ae_of_all _ hbound)
    _ = s ^ 4 * Krem d := by
        rw [integral_const_mul, integral_const_mul, Krem, ← hK₀, ← hc2]

theorem hasFDerivAt_tfShift_gaussWin :
    HasFDerivAt (fun z : Phase d => tfShift z (gaussWin d)) (D0 (d := d)) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO ?_
    (Asymptotics.isLittleO_norm_pow_id (E' := Phase d) (n := 2) one_lt_two)
  refine Asymptotics.IsBigO.of_bound (√(Krem d)) ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : Phase d) one_pos] with h hh
  rw [mem_closedBall, dist_zero_right] at hh
  rw [zero_add, tfShift_zero_apply, norm_pow, norm_norm]
  have := norm_rem_sq_le h hh
  calc ‖tfShift h (gaussWin d) - gaussWin d - D0 h‖
      = √(‖tfShift h (gaussWin d) - gaussWin d - D0 h‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √(‖h‖ ^ 4 * Krem d) := Real.sqrt_le_sqrt this
    _ = √(Krem d) * ‖h‖ ^ 2 := by
        rw [Real.sqrt_mul (by positivity), show ‖h‖ ^ 4 = (‖h‖ ^ 2) ^ 2 by ring,
          Real.sqrt_sq (by positivity)]
        ring

theorem tfShift_add_eq (w z : Phase d) (f : L2 d) :
    tfShift (w + z) f = Complex.exp (2 * π * Complex.I *
      ((inner ℝ (WithLp.ofLp z).2 (WithLp.ofLp w).1 : ℝ) : ℂ)) • tfShift w (tfShift z f) := by
  rw [tfShift_tfShift, smul_smul, ← Complex.exp_add]
  rw [show 2 * (π : ℂ) * Complex.I * ((inner ℝ (WithLp.ofLp z).2 (WithLp.ofLp w).1 : ℝ) : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I *
        ((-inner ℝ (WithLp.ofLp z).2 (WithLp.ofLp w).1 : ℝ) : ℂ) = 0 by push_cast; ring,
    Complex.exp_zero, one_smul]

theorem differentiableAt_tfShift_add (w : Phase d) :
    DifferentiableAt ℝ (fun z : Phase d => tfShift (w + z) (gaussWin d)) 0 := by
  have h0 := (hasFDerivAt_tfShift_gaussWin (d := d)).differentiableAt
  have heq : (fun z : Phase d => tfShift (w + z) (gaussWin d)) = fun z =>
      Complex.exp (2 * π * Complex.I * ((inner ℝ (WithLp.ofLp z).2 (WithLp.ofLp w).1 : ℝ) : ℂ)) •
        tfShift w (tfShift z (gaussWin d)) := by
    funext z; exact tfShift_add_eq w z _
  rw [heq]
  have hc : DifferentiableAt ℝ (fun z : Phase d => Complex.exp (2 * π * Complex.I *
      ((inner ℝ (WithLp.ofLp z).2 (WithLp.ofLp w).1 : ℝ) : ℂ))) 0 := by
    have hl : DifferentiableAt ℝ (fun z : Phase d =>
        ((inner ℝ (WithLp.ofLp z).2 (WithLp.ofLp w).1 : ℝ) : ℂ)) 0 := by
      have : (fun z : Phase d => ((inner ℝ (WithLp.ofLp z).2 (WithLp.ofLp w).1 : ℝ) : ℂ)) =
          fun z => Complex.ofRealCLM (((innerSL ℝ (WithLp.ofLp w).1).comp phaseSnd) z) := by
        funext z
        simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, phaseSnd_apply,
          Complex.ofRealCLM_apply]
        rw [real_inner_comm]
      rw [this]
      exact (Complex.ofRealCLM.comp ((innerSL ℝ _).comp phaseSnd)).differentiableAt
    exact (hl.const_mul _).cexp
  have : ContinuousSMul ℝ (Phase d) := IsBoundedSMul.continuousSMul
  have hf : DifferentiableAt ℝ (fun z : Phase d => tfShift w (tfShift z (gaussWin d))) 0 :=
    ((tfShift w).toContinuousLinearMap.restrictScalars ℝ).differentiableAt.comp (0 : Phase d) h0
  exact hc.smul hf

end Gauss

end Prop55B

section Prop55C
open Metric

namespace Gauss

theorem exists_sep_pos (Λ : Finset (Phase d)) (w : Phase d) :
    ∃ ρ > 0, ∀ μ ∈ Λ, μ ≠ w → ρ ≤ dist μ w := by
  classical
  by_cases hS : ((Λ.erase w).image (fun μ => dist μ w)).Nonempty
  · refine ⟨((Λ.erase w).image (fun μ => dist μ w)).min' hS, ?_, fun μ hμ hne => ?_⟩
    · obtain ⟨μ, hμ, hμeq⟩ := Finset.mem_image.1 (Finset.min'_mem _ hS)
      rw [← hμeq]; exact dist_pos.2 (Finset.ne_of_mem_erase hμ)
    · exact Finset.min'_le _ _ (Finset.mem_image.2 ⟨μ, Finset.mem_erase.2 ⟨hne, hμ⟩, rfl⟩)
  · exact ⟨1, one_pos, fun μ hμ hne =>
      absurd ⟨_, Finset.mem_image.2 ⟨μ, Finset.mem_erase.2 ⟨hne, hμ⟩, rfl⟩⟩ hS⟩

/-- The derivative of `z ↦ π(w + z) g_d` at `0` in a direction `v ≠ 0` is not in the Gabor
span of `Λ ∋ w`. -/
theorem fderiv_notMem_gaborSpan (Λ : Finset (Phase d)) {w : Phase d} (hw : w ∈ Λ)
    {D : Phase d →L[ℝ] L2 d}
    (hD : HasFDerivAt (fun z : Phase d => tfShift (w + z) (gaussWin d)) D 0)
    {v : Phase d} (hv : v ≠ 0) : D v ∉ gaborSpan (gaussWin d) Λ := by
  classical
  intro hmem
  obtain ⟨a, ha⟩ := (Fintype.mem_span_image_iff_exists_fun ℂ).1 hmem
  obtain ⟨ρ, hρ, hρw⟩ := exists_sep_pos Λ w
  set n := Λ.card with hn
  set B : ℝ := max 1 (4 / ρ ^ 2) with hB
  have hB1 : 1 ≤ B := le_max_left _ _
  set A : ℝ := 4 ^ n * ((n + 1).factorial : ℝ) * B ^ n with hAdef
  have hA : 0 < A := by positivity
  set ε : ℝ := 1 / (2 * √A) with hεdef
  have hε : 0 < ε := by positivity
  have hεA : A * ε ^ 2 = 1 / 4 := by
    rw [hεdef, div_pow, mul_pow, Real.sq_sqrt hA.le]; field_simp; ring
  have hlo := (hasFDerivAt_iff_isLittleO_nhds_zero.1 hD).def hε
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff.1 hlo
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  set r : ℝ := min (δ₁ / 2) (min 1 (ρ / 2)) with hrdef
  have hr : 0 < r := lt_min (by positivity) (lt_min one_pos (by positivity))
  have hr1 : r ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hrρ : r ≤ ρ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set s : ℝ := r / ‖v‖ with hsdef
  have hs : 0 < s := div_pos hr hvn
  have hsv : ‖s • v‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, hsdef, div_mul_cancel₀ _ hvn.ne']
  have hF := hball (y := s • v) (by
    rw [dist_zero_right, hsv]; linarith [min_le_left (δ₁ / 2) (min 1 (ρ / 2))])
  simp only [zero_add, add_zero] at hF
  rw [hsv, ContinuousLinearMap.map_smul, ← ha] at hF
  -- the configuration
  set e : Fin n ≃ ↥(Λ : Set (Phase d)) := Λ.equivFin.symm with he
  set ind : ↥(Λ : Set (Phase d)) → ℂ := fun i => if (i : Phase d) = w then 1 else 0 with hind
  set Z : Fin (n + 1) → Phase d :=
    Fin.cons (w + s • v) (fun k => ((e k : ↥(Λ : Set (Phase d))) : Phase d)) with hZ
  set c : Fin (n + 1) → ℂ := Fin.cons 1 (fun k => -(ind (e k) + (s : ℂ) * a (e k))) with hc
  have hsum : ∑ j, c j • tfShift (Z j) (gaussWin d) = tfShift (w + s • v) (gaussWin d) -
      tfShift w (gaussWin d) - s • ∑ i, a i • tfShift (i : Phase d) (gaussWin d) := by
    rw [Fin.sum_univ_succ]
    simp only [hZ, hc, Fin.cons_zero, Fin.cons_succ, one_smul, neg_smul, add_smul,
      Finset.sum_neg_distrib, Finset.sum_add_distrib]
    rw [e.sum_comp (fun i => ind i • tfShift (i : Phase d) (gaussWin d)),
      e.sum_comp (fun i => ((s : ℂ) * a i) • tfShift (i : Phase d) (gaussWin d))]
    have h1 : ∑ i : ↥(Λ : Set (Phase d)), ind i • tfShift (i : Phase d) (gaussWin d) =
        tfShift w (gaussWin d) := by
      rw [Fintype.sum_eq_single ⟨w, hw⟩ (fun i hi => by
        have : (i : Phase d) ≠ w := fun h => hi (Subtype.ext h)
        simp [hind, this])]
      simp [hind]
    have h2 : ∑ i : ↥(Λ : Set (Phase d)), ((s : ℂ) * a i) • tfShift (i : Phase d) (gaussWin d) =
        s • ∑ i, a i • tfShift (i : Phase d) (gaussWin d) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← smul_smul, Complex.coe_smul]
      rfl
    rw [h1, h2]
    abel
  have hZne : ∀ j, j ≠ 0 → Z j ≠ Z 0 := by
    intro j hj
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hj
    simp only [hZ, Fin.cons_zero, Fin.cons_succ]
    intro h
    by_cases hkw : ((e k : ↥(Λ : Set (Phase d))) : Phase d) = w
    · rw [hkw] at h
      have : s • v = 0 := by
        have := congrArg (fun x => x - w) h
        simpa using this.symm
      exact hv ((smul_eq_zero.1 this).resolve_left hs.ne')
    · have h1 := hρw _ (e k).2 hkw
      have h2 : dist ((e k : ↥(Λ : Set (Phase d))) : Phase d) w ≤ r := by
        rw [h, dist_eq_norm, add_sub_cancel_left, hsv]
      linarith
  have hb := norm_sq_coeff_le_gen Z c 0 hZne
  rw [hsum] at hb
  have hc0 : ‖c 0‖ = 1 := by simp [hc]
  rw [hc0, one_pow, Nat.add_sub_cancel] at hb
  -- the product of distance factors
  have hprod : (∏ j, max 1 (dist (Z j) (Z 0) ^ 2)⁻¹) ≤ B ^ n * (r ^ 2)⁻¹ := by
    rw [Fin.prod_univ_succ]
    simp only [hZ, Fin.cons_zero, Fin.cons_succ, dist_self]
    rw [show max (1 : ℝ) ((0 : ℝ) ^ 2)⁻¹ = 1 by simp, one_mul]
    rw [e.prod_comp (fun i => max 1 (dist (i : Phase d) (w + s • v) ^ 2)⁻¹)]
    have hle : ∀ i : ↥(Λ : Set (Phase d)), max 1 (dist (i : Phase d) (w + s • v) ^ 2)⁻¹ ≤
        B * (if (i : Phase d) = w then (r ^ 2)⁻¹ else 1) := by
      intro i
      by_cases hiw : (i : Phase d) = w
      · rw [ite_eq_left hiw, hiw, dist_eq_norm, sub_add_cancel_left, norm_neg, hsv]
        have hr2 : 1 ≤ (r ^ 2)⁻¹ := one_le_inv₀ (by positivity) |>.2 (by nlinarith)
        rw [max_eq_right hr2]
        exact le_mul_of_one_le_left (by positivity) hB1
      · rw [ite_eq_right hiw, mul_one]
        have h1 := hρw _ i.2 hiw
        have h2 : ρ / 2 ≤ dist (i : Phase d) (w + s • v) := by
          have := dist_triangle (i : Phase d) (w + s • v) w
          rw [dist_comm (w + s • v) w, dist_eq_norm w, sub_add_cancel_left, norm_neg, hsv] at this
          linarith
        refine max_le hB1 ?_
        calc (dist (i : Phase d) (w + s • v) ^ 2)⁻¹ ≤ ((ρ / 2) ^ 2)⁻¹ := by
              gcongr
          _ = 4 / ρ ^ 2 := by field_simp; ring
          _ ≤ B := le_max_right _ _
    calc ∏ i : ↥(Λ : Set (Phase d)), max 1 (dist (i : Phase d) (w + s • v) ^ 2)⁻¹
        ≤ ∏ i : ↥(Λ : Set (Phase d)), B * (if (i : Phase d) = w then (r ^ 2)⁻¹ else 1) :=
          Finset.prod_le_prod₀ (fun i _ => le_trans zero_le_one (le_max_left _ _))
            (fun i _ => hle i)
      _ = B ^ n * (r ^ 2)⁻¹ := by
          have hcard : Fintype.card ↥(Λ : Set (Phase d)) = n := by simp [hn]
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard]
          rw [Fintype.prod_eq_single ⟨w, hw⟩ (fun i hi => by
            have : (i : Phase d) ≠ w := fun h => hi (Subtype.ext h)
            simp [this])]
          simp
  have hFsq : ‖tfShift (w + s • v) (gaussWin d) - tfShift w (gaussWin d) -
      s • ∑ i, a i • tfShift (i : Phase d) (gaussWin d)‖ ^ 2 ≤ (ε * r) ^ 2 := by
    gcongr
  have : (1 : ℝ) ≤ 1 / 4 := by
    calc (1 : ℝ) ≤ 4 ^ n * ((n + 1).factorial : ℝ) * (∏ j, max 1 (dist (Z j) (Z 0) ^ 2)⁻¹) *
          ‖tfShift (w + s • v) (gaussWin d) - tfShift w (gaussWin d) -
            s • ∑ i, a i • tfShift (i : Phase d) (gaussWin d)‖ ^ 2 := hb
      _ ≤ 4 ^ n * ((n + 1).factorial : ℝ) * (B ^ n * (r ^ 2)⁻¹) * (ε * r) ^ 2 := by
          gcongr
      _ = A * ε ^ 2 := by rw [hAdef]; field_simp
      _ = 1 / 4 := hεA
  norm_num at this

theorem posDef_nondegMatrix_gauss (Λ : Finset (Phase d)) {w : Phase d} (hw : w ∈ Λ) :
    (nondegMatrix (gaussWin d) (gaborSpan (gaussWin d) Λ) w).PosDef := by
  classical
  set V := gaborSpan (gaussWin d) Λ with hVdef
  have hVfin : FiniteDimensional ℂ V :=
    FiniteDimensional.span_of_finite ℂ (Λ.finite_toSet.image _)
  have hVc : V.HasOrthogonalProjection := inferInstance
  set D := fderiv ℝ (fun z : Phase d => tfShift (w + z) (gaussWin d)) 0 with hDdef
  have hD : HasFDerivAt (fun z : Phase d => tfShift (w + z) (gaussWin d)) D 0 :=
    (differentiableAt_tfShift_add w).hasFDerivAt
  set e : Fin d ⊕ Fin d → Phase d :=
    Sum.elim (fun l => WithLp.toLp 2 (EuclideanSpace.single l 1, 0))
    (fun l => WithLp.toLp 2 (0, EuclideanSpace.single l 1)) with he
  set P := Vᗮ.starProjection with hP
  have hM : ∀ i j, nondegMatrix (gaussWin d) V w i j =
      (inner ℂ (P (D (e i))) (P (D (e j)))).re := fun i j => rfl
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · refine Matrix.IsHermitian.ext fun i j => ?_
    rw [hM, hM, star_trivial, ← inner_conj_symm, Complex.conj_re]
  · intro x hx
    set v : Phase d := ∑ i, x i • e i with hv
    have hPD : P (D v) = ∑ i, (x i : ℂ) • P (D (e i)) := by
      rw [hv, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ContinuousLinearMap.map_smul, P.map_smul_of_tower, Complex.coe_smul]
      rfl
    have hq : dotProduct (star x) (Matrix.mulVec (nondegMatrix (gaussWin d) V w) x) =
        ‖P (D v)‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hPD]
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
        RCLike.re_to_complex, Complex.re_sum, dotProduct, Matrix.mulVec, star_trivial, hM,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      have hs := inner_re_symm (𝕜 := ℂ) (P (D (e i))) (P (D (e j)))
      simp only [RCLike.re_to_complex] at hs
      rw [hs]
      ring
    rw [hq]
    have hv0 : v ≠ 0 := by
      intro h0
      apply hx
      funext i
      cases i with
      | inl l =>
        have := congrArg (fun u : Phase d => (WithLp.ofLp u).1 l) h0
        simpa [hv, he, Fintype.sum_sum_type, Prod.fst_sum, Prod.snd_sum, PiLp.single_apply,
          Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq'] using this
      | inr l =>
        have := congrArg (fun u : Phase d => (WithLp.ofLp u).2 l) h0
        simpa [hv, he, Fintype.sum_sum_type, Prod.fst_sum, Prod.snd_sum, PiLp.single_apply,
          Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq'] using this
    have hPD0 : P (D v) ≠ 0 := by
      intro h0
      rw [hP, Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal] at h0
      exact fderiv_notMem_gaborSpan Λ hw hD hv0 h0
    have := norm_pos_iff.2 hPD0
    positivity

end Gauss

end Prop55C

end HRT

end

end
