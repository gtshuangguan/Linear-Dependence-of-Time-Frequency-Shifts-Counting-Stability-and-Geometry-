module

public import Mathlib
public import HRTLean.Frozen.Defs.EffExceptionalSet
public import HRTLean.Frozen.Defs.GaussWin
public import HRTLean.Frozen.Defs.ThetaGauss
import HRTLean.Frozen.Lemma22
import HRTLean.Frozen.Prop42Lower
import HRTLean.Infra.GaussGram
import HRTLean.Infra.Packing

/-!
# Provider for `HRT.effExceptionalSet_gaussWin_cover_volume`

Same route as the source (L952–L958): with `ε₀ = (2(m+1)²Θ_m(1))^{-1/2}` and
`δ = (ε/ε₀)^{1/m}`, `m + 1` points of `E_ε(g_d,V)` that are `δ`-separated would contradict
(eq:gauss-k) (the frozen `HRT.inv_le_gramEig_gaussWin`) and Lemma 2.2 (the frozen
`HRT.gramEig_le_sum_infDist_sq`); a maximal `δ`-separated subset has at most `m` points and its
closed `δ`-balls cover `E_ε(g_d,V)` (`HRT.exists_finset_cover_of_separated_card_le`), so
`|E_ε(g_d,V)| ≤ m |B(0,1)| ε₀^{-2d/m} ε^{2d/m}`.
-/

public section

noncomputable section

open MeasureTheory Real Finset
open scoped ComplexConjugate
open Metric

namespace HRT.Provider

open HRT

variable {d : ℕ}

theorem card_le_of_gauss (hd : 1 ≤ d) {m : ℕ} (V : Submodule ℂ (L2 d))
    [FiniteDimensional ℂ V] (hV : Module.finrank ℂ V ≤ m) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hβ : 2 * ((m + 1 : ℕ) : ℝ) * ε ^ 2 ≤ ((m + 1) * thetaGauss m δ)⁻¹)
    (t : Finset (Phase d)) (ht : (t : Set (Phase d)) ⊆ effExceptionalSet (gaussWin d) V ε)
    (hsep : (t : Set (Phase d)).Pairwise (fun x y => δ ≤ dist x y)) : t.card ≤ m := by
  by_contra hcard
  obtain ⟨Z, hZinj, hZt⟩ := exists_injective_fin_of_le_card t (n := m + 1) (by omega)
  have hZsep : ∀ i j, i ≠ j → δ ≤ dist (Z i) (Z j) :=
    fun i j hij => hsep (hZt i) (hZt j) (hZinj.ne hij)
  have hlow := (HRT.inv_le_gramEig_gaussWin hd hδ Z hZsep (Fin.last m)).1
  have hup :=
    _root_.HRT.gramEig_le_sum_infDist_sq (fun i => tfShift (Z i) (gaussWin d)) m (by omega) V hV
  have hsum : ∑ j, infDist (tfShift (Z j) (gaussWin d)) (V : Set (L2 d)) ^ 2 ≤ (m + 1) * ε ^ 2 := by
    calc ∑ j, infDist (tfShift (Z j) (gaussWin d)) (V : Set (L2 d)) ^ 2
        ≤ ∑ _j : Fin (m + 1), ε ^ 2 :=
          Finset.sum_le_sum fun j _ => pow_le_pow_left₀ infDist_nonneg (ht (hZt j)) 2
      _ = (m + 1) * ε ^ 2 := by simp
  have h1 : ((Fin.last m : Fin (m + 1)).val + 1 : ℝ) = (m + 1 : ℕ) := by simp
  have hfin : (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m := rfl
  rw [hfin] at hup
  have := hlow.trans (hup.1.trans hup.2)
  simp only [Fin.val_last] at this
  push_cast at hβ
  nlinarith [sq_pos_of_pos hε]

theorem effExceptionalSet_gaussWin_cover_volume {m : ℕ} (hm : 2 ≤ m) :
    ∃ ε₀ > 0, ∀ d : ℕ, 1 ≤ d → ∃ C > 0, ∀ V : Submodule ℂ (L2 d), FiniteDimensional ℂ V →
      Module.finrank ℂ V ≤ m → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        (∃ s : Finset (Phase d), s.card ≤ m ∧
          effExceptionalSet (gaussWin d) V ε ⊆ ⋃ x ∈ s, closedBall x ((ε / ε₀) ^ (1 / (m : ℝ)))) ∧
        volume (effExceptionalSet (gaussWin d) V ε) ≤
          ENNReal.ofReal (C * ε ^ (2 * d / (m : ℝ))) := by
  set T := thetaGauss m 1 with hTdef
  have hT : 0 < T := Gauss.thetaGauss_pos m 1
  set ε₀ := (Real.sqrt (2 * ((m + 1 : ℕ) : ℝ) ^ 2 * T))⁻¹ with hε₀def
  have hε₀ : 0 < ε₀ := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  have hε₀sq : ε₀ ^ 2 = (2 * ((m + 1 : ℕ) : ℝ) ^ 2 * T)⁻¹ := by
    rw [hε₀def, inv_pow, Real.sq_sqrt (by positivity)]
  refine ⟨ε₀, hε₀, fun d hd => ?_⟩
  set q : ℝ := (m : ℝ) with hqdef
  have hq : 0 < q := by rw [hqdef]; exact_mod_cast (by omega : 0 < m)
  set B := (volume (ball (0 : Phase d) 1)).toReal
  have hB : 0 < B := ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne'
    measure_ball_lt_top.ne
  refine ⟨m * B / ε₀ ^ (2 * d / q), by positivity, fun V hVfd hV ε hε hεle => ?_⟩
  set δ := (ε / ε₀) ^ (1 / q) with hδdef
  have hεε₀ : 0 < ε / ε₀ := div_pos hε hε₀
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos hεε₀ _
  have hδ1 : δ ≤ 1 := Real.rpow_le_one hεε₀.le ((div_le_one hε₀).mpr hεle) (by positivity)
  have hδpow : δ ^ (2 * m) = (ε / ε₀) ^ 2 := by
    rw [hδdef, ← Real.rpow_natCast, ← Real.rpow_mul hεε₀.le]
    rw [show 1 / q * ((2 * m : ℕ) : ℝ) = (2 : ℝ) by
      rw [hqdef]; push_cast; field_simp]
    norm_cast
  have hβ : 2 * ((m + 1 : ℕ) : ℝ) * ε ^ 2 ≤ ((m + 1) * thetaGauss m δ)⁻¹ := by
    have hΘ := Gauss.thetaGauss_le m hδ0 hδ1
    rw [hδpow] at hΘ
    have hΘp := Gauss.thetaGauss_pos m δ
    calc 2 * ((m + 1 : ℕ) : ℝ) * ε ^ 2 = ((m + 1) * (((ε / ε₀) ^ 2)⁻¹ * T))⁻¹ := by
          rw [div_pow, hε₀sq]; field_simp; push_cast; ring
      _ ≤ ((m + 1) * thetaGauss m δ)⁻¹ := inv_anti₀ (by positivity) (by gcongr)
  have hpack : ∀ t : Finset (Phase d), (t : Set (Phase d)) ⊆ effExceptionalSet (gaussWin d) V ε →
      (t : Set (Phase d)).Pairwise (fun x y => δ ≤ dist x y) → t.card ≤ m :=
    fun t ht hsep => card_le_of_gauss hd V hV hε hδ0 hβ t ht hsep
  obtain ⟨s, hs, -, hcover⟩ := exists_finset_cover_of_separated_card_le _ hδ0.le m hpack
  refine ⟨⟨s, hs, hcover⟩, ?_⟩
  calc volume (effExceptionalSet (gaussWin d) V ε) ≤ volume (⋃ x ∈ s, closedBall x δ) :=
        measure_mono hcover
    _ ≤ s.card * (ENNReal.ofReal (δ ^ (2 * d)) * volume (ball (0 : Phase d) 1)) :=
        volume_biUnion_closedBall_le s hδ0.le
    _ = ENNReal.ofReal (s.card * δ ^ (2 * d) * B) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast, ENNReal.ofReal_toReal measure_ball_lt_top.ne, mul_assoc]
    _ ≤ ENNReal.ofReal (m * B / ε₀ ^ (2 * d / q) * ε ^ (2 * d / q)) := by
        apply ENNReal.ofReal_le_ofReal
        have hδpow' : δ ^ (2 * d) = ε ^ (2 * d / q) / ε₀ ^ (2 * d / q) := by
          rw [hδdef, ← Real.rpow_natCast, ← Real.rpow_mul hεε₀.le, Real.div_rpow hε.le hε₀.le]
          congr 2 <;> push_cast <;> ring
        rw [hδpow']
        have hcard : (s.card : ℝ) ≤ m := by exact_mod_cast hs
        have : 0 ≤ ε ^ (2 * d / q) / ε₀ ^ (2 * d / q) * B := by positivity
        calc (s.card : ℝ) * (ε ^ (2 * d / q) / ε₀ ^ (2 * d / q)) * B
            = s.card * (ε ^ (2 * d / q) / ε₀ ^ (2 * d / q) * B) := by ring
          _ ≤ m * (ε ^ (2 * d / q) / ε₀ ^ (2 * d / q) * B) := by gcongr
          _ = m * B / ε₀ ^ (2 * d / q) * ε ^ (2 * d / q) := by ring

end HRT.Provider

end

end
