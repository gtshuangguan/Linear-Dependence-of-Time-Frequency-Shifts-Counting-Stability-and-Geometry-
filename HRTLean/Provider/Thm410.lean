module

public import Mathlib
public import HRTLean.Frozen.Defs.EffExceptionalSet
public import HRTLean.Frozen.Defs.GramBeta
public import HRTLean.Frozen.Defs.Stft
import HRTLean.Frozen.Cor49Ineq
import HRTLean.Infra.GramBeta
import HRTLean.Infra.Packing

/-!
# Provider for `HRT.effExceptionalSet_cover_volume` (Theorem 4.10 = Theorem B)

Source route (L1141-L1164): with `N = m² + 1`, `b = β(1)` and `0 < δ ≤ 1`,
`β(δ) ≥ b δ^{2m²}` (`HRT.gramBeta_one_mul_pow_le`). Put `ε₀ = (b/(4N))^{1/2}` and
`δ = (ε/ε₀)^{1/m²}`; then `β(δ) ≥ 4N ε²`. If `E_ε(f,V)` had `N` points that are `δ`-separated,
(eq:dist-sum) (the sealed frozen `HRT.sum_infDist_sq_ge_gramBeta`) would give
`2N ε² ≤ β(δ)/2 ≤ ∑ dist(π(z_j)f, V)² ≤ N ε²`. So a maximal `δ`-separated subset has at most `m²`
points, its closed `δ`-balls cover `E_ε(f,V)`, and `|E_ε(f,V)| ≤ m² ω_{2d} δ^{2d}`, which is
`C ε^{2d/m²}` with `C = m² |B(0,1)| ε₀^{-2d/m²}`. Same route as the source; the packing and volume
steps are `HRT.exists_finset_cover_of_separated_card_le` and `HRT.volume_biUnion_closedBall_le`.
-/

public section

noncomputable section

open MeasureTheory Metric

namespace HRT.Provider

open HRT

variable {d : ℕ}

/-- The separation step of Theorem 4.10 (L1150-L1159): if `4N ε² ≤ β(δ)` with `N = m² + 1` and
`ε > 0`, every `δ`-separated finite subset of `E_ε(f,V)` with `dim V ≤ m` has at most `m²`
points. -/
theorem card_le_of_gramBeta (hd : 1 ≤ d) {m : ℕ} (hm : 1 ≤ m) {r κ : ℝ} (hr : 0 < r)
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (f : L2 d) (hf : ‖f‖ = 1)
    (hfr : ∀ w : Phase d, ‖w‖ ≤ r → κ ≤ ‖stft f f w‖) (V : Submodule ℂ (L2 d))
    [FiniteDimensional ℂ V] (hV : Module.finrank ℂ V ≤ m) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hβ : 4 * ((m ^ 2 + 1 : ℕ) : ℝ) * ε ^ 2 ≤ gramBeta d (m ^ 2 + 1) r κ δ)
    (t : Finset (Phase d)) (ht : (t : Set (Phase d)) ⊆ effExceptionalSet f V ε)
    (hsep : (t : Set (Phase d)).Pairwise (fun x y => δ ≤ dist x y)) : t.card ≤ m ^ 2 := by
  by_contra hcard
  set N := m ^ 2 + 1 with hNdef
  obtain ⟨Z, hZinj, hZt⟩ := exists_injective_fin_of_le_card t (n := N) (by omega)
  have hZsep : ∀ i j, i ≠ j → δ ≤ dist (Z i) (Z j) :=
    fun i j hij => hsep (hZt i) (hZt j) (hZinj.ne hij)
  have hN2 : 2 ≤ N := by nlinarith
  have h := HRT.sum_infDist_sq_ge_gramBeta hd f hf hκ0 hκ1 hr hfr hN2 hδ Z hZsep V hV
    (by omega)
  have hup : ∑ j, infDist (tfShift (Z j) f) (V : Set (L2 d)) ^ 2 ≤ N * ε ^ 2 := by
    calc ∑ j, infDist (tfShift (Z j) f) (V : Set (L2 d)) ^ 2 ≤ ∑ _j : Fin N, ε ^ 2 :=
          Finset.sum_le_sum fun j _ => pow_le_pow_left₀ infDist_nonneg (ht (hZt j)) 2
      _ = N * ε ^ 2 := by simp
  have hN1 : ((N : ℕ) : ℝ) - m ^ 2 = 1 := by
    rw [hNdef]; push_cast; ring
  rw [hN1] at h
  have hNpos : (0 : ℝ) < N := by positivity
  nlinarith [sq_pos_of_pos hε]

/-- Theorem 4.10 (`cor:measure`, Theorem B at `κ = 1/2`), with `N = m² + 1`, `b = β(1)`,
`ε₀ = (b/(4N))^{1/2}` and `C = m² |B(0,1)| ε₀^{-2d/m²}` (L1146-L1164). -/
theorem effExceptionalSet_cover_volume (hd : 1 ≤ d) {m : ℕ} (hm : 2 ≤ m) {r κ : ℝ}
    (hr : 0 < r) (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ f : L2 d, ‖f‖ = 1 → (∀ w : Phase d, ‖w‖ ≤ r → κ ≤ ‖stft f f w‖) →
      ∀ V : Submodule ℂ (L2 d), FiniteDimensional ℂ V → Module.finrank ℂ V ≤ m →
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        (∃ s : Finset (Phase d), s.card ≤ m ^ 2 ∧
          effExceptionalSet f V ε ⊆ ⋃ x ∈ s, closedBall x ((ε / ε₀) ^ (1 / (m ^ 2 : ℝ)))) ∧
        volume (effExceptionalSet f V ε) ≤ ENNReal.ofReal (C * ε ^ (2 * d / (m ^ 2 : ℝ))) := by
  set N := m ^ 2 + 1 with hNdef
  set b := gramBeta d N r κ 1 with hbdef
  have hb : 0 < b := gramBeta_pos hd (by omega) hκ0 hr one_pos
  have hNpos : (0 : ℝ) < N := by positivity
  set ε₀ := Real.sqrt (b / (4 * N)) with hε₀def
  have hε₀ : 0 < ε₀ := Real.sqrt_pos.mpr (by positivity)
  have hε₀sq : ε₀ ^ 2 = b / (4 * N) := Real.sq_sqrt (by positivity)
  set q : ℝ := (m ^ 2 : ℝ) with hqdef
  have hq : 0 < q := by positivity
  set B := (volume (ball (0 : Phase d) 1)).toReal
  have hB : 0 < B := ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne'
    measure_ball_lt_top.ne
  refine ⟨ε₀, hε₀, (m ^ 2 : ℕ) * B / ε₀ ^ (2 * d / q), by positivity,
    fun f hf hfr V hVfd hV ε hε hεle => ?_⟩
  set δ := (ε / ε₀) ^ (1 / q) with hδdef
  have hεε₀ : 0 < ε / ε₀ := div_pos hε hε₀
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos hεε₀ _
  have hδ1 : δ ≤ 1 := Real.rpow_le_one hεε₀.le ((div_le_one hε₀).mpr hεle) (by positivity)
  have hδpow : δ ^ (2 * (N - 1)) = (ε / ε₀) ^ 2 := by
    rw [hδdef, ← Real.rpow_natCast, ← Real.rpow_mul hεε₀.le]
    rw [show 1 / q * ((2 * (N - 1) : ℕ) : ℝ) = (2 : ℝ) by
      rw [hNdef, Nat.add_sub_cancel, hqdef]; push_cast; field_simp]
    norm_cast
  have hβ : 4 * (N : ℝ) * ε ^ 2 ≤ gramBeta d N r κ δ := by
    refine le_trans (le_of_eq ?_) (gramBeta_one_mul_pow_le (by omega) hr hδ0 hδ1)
    rw [← hbdef, hδpow, div_pow, hε₀sq]
    field_simp
  have hpack : ∀ t : Finset (Phase d), (t : Set (Phase d)) ⊆ effExceptionalSet f V ε →
      (t : Set (Phase d)).Pairwise (fun x y => δ ≤ dist x y) → t.card ≤ m ^ 2 :=
    fun t ht hsep => card_le_of_gramBeta hd (by omega) hr hκ0 hκ1 f hf hfr V hV hε hδ0 hβ t ht
      hsep
  obtain ⟨s, hs, -, hcover⟩ := exists_finset_cover_of_separated_card_le _ hδ0.le (m ^ 2) hpack
  refine ⟨⟨s, hs, hcover⟩, ?_⟩
  calc volume (effExceptionalSet f V ε) ≤ volume (⋃ x ∈ s, closedBall x δ) := measure_mono hcover
    _ ≤ s.card * (ENNReal.ofReal (δ ^ (2 * d)) * volume (ball (0 : Phase d) 1)) :=
        volume_biUnion_closedBall_le s hδ0.le
    _ = ENNReal.ofReal (s.card * δ ^ (2 * d) * B) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast, ENNReal.ofReal_toReal measure_ball_lt_top.ne, mul_assoc]
    _ ≤ ENNReal.ofReal ((m ^ 2 : ℕ) * B / ε₀ ^ (2 * d / q) * ε ^ (2 * d / q)) := by
        apply ENNReal.ofReal_le_ofReal
        have hδpow' : δ ^ (2 * d) = ε ^ (2 * d / q) / ε₀ ^ (2 * d / q) := by
          rw [hδdef, ← Real.rpow_natCast, ← Real.rpow_mul hεε₀.le, Real.div_rpow hε.le hε₀.le]
          congr 2 <;> push_cast <;> ring
        rw [hδpow']
        have hcard : (s.card : ℝ) ≤ (m ^ 2 : ℕ) := by exact_mod_cast hs
        have : 0 ≤ ε ^ (2 * d / q) / ε₀ ^ (2 * d / q) * B := by positivity
        calc (s.card : ℝ) * (ε ^ (2 * d / q) / ε₀ ^ (2 * d / q)) * B
            = s.card * (ε ^ (2 * d / q) / ε₀ ^ (2 * d / q) * B) := by ring
          _ ≤ (m ^ 2 : ℕ) * (ε ^ (2 * d / q) / ε₀ ^ (2 * d / q) * B) := by gcongr
          _ = (m ^ 2 : ℕ) * B / ε₀ ^ (2 * d / q) * ε ^ (2 * d / q) := by ring

end HRT.Provider

end

end
