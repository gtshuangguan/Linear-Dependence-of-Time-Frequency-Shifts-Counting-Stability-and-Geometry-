module

public import Mathlib
public import HRTLean.Frozen.Defs.EffExceptionalSet
public import HRTLean.Frozen.Defs.SigmaSep
import HRTLean.Frozen.Lemma22
import HRTLean.Infra.Packing

/-!
# Provider for `HRT.effExceptionalSet_cover_volume_of_sigmaSep` (Theorem 4.7)

Source (L1039-L1041, referring to the proof of Theorem 4.4, L952-L958): with
`ε₀ = (c/(2(m+1)))^{1/2}` and `δ = (ε/ε₀)^{1/q}`, `c δ^{2q} = 2(m+1) ε²`, so `E_ε(f,V)` has no
`m + 1` points that are `δ`-separated (Lemma 2.2); a maximal `δ`-separated subset has at most `m`
points, its closed `δ`-balls cover `E_ε(f,V)`, and `|E_ε(f,V)| ≤ m ω_{2d} δ^{2d}`.
Same route; the packing and volume steps are `HRT.exists_finset_cover_of_separated_card_le` and
`HRT.volume_biUnion_closedBall_le` (`Infra/Packing.lean`).
-/

public section

noncomputable section

open MeasureTheory Metric

namespace HRT.Provider

open HRT

/-- The separation step of Theorems 4.4 and 4.7 (L955, L1040): if `a ≤ σ_f(m, δ)` and
`(m+1) ε² < a`, then every `δ`-separated finite subset of `E_ε(f,V)` with `dim V ≤ m` has at most
`m` points. Otherwise `m + 1` of its points give `a ≤ λ_{m+1}(G) ≤ ∑ⱼ dist(π(zⱼ)f, V)² ≤ (m+1) ε²`
by Lemma 2.2 (the sealed export). -/
theorem card_le_of_sigmaSep {d : ℕ} (f : L2 d) (m : ℕ) (V : Submodule ℂ (L2 d))
    [FiniteDimensional ℂ V] (hV : Module.finrank ℂ V ≤ m) {δ ε a : ℝ}
    (ha : (a : EReal) ≤ sigmaSep f m δ) (hlt : (m + 1) * ε ^ 2 < a)
    (t : Finset (Phase d)) (ht : (t : Set (Phase d)) ⊆ effExceptionalSet f V ε)
    (hsep : (t : Set (Phase d)).Pairwise (fun x y => δ ≤ dist x y)) : t.card ≤ m := by
  by_contra hcard
  obtain ⟨Z, hZinj, hZt⟩ := exists_injective_fin_of_le_card t (n := m + 1) (by omega)
  have hZsep : ∀ i j, i ≠ j → δ ≤ dist (Z i) (Z j) :=
    fun i j hij => hsep (hZt i) (hZt j) (hZinj.ne hij)
  have h1 : a ≤ gramEig (fun i => tfShift (Z i) f) (Fin.last m) := by
    have := ha.trans (iInf₂_le Z hZsep)
    exact_mod_cast this
  have h2 := (HRT.gramEig_le_sum_infDist_sq (fun i => tfShift (Z i) f) m (Nat.lt_succ_self m) V hV)
  have h3 : ∑ j, infDist (tfShift (Z j) f) (V : Set (L2 d)) ^ 2 ≤ (m + 1) * ε ^ 2 := by
    calc ∑ j, infDist (tfShift (Z j) f) (V : Set (L2 d)) ^ 2 ≤ ∑ _j : Fin (m + 1), ε ^ 2 :=
          Finset.sum_le_sum fun j _ => pow_le_pow_left₀ infDist_nonneg (ht (hZt j)) 2
      _ = (m + 1) * ε ^ 2 := by simp
  have h4 : gramEig (fun i => tfShift (Z i) f) (Fin.last m) ≤ (m + 1) * ε ^ 2 :=
    (h2.1.trans h2.2).trans h3
  linarith

/-- Theorem 4.7 (`thm:hrt-volume`), with `ε₀ = (c / (2(m+1)))^{1/2}` and
`C = m |B(0,1)| ε₀^{-2d/q}` (L1040). -/
theorem effExceptionalSet_cover_volume_of_sigmaSep (m : ℕ) (hm : 1 ≤ m) (c : ℝ) (hc : 0 < c) :
    ∃ ε₀ > 0, ∀ d : ℕ, 1 ≤ d → ∀ q : ℝ, 0 < q → ∃ C > 0, ∀ f : L2 d, ‖f‖ = 1 →
      (∀ δ : ℝ, 0 < δ → δ ≤ 1 → ((c * δ ^ (2 * q) : ℝ) : EReal) ≤ sigmaSep f m δ) →
      ∀ V : Submodule ℂ (L2 d), FiniteDimensional ℂ V → Module.finrank ℂ V ≤ m →
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        (∃ s : Finset (Phase d), s.card ≤ m ∧
          effExceptionalSet f V ε ⊆ ⋃ x ∈ s, closedBall x ((ε / ε₀) ^ (1 / q))) ∧
        volume (effExceptionalSet f V ε) ≤ ENNReal.ofReal (C * ε ^ (2 * d / q)) := by
  set ε₀ := Real.sqrt (c / (2 * (m + 1))) with hε₀def
  have hε₀ : 0 < ε₀ := Real.sqrt_pos.mpr (by positivity)
  have hε₀sq : ε₀ ^ 2 = c / (2 * (m + 1)) := Real.sq_sqrt (by positivity)
  refine ⟨ε₀, hε₀, fun d _ q hq => ?_⟩
  set B := (volume (ball (0 : Phase d) 1)).toReal
  have hB : 0 < B := ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne'
    measure_ball_lt_top.ne
  refine ⟨m * B / ε₀ ^ (2 * d / q), by positivity, fun f _ hσ V hVfd hV ε hε hεle => ?_⟩
  set δ := (ε / ε₀) ^ (1 / q) with hδdef
  have hεε₀ : 0 < ε / ε₀ := div_pos hε hε₀
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos hεε₀ _
  have hδ1 : δ ≤ 1 := Real.rpow_le_one hεε₀.le ((div_le_one hε₀).mpr hεle) (by positivity)
  have hδq : δ ^ (2 * q) = (ε / ε₀) ^ 2 := by
    rw [hδdef, ← Real.rpow_mul hεε₀.le]
    rw [show 1 / q * (2 * q) = (2 : ℝ) by field_simp]
    norm_cast
  have hcδ : c * δ ^ (2 * q) = 2 * (m + 1) * ε ^ 2 := by
    rw [hδq, div_pow, hε₀sq]
    field_simp
  have hpack : ∀ t : Finset (Phase d), (t : Set (Phase d)) ⊆ effExceptionalSet f V ε →
      (t : Set (Phase d)).Pairwise (fun x y => δ ≤ dist x y) → t.card ≤ m := by
    intro t ht hsep
    exact card_le_of_sigmaSep f m V hV (hσ δ hδ0 hδ1)
      (by rw [hcδ]; nlinarith [sq_pos_of_pos hε]) t ht hsep
  obtain ⟨s, hs, -, hcover⟩ := exists_finset_cover_of_separated_card_le _ hδ0.le m hpack
  refine ⟨⟨s, hs, hcover⟩, ?_⟩
  calc volume (effExceptionalSet f V ε) ≤ volume (⋃ x ∈ s, closedBall x δ) := measure_mono hcover
    _ ≤ s.card * (ENNReal.ofReal (δ ^ (2 * d)) * volume (ball (0 : Phase d) 1)) :=
        volume_biUnion_closedBall_le s hδ0.le
    _ = ENNReal.ofReal (s.card * δ ^ (2 * d) * B) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast, ENNReal.ofReal_toReal measure_ball_lt_top.ne, mul_assoc]
    _ ≤ ENNReal.ofReal (m * B / ε₀ ^ (2 * d / q) * ε ^ (2 * d / q)) := by
        apply ENNReal.ofReal_le_ofReal
        have hδpow : δ ^ (2 * d) = ε ^ (2 * d / q) / ε₀ ^ (2 * d / q) := by
          rw [hδdef, ← Real.rpow_natCast, ← Real.rpow_mul hεε₀.le, Real.div_rpow hε.le hε₀.le]
          congr 2 <;> push_cast <;> ring
        rw [hδpow]
        have hcard : (s.card : ℝ) ≤ m := by exact_mod_cast hs
        have : 0 ≤ ε ^ (2 * d / q) / ε₀ ^ (2 * d / q) * B := by positivity
        calc (s.card : ℝ) * (ε ^ (2 * d / q) / ε₀ ^ (2 * d / q)) * B
            = s.card * (ε ^ (2 * d / q) / ε₀ ^ (2 * d / q) * B) := by ring
          _ ≤ m * (ε ^ (2 * d / q) / ε₀ ^ (2 * d / q) * B) := by gcongr
          _ = m * B / ε₀ ^ (2 * d / q) * ε ^ (2 * d / q) := by ring

end HRT.Provider

end

end
