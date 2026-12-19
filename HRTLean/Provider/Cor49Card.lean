module

public import Mathlib
public import HRTLean.Frozen.Defs.EffExceptionalSet
public import HRTLean.Frozen.Defs.GramBeta
public import HRTLean.Frozen.Defs.Stft
import HRTLean.Frozen.Cor49Ineq
import HRTLean.Infra.GramBeta
import HRTLean.Infra.Packing

/-!
# Provider for `HRT.card_le_of_separated_subset_effExceptionalSet` (Corollary 4.9, "in particular")

Source route (L1131): for `N = m² + 1` take `ε = √(β/(4N))`; if `N` points of a `δ`-separated
subset of `E_ε(f,V)` existed, the left side of (eq:dist-sum) would be at most `N ε² = β/4`,
contradicting (eq:dist-sum), whose right side is `β/2`. `ε` depends only on `d, m, r, κ, δ`.

`card_le_of_separated_subset_aux` takes (eq:dist-sum) at `N = m² + 1` as a hypothesis. The export
applies it to the sealed frozen `HRT.sum_infDist_sq_ge_gramBeta`.
-/

public section

noncomputable section

open Metric

namespace HRT.Provider

open HRT

variable {d : ℕ}


/-- Corollary 4.9 "in particular" from (eq:dist-sum) at `N = m² + 1`: with `ε = √(β/(4N))`,
`N` points of a `δ`-separated subset of `E_ε(f,V)` would give `β/2 ≤ ∑ dist² ≤ N ε² = β/4`. -/
theorem card_le_of_separated_subset_aux (hd : 1 ≤ d) {m : ℕ}
    {κ r δ : ℝ} (hκ0 : 0 < κ) (hr : 0 < r) (hδ : 0 < δ)
    (hineq : ∀ f : L2 d, ‖f‖ = 1 → (∀ w : Phase d, ‖w‖ ≤ r → κ ≤ ‖stft f f w‖) →
      ∀ Z : Fin (m ^ 2 + 1) → Phase d, (∀ i j, i ≠ j → δ ≤ dist (Z i) (Z j)) →
      ∀ V : Submodule ℂ (L2 d), FiniteDimensional ℂ V → Module.finrank ℂ V ≤ m →
        ((((m ^ 2 + 1 : ℕ) : ℝ) - m ^ 2) / 2 * gramBeta d (m ^ 2 + 1) r κ δ ≤
          ∑ i, infDist (tfShift (Z i) f) (V : Set (L2 d)) ^ 2)) :
    ∃ ε > 0, ∀ f : L2 d, ‖f‖ = 1 → (∀ w : Phase d, ‖w‖ ≤ r → κ ≤ ‖stft f f w‖) →
      ∀ V : Submodule ℂ (L2 d), FiniteDimensional ℂ V → Module.finrank ℂ V ≤ m →
      ∀ S : Finset (Phase d), (S : Set (Phase d)) ⊆ effExceptionalSet f V ε →
        (S : Set (Phase d)).Pairwise (fun x y => δ ≤ dist x y) → S.card ≤ m ^ 2 := by
  set N := m ^ 2 + 1 with hNdef
  set β := gramBeta d N r κ δ
  have hβ : 0 < β := gramBeta_pos hd (by omega) hκ0 hr hδ
  have hNpos : (0 : ℝ) < N := by positivity
  refine ⟨Real.sqrt (β / (4 * N)), Real.sqrt_pos.mpr (by positivity), ?_⟩
  intro f hf hfr V hVfd hV S hS hsep
  by_contra hlt
  push Not at hlt
  obtain ⟨Z, hZinj, hZS⟩ := exists_injective_fin_of_le_card S (n := N) (by omega)
  have hZsep : ∀ i j, i ≠ j → δ ≤ dist (Z i) (Z j) := fun i j hij =>
    hsep (hZS i) (hZS j) (hZinj.ne hij)
  have h := hineq f hf hfr Z hZsep V hVfd hV
  have hε : ∀ i, infDist (tfShift (Z i) f) (V : Set (L2 d)) ^ 2 ≤ β / (4 * N) := fun i => by
    have hi : infDist (tfShift (Z i) f) (V : Set (L2 d)) ≤ Real.sqrt (β / (4 * N)) := hS (hZS i)
    calc infDist (tfShift (Z i) f) (V : Set (L2 d)) ^ 2 ≤ Real.sqrt (β / (4 * N)) ^ 2 := by
          gcongr
          exact infDist_nonneg
      _ = β / (4 * N) := Real.sq_sqrt (by positivity)
  have hsum : ∑ i, infDist (tfShift (Z i) f) (V : Set (L2 d)) ^ 2 ≤ N * (β / (4 * N)) := by
    calc _ ≤ ∑ _i : Fin N, β / (4 * N) := Finset.sum_le_sum fun i _ => hε i
      _ = N * (β / (4 * N)) := by simp
  have hN1 : ((N : ℕ) : ℝ) - m ^ 2 = 1 := by
    rw [hNdef]; push_cast; ring
  rw [hN1] at h
  have : (N : ℝ) * (β / (4 * N)) = β / 4 := by field_simp
  linarith

/-- Corollary 4.9 (`cor:quant`), "in particular" (`N = m² + 1`). -/
theorem card_le_of_separated_subset_effExceptionalSet (hd : 1 ≤ d) {m : ℕ} (hm : 1 ≤ m)
    {κ r δ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (hr : 0 < r) (hδ : 0 < δ) :
    ∃ ε > 0, ∀ f : L2 d, ‖f‖ = 1 → (∀ w : Phase d, ‖w‖ ≤ r → κ ≤ ‖stft f f w‖) →
      ∀ V : Submodule ℂ (L2 d), FiniteDimensional ℂ V → Module.finrank ℂ V ≤ m →
      ∀ S : Finset (Phase d), (S : Set (Phase d)) ⊆ effExceptionalSet f V ε →
        (S : Set (Phase d)).Pairwise (fun x y => δ ≤ dist x y) → S.card ≤ m ^ 2 :=
  card_le_of_separated_subset_aux hd hκ0 hr hδ fun f hf hfr Z hZ V _ hV =>
    HRT.sum_infDist_sq_ge_gramBeta hd f hf hκ0 hκ1 hr hfr (by nlinarith) hδ Z hZ V hV (by omega)

end HRT.Provider

end

end
