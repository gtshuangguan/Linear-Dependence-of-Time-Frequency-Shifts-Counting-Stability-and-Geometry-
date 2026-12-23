module

public import Mathlib
public import HRTLean.Frozen.Prop39
public import HRTLean.Infra.CountingFn
public import HRTLean.Provider.EssPoints
public import HRTLean.Provider.LatticeIndependence
public import HRTLean.Provider.Prop39
import HRTLean.Provider.FivePoints

/-!
# The limit of `N_{d,f}(m)/m`
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal Pointwise

namespace HRT

variable {d : ℕ}

/-- A dependent finite Gabor system carries a relation with nonzero coefficients. -/
theorem exists_relation_of_dependent {f : L2 d} {Λ : Finset (Phase d)}
    (h : ¬ LinearIndepOn ℂ (fun z => tfShift z f) (Λ : Set (Phase d))) :
    ∃ (S : Finset (Phase d)) (c : Phase d → ℂ), S.Nonempty ∧ (∀ s ∈ S, c s ≠ 0) ∧
      ∑ s ∈ S, c s • tfShift s f = 0 := by
  by_contra hcon
  push Not at hcon
  exact h (linearIndepOn_of_forall_relation fun S _ hS c hc => hcon S c hS hc)

/-- Translates of one relation give `#(n • S)` independent relations on `(n + 1) • S`. -/
theorem finrank_gaborSpan_nsmul_add_card_le [DecidableEq (Phase d)] {f : L2 d}
    {S : Finset (Phase d)} (hS : S.Nonempty) {c : Phase d → ℂ} (hc : ∀ s ∈ S, c s ≠ 0)
    (hrel : ∑ s ∈ S, c s • tfShift s f = 0) (n : ℕ) :
    Module.finrank ℂ (gaborSpan f ((n + 1) • S)) + (n • S).card ≤ ((n + 1) • S).card := by
  rw [succ_nsmul]
  refine finrank_span_add_card_le (T := n • S) (S := S) hS (q := fun μ s => c s * cocyc μ s)
    (fun μ _ s hs => mul_ne_zero (hc s hs) (cocyc_ne_zero _ _)) (Φ := fun z => tfShift z f) ?_
  intro μ _
  have h1 : tfShift μ (∑ s ∈ S, c s • tfShift s f) = 0 := by rw [hrel, map_zero]
  rw [map_sum] at h1
  rw [← h1]
  exact Finset.sum_congr rfl fun s _ => by rw [map_smul, tfShift_tfShift', smul_smul]

/-- If some finite Gabor system of `f ≠ 0` is dependent, then `N_{d,f}(m)/m` is unbounded. -/
theorem exists_mul_le_countingFn {f : L2 d} (hf : f ≠ 0)
    (h : ∃ Λ : Finset (Phase d), ¬ LinearIndepOn ℂ (fun z => tfShift z f) (Λ : Set (Phase d)))
    (C : ℕ) : ∃ m : ℕ, 1 ≤ m ∧ ((C * m : ℕ) : ℕ∞) ≤ countingFn f m := by
  classical
  obtain ⟨Λ, hΛ⟩ := h
  obtain ⟨S, c, hS, hc, hrel⟩ := exists_relation_of_dependent hΛ
  by_contra hcon
  push Not at hcon
  have hC : 1 ≤ C := by
    by_contra h0
    have h1 := hcon 1 le_rfl
    simp [show C = 0 by omega] at h1
  have hC' : (0 : ℝ) < C := by exact_mod_cast hC
  refine not_forall_card_nsmul_le S (r := 1 - 1 / C) ?_ ?_ fun n => ?_
  · rw [sub_nonneg, div_le_one hC']
    exact_mod_cast hC
  · have : 0 < 1 / (C : ℝ) := by positivity
    linarith
  set A := (n + 1) • S with hA
  have hAne : A.Nonempty := hS.nsmul
  have hfd := finiteDimensional_gaborSpan f A
  set m := Module.finrank ℂ (gaborSpan f A) with hm
  have hm1 : 1 ≤ m := by
    obtain ⟨z, hz⟩ := hAne
    have : Nontrivial (gaborSpan f A) :=
      ⟨⟨⟨tfShift z f, coe_subset_exceptionalSet_gaborSpan f A hz⟩, 0, fun h0 =>
        tfShift_ne_zero z hf (congrArg Subtype.val h0)⟩⟩
    exact Module.finrank_pos
  have h1 : (A.card : ℕ∞) < ((C * m : ℕ) : ℕ∞) := by
    calc (A.card : ℕ∞) = (A : Set (Phase d)).encard := (Set.encard_coe_eq_coe_finsetCard A).symm
      _ ≤ (exceptionalSet f (gaborSpan f A)).encard :=
          Set.encard_le_encard (coe_subset_exceptionalSet_gaborSpan f A)
      _ ≤ countingFn f m := Provider.encard_le_countingFn f A hm.symm
      _ < _ := hcon m hm1
  have h2 : A.card < C * m := by exact_mod_cast h1
  have h3 := finrank_gaborSpan_nsmul_add_card_le hS hc hrel n
  rw [← hA, ← hm] at h3
  have h4 : (A.card : ℝ) ≤ C * m := by exact_mod_cast h2.le
  have h5 : (m : ℝ) + (n • S).card ≤ A.card := by exact_mod_cast h3
  have h6 : (A.card : ℝ) / C ≤ m := by
    rw [div_le_iff₀ hC']
    linarith
  calc ((n • S).card : ℝ) ≤ A.card - A.card / C := by linarith
    _ = (1 - 1 / C) * A.card := by ring

/-- If every finite Gabor system of `f` is independent, then `N_{d,f}(m) = m`. -/
theorem countingFn_eq_of_independent (hd : 1 ≤ d) {f : L2 d} (hf : f ≠ 0)
    (h : ∀ Λ : Finset (Phase d), LinearIndepOn ℂ (fun z => tfShift z f) (Λ : Set (Phase d)))
    {m : ℕ} (hm : 1 ≤ m) : countingFn f m = m := by
  apply le_antisymm
  · refine iSup₂_le fun Λ hΛ => ?_
    have hfd := finiteDimensional_gaborSpan f Λ
    by_contra hlt
    obtain ⟨F, hF, hc⟩ := exists_finset_card_eq_of_not_encard_le hlt
    have h1 := (linearIndepOn_iff_finrank_gaborSpan f F).1 (h F)
    have h2 := Submodule.finrank_mono (gaborSpan_le_of_subset hF)
    omega
  · exact natCast_le_countingFn hd f hf m hm

/-- `(q + 1) N(m) ≤ N((q + 1) m + r)`. -/
theorem mul_countingFn_le (hd : 1 ≤ d) {f : L2 d} (hf : f ≠ 0) {m : ℕ} (hm : 1 ≤ m) (q r : ℕ) :
    ((q + 1 : ℕ) : ℕ∞) * countingFn f m ≤ countingFn f ((q + 1) * m + r) := by
  obtain ⟨hadd, hone⟩ := HRT.countingFn_superadditive hd f hf
  have h1 : ((q + 1 : ℕ) : ℕ∞) * countingFn f m ≤ countingFn f ((q + 1) * m) := by
    induction q with
    | zero => simp
    | succ q ih =>
      calc ((q + 1 + 1 : ℕ) : ℕ∞) * countingFn f m
          = ((q + 1 : ℕ) : ℕ∞) * countingFn f m + countingFn f m := by
            rw [Nat.cast_add (q + 1) 1, add_mul, Nat.cast_one, one_mul]
        _ ≤ countingFn f ((q + 1) * m) + countingFn f m := by gcongr
        _ ≤ countingFn f ((q + 1) * m + m) := hadd _ _ (Nat.mul_pos (by omega) hm) hm
        _ = _ := by congr 1; ring
  refine h1.trans ?_
  induction r with
  | zero => simp
  | succ r ih =>
    calc countingFn f ((q + 1) * m) ≤ countingFn f ((q + 1) * m + r) := ih
      _ ≤ countingFn f ((q + 1) * m + r) + 1 := le_self_add
      _ ≤ _ := hone _ (by nlinarith [Nat.mul_pos (show 0 < q + 1 by omega) hm])

/-- In the dependent case, `N_{d,f}(m)/m → ∞`. -/
theorem tendsto_countingFn_div_top (hd : 1 ≤ d) {f : L2 d} (hf : f ≠ 0)
    (h : ∃ Λ : Finset (Phase d), ¬ LinearIndepOn ℂ (fun z => tfShift z f) (Λ : Set (Phase d))) :
    Tendsto (fun m : ℕ => (countingFn f m : ℝ≥0∞) / m) atTop (𝓝 ∞) := by
  rw [ENNReal.tendsto_nhds_top_iff_nat]
  intro K
  obtain ⟨m, hm, hNm⟩ := exists_mul_le_countingFn hf h (2 * (K + 1))
  filter_upwards [eventually_ge_atTop m] with n hn
  obtain ⟨q, hq⟩ : ∃ q, n / m = q + 1 := ⟨n / m - 1, by have := Nat.div_pos hn hm; omega⟩
  have hdiv : (q + 1) * m + n % m = n := by
    rw [← hq, mul_comm]
    exact Nat.div_add_mod n m
  have h1 : (((K + 1) * n : ℕ) : ℕ∞) ≤ countingFn f n := by
    calc (((K + 1) * n : ℕ) : ℕ∞) ≤ (((q + 1) * (2 * (K + 1) * m) : ℕ) : ℕ∞) := by
          have hmod := Nat.mod_lt n hm
          have h2 : n ≤ 2 * ((q + 1) * m) := by nlinarith
          have h3 : (K + 1) * n ≤ (q + 1) * (2 * (K + 1) * m) := by
            calc (K + 1) * n ≤ (K + 1) * (2 * ((q + 1) * m)) := Nat.mul_le_mul_left _ h2
              _ = _ := by ring
          exact_mod_cast h3
      _ = ((q + 1 : ℕ) : ℕ∞) * ((2 * (K + 1) * m : ℕ) : ℕ∞) := Nat.cast_mul _ _
      _ ≤ ((q + 1 : ℕ) : ℕ∞) * countingFn f m := by gcongr
      _ ≤ countingFn f ((q + 1) * m + n % m) := mul_countingFn_le hd hf hm q _
      _ = countingFn f n := by rw [hdiv]
  have h4 : (((K + 1) * n : ℕ) : ℝ≥0∞) ≤ (countingFn f n : ℝ≥0∞) := by
    have := ENat.toENNReal_le.2 h1
    simpa using this
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by
    have : n ≠ 0 := by omega
    exact_mod_cast this
  calc (K : ℝ≥0∞) < (K + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_self K
    _ ≤ (countingFn f n : ℝ≥0∞) / n := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl hn0) (Or.inl (ENNReal.natCast_ne_top n))]
        rw [← Nat.cast_mul]
        exact h4

namespace Provider

/-- The limit of `N_{d,f}(m)/m` exists and equals the supremum; it is `1` if every finite Gabor
system generated by `f` is linearly independent, and `∞` otherwise. -/
theorem tendsto_countingFn_div (hd : 1 ≤ d) (f : L2 d) (hf : f ≠ 0) :
    Tendsto (fun m : ℕ => (countingFn f m : ℝ≥0∞) / m) atTop
        (𝓝 (⨆ (m : ℕ) (_ : 1 ≤ m), (countingFn f m : ℝ≥0∞) / m)) ∧
    ((∀ Λ : Finset (Phase d), LinearIndepOn ℂ (fun z => tfShift z f) (Λ : Set (Phase d))) →
      (∀ m : ℕ, 1 ≤ m → countingFn f m = m) ∧
        Tendsto (fun m : ℕ => (countingFn f m : ℝ≥0∞) / m) atTop (𝓝 1)) ∧
    ((∃ Λ : Finset (Phase d), ¬ LinearIndepOn ℂ (fun z => tfShift z f) (Λ : Set (Phase d))) →
      Tendsto (fun m : ℕ => (countingFn f m : ℝ≥0∞) / m) atTop (𝓝 ∞)) := by
  have hone : (∀ Λ : Finset (Phase d), LinearIndepOn ℂ (fun z => tfShift z f) (Λ : Set (Phase d))) →
      ∀ m : ℕ, 1 ≤ m → (countingFn f m : ℝ≥0∞) / m = 1 := by
    intro h m hm
    rw [countingFn_eq_of_independent hd hf h hm, ENat.toENNReal_coe]
    refine ENNReal.div_self ?_ (ENNReal.natCast_ne_top m)
    exact_mod_cast (by omega : m ≠ 0)
  have hlim1 : (∀ Λ : Finset (Phase d),
      LinearIndepOn ℂ (fun z => tfShift z f) (Λ : Set (Phase d))) →
      Tendsto (fun m : ℕ => (countingFn f m : ℝ≥0∞) / m) atTop (𝓝 1) := by
    intro h
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact (hone h m hm).symm
  refine ⟨?_, fun h => ⟨fun m hm => countingFn_eq_of_independent hd hf h hm, hlim1 h⟩,
    tendsto_countingFn_div_top hd hf⟩
  by_cases h : ∀ Λ : Finset (Phase d), LinearIndepOn ℂ (fun z => tfShift z f) (Λ : Set (Phase d))
  · have hsup : (⨆ (m : ℕ) (_ : 1 ≤ m), (countingFn f m : ℝ≥0∞) / m) = 1 := by
      apply le_antisymm
      · exact iSup₂_le fun m hm => (hone h m hm).le
      · rw [← hone h 1 le_rfl]
        exact le_iSup₂_of_le (f := fun (m : ℕ) (_ : 1 ≤ m) => (countingFn f m : ℝ≥0∞) / m) 1 le_rfl
          le_rfl
    rw [hsup]
    exact hlim1 h
  · push Not at h
    have ht := tendsto_countingFn_div_top hd hf h
    have hsup : (⨆ (m : ℕ) (_ : 1 ≤ m), (countingFn f m : ℝ≥0∞) / m) = ∞ := by
      rw [eq_top_iff]
      refine le_of_tendsto ht ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      exact le_iSup₂_of_le (f := fun (m : ℕ) (_ : 1 ≤ m) => (countingFn f m : ℝ≥0∞) / m) m hm le_rfl
    rw [hsup]
    exact ht

end Provider

end HRT

end

end
