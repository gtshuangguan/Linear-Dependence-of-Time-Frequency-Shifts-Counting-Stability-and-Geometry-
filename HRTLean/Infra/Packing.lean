module

public import Mathlib
public import HRTLean.Frozen.Defs.Phase

/-!
# Packing and covering by balls (Section 4)

Not a frozen anchor. The covering step "a maximal `δ`-separated subset of `E_ε(f,V)` has at most
`k` points, and the closed `δ`-balls around it cover `E_ε(f,V)`" (proofs of Proposition 4.6,
Theorems 4.7 and 4.10, Theorem 4.4) and the volume of a union of balls in `ℝ^{2d}`.
-/

public section

noncomputable section

open MeasureTheory Metric

namespace HRT

/-- Maximal separated subsets (node `sec4#packing`, L1021, L957, L1161): if every `δ`-separated
finite subset of `S` has at most `k` points, then `S` is covered by at most `k` closed balls of
radius `δ` centered in `S` (a separated subset of maximal size). -/
theorem exists_finset_cover_of_separated_card_le {X : Type*} [PseudoMetricSpace X] (S : Set X)
    {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ)
    (h : ∀ t : Finset X, (t : Set X) ⊆ S → (t : Set X).Pairwise (fun x y => δ ≤ dist x y) →
      t.card ≤ k) :
    ∃ s : Finset X, s.card ≤ k ∧ (s : Set X) ⊆ S ∧ S ⊆ ⋃ x ∈ s, closedBall x δ := by
  classical
  let P : ℕ → Prop := fun n => ∃ t : Finset X, (t : Set X) ⊆ S ∧
    (t : Set X).Pairwise (fun x y => δ ≤ dist x y) ∧ t.card = n
  have hP0 : P 0 := ⟨∅, by simp, by simp, rfl⟩
  obtain ⟨t, htS, htsep, htcard⟩ : P (Nat.findGreatest P k) :=
    Nat.findGreatest_spec (Nat.zero_le k) hP0
  refine ⟨t, htcard ▸ Nat.findGreatest_le k, htS, fun y hy => ?_⟩
  by_contra hcov
  simp only [Set.mem_iUnion, mem_closedBall, not_exists, not_le] at hcov
  have hyt : y ∉ t := fun hy' => by
    have := hcov y hy'
    rw [dist_self] at this
    linarith
  have hsep' : ((insert y t : Finset X) : Set X).Pairwise (fun x y => δ ≤ dist x y) := by
    rw [Finset.coe_insert, Set.pairwise_insert]
    refine ⟨htsep, fun b hb _ => ⟨le_of_lt (hcov b hb), ?_⟩⟩
    rw [dist_comm]; exact le_of_lt (hcov b hb)
  have hsub : ((insert y t : Finset X) : Set X) ⊆ S := by
    rw [Finset.coe_insert]; exact Set.insert_subset hy htS
  have hcard : (insert y t).card = Nat.findGreatest P k + 1 := by
    rw [Finset.card_insert_of_notMem hyt, htcard]
  have hle : Nat.findGreatest P k + 1 ≤ k := hcard ▸ h _ hsub hsep'
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hle ⟨_, hsub, hsep', hcard⟩

/-- A finset with at least `n` points carries an injective `n`-tuple. -/
theorem exists_injective_fin_of_le_card {X : Type*} (t : Finset X) {n : ℕ} (h : n ≤ t.card) :
    ∃ Z : Fin n → X, Function.Injective Z ∧ ∀ i, Z i ∈ t := by
  obtain ⟨e⟩ : Nonempty (Fin n ↪ t) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  exact ⟨fun i => (e i : X), fun i j hij => e.injective (Subtype.ext hij), fun i => (e i).2⟩

/-- The phase space `ℝ^{2d}` has real dimension `2d`. -/
theorem finrank_phase (d : ℕ) : Module.finrank ℝ (Phase d) = 2 * d := by
  rw [(WithLp.linearEquiv 2 ℝ (Rd d × Rd d)).finrank_eq, Module.finrank_prod]
  simp [Rd]; ring

/-- Volume of a union of closed balls (node `sec4#ballvol`, L1161-L1164):
`|⋃_{x ∈ s} B(x, r)| ≤ #s · r^{2d} · |B(0, 1)|`. -/
theorem volume_biUnion_closedBall_le {d : ℕ} (s : Finset (Phase d)) {r : ℝ} (hr : 0 ≤ r) :
    volume (⋃ x ∈ s, closedBall x r) ≤
      s.card * (ENNReal.ofReal (r ^ (2 * d)) * volume (ball (0 : Phase d) 1)) := by
  refine (measure_biUnion_finset_le s _).trans (le_of_eq ?_)
  simp_rw [Measure.addHaar_closedBall volume _ hr, finrank_phase]
  rw [Finset.sum_const, nsmul_eq_mul]

end HRT

end

end
