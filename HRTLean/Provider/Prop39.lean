module

public import Mathlib
public import HRTLean.Frozen.Defs.CountingFn
public import HRTLean.Infra.Gabor
import HRTLean.Frozen.Thm35

/-!
# Provider for `HRT.countingFn_superadditive` (Proposition 3.9)

Source `prop:superadd` (statement L654–L660, proof L662–L704):

* `finite_exceptionalSet`: `E(f,V)` is finite for finite-dimensional `V` (Theorem 3.5, the sealed
  frozen export `HRT.exceptionalSet_encard_le`, when `dim V ≥ 2`; at most one point when
  `dim V ≤ 1`, since distinct shifts are not proportional).
* `exists_glue`: for finite `Λ₁, Λ₂` and `|z|` large, `Λ = Λ₁ ∪ (z + Λ₂)` has
  `dim span G(f,Λ) = dim V₁ + dim V₂` and `E(f,V₁) ∪ (z + E(f,V₂)) ⊆ E(f,V)` disjointly
  (`Infra/Gabor`: `V = V₁ + π(z) V₂` and `V₁ ∩ π(z) V₂ = 0` for large `|z|`).
* The supremum in `N_{d,f}` need not be attained in the Lean proof: each pair of admissible
  `Λ₁, Λ₂` is glued directly. When no admissible set of some dimension is given, one is built by
  gluing copies of `{0}` (`exists_finrank_eq`); the source instead quotes Corollary 3.6.
* The second assertion uses `N_{d,f}(1) ≥ 1` (`Λ = {0}`), which is all the source's
  `N_{d,f}(1) = 1` contributes.
-/

public section

noncomputable section

open Filter Topology

namespace HRT.Provider

open HRT

variable {d : ℕ}

/-- `E(f,V)` is finite for every finite-dimensional `V` and `f ≠ 0`. -/
theorem finite_exceptionalSet (hd : 1 ≤ d) (f : L2 d) (hf : f ≠ 0) (V : Submodule ℂ (L2 d))
    [FiniteDimensional ℂ V] : (exceptionalSet f V).Finite := by
  by_cases h : Module.finrank ℂ V ≤ 1
  · exact (exceptionalSet_subsingleton f hf V h).finite
  · have hE := HRT.exceptionalSet_encard_le hd f hf V (by omega : 2 ≤ Module.finrank ℂ V) rfl
    exact Set.encard_lt_top_iff.1 (hE.trans_lt (ENat.natCast_lt_top _))

theorem finrank_gaborSpan_singleton_zero (f : L2 d) (hf : f ≠ 0) :
    Module.finrank ℂ (gaborSpan f {0}) = 1 := by
  unfold gaborSpan
  rw [Finset.coe_singleton, Set.image_singleton, tfShift_zero_apply]
  exact finrank_span_singleton hf

/-- Gluing far apart: for finite `Λ₁, Λ₂` there is a finite `Λ` with
`dim span G(f,Λ) = dim span G(f,Λ₁) + dim span G(f,Λ₂)` and
`#E(f, span G(f,Λ₁)) + #E(f, span G(f,Λ₂)) ≤ #E(f, span G(f,Λ))`. -/
theorem exists_glue (hd : 1 ≤ d) (f : L2 d) (hf : f ≠ 0) (Λ₁ Λ₂ : Finset (Phase d)) :
    ∃ Λ : Finset (Phase d),
      Module.finrank ℂ (gaborSpan f Λ) =
        Module.finrank ℂ (gaborSpan f Λ₁) + Module.finrank ℂ (gaborSpan f Λ₂) ∧
      (exceptionalSet f (gaborSpan f Λ₁)).encard + (exceptionalSet f (gaborSpan f Λ₂)).encard ≤
        (exceptionalSet f (gaborSpan f Λ)).encard := by
  classical
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h1 := finiteDimensional_gaborSpan f Λ₁
  have h2 := finiteDimensional_gaborSpan f Λ₂
  have hE₁ := finite_exceptionalSet hd f hf (gaborSpan f Λ₁)
  have hE₂ := finite_exceptionalSet hd f hf (gaborSpan f Λ₂)
  have hbad : (Set.image2 (fun a b => a - b) (exceptionalSet f (gaborSpan f Λ₁))
      (exceptionalSet f (gaborSpan f Λ₂)))ᶜ ∈ cocompact (Phase d) :=
    (hE₁.image2 _ hE₂).isCompact.compl_mem_cocompact
  obtain ⟨z, hz_inf, hz_bad⟩ :=
    ((eventually_inf_map_tfShift_eq_bot (gaborSpan f Λ₁) (gaborSpan f Λ₂)).and hbad).exists
  refine ⟨Λ₁ ∪ Λ₂.image (z + ·), ?_, ?_⟩
  · rw [gaborSpan_union_image]
    have hW : Module.finrank ℂ ((gaborSpan f Λ₂).map (tfShift z).toLinearMap) =
        Module.finrank ℂ (gaborSpan f Λ₂) :=
      (LinearEquiv.finrank_eq
        (Submodule.equivMapOfInjective _ (tfShift z).injective (gaborSpan f Λ₂))).symm
    have := Submodule.finrank_sup_add_finrank_inf_eq (gaborSpan f Λ₁)
      ((gaborSpan f Λ₂).map (tfShift z).toLinearMap)
    rw [hz_inf, finrank_bot, add_zero, hW] at this
    exact this
  · rw [gaborSpan_union_image]
    have hdisj : Disjoint (exceptionalSet f (gaborSpan f Λ₁))
        ((z + ·) '' exceptionalSet f (gaborSpan f Λ₂)) := by
      rw [Set.disjoint_left]
      rintro a ha ⟨b, hb, rfl⟩
      exact hz_bad ⟨z + b, ha, b, hb, add_sub_cancel_right z b⟩
    rw [← (add_right_injective z).injOn.encard_image (s := exceptionalSet f (gaborSpan f Λ₂)),
      ← Set.encard_union_eq hdisj]
    apply Set.encard_le_encard
    rintro w (hw | ⟨b, hb, rfl⟩)
    · exact Submodule.mem_sup_left hw
    · apply Submodule.mem_sup_right
      obtain ⟨c, hc, hcw⟩ := exists_tfShift_tfShift_eq_smul z b f
      have hmem : tfShift z (tfShift b f) ∈ (gaborSpan f Λ₂).map (tfShift z).toLinearMap :=
        Submodule.mem_map_of_mem hb
      rw [hcw] at hmem
      have := Submodule.smul_mem _ c⁻¹ hmem
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this

/-- Every dimension `m ≥ 1` is attained by some `span G(f,Λ)`. -/
theorem exists_finrank_eq (hd : 1 ≤ d) (f : L2 d) (hf : f ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    ∃ Λ : Finset (Phase d), Module.finrank ℂ (gaborSpan f Λ) = m := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨{0}, finrank_gaborSpan_singleton_zero f hf⟩
  | succ m hm ih =>
    obtain ⟨Λ, hΛ⟩ := ih
    obtain ⟨Λ', hdim, -⟩ := exists_glue hd f hf Λ {0}
    exact ⟨Λ', by rw [hdim, hΛ, finrank_gaborSpan_singleton_zero f hf]⟩

theorem encard_le_countingFn (f : L2 d) (Λ : Finset (Phase d)) {k : ℕ}
    (h : Module.finrank ℂ (gaborSpan f Λ) = k) :
    (exceptionalSet f (gaborSpan f Λ)).encard ≤ countingFn f k :=
  le_iSup₂_of_le (f := fun Λ (_ : Module.finrank ℂ (gaborSpan f Λ) = k) =>
    (exceptionalSet f (gaborSpan f Λ)).encard) Λ h le_rfl

/-- Proposition 3.9: `N_{d,f}(m) + N_{d,f}(n) ≤ N_{d,f}(m + n)`, and
`N_{d,f}(m) + 1 ≤ N_{d,f}(m + 1)`. -/
theorem countingFn_superadditive (hd : 1 ≤ d) (f : L2 d) (hf : f ≠ 0) :
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → countingFn f m + countingFn f n ≤ countingFn f (m + n)) ∧
      ∀ m : ℕ, 1 ≤ m → countingFn f m + 1 ≤ countingFn f (m + 1) := by
  have pick : ∀ k, 1 ≤ k → ∀ Λ : Finset (Phase d), ∃ Λ' : Finset (Phase d),
      Module.finrank ℂ (gaborSpan f Λ') = k ∧
      (⨆ (_ : Module.finrank ℂ (gaborSpan f Λ) = k), (exceptionalSet f (gaborSpan f Λ)).encard) ≤
        (exceptionalSet f (gaborSpan f Λ')).encard := by
    intro k hk Λ
    by_cases h : Module.finrank ℂ (gaborSpan f Λ) = k
    · exact ⟨Λ, h, iSup_le fun _ => le_rfl⟩
    · obtain ⟨Λ', hΛ'⟩ := exists_finrank_eq hd f hf k hk
      exact ⟨Λ', hΛ', by simp [h]⟩
  have key : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      countingFn f m + countingFn f n ≤ countingFn f (m + n) := by
    intro m n hm hn
    refine ENat.iSup_add_iSup_le fun Λ₁ Λ₂ => ?_
    obtain ⟨Λ₁', h₁, hle₁⟩ := pick m hm Λ₁
    obtain ⟨Λ₂', h₂, hle₂⟩ := pick n hn Λ₂
    obtain ⟨Λ, hdim, hcard⟩ := exists_glue hd f hf Λ₁' Λ₂'
    calc _ ≤ (exceptionalSet f (gaborSpan f Λ₁')).encard +
          (exceptionalSet f (gaborSpan f Λ₂')).encard := add_le_add hle₁ hle₂
      _ ≤ (exceptionalSet f (gaborSpan f Λ)).encard := hcard
      _ ≤ countingFn f (m + n) := encard_le_countingFn f Λ (by rw [hdim, h₁, h₂])
  refine ⟨key, fun m hm => ?_⟩
  have h1 : 1 ≤ countingFn f 1 := by
    refine le_trans ?_ (encard_le_countingFn f {0} (finrank_gaborSpan_singleton_zero f hf))
    rw [Set.one_le_encard_iff_nonempty]
    exact ⟨0, coe_subset_exceptionalSet_gaborSpan f {0} (by simp)⟩
  calc countingFn f m + 1 ≤ countingFn f m + countingFn f 1 := by gcongr
    _ ≤ countingFn f (m + 1) := key m 1 hm le_rfl

end HRT.Provider

end

end
