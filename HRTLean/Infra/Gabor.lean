module

public import Mathlib
public import HRTLean.Frozen.Defs.ExceptionalSet
public import HRTLean.Frozen.Defs.GaborSpan
public import HRTLean.Infra.TFShift
public import HRTLean.Infra.StftDecay

/-!
# Gabor spans: non-proportional shifts, translation, and far-apart gluing

Not a frozen anchor. Used by the providers of Corollary 3.8 and Proposition 3.9.

* `two_le_finrank_of_mem`: distinct time-frequency shifts of `f ≠ 0` are never proportional, so a
  subspace containing two of them has dimension at least 2 (source: proofs of Cor 3.8 and the
  case `N = 2` of Cor 3.6, via Lemma 2.1 (2) and `eq:modulus`).
* `gaborSpan_union_image`: `span G(f, Λ₁ ∪ (z + Λ₂)) = span G(f,Λ₁) + π(z) span G(f,Λ₂)`
  (composition law; source proof of Prop 3.9).
* `eventually_inf_map_tfShift_eq_bot`: for finite-dimensional `V₁, V₂`, `V₁ ∩ π(z) V₂ = 0` once
  `|z|` is large. The source shows the Gram matrix of orthonormal bases tends to the identity;
  here the same entries `⟨u_j, π(z) v_k⟩ → 0` (Lemma 2.1 (4)) bound `|⟨x, x⟩|` for a common vector.
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace HRT

variable {d : ℕ}

/-- `|⟪π(z₁) f, π(z₂) f⟫| = |⟪f, π(z₂ - z₁) f⟫|` (source `eq:modulus`, up to conjugation). -/
theorem norm_inner_tfShift_tfShift_eq (z₁ z₂ : Phase d) (f : L2 d) :
    ‖inner ℂ (tfShift z₁ f) (tfShift z₂ f)‖ = ‖inner ℂ f (tfShift (z₂ - z₁) f)‖ := by
  obtain ⟨κ, ℓ, hκ, h⟩ := inner_tfShift_tfShift_eq_shift z₁ z₂ f
  have h0 := h 0
  rw [tfShift_zero_apply, zero_add, map_zero] at h0
  rw [h0, norm_mul, norm_mul, hκ, Complex.ofReal_zero, mul_zero, Complex.exp_zero, norm_one,
    one_mul, one_mul]

theorem tfShift_ne_zero (z : Phase d) {f : L2 d} (hf : f ≠ 0) : tfShift z f ≠ 0 := by
  intro h
  apply hf
  rw [← norm_eq_zero, ← LinearIsometry.norm_map (tfShift z), h, norm_zero]

/-- Distinct time-frequency shifts of `f ≠ 0` are not proportional: a finite-dimensional subspace
containing two of them has dimension at least 2. -/
theorem two_le_finrank_of_mem (f : L2 d) (hf : f ≠ 0) (V : Submodule ℂ (L2 d))
    [FiniteDimensional ℂ V] {z₁ z₂ : Phase d} (hne : z₁ ≠ z₂) (h₁ : tfShift z₁ f ∈ V)
    (h₂ : tfShift z₂ f ∈ V) : 2 ≤ Module.finrank ℂ V := by
  by_contra hlt
  obtain ⟨v, hv⟩ := finrank_le_one_iff.1 (by omega : Module.finrank ℂ V ≤ 1)
  obtain ⟨c₁, hc₁⟩ := hv ⟨_, h₁⟩
  obtain ⟨c₂, hc₂⟩ := hv ⟨_, h₂⟩
  have hc₁' : c₁ • (v : L2 d) = tfShift z₁ f := congrArg Subtype.val hc₁
  have hc₂' : c₂ • (v : L2 d) = tfShift z₂ f := congrArg Subtype.val hc₂
  have hx := tfShift_ne_zero z₁ hf
  have hy := tfShift_ne_zero z₂ hf
  have hc₁0 : c₁ ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc₁'
    exact hx hc₁'.symm
  have hy_eq : tfShift z₂ f = (c₂ / c₁) • tfShift z₁ f := by
    rw [← hc₁', ← hc₂', smul_smul, div_mul_cancel₀ _ hc₁0]
  have hr : c₂ / c₁ ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hy_eq
    exact hy hy_eq
  have hnorm := (norm_inner_eq_norm_iff hx hy).2 ⟨c₂ / c₁, hr, hy_eq⟩
  rw [norm_inner_tfShift_tfShift_eq, LinearIsometry.norm_map, LinearIsometry.norm_map,
    ← sq] at hnorm
  exact hne (sub_eq_zero.1 (eq_zero_of_norm_inner_tfShift_eq f hf hnorm)).symm

/-- For `f ≠ 0` and `dim V ≤ 1`, `E(f,V)` has at most one point. -/
theorem exceptionalSet_subsingleton (f : L2 d) (hf : f ≠ 0) (V : Submodule ℂ (L2 d))
    [FiniteDimensional ℂ V] (h : Module.finrank ℂ V ≤ 1) : (exceptionalSet f V).Subsingleton := by
  intro z₁ h₁ z₂ h₂
  by_contra hne
  have := two_le_finrank_of_mem f hf V hne h₁ h₂
  omega

theorem finiteDimensional_gaborSpan (f : L2 d) (Λ : Finset (Phase d)) :
    FiniteDimensional ℂ (gaborSpan f Λ) :=
  FiniteDimensional.span_of_finite ℂ (Λ.finite_toSet.image _)

/-- `Λ ⊆ E(f, span G(f,Λ))`. -/
theorem coe_subset_exceptionalSet_gaborSpan (f : L2 d) (Λ : Finset (Phase d)) :
    (Λ : Set (Phase d)) ⊆ exceptionalSet f (gaborSpan f Λ) :=
  fun z hz => Submodule.subset_span ⟨z, hz, rfl⟩

theorem exp_ne_zero_aux (x : ℝ) : Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) ≠ 0 :=
  Complex.exp_ne_zero _

/-- `π(z) π(w) f` is a nonzero multiple of `π(z + w) f`. -/
theorem exists_tfShift_tfShift_eq_smul (z w : Phase d) (f : L2 d) :
    ∃ c : ℂ, c ≠ 0 ∧ tfShift z (tfShift w f) = c • tfShift (z + w) f :=
  ⟨_, Complex.exp_ne_zero _, tfShift_tfShift z w f⟩

/-- `span G(f, Λ₁ ∪ (z + Λ₂)) = span G(f,Λ₁) ⊔ π(z) span G(f,Λ₂)`. -/
theorem gaborSpan_union_image (f : L2 d) (Λ₁ Λ₂ : Finset (Phase d)) (z : Phase d) :
    gaborSpan f (Λ₁ ∪ Λ₂.image (z + ·)) =
      gaborSpan f Λ₁ ⊔ (gaborSpan f Λ₂).map (tfShift z).toLinearMap := by
  classical
  unfold gaborSpan
  rw [Finset.coe_union, Set.image_union, Submodule.span_union, Finset.coe_image,
    Submodule.map_span]
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    obtain ⟨c, hc, hcw⟩ := exists_tfShift_tfShift_eq_smul z w f
    have hmem : tfShift z (tfShift w f) ∈ Submodule.span ℂ
        ((tfShift z).toLinearMap '' ((fun z => tfShift z f) '' (Λ₂ : Set (Phase d)))) :=
      Submodule.subset_span ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    rw [hcw] at hmem
    have := Submodule.smul_mem _ c⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  · rw [Submodule.span_le]
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    obtain ⟨c, -, hcw⟩ := exists_tfShift_tfShift_eq_smul z w f
    change tfShift z (tfShift w f) ∈ _
    rw [hcw]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨z + w, ⟨w, hw, rfl⟩, rfl⟩)

/-- Expansion bound: for `u ∈ V₁`, `v ∈ V₂` and orthonormal bases `b` of `V₁`, `c` of `V₂`,
`|⟪u, T v⟫| ≤ ‖u‖ ‖v‖ ∑_{j,k} |⟪b_j, T c_k⟫|`. -/
theorem norm_inner_le_sum_orthonormalBasis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (V₁ V₂ : Submodule ℂ E) [FiniteDimensional ℂ V₁]
    [FiniteDimensional ℂ V₂] (T : E →ₗ[ℂ] E) {u v : E} (hu : u ∈ V₁) (hv : v ∈ V₂) :
    ‖inner ℂ u (T v)‖ ≤ ‖u‖ * ‖v‖ * ∑ j, ∑ k,
      ‖inner ℂ ((stdOrthonormalBasis ℂ V₁ j : V₁) : E) (T ((stdOrthonormalBasis ℂ V₂ k : V₂)))‖ := by
  set b := stdOrthonormalBasis ℂ V₁
  set c := stdOrthonormalBasis ℂ V₂
  have hu_exp : u = ∑ j, inner ℂ ((b j : V₁) : E) u • ((b j : V₁) : E) := by
    have := congrArg Subtype.val (b.sum_repr' ⟨u, hu⟩)
    simpa [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_inner] using this.symm
  have hv_exp : v = ∑ k, inner ℂ ((c k : V₂) : E) v • ((c k : V₂) : E) := by
    have := congrArg Subtype.val (c.sum_repr' ⟨v, hv⟩)
    simpa [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_inner] using this.symm
  have hb : ∀ j, ‖inner ℂ ((b j : V₁) : E) u‖ ≤ ‖u‖ := fun j => by
    calc _ ≤ ‖((b j : V₁) : E)‖ * ‖u‖ := norm_inner_le_norm _ _
      _ = ‖u‖ := by rw [Submodule.norm_coe, b.orthonormal.1 j, one_mul]
  have hc : ∀ k, ‖inner ℂ ((c k : V₂) : E) v‖ ≤ ‖v‖ := fun k => by
    calc _ ≤ ‖((c k : V₂) : E)‖ * ‖v‖ := norm_inner_le_norm _ _
      _ = ‖v‖ := by rw [Submodule.norm_coe, c.orthonormal.1 k, one_mul]
  have hexp : inner ℂ u (T v) = ∑ j, ∑ k,
      (starRingEnd ℂ (inner ℂ ((b j : V₁) : E) u) * inner ℂ ((c k : V₂) : E) v) *
        inner ℂ ((b j : V₁) : E) (T ((c k : V₂) : E)) := by
    conv_lhs => rw [hu_exp, hv_exp]
    simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hexp, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul, norm_mul, RCLike.norm_conj]
  gcongr
  · exact hb j
  · exact hc k

/-- For finite-dimensional `V₁, V₂ ⊆ L²`, `V₁ ⊓ π(z) V₂ = 0` for all `z` outside a compact set. -/
theorem eventually_inf_map_tfShift_eq_bot (V₁ V₂ : Submodule ℂ (L2 d)) [FiniteDimensional ℂ V₁]
    [FiniteDimensional ℂ V₂] :
    ∀ᶠ z in cocompact (Phase d), V₁ ⊓ V₂.map (tfShift z).toLinearMap = ⊥ := by
  set b := stdOrthonormalBasis ℂ V₁
  set c := stdOrthonormalBasis ℂ V₂
  set S : Phase d → ℝ := fun z => ∑ j, ∑ k,
    ‖inner ℂ ((b j : V₁) : L2 d) (tfShift z ((c k : V₂) : L2 d))‖ with hS
  have hlim : Tendsto S (cocompact (Phase d)) (𝓝 0) := by
    have : Tendsto S (cocompact (Phase d)) (𝓝 (∑ _j : Fin (Module.finrank ℂ V₁),
        ∑ _k : Fin (Module.finrank ℂ V₂), (0 : ℝ))) := by
      refine tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun k _ => ?_
      have h := (tendsto_stft_cocompact ((c k : V₂) : L2 d) ((b j : V₁) : L2 d)).norm
      rw [norm_zero] at h
      refine h.congr fun z => ?_
      rw [stft, norm_inner_symm]
    simpa using this
  filter_upwards [(tendsto_order.1 hlim).2 1 one_pos] with z hz
  rw [Submodule.eq_bot_iff]
  rintro x ⟨hx₁, hx₂⟩
  obtain ⟨v, hv, hvx⟩ := Submodule.mem_map.1 hx₂
  by_contra hx0
  have hbound := norm_inner_le_sum_orthonormalBasis V₁ V₂ (tfShift z).toLinearMap hx₁ hv
  rw [hvx] at hbound
  have hx0' : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hself : ‖inner ℂ x x‖ = ‖x‖ * ‖x‖ := by
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, sq]
  have hnv : ‖v‖ = ‖x‖ := by
    rw [← hvx]
    exact (LinearIsometry.norm_map _ v).symm
  rw [hnv, hself] at hbound
  have hz' : (∑ j, ∑ k, ‖inner ℂ ((b j : V₁) : L2 d)
      ((tfShift z).toLinearMap ((c k : V₂) : L2 d))‖) < 1 := hz
  nlinarith [mul_pos (mul_pos hx0' hx0') (sub_pos.2 hz')]

end HRT

end

end
