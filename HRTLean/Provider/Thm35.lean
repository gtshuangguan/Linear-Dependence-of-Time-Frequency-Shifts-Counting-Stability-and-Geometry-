module

public import Mathlib
public import HRTLean.Frozen.Defs.ExceptionalSet
public import HRTLean.Frozen.Defs.ProjTF
public import HRTLean.Infra.TFShift
public import HRTLean.Infra.StftDecay
public import HRTLean.Infra.ExpPoly
import HRTLean.Frozen.Prop31
import HRTLean.Provider.Prop31

/-!
# Provider for `HRT.exceptionalSet_encard_le` (Theorem 3.5 = Theorem A)

Proof route (source `thm:count`, statement L514–L523, proof L525–L590):

* `thm:count#le-msq`: for `z ∈ E(f,V)` the projection `P_z` restricts to an endomorphism of `V`;
  by Proposition 3.1 (the sealed frozen export `HRT.projTF_linearIndependent`) these restrictions
  are linearly independent in `End(V)`, so `E(f,V)` is finite with `#E ≤ m²`.
* If `#E = m²` the restrictions span `End(V)`. For distinct `z₀, z₁ ∈ E` expand the rank-one maps
  `x ↦ ⟪π(z₀)f, x⟫ π(z₁)f` and `x ↦ ⟪π(z₁)f, x⟫ π(z₀)f` in that basis and pair with `π(w)`
  (`sum_mul_inner_apply_eq`, the trace step). With `S(w) = ⟪f, π(w) f⟫` (`= conj V_f f(w)`) this
  gives `S(w + δ) = p(w) S(w)` and `S(w - δ) = q(w) S(w)` for exponential polynomials `p, q`,
  `δ = z₁ - z₀` (`thm:count#pq`).
* Since `S` is continuous with `S(0) = 1`, `p(w) q(w + δ) = 1` near `0`, hence as elements of the
  group algebra (`thm:count#analytic`), so `p` is a single term `c e^{2πi ℓ}`
  (`ext:reciprocal-exppoly`). Then `|S(w + δ)| = |c| |S(w)|`; at `w = 0` and `w = -δ`, with
  `|S| ≤ 1`, this forces `|c| = 1` and `|S(δ)| = 1`, so `δ = 0` by Lemma 2.1 (2), a contradiction.

Route differences from the printed proof are recorded as PR-3 to PR-5 in `docs/DEVIATIONS.md`.
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace HRT.Provider

open HRT

variable {d : ℕ}

/-- If `∑ cᵢ ⟪uᵢ, x⟫ vᵢ = ⟪u₀, x⟫ v₀` for every `x`, then `∑ cᵢ ⟪uᵢ, A vᵢ⟫ = ⟪u₀, A v₀⟫` for every
linear map `A` (trace on the finite-dimensional span of the `A vᵢ` and `A v₀`). -/
theorem sum_mul_inner_apply_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : Type*} [Fintype ι] (u v : ι → E) (c : ι → ℂ) (u₀ v₀ : E)
    (h : ∀ x, ∑ i, c i • (inner ℂ (u i) x • v i) = inner ℂ u₀ x • v₀) (A : E →ₗ[ℂ] E) :
    ∑ i, c i * inner ℂ (u i) (A (v i)) = inner ℂ u₀ (A v₀) := by
  classical
  set W : Submodule ℂ E := Submodule.span ℂ (insert (A v₀) (Set.range fun i => A (v i)))
  have : FiniteDimensional ℂ W :=
    FiniteDimensional.span_of_finite ℂ ((Set.finite_range _).insert _)
  have hAW : ∀ i, A (v i) ∈ W := fun i =>
    Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  have hA0 : A v₀ ∈ W := Submodule.subset_span (Set.mem_insert _ _)
  let M : ι → W →ₗ[ℂ] W := fun i =>
    ((innerₛₗ ℂ (u i)).comp W.subtype).smulRight ⟨A (v i), hAW i⟩
  let M₀ : W →ₗ[ℂ] W := ((innerₛₗ ℂ u₀).comp W.subtype).smulRight ⟨A v₀, hA0⟩
  have hM : ∑ i, c i • M i = M₀ := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    have hx := congrArg A (h x)
    simp only [map_sum, map_smul] at hx
    simpa [M, M₀] using hx
  have htr := congrArg (LinearMap.trace ℂ W) hM
  simpa [map_sum, M, M₀] using htr

/-- The rank-one endomorphism `x ↦ ⟪u, x⟫ v` of `V`. -/
def rankOneEnd (V : Submodule ℂ (L2 d)) (u : L2 d) (v : V) : V →ₗ[ℂ] V :=
  ((innerₛₗ ℂ u).comp V.subtype).smulRight v

theorem inner_coe_orthogonalProjectionOnto {V : Submodule ℂ (L2 d)} [V.HasOrthogonalProjection]
    {u : L2 d} (hu : u ∈ V) (x : L2 d) :
    inner ℂ u ((V.orthogonalProjectionOnto x : V) : L2 d) = inner ℂ u x := by
  have := Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (K := V) ⟨u, hu⟩ x
  rwa [Submodule.coe_inner] at this

theorem rankOneEnd_apply (V : Submodule ℂ (L2 d)) [V.HasOrthogonalProjection] {u : L2 d}
    (hu : u ∈ V) (v : V) (x : L2 d) :
    ((rankOneEnd V u v (V.orthogonalProjectionOnto x) : V) : L2 d) =
      inner ℂ u x • (v : L2 d) := by
  simp only [rankOneEnd, LinearMap.smulRight_apply, LinearMap.coe_comp, Function.comp_apply,
    Submodule.coe_subtype, innerₛₗ_apply_apply, Submodule.coe_smul]
  rw [inner_coe_orthogonalProjectionOnto hu]

/-- Evaluating a combination of rank-one endomorphisms of `V` at `P_V x`. -/
theorem rankOneEnd_sum_apply {ι : Type*} (s : Finset ι) (V : Submodule ℂ (L2 d))
    [V.HasOrthogonalProjection] (u : ι → L2 d) (hu : ∀ i, u i ∈ V) (v : ι → V) (g : ι → ℂ)
    (x : L2 d) :
    (((∑ i ∈ s, g i • rankOneEnd V (u i) (v i)) (V.orthogonalProjectionOnto x) : V) : L2 d) =
      ∑ i ∈ s, g i • (inner ℂ (u i) x • (v i : L2 d)) := by
  rw [LinearMap.sum_apply, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, Submodule.coe_smul, rankOneEnd_apply V (hu i)]

/-- Proposition 3.1 for an arbitrary index set of distinct points. -/
theorem projTF_linearIndependent_subtype (hd : 1 ≤ d) (f : L2 d) (hf : ‖f‖ = 1)
    (S : Set (Phase d)) : LinearIndependent ℂ (fun z : S => projTF f z) := by
  rw [linearIndependent_iff_linearIndepOn_finset]
  intro s
  have h := HRT.projTF_linearIndependent hd f hf
    (fun i : Fin s.card => ((s.equivFin.symm i : s) : S).1)
    (Subtype.val_injective.comp (Subtype.val_injective.comp s.equivFin.symm.injective))
  exact (linearIndependent_equiv s.equivFin.symm).1 h

theorem exceptionalSet_smul (f : L2 d) {c : ℂ} (hc : c ≠ 0) (V : Submodule ℂ (L2 d)) :
    exceptionalSet (c • f) V = exceptionalSet f V := by
  ext z
  change tfShift z (c • f) ∈ V ↔ tfShift z f ∈ V
  rw [map_smul]
  exact Submodule.smul_mem_iff V hc

/-- The `m² - 1` step: if a finite `E ⊆ E(f,V)` with at least two points gives
`#E = dim End(V)` independent restricted projections, contradiction. -/
theorem false_of_card_eq_finrank (f : L2 d) (hf : ‖f‖ = 1) (V : Submodule ℂ (L2 d))
    [FiniteDimensional ℂ V] (E : Set (Phase d)) [Fintype E]
    (hE : ∀ z : E, tfShift (z : Phase d) f ∈ V)
    (hli : LinearIndependent ℂ
      (fun z : E => rankOneEnd V (tfShift (z : Phase d) f) ⟨tfShift (z : Phase d) f, hE z⟩))
    (hcard : Fintype.card E = Module.finrank ℂ (V →ₗ[ℂ] V))
    (htwo : 1 < Fintype.card E) : False := by
  set r : E → (V →ₗ[ℂ] V) := fun z =>
    rankOneEnd V (tfShift (z : Phase d) f) ⟨tfShift (z : Phase d) f, hE z⟩ with hr
  have : FiniteDimensional ℂ (V →ₗ[ℂ] V) := Module.Finite.linearMap ℂ ℂ V V
  have hspan : Submodule.span ℂ (Set.range r) = ⊤ :=
    LinearIndependent.span_eq_top_of_card_eq_finrank' (V := V →ₗ[ℂ] V) (K := ℂ) hli hcard
  have hmemV : ∀ z : E, tfShift (z : Phase d) f ∈ V := hE
  -- expansion of `x ↦ ⟪π(a)f, x⟫ π(b)f` in the basis `{P_z}`
  have hexp : ∀ a b : E, ∃ c : E → ℂ, ∀ x : L2 d,
      ∑ z, c z • (inner ℂ (tfShift (z : Phase d) f) x • tfShift (z : Phase d) f) =
        inner ℂ (tfShift (a : Phase d) f) x • tfShift (b : Phase d) f := by
    intro a b
    have hmem : rankOneEnd V (tfShift (a : Phase d) f) ⟨tfShift (b : Phase d) f, hE b⟩ ∈
        Submodule.span ℂ (Set.range r) := by
      rw [hspan]
      exact Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hmem
    refine ⟨c, fun x => ?_⟩
    have := congrArg (fun T : V →ₗ[ℂ] V => ((T (V.orthogonalProjectionOnto x) : V) : L2 d)) hc
    simp only [hr] at this
    rw [rankOneEnd_sum_apply Finset.univ V _ (fun z => hmemV z), rankOneEnd_apply V (hmemV a)]
      at this
    exact this
  set S : Phase d → ℂ := fun w => inner ℂ f (tfShift w f) with hS
  -- `S(w + (b - a)) = p(w) S(w)` for an exponential polynomial `p`
  have hrel : ∀ a b : E, ∃ p : AddMonoidAlgebra ℂ (Freq d),
      ∀ w, S (w + ((b : Phase d) - a)) = evalExp w p * S w := by
    intro a b
    obtain ⟨c, hc⟩ := hexp a b
    obtain ⟨κ, ℓ, hκ, hshift⟩ := inner_tfShift_tfShift_eq_shift (a : Phase d) b f
    have hκ0 : κ ≠ 0 := by
      rintro rfl
      simp at hκ
    refine ⟨AddMonoidAlgebra.single (-ℓ) κ⁻¹ *
      ∑ z : E, AddMonoidAlgebra.single (symp (z : Phase d)) (c z), fun w => ?_⟩
    have htr := sum_mul_inner_apply_eq (fun z : E => tfShift (z : Phase d) f)
      (fun z : E => tfShift (z : Phase d) f) c (tfShift (a : Phase d) f)
      (tfShift (b : Phase d) f) hc (tfShift w).toLinearMap
    simp only [LinearIsometry.coe_toLinearMap, inner_tfShift_tfShift_tfShift] at htr
    rw [hshift w] at htr
    have h1 : κ * expChar ℓ w * S (w + ((b : Phase d) - a)) =
        (∑ z : E, c z * expChar (symp (z : Phase d)) w) * S w := by
      simp only [expChar, hS]
      rw [← htr, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ => ?_
      ring
    have h2 : κ⁻¹ * κ = 1 := inv_mul_cancel₀ hκ0
    have h3 : expChar (-ℓ) w * expChar ℓ w = 1 := by
      rw [← expChar_add_left, neg_add_cancel]
      simp [expChar]
    rw [map_mul, evalExp_single, map_sum]
    simp only [evalExp_single]
    linear_combination (κ⁻¹ * expChar (-ℓ) w) * h1 -
      S (w + ((b : Phase d) - a)) * κ⁻¹ * κ * h3 - S (w + ((b : Phase d) - a)) * h2
  obtain ⟨z₀, z₁, hne⟩ := Fintype.exists_pair_of_one_lt_card htwo
  obtain ⟨p, hp⟩ := hrel z₀ z₁
  obtain ⟨q, hq⟩ := hrel z₁ z₀
  set δ : Phase d := (z₁ : Phase d) - z₀ with hδ
  obtain ⟨q', hq'⟩ := exists_evalExp_add q δ
  have hSrel : ∀ w, S w = evalExp w q' * evalExp w p * S w := by
    intro w
    have h1 := hq (w + δ)
    rw [show w + δ + ((z₀ : Phase d) - z₁) = w by rw [hδ]; abel, hq' w, hp w] at h1
    rw [mul_assoc]
    exact h1
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hf
  have hS0 : S 0 = 1 := by
    simp only [hS, tfShift_zero_apply, inner_self_eq_norm_sq_to_K, hf]
    norm_num
  have hScont : Continuous S := continuous_const.inner (continuous_tfShift_apply f)
  have hnear : ∀ᶠ w in 𝓝 0, S w ≠ 0 :=
    hScont.continuousAt.eventually_ne (by rw [hS0]; exact one_ne_zero)
  have hpq : q' * p = 1 := by
    have h0 : q' * p - 1 = 0 := by
      apply eq_zero_of_evalExp_eventually_zero
      filter_upwards [hnear] with w hw
      have hab : evalExp w q' * evalExp w p = 1 := by
        apply mul_right_cancel₀ hw
        rw [one_mul]
        exact (hSrel w).symm
      rw [map_sub, map_mul, map_one, hab, sub_self]
    exact sub_eq_zero.1 h0
  obtain ⟨ℓ₀, c₀, -, hpsingle⟩ := exists_single_of_mul_eq_one (p := p) (q := q')
    (by rw [mul_comm]; exact hpq)
  have hnorm : ∀ w, ‖S (w + δ)‖ = ‖c₀‖ * ‖S w‖ := by
    intro w
    rw [hp w, hpsingle, evalExp_single, norm_mul, norm_mul, norm_expChar, mul_one]
  have hSle : ∀ w, ‖S w‖ ≤ 1 := fun w => by
    simpa [hS, hf] using norm_inner_tfShift_le f w
  have h_at0 := hnorm 0
  have h_atneg := hnorm (-δ)
  rw [zero_add, hS0, norm_one, mul_one] at h_at0
  rw [neg_add_cancel, hS0, norm_one] at h_atneg
  have hc1 : ‖c₀‖ = 1 := by
    refine le_antisymm (h_at0 ▸ hSle δ) ?_
    calc 1 = ‖c₀‖ * ‖S (-δ)‖ := h_atneg
      _ ≤ ‖c₀‖ * 1 := mul_le_mul_of_nonneg_left (hSle _) (norm_nonneg _)
      _ = ‖c₀‖ := mul_one _
  have hδ0 : δ = 0 :=
    eq_zero_of_norm_inner_tfShift_eq f hf0 (by rw [hf, one_pow]; exact h_at0.trans hc1)
  exact hne (Subtype.ext (sub_eq_zero.1 (hδ ▸ hδ0)).symm)

/-- Theorem 3.5 (Theorem A): for `f ≠ 0` and an `m`-dimensional subspace `V` with `m ≥ 2`,
`#E(f,V) ≤ m² - 1` (in particular `E(f,V)` is finite). -/
theorem exceptionalSet_encard_le (hd : 1 ≤ d) (f : L2 d) (hf : f ≠ 0)
    (V : Submodule ℂ (L2 d)) {m : ℕ} (hm : 2 ≤ m) (hV : Module.finrank ℂ V = m) :
    (exceptionalSet f V).encard ≤ ((m ^ 2 - 1 : ℕ) : ℕ∞) := by
  -- normalize `f`
  have hnf : ‖f‖ ≠ 0 := norm_ne_zero_iff.2 hf
  have hc : ((‖f‖ : ℂ)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast hnf)
  set f₁ : L2 d := ((‖f‖ : ℂ)⁻¹) • f with hf₁
  have hf₁n : ‖f₁‖ = 1 := by
    rw [hf₁, norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hnf]
  rw [← exceptionalSet_smul f hc V]
  have hfd : FiniteDimensional ℂ V := Module.finite_of_finrank_pos (by omega)
  set E := exceptionalSet f₁ V
  have hmemV : ∀ z : E, tfShift (z : Phase d) f₁ ∈ V := fun z => z.2
  set r : E → (V →ₗ[ℂ] V) := fun z =>
    rankOneEnd V (tfShift (z : Phase d) f₁) ⟨tfShift (z : Phase d) f₁, z.2⟩ with hr
  -- `thm:count#le-msq`: the restricted projections are independent in `End(V)`
  have hfinEnd : FiniteDimensional ℂ (V →ₗ[ℂ] V) := Module.Finite.linearMap ℂ ℂ V V
  have hfinrEnd : Module.finrank ℂ (V →ₗ[ℂ] V) = m * m := by
    rw [Module.finrank_linearMap ℂ ℂ V V, hV]
  have hli : LinearIndependent ℂ r := by
    refine (linearIndependent_iff' (R := ℂ) (M := V →ₗ[ℂ] V) (v := r)).2 ?_
    intro s g hg i hi
    have hP : ∑ j ∈ s, g j • projTF f₁ (j : Phase d) = 0 := by
      refine ContinuousLinearMap.ext fun x => ?_
      have := congrArg (fun T : V →ₗ[ℂ] V => ((T (V.orthogonalProjectionOnto x) : V) : L2 d)) hg
      simp only [hr] at this
      rw [rankOneEnd_sum_apply s V _ (fun z => hmemV z)] at this
      simpa [projTF_apply_of_norm_eq_one hf₁n] using this
    exact linearIndependent_iff'.1 (projTF_linearIndependent_subtype hd f₁ hf₁n E) s g hP i hi
  have hfin : Finite E := LinearIndependent.finite (R := ℂ) (M := V →ₗ[ℂ] V) hli
  have := Fintype.ofFinite E
  have hcard_le : Fintype.card E ≤ m * m := by
    have := LinearIndependent.fintype_card_le_finrank (R := ℂ) (M := V →ₗ[ℂ] V) hli
    rwa [hfinrEnd] at this
  have hcard_ne : Fintype.card E ≠ m * m := by
    intro h
    refine false_of_card_eq_finrank f₁ hf₁n V E hmemV hli ?_ ?_
    · rw [h, hfinrEnd]
    · rw [h]
      exact lt_of_lt_of_le (by norm_num) (Nat.mul_le_mul hm hm)
  have hlt : Fintype.card E ≤ m ^ 2 - 1 := by
    rw [sq]
    omega
  rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card]
  exact_mod_cast hlt

end HRT.Provider

end

end
