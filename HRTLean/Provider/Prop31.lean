module

public import Mathlib
public import HRTLean.Frozen.Defs.ProjTF
public import HRTLean.Frozen.Defs.Stft
public import HRTLean.Infra.TFShift

/-!
# Provider for `HRT.projTF_linearIndependent` (Proposition 3.1)

Proof route (source `prop:indep-proof`, L353–L383):

* `prop:indep#trace` (`sum_mul_inner_apply_eq_zero`): from `∑ cᵢ P_{zᵢ} = 0`, pairing with `π(w)`
  gives `∑ cᵢ ⟪vᵢ, π(w) vᵢ⟫ = 0`. The source takes a trace on `L²`; here the trace is
  `LinearMap.trace` on the finite-dimensional span of the `vᵢ` and `π(w) vᵢ`, which has the same
  value on these rank-one operators.
* commutation law (`inner_tfShift_tfShift_tfShift`):
  `⟪vᵢ, π(w) vᵢ⟫ = e^{2πi σ(zᵢ,w)} conj V_f f(w)`.
* Lemma 2.1 (1) and the continuity part of (4) (`stft_self_zero`, `continuous_stft`):
  `V_f f` is continuous with `V_f f(0) = 1`, so `∑ cᵢ e^{2πi σ(zᵢ,w)} = 0` for `w` near `0`.
* `prop:indep#expsum` (`coeffs_eq_zero_of_sum_sympChar`): proof-route deviation PR-1 (see
  `docs/DEVIATIONS.md`). The source restricts to a generic line and uses derivatives at `0` and a
  Vandermonde matrix. Here: the exponential sum is real-analytic on the connected phase space, so
  it vanishes everywhere (identity theorem), and Dedekind's independence of characters gives
  `c = 0`; the characters are distinct because `σ` is nondegenerate.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Complex
open scoped InnerProductSpace

namespace HRT.Provider

open HRT

variable {d : ℕ}

/-- For a unit vector `f`, `P_z x = ⟪π(z) f, x⟫ π(z) f`. -/
theorem projTF_apply_of_norm_eq_one {f : L2 d} (hf : ‖f‖ = 1) (z : Phase d) (x : L2 d) :
    projTF f z x = inner ℂ (tfShift z f) x • tfShift z f := by
  rw [projTF, Submodule.starProjection_singleton, LinearIsometry.norm_map, hf]
  simp

/-- `prop:indep#trace`. If `∑ cᵢ ⟪vᵢ, x⟫ vᵢ = 0` for every `x`, then `∑ cᵢ ⟪vᵢ, A vᵢ⟫ = 0` for
every linear map `A`: take the trace of `x ↦ ∑ cᵢ ⟪vᵢ, x⟫ A vᵢ` on the finite-dimensional span of
the `vᵢ` and the `A vᵢ`. -/
theorem sum_mul_inner_apply_eq_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {N : ℕ} (v : Fin N → E) (c : Fin N → ℂ) (h : ∀ x, ∑ i, c i • (inner ℂ (v i) x • v i) = 0)
    (A : E →ₗ[ℂ] E) : ∑ i, c i * inner ℂ (v i) (A (v i)) = 0 := by
  classical
  set W : Submodule ℂ E := Submodule.span ℂ (Set.range v ∪ Set.range fun i => A (v i))
  have : FiniteDimensional ℂ W :=
    FiniteDimensional.span_of_finite ℂ ((Set.finite_range v).union (Set.finite_range _))
  have hAW : ∀ i, A (v i) ∈ W := fun i => Submodule.subset_span (Or.inr ⟨i, rfl⟩)
  let M : Fin N → W →ₗ[ℂ] W := fun i =>
    ((innerₛₗ ℂ (v i)).comp W.subtype).smulRight ⟨A (v i), hAW i⟩
  have hM : ∑ i, c i • M i = 0 := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    have hx := congrArg A (h x)
    simp only [map_sum, map_smul, map_zero] at hx
    simpa [M] using hx
  have htr := congrArg (LinearMap.trace ℂ W) hM
  simpa [map_sum, M] using htr

/-- The character `w ↦ e^{2πi σ(z,w)}` of phase space, as a monoid hom out of
`Multiplicative (Phase d)`. -/
def sympChar (z : Phase d) : Multiplicative (Phase d) →* ℂ where
  toFun w := Complex.exp (2 * Real.pi * Complex.I * (symp z w.toAdd : ℂ))
  map_one' := by simp
  map_mul' w₁ w₂ := by
    rw [toAdd_mul, map_add, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem eq_zero_of_forall_mul_eq_int {s : ℝ} (h : ∀ r : ℝ, ∃ n : ℤ, r * s = n) : s = 0 := by
  by_contra hs
  obtain ⟨n, hn⟩ := h (1 / (2 * s))
  have h1 : (2 * n : ℝ) = 1 := by
    rw [← hn]
    field_simp
  have h2 : (2 * n : ℤ) = 1 := by exact_mod_cast h1
  omega

/-- Distinct points of phase space give distinct characters: `σ` is nondegenerate. -/
theorem sympChar_injective : Function.Injective (sympChar (d := d)) := by
  intro z z' hzz'
  have key : ∀ w : Phase d, ∃ n : ℤ, symp (z - z') w = n := by
    intro w
    have h1 := DFunLike.congr_fun hzz' (Multiplicative.ofAdd w)
    simp only [sympChar, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] at h1
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    refine ⟨n, ?_⟩
    have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h2 : ((symp (z - z') w : ℝ) : ℂ) * (2 * Real.pi * Complex.I) =
        (n : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [symp_sub_left]
      push_cast
      linear_combination hn
    exact_mod_cast mul_right_cancel₀ hne h2
  have hzero : ∀ w : Phase d, symp (z - z') w = 0 := by
    intro w
    apply eq_zero_of_forall_mul_eq_int
    intro r
    obtain ⟨n, hn⟩ := key (r • w)
    exact ⟨n, by rw [← hn, map_smul, smul_eq_mul]⟩
  set u := z - z' with hu
  have ha : (WithLp.ofLp u).1 = 0 := by
    have := hzero (WithLp.toLp 2 (0, (WithLp.ofLp u).1))
    rw [symp_apply] at this
    simpa using this
  have hb : (WithLp.ofLp u).2 = 0 := by
    have := hzero (WithLp.toLp 2 ((WithLp.ofLp u).2, 0))
    rw [symp_apply] at this
    simpa using this
  have hu0 : u = 0 := by
    apply WithLp.ofLp_injective
    rw [WithLp.ofLp_zero]
    exact Prod.ext ha hb
  exact sub_eq_zero.1 hu0

/-- `prop:indep#expsum`, Lean route (deviation PR-1). If `∑ cᵢ e^{2πi σ(zᵢ,w)}` vanishes for all
`w` near `0` and the `zᵢ` are distinct, then every `cᵢ = 0`. -/
theorem coeffs_eq_zero_of_sum_sympChar {N : ℕ} (z : Fin N → Phase d)
    (hz : Function.Injective z) (c : Fin N → ℂ)
    (h : (fun w : Phase d => ∑ i, c i * Complex.exp (2 * Real.pi * Complex.I * (symp (z i) w : ℂ)))
      =ᶠ[𝓝 0] 0) :
    ∀ i, c i = 0 := by
  set F := fun w : Phase d =>
    ∑ i, c i * Complex.exp (2 * Real.pi * Complex.I * (symp (z i) w : ℂ)) with hF
  have hFa : AnalyticOnNhd ℝ F Set.univ := by
    intro w _
    have hterm : ∀ i, AnalyticAt ℝ (fun w : Phase d =>
        c i * Complex.exp (2 * Real.pi * Complex.I * (symp (z i) w : ℂ))) w := by
      intro i
      have h1 : AnalyticAt ℂ (fun u : ℂ => c i * Complex.exp (2 * Real.pi * Complex.I * u))
          (symp (z i) w : ℂ) := by
        fun_prop
      have h2 : AnalyticAt ℝ (fun w : Phase d => (symp (z i) w : ℂ)) w :=
        (Complex.ofRealCLM.comp (symp (z i))).analyticAt w
      exact AnalyticAt.comp (f := fun w : Phase d => (symp (z i) w : ℂ)) (x := w)
        (h1.restrictScalars (𝕜 := ℝ)) h2
    exact Finset.analyticAt_fun_sum Finset.univ fun i _ => hterm i
  have hF0 : Set.EqOn F 0 Set.univ :=
    hFa.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ 0) h
  have hli : LinearIndependent ℂ (fun i => (sympChar (z i) : Multiplicative (Phase d) → ℂ)) :=
    (linearIndependent_monoidHom (Multiplicative (Phase d)) ℂ).comp (fun i => sympChar (z i))
      (sympChar_injective.comp hz)
  rw [Fintype.linearIndependent_iff] at hli
  apply hli c
  funext w
  have := hF0 (Set.mem_univ (Multiplicative.toAdd w))
  simpa [F, sympChar, Finset.sum_apply, smul_eq_mul] using this

/-- Proposition 3.1: for a unit vector `f` and distinct `z₁, …, z_N`, the rank-one projections
`P_{z₁}, …, P_{z_N}` are linearly independent. -/
theorem projTF_linearIndependent (_hd : 1 ≤ d) (f : L2 d) (hf : ‖f‖ = 1) {N : ℕ}
    (z : Fin N → Phase d) (hz : Function.Injective z) :
    LinearIndependent ℂ (fun i => projTF f (z i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  set v : Fin N → L2 d := fun i => tfShift (z i) f with hv
  have hsum : ∀ x, ∑ i, c i • (inner ℂ (v i) x • v i) = 0 := by
    intro x
    have := congrArg (fun T : L2 d →L[ℂ] L2 d => T x) hc
    simpa [projTF_apply_of_norm_eq_one hf, v] using this
  -- Pairing with `π(w)`: `(∑ cᵢ e^{2πi σ(zᵢ,w)}) · conj V_f f(w) = 0`.
  have htr : ∀ w : Phase d,
      (∑ i, c i * Complex.exp (2 * Real.pi * Complex.I * (symp (z i) w : ℂ))) *
        starRingEnd ℂ (stft f f w) = 0 := by
    intro w
    have := sum_mul_inner_apply_eq_zero v c hsum (tfShift w).toLinearMap
    rw [Finset.sum_mul, ← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [v, LinearIsometry.coe_toLinearMap, inner_tfShift_tfShift_tfShift, stft,
      inner_conj_symm]
    ring
  -- Lemma 2.1 (1) and the continuity part of (4): `V_f f` is continuous with `V_f f(0) = 1`,
  -- so it is nonzero near `0`.
  have hS : ∀ᶠ w in 𝓝 (0 : Phase d), starRingEnd ℂ (stft f f w) ≠ 0 := by
    have h0 : stft f f 0 ≠ 0 := by
      rw [stft_self_zero, hf]
      norm_num
    exact ((continuous_stft f f).continuousAt.eventually_ne h0).mono fun w hw =>
      (map_ne_zero (starRingEnd ℂ)).2 hw
  have hF : (fun w : Phase d =>
      ∑ i, c i * Complex.exp (2 * Real.pi * Complex.I * (symp (z i) w : ℂ))) =ᶠ[𝓝 0] 0 :=
    hS.mono fun w hw => (mul_eq_zero.1 (htr w)).resolve_right hw
  exact coeffs_eq_zero_of_sum_sympChar z hz c hF

end HRT.Provider

end

end
