module

public import Mathlib
public import HRTLean.Frozen.Defs.Phase

/-!
# Exponential polynomials on phase space

Not a frozen anchor. An exponential polynomial `w ↦ ∑ c_ℓ e^{2πi ℓ(w)}` with finitely many real
frequencies `ℓ` (continuous linear functionals on phase space) is represented by an element of the
group algebra `ℂ[Freq d]`; `evalExp w` evaluates it at `w` and is a ring homomorphism.

* `analyticAt_evalExp`: exponential polynomials are real-analytic.
* `eq_zero_of_evalExp_eventually_zero`: one that vanishes near `0` is the zero element
  (identity theorem plus Dedekind independence of the characters).
* `exists_single_of_mul_eq_one`: if `p q = 1` then `p` is a single term `c e^{2πi ℓ}`
  (`ext:reciprocal-exppoly`; the group of frequencies is a `ℚ`-vector space, so it has
  `TwoUniqueSums`, and the two uniquely attained sums cannot both be `0`).
-/

public section

noncomputable section

open Filter Topology

namespace HRT

variable {d : ℕ}

/-- Frequencies: continuous linear functionals on phase space. -/
abbrev Freq (d : ℕ) := Phase d →L[ℝ] ℝ

/-- The character `w ↦ e^{2πi ℓ(w)}`. -/
@[expose] def expChar (ℓ : Freq d) (w : Phase d) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (ℓ w : ℂ))

theorem expChar_add_left (ℓ ℓ' : Freq d) (w : Phase d) :
    expChar (ℓ + ℓ') w = expChar ℓ w * expChar ℓ' w := by
  have h : (ℓ + ℓ') w = ℓ w + ℓ' w := rfl
  simp only [expChar, h, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem expChar_add_right (ℓ : Freq d) (w w' : Phase d) :
    expChar ℓ (w + w') = expChar ℓ w * expChar ℓ w' := by
  simp only [expChar, map_add, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem norm_expChar (ℓ : Freq d) (w : Phase d) : ‖expChar ℓ w‖ = 1 := by
  unfold expChar
  rw [show (2 * Real.pi * Complex.I * ((ℓ w : ℝ) : ℂ)) = ((2 * Real.pi * ℓ w : ℝ) : ℂ) *
    Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- `ℓ ↦ e^{2πi ℓ(w)}` as a monoid hom out of `Multiplicative (Freq d)`. -/
def evalChar (w : Phase d) : Multiplicative (Freq d) →* ℂ where
  toFun ℓ := expChar ℓ.toAdd w
  map_one' := by simp [expChar]
  map_mul' ℓ ℓ' := by rw [toAdd_mul, expChar_add_left]

/-- Evaluation at `w` of an exponential polynomial. -/
def evalExp (w : Phase d) : AddMonoidAlgebra ℂ (Freq d) →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ (Freq d) (evalChar w)

theorem evalExp_single (w : Phase d) (ℓ : Freq d) (c : ℂ) :
    evalExp w (AddMonoidAlgebra.single ℓ c) = c * expChar ℓ w := by
  simp [evalExp, evalChar]

theorem evalExp_apply (w : Phase d) (p : AddMonoidAlgebra ℂ (Freq d)) :
    evalExp w p = p.coeff.sum fun ℓ c => c * expChar ℓ w := by
  simp [evalExp, AddMonoidAlgebra.lift_apply, evalChar]

/-- Translating the variable of an exponential polynomial gives another one. -/
theorem exists_evalExp_add (q : AddMonoidAlgebra ℂ (Freq d)) (δ : Phase d) :
    ∃ q' : AddMonoidAlgebra ℂ (Freq d), ∀ w, evalExp (w + δ) q = evalExp w q' := by
  induction q using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, fun w => by simp⟩
  | add p q hp hq =>
    obtain ⟨p', hp'⟩ := hp
    obtain ⟨q', hq'⟩ := hq
    exact ⟨p' + q', fun w => by simp only [map_add, hp', hq']⟩
  | single ℓ c =>
    refine ⟨AddMonoidAlgebra.single ℓ (c * expChar ℓ δ), fun w => ?_⟩
    rw [evalExp_single, evalExp_single, expChar_add_right]
    ring

/-- Exponential polynomials are real-analytic. -/
theorem analyticAt_evalExp (p : AddMonoidAlgebra ℂ (Freq d)) (w : Phase d) :
    AnalyticAt ℝ (fun w => evalExp w p) w := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simpa using (analyticAt_const : AnalyticAt ℝ (fun _ : Phase d => (0 : ℂ)) w)
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | single ℓ c =>
    simp only [evalExp_single, expChar]
    have h1 : AnalyticAt ℂ (fun u : ℂ => c * Complex.exp (2 * Real.pi * Complex.I * u))
        (ℓ w : ℂ) := by
      fun_prop
    have h2 : AnalyticAt ℝ (fun w : Phase d => (ℓ w : ℂ)) w :=
      (Complex.ofRealCLM.comp ℓ).analyticAt w
    exact AnalyticAt.comp (f := fun w : Phase d => (ℓ w : ℂ)) (x := w)
      (h1.restrictScalars (𝕜 := ℝ)) h2

theorem eq_zero_of_forall_mul_mem_int {s : ℝ} (h : ∀ r : ℝ, ∃ n : ℤ, r * s = n) : s = 0 := by
  by_contra hs
  obtain ⟨n, hn⟩ := h (1 / (2 * s))
  have h1 : (2 * n : ℝ) = 1 := by
    rw [← hn]
    field_simp
  have h2 : (2 * n : ℤ) = 1 := by exact_mod_cast h1
  omega

/-- The character `e^{2πi ℓ(·)}` as a monoid hom out of `Multiplicative (Phase d)`. -/
def charHom (ℓ : Freq d) : Multiplicative (Phase d) →* ℂ where
  toFun w := expChar ℓ w.toAdd
  map_one' := by simp [expChar]
  map_mul' w w' := by rw [toAdd_mul, expChar_add_right]

/-- Distinct frequencies give distinct characters. -/
theorem charHom_injective : Function.Injective (charHom (d := d)) := by
  intro ℓ ℓ' h
  have key : ∀ w : Phase d, ∃ n : ℤ, (ℓ - ℓ') w = n := by
    intro w
    have h1 := DFunLike.congr_fun h (Multiplicative.ofAdd w)
    simp only [charHom, expChar, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] at h1
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    refine ⟨n, ?_⟩
    have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h2 : (((ℓ - ℓ') w : ℝ) : ℂ) * (2 * Real.pi * Complex.I) =
        (n : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [show (ℓ - ℓ') w = ℓ w - ℓ' w from rfl]
      push_cast
      linear_combination hn
    exact_mod_cast mul_right_cancel₀ hne h2
  have hzero : ∀ w : Phase d, (ℓ - ℓ') w = 0 := by
    intro w
    apply eq_zero_of_forall_mul_mem_int
    intro r
    obtain ⟨n, hn⟩ := key (r • w)
    exact ⟨n, by rw [← hn, map_smul, smul_eq_mul]⟩
  ext w
  have := hzero w
  rw [show (ℓ - ℓ') w = ℓ w - ℓ' w from rfl, sub_eq_zero] at this
  exact this

/-- An exponential polynomial that vanishes everywhere is zero (Dedekind). -/
theorem eq_zero_of_evalExp_eq_zero (p : AddMonoidAlgebra ℂ (Freq d))
    (h : ∀ w, evalExp w p = 0) : p = 0 := by
  classical
  have hli : LinearIndependent ℂ (fun ℓ : Freq d => (charHom ℓ : Multiplicative (Phase d) → ℂ)) :=
    (linearIndependent_monoidHom (Multiplicative (Phase d)) ℂ).comp _ charHom_injective
  rw [linearIndependent_iff] at hli
  have hc := hli p.coeff (by
    funext x
    rw [Finsupp.linearCombination_apply]
    have hx := h x.toAdd
    rw [evalExp_apply] at hx
    simpa [Finsupp.sum, Finset.sum_apply, charHom, smul_eq_mul] using hx)
  apply AddMonoidAlgebra.coeff_injective
  simpa using hc

/-- An exponential polynomial that vanishes near `0` is zero. -/
theorem eq_zero_of_evalExp_eventually_zero (p : AddMonoidAlgebra ℂ (Freq d))
    (h : ∀ᶠ w in 𝓝 0, evalExp w p = 0) : p = 0 := by
  apply eq_zero_of_evalExp_eq_zero
  have hF : AnalyticOnNhd ℝ (fun w => evalExp w p) Set.univ := fun w _ => analyticAt_evalExp p w
  have := hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ 0) h
  exact fun w => this (Set.mem_univ w)

/-- `ext:reciprocal-exppoly`: if `p q = 1` in `ℂ[Freq d]`, then `p` is a single term. -/
theorem exists_single_of_mul_eq_one {p q : AddMonoidAlgebra ℂ (Freq d)} (h : p * q = 1) :
    ∃ (ℓ : Freq d) (c : ℂ), c ≠ 0 ∧ p = AddMonoidAlgebra.single ℓ c := by
  classical
  let _ : Module ℚ (Freq d) := Module.compHom (Freq d) (algebraMap ℚ ℝ)
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at h
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp at h
  have hA : p.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    exact fun h0 => hp0 (AddMonoidAlgebra.coeff_injective (by simpa using h0))
  have hB : q.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    exact fun h0 => hq0 (AddMonoidAlgebra.coeff_injective (by simpa using h0))
  -- a uniquely attained sum `a + b` has `a + b = 0`
  have hzero : ∀ a b, a ∈ p.coeff.support → b ∈ q.coeff.support →
      UniqueAdd p.coeff.support q.coeff.support a b → a + b = 0 := by
    intro a b ha hb hu
    have hcoef := AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd hu
    rw [h, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply] at hcoef
    by_contra hne
    simp only [hne, ↓reduceIte] at hcoef
    exact mul_ne_zero (Finsupp.mem_support_iff.1 ha) (Finsupp.mem_support_iff.1 hb) hcoef.symm
  have hcard : p.coeff.support.card = 1 := by
    by_contra hne
    have h1 : 1 < p.coeff.support.card * q.coeff.support.card := by
      have hA1 : 1 ≤ p.coeff.support.card := hA.card_pos
      have hB1 : 1 ≤ q.coeff.support.card := hB.card_pos
      have hA2 : 2 ≤ p.coeff.support.card := by omega
      nlinarith
    obtain ⟨p1, hp1, p2, hp2, hne12, hu1, hu2⟩ := TwoUniqueSums.uniqueAdd_of_one_lt_card h1
    rw [Finset.mem_product] at hp1 hp2
    have s1 := hzero _ _ hp1.1 hp1.2 hu1
    have s2 := hzero _ _ hp2.1 hp2.2 hu2
    obtain ⟨e1, e2⟩ := hu1 hp2.1 hp2.2 (s2.trans s1.symm)
    exact hne12 (Prod.ext e1 e2).symm
  obtain ⟨ℓ, hℓ⟩ := Finset.card_eq_one.1 hcard
  obtain ⟨hne, hsingle⟩ := Finsupp.support_eq_singleton.1 hℓ
  exact ⟨ℓ, p.coeff ℓ, hne, AddMonoidAlgebra.coeff_injective hsingle⟩

end HRT

end

end
