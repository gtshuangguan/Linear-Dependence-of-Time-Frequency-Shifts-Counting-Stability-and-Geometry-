module

public import Mathlib
public import HRTLean.Frozen.Defs.Lojasiewicz
public import HRTLean.Frozen.Defs.Stft
public import HRTLean.Frozen.Defs.ExceptionalSet
public import HRTLean.Frozen.Defs.EffExceptionalSet
public import HRTLean.Frozen.Defs.GramBeta
public import HRTLean.Frozen.Defs.GramEig
public import HRTLean.Frozen.GramEigSpec
public import HRTLean.Frozen.Lemma22
public import HRTLean.Infra.ExcDist
public import HRTLean.Infra.ExpIntegral
public import HRTLean.Infra.ExpSum
public import HRTLean.Infra.GramBeta
public import HRTLean.Infra.Lojasiewicz
public import HRTLean.Infra.Moyal
public import HRTLean.Infra.Packing
public import HRTLean.Infra.StftDecay
public import HRTLean.Infra.TFShift
public import HRTLean.Provider.Cor49Ineq
public import HRTLean.Provider.Lemma22
public import HRTLean.Provider.Prop46

/-!
# Provider for `HRT.hausdorffEDist_effExceptionalSet_le_of_lojasiewicz`

Source route (l.1207-1292), Lean route PR-20. Fix `f` with `‖f‖ = 1` and `κ ≤ |V_f f|` on the
ball of radius `r`, and `V` with `dim V = m`. Let `μ` be Lebesgue measure on `ℝ^d × ℝ^d`
restricted to the closed ball `B_r` (max norm), `H = L²(μ)`.

* `G_z = V_{π(z)f} π(z)f ∈ H` (`Gz`); `G_z(w) = e^{2πiσ(w,z)} V_f f(w)` (`coeFn_Gz`), and
  `W = span{V_{v_i} v_j}` (`Wsp`, `dim W ≤ m²`). `h(z) = dist_H(G_z, W)²` (`hfun`).
* `h ≤ 4 vol(B_r) dist(π(z)f, V)²` (`infDist_Gz_sq_le`): `V_v v ∈ W` for `v = P_V π(z)f`
  (`Vres_mem_Wsp`), and `V_u u - V_v v = V_u(u - v) + V_{u-v} v` with `‖V_g f‖_∞ ≤ ‖g‖ ‖f‖`.
* `h` is real analytic (`analyticOnNhd_hfun`): `‖G_z‖² = ∫ |V_f f|²` is constant and each
  `⟨w_k, G_z⟩` is an exponential integral over the bounded set `B_r`
  (`HRT.ExpInt.analyticOnNhd_integral_mul_exp`).
* Packing (`sum_hfun_ge`): the cube bound of Theorem 3.3 gives a Riesz bound
  `β(δ) ∑ |c_j|² ≤ ‖∑ c_j G_{z_j}‖²` for `δ`-separated `z_j` (`riesz_Gz`, since the cube lies in
  `B_r`), and Lemma 2.2 (`sum_infDist_sq_ge_of_riesz`) gives `β(δ) ≤ ∑ h(z_j)` for `m² + 1`
  points. Hence `{h ≤ K ε²}` is covered by `m²` balls of radius `δ = (ε/ε₁)^{1/m²}`,
  `{h ≤ K ε₁²}` is compact, and `{h = 0}` is finite (`finite_hfun_zero`).
* The Łojasiewicz descent (`HRT.Loj`) makes every component of `{h ≤ K ε²}` meet `{h = 0}`;
  components have diameter at most `2m²δ`; the gap between `E` and `{h = 0} \ E` and
  `HRT.ExcDist.eventually_effExceptionalSet_subset` put that zero in `E` for small `ε`.
  `C = 2m² ε₁^{-1/m²}`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Real

namespace HRT.Provider

namespace T51Loj

open HRT HRT.Moyal HRT.ExpInt HRT.ExcDist HRT.Loj

section Hilb

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Lemma 2.2 with a Riesz lower bound: `(N - k) β ≤ ∑ dist(v_j, W)²` when `dim W ≤ k < N`. -/
theorem sum_infDist_sq_ge_of_riesz {N : ℕ} (v : Fin N → H) {β : ℝ}
    (hR : ∀ c : Fin N → ℂ, β * ∑ j, ‖c j‖ ^ 2 ≤ ‖∑ j, c j • v j‖ ^ 2)
    (W : Submodule ℂ H) [FiniteDimensional ℂ W] {k : ℕ} (hW : Module.finrank ℂ W ≤ k)
    (hkN : k < N) :
    ((N : ℝ) - k) * β ≤ ∑ j, infDist (v j) (W : Set H) ^ 2 := by
  classical
  have hN : 0 < N := by omega
  have hlast : β ≤ gramEig v ⟨N - 1, by omega⟩ :=
    HRT.Provider.le_gramEig_last_of_riesz v hN hR
  have hall : ∀ i, β ≤ gramEig v i := fun i =>
    hlast.trans ((HRT.gramEig_spec v).1 (Fin.mk_le_mk.mpr (by omega)))
  obtain ⟨-, hKF⟩ := _root_.HRT.gramEig_le_sum_infDist_sq v k hkN W hW
  have hlow : ((N : ℝ) - k) * β ≤ ∑ i : Fin N with k ≤ i.val, gramEig v i := by
    calc ((N : ℝ) - k) * β = ∑ i : Fin N with k ≤ i.val, β := by
          rw [Finset.sum_const, HRT.Provider.card_filter_le_val, nsmul_eq_mul,
            Nat.cast_sub hkN.le]
      _ ≤ _ := Finset.sum_le_sum fun i _ => hall i
  linarith

end Hilb

section LpGen

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem coeFn_finset_sum_Lp {ι : Type*} (s : Finset ι) (F : ι → Lp ℂ 2 μ) :
    ((∑ i ∈ s, F i : Lp ℂ 2 μ) : α → ℂ) =ᵐ[μ] fun t => ∑ i ∈ s, (F i : α → ℂ) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℂ 2 μ
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (F a) (∑ i ∈ s, F i), ih] with t h1 h2
    rw [h1, Pi.add_apply, h2]

theorem norm_sq_eq_integral_Lp (F : Lp ℂ 2 μ) : ‖F‖ ^ 2 = ∫ t, ‖(F : α → ℂ) t‖ ^ 2 ∂μ := by
  have h2 : (∫ t, inner ℂ ((F : α → ℂ) t) ((F : α → ℂ) t) ∂μ) =
      ((∫ t, ‖(F : α → ℂ) t‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only
    rw [RCLike.inner_apply', Complex.conj_mul']
    push_cast
    rfl
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def, h2]
  simp

end LpGen

variable {d : ℕ}

/-- The S-restricted form of the Theorem 3.3 lower bound: `β ∑|c_j|² ≤ ∫_{B_r} |V_f f|² |F|²`. -/
theorem gramBeta_mul_le_setIntegral (hd : 1 ≤ d) (f : L2 d) {κ r : ℝ} (hκ0 : 0 < κ)
    (hr : 0 < r) (hfr : ∀ w : Phase d, ‖w‖ ≤ r → κ ≤ ‖stft f f w‖) {N : ℕ} (hN : 1 ≤ N)
    {δ : ℝ} (hδ : 0 < δ) (Z : Fin N → Phase d) (hZ : ∀ i j, i ≠ j → δ ≤ dist (Z i) (Z j))
    (c : Fin N → ℂ) :
    gramBeta d N r κ δ * ∑ j, ‖c j‖ ^ 2 ≤
      ∫ p in closedBall (0 : Rd d × Rd d) r, ‖V f f p‖ ^ 2 * ‖esum Z c p‖ ^ 2
        ∂(volume.prod volume) := by
  have hn0 : (0 : ℝ) < ((d + d : ℕ) : ℝ) := by
    have : 1 ≤ d + d := by omega
    exact_mod_cast this
  have hsq : 0 < Real.sqrt ((d + d : ℕ) : ℝ) := Real.sqrt_pos.2 hn0
  have hs : 0 < r / Real.sqrt ((d + d : ℕ) : ℝ) := div_pos hr hsq
  let L := phaseEuclid d
  let T : Rd d × Rd d → (Fin (d + d) → ℝ) := fun p => WithLp.ofLp (L (WithLp.toLp 2 p))
  have hT : MeasurePreserving T (volume.prod volume) volume :=
    (PiLp.volume_preserving_ofLp (Fin (d + d))).comp
      (L.measurePreserving.comp (WithLp.volume_preserving_toLp (Rd d) (Rd d)))
  let Tm : (Rd d × Rd d) ≃ᵐ (Fin (d + d) → ℝ) :=
    (MeasurableEquiv.toLp 2 (Rd d × Rd d)).trans
      (L.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 (Fin (d + d) → ℝ)).symm)
  have hTe : MeasurableEmbedding T := Tm.measurableEmbedding
  let ν : Fin N → EuclideanSpace ℝ (Fin (d + d)) := fun k => L (phaseJ (Z k))
  have hν : ∀ i j, i ≠ j → δ ≤ dist (ν i) (ν j) := fun i j hij => by
    simp only [ν, LinearIsometryEquiv.dist_map, dist_phaseJ]
    exact hZ i j hij
  have hF : ∀ p, esum Z c p = ExpSum.Fsum c ν (T p) := by
    intro p
    simp only [esum, ExpSum.Fsum, ExpSum.ex, ech, T, ν, WithLp.toLp_ofLp,
      LinearIsometryEquiv.inner_map_map, inner_phaseJ]
  have hcube : MeasurableSet (ExpSum.cube (d + d) (r / Real.sqrt ((d + d : ℕ) : ℝ))) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  set S := T ⁻¹' ExpSum.cube (d + d) (r / Real.sqrt ((d + d : ℕ) : ℝ)) with hS
  have hSm : MeasurableSet S := hT.measurable hcube
  have hSle : ∀ p ∈ S, ‖(WithLp.toLp 2 p : Phase d)‖ ≤ r := by
    intro p hp
    have h1 : ‖(WithLp.toLp 2 p : Phase d)‖ = ‖(WithLp.toLp 2 (T p) :
        EuclideanSpace ℝ (Fin (d + d)))‖ := by
      simp only [T, WithLp.toLp_ofLp, LinearIsometryEquiv.norm_map]
    rw [h1]
    refine (norm_le_of_abs_le hs.le _ fun k => ?_).trans_eq ?_
    · have hk := Set.mem_univ_pi.1 hp k
      exact abs_le.2 ⟨hk.1, hk.2⟩
    · field_simp
  have hSr : ∀ p ∈ S, κ ^ 2 ≤ ‖V f f p‖ ^ 2 := fun p hp =>
    pow_le_pow_left₀ hκ0.le (hfr _ (hSle p hp)) 2
  have hSB : S ⊆ closedBall (0 : Rd d × Rd d) r := by
    intro p hp
    have h := hSle p hp
    have h1 := norm_fst_le (WithLp.toLp 2 p : Phase d)
    have h2 := norm_snd_le (WithLp.toLp 2 p : Phase d)
    simp only at h1 h2
    rw [mem_closedBall_zero_iff, norm_prod_le_iff]
    exact ⟨h1.trans h, h2.trans h⟩
  have hexp := ExpSum.expSum_lower_bound hN hs hδ ν hν c
  have hInt := integrable_norm_V_sq_mul_norm_esum_sq f Z c
  rw [gramBeta_eq hd hN hr hδ, mul_assoc]
  calc κ ^ 2 * (1 / N * (2 * (r / Real.sqrt ((d + d : ℕ) : ℝ)) / ((N : ℝ) + 1) ^ 2) ^ (d + d) /
        (1 + Real.sqrt ((d + d : ℕ) : ℝ) * N / (4 * (r / Real.sqrt ((d + d : ℕ) : ℝ))) / δ) ^
          (2 * (N - 1)) * ∑ j, ‖c j‖ ^ 2)
      ≤ κ ^ 2 * ∫ y in ExpSum.cube (d + d) (r / Real.sqrt ((d + d : ℕ) : ℝ)),
          ‖ExpSum.Fsum c ν y‖ ^ 2 := by
        gcongr
    _ = κ ^ 2 * ∫ p in S, ‖ExpSum.Fsum c ν (T p)‖ ^ 2 ∂(volume.prod volume) := by
        rw [hS, hT.setIntegral_preimage_emb hTe (fun y => ‖ExpSum.Fsum c ν y‖ ^ 2)]
    _ = ∫ p in S, κ ^ 2 * ‖esum Z c p‖ ^ 2 ∂(volume.prod volume) := by
        rw [← integral_const_mul]
        simp only [hF]
    _ ≤ ∫ p in S, ‖V f f p‖ ^ 2 * ‖esum Z c p‖ ^ 2 ∂(volume.prod volume) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun p => by positivity) hInt.integrableOn ?_
        refine (ae_restrict_iff' hSm).2 (Filter.Eventually.of_forall fun p hp => ?_)
        exact mul_le_mul_of_nonneg_right (hSr p hp) (by positivity)
    _ ≤ ∫ p in closedBall (0 : Rd d × Rd d) r, ‖V f f p‖ ^ 2 * ‖esum Z c p‖ ^ 2
          ∂(volume.prod volume) :=
        setIntegral_mono_set hInt.integrableOn
          (ae_of_all _ fun p => (by positivity : (0 : ℝ) ≤ ‖V f f p‖ ^ 2 * ‖esum Z c p‖ ^ 2))
          (Filter.Eventually.of_forall fun p hp => hSB hp)

section Ball

variable (r : ℝ)

/-- Lebesgue measure on `ℝ^d × ℝ^d` restricted to the closed ball of radius `r`. -/
abbrev muB : Measure (Rd d × Rd d) := (volume.prod volume).restrict (closedBall 0 r)

instance isFiniteMeasure_muB : IsFiniteMeasure (muB (d := d) r) :=
  isFiniteMeasure_restrict.2 (isCompact_closedBall _ r).measure_lt_top.ne

theorem memLp_V (g f : L2 d) : MemLp (V g f) 2 (muB r) :=
  MemLp.of_bound (continuous_V g f).aestronglyMeasurable (‖g‖ * ‖f‖)
    (ae_of_all _ fun q => norm_stft_le g f (WithLp.toLp 2 q))

/-- `V_g f` restricted to the ball, as an element of `L²(B_r)`. -/
def Vres (g f : L2 d) : Lp ℂ 2 (muB (d := d) r) := (memLp_V r g f).toLp _

theorem coeFn_Vres (g f : L2 d) :
    (Vres r g f : Rd d × Rd d → ℂ) =ᵐ[muB r] V g f := (memLp_V r g f).coeFn_toLp

/-- `q ↦ (z ↦ 2πi σ(q, z))`. -/
def Llin : (Rd d × Rd d) →ₗ[ℝ] (Phase d →L[ℝ] ℂ) where
  toFun q := (2 * π * Complex.I : ℂ) • (Complex.ofRealCLM.comp (symp (WithLp.toLp 2 q)))
  map_add' q q' := by ext z; simp [symp_apply, inner_add_left]; ring
  map_smul' c q := by ext z; simp [symp_apply, inner_smul_left]; ring

def Lq (q : Rd d × Rd d) : Phase d →L[ℝ] ℂ := Llin q

theorem Lq_apply (q : Rd d × Rd d) (z : Phase d) :
    Lq q z = 2 * π * Complex.I * (symp (WithLp.toLp 2 q) z : ℂ) := by
  simp [Lq, Llin]

theorem continuous_Lq : Continuous (Lq (d := d)) := Llin.continuous_of_finiteDimensional

theorem norm_exp_Lq (q : Rd d × Rd d) (z : Phase d) : ‖Complex.exp (Lq q z)‖ = 1 := by
  rw [Lq_apply]; exact norm_exp_two_pi_I_mul _

theorem exp_Lq_eq_conj_ech (q : Rd d × Rd d) (z : Phase d) :
    Complex.exp (Lq q z) = starRingEnd ℂ (ech z q) := by
  rw [Lq_apply, ech, ← Complex.exp_conj]
  congr 1
  rw [symp_comm z (WithLp.toLp 2 q)]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring

theorem V_tfShift (f : L2 d) (z : Phase d) (q : Rd d × Rd d) :
    V (tfShift z f) (tfShift z f) q = Complex.exp (Lq q z) * V f f q := by
  have h := stft_eq_conj_mul_stft f f (WithLp.toLp 2 q) z
  have hn := norm_exp_two_pi_I_mul (symp (WithLp.toLp 2 q) z)
  change stft (tfShift z f) (tfShift z f) (WithLp.toLp 2 q) =
    Complex.exp (Lq q z) * stft f f (WithLp.toLp 2 q)
  rw [h, Lq_apply, ← mul_assoc, Complex.mul_conj', hn]
  simp

variable (f : L2 d)

/-- `G_z = V_{π(z)f} π(z)f` restricted to the ball. -/
def Gz (z : Phase d) : Lp ℂ 2 (muB (d := d) r) := Vres r (tfShift z f) (tfShift z f)

theorem coeFn_Gz (z : Phase d) :
    (Gz r f z : Rd d × Rd d → ℂ) =ᵐ[muB r] fun q => Complex.exp (Lq q z) * V f f q := by
  unfold Gz
  filter_upwards [coeFn_Vres r (tfShift z f) (tfShift z f)] with q hq
  rw [hq, V_tfShift]

theorem inner_Gz (w : Lp ℂ 2 (muB (d := d) r)) (z : Phase d) :
    inner ℂ w (Gz r f z) = ∫ q, (starRingEnd ℂ ((w : Rd d × Rd d → ℂ) q) * V f f q) *
      Complex.exp (Lq q z) ∂(muB r) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_Gz r f z] with q hq
  rw [hq, RCLike.inner_apply']
  ring

theorem analyticOnNhd_inner_Gz (w : Lp ℂ 2 (muB (d := d) r)) :
    AnalyticOnNhd ℝ (fun z => inner ℂ w (Gz r f z)) Set.univ := by
  have hw1 : Integrable (fun q => ‖(w : Rd d × Rd d → ℂ) q‖) (muB r) :=
    ((Lp.memLp w).integrable one_le_two).norm
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : Rd d × Rd d) r).exists_bound_of_continuousOn
    continuous_Lq.continuousOn
  have hmeas : AEStronglyMeasurable (fun q => starRingEnd ℂ ((w : Rd d × Rd d → ℂ) q) *
      V f f q) (muB r) :=
    (Lp.memLp w).aestronglyMeasurable.star.mul (continuous_V f f).aestronglyMeasurable
  have h := analyticOnNhd_integral_mul_exp (μ := muB r) hmeas continuous_Lq (fun R => ?_)
  · have heq : (fun z => inner ℂ w (Gz r f z)) = fun z => ∫ q, (starRingEnd ℂ
        ((w : Rd d × Rd d → ℂ) q) * V f f q) * Complex.exp (Lq q z) ∂(muB r) :=
      funext (inner_Gz r f w)
    rw [heq]
    exact h
  · refine (hw1.mul_const (‖f‖ * ‖f‖ * Real.exp (|R| * K))).mono'
      (hmeas.norm.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_Lq.norm)).aestronglyMeasurable) ?_
    refine (ae_restrict_iff' measurableSet_closedBall).2 (ae_of_all _ fun q hq => ?_)
    have hVq : ‖V f f q‖ ≤ ‖f‖ * ‖f‖ := norm_stft_le f f (WithLp.toLp 2 q)
    have hexp : Real.exp (R * ‖Lq q‖) ≤ Real.exp (|R| * K) := by
      refine Real.exp_le_exp.2 ?_
      have h1 : R * ‖Lq q‖ ≤ |R| * ‖Lq q‖ :=
        mul_le_mul_of_nonneg_right (le_abs_self R) (norm_nonneg _)
      have h2 : |R| * ‖Lq q‖ ≤ |R| * K := mul_le_mul_of_nonneg_left (hK q hq) (abs_nonneg R)
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_mul, Complex.norm_conj]
    calc ‖(w : Rd d × Rd d → ℂ) q‖ * ‖V f f q‖ * Real.exp (R * ‖Lq q‖)
        ≤ ‖(w : Rd d × Rd d → ℂ) q‖ * (‖f‖ * ‖f‖) * Real.exp (|R| * K) := by
          gcongr
      _ = ‖(w : Rd d × Rd d → ℂ) q‖ * (‖f‖ * ‖f‖ * Real.exp (|R| * K)) := by ring

theorem norm_Gz_sq (z : Phase d) :
    ‖Gz r f z‖ ^ 2 = ∫ q, ‖V f f q‖ ^ 2 ∂(muB r) := by
  rw [norm_sq_eq_integral_Lp]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_Gz r f z] with q hq
  rw [hq, norm_mul, norm_exp_Lq, one_mul]

theorem riesz_Gz (hd : 1 ≤ d) {κ : ℝ} (hκ0 : 0 < κ) (hr : 0 < r)
    (hfr : ∀ w : Phase d, ‖w‖ ≤ r → κ ≤ ‖stft f f w‖) {N : ℕ} (hN : 1 ≤ N) {δ : ℝ}
    (hδ : 0 < δ) (Z : Fin N → Phase d) (hZ : ∀ i j, i ≠ j → δ ≤ dist (Z i) (Z j))
    (c : Fin N → ℂ) :
    gramBeta d N r κ δ * ∑ j, ‖c j‖ ^ 2 ≤ ‖∑ j, c j • Gz r f (Z j)‖ ^ 2 := by
  have h := gramBeta_mul_le_setIntegral hd f hκ0 hr hfr hN hδ Z hZ
    (fun j => starRingEnd ℂ (c j))
  simp only [Complex.norm_conj] at h
  refine h.trans (le_of_eq ?_)
  rw [norm_sq_eq_integral_Lp]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_finset_sum_Lp Finset.univ (fun j => c j • Gz r f (Z j)),
    ae_all_iff.2 fun j => Lp.coeFn_smul (c j) (Gz r f (Z j)),
    ae_all_iff.2 fun j => coeFn_Gz r f (Z j)] with q h1 h2 h3
  rw [h1]
  simp only [h2, Pi.smul_apply, h3, smul_eq_mul]
  have hs : ∑ j, c j * (Complex.exp (Lq q (Z j)) * V f f q) =
      V f f q * starRingEnd ℂ (esum Z (fun j => starRingEnd ℂ (c j)) q) := by
    rw [esum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [exp_Lq_eq_conj_ech, map_mul, Complex.conj_conj]
    ring
  rw [hs, norm_mul, Complex.norm_conj, mul_pow]

end Ball

section Thm51

variable (r : ℝ)

theorem stft_sum_sum {ι : Type*} (s : Finset ι) (a : ι → ℂ) (x : ι → L2 d) (w : Phase d) :
    stft (∑ i ∈ s, a i • x i) (∑ j ∈ s, a j • x j) w =
      ∑ i ∈ s, ∑ j ∈ s, (starRingEnd ℂ (a i) * a j) * stft (x i) (x j) w := by
  simp only [stft, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- `W = span{V_{b_i} b_j}` in `L²(B_r)` for the standard orthonormal basis `b` of `U`. -/
def Wsp (U : Submodule ℂ (L2 d)) [FiniteDimensional ℂ U] :
    Submodule ℂ (Lp ℂ 2 (muB (d := d) r)) :=
  Submodule.span ℂ (Set.range fun ij : Fin (Module.finrank ℂ U) × Fin (Module.finrank ℂ U) =>
    Vres r (((stdOrthonormalBasis ℂ U) ij.1 : U) : L2 d)
      (((stdOrthonormalBasis ℂ U) ij.2 : U) : L2 d))

instance finiteDimensional_Wsp (U : Submodule ℂ (L2 d)) [FiniteDimensional ℂ U] :
    FiniteDimensional ℂ (Wsp r U) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

theorem finrank_Wsp_le (U : Submodule ℂ (L2 d)) [FiniteDimensional ℂ U] {m : ℕ}
    (hU : Module.finrank ℂ U ≤ m) : Module.finrank ℂ (Wsp r U) ≤ m ^ 2 := by
  refine (finrank_range_le_card _).trans ?_
  rw [Fintype.card_prod, Fintype.card_fin, sq]
  exact Nat.mul_le_mul hU hU

theorem Vres_mem_Wsp (U : Submodule ℂ (L2 d)) [FiniteDimensional ℂ U] {v : L2 d}
    (hv : v ∈ U) : Vres r v v ∈ Wsp r U := by
  classical
  set b := stdOrthonormalBasis ℂ U
  set c : Fin (Module.finrank ℂ U) → ℂ := fun i => inner ℂ ((b i : U) : L2 d) v with hc
  have hv' : v = ∑ i, c i • ((b i : U) : L2 d) := by
    have h := b.sum_repr' (⟨v, hv⟩ : U)
    have h2 := congrArg (fun x : U => (x : L2 d)) h
    simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_inner] at h2
    exact h2.symm
  have heq : Vres r v v = ∑ i, ∑ j, (starRingEnd ℂ (c i) * c j) •
      Vres r ((b i : U) : L2 d) ((b j : U) : L2 d) := by
    apply Lp.ext
    filter_upwards [coeFn_Vres r v v, coeFn_finset_sum_Lp Finset.univ (fun i => ∑ j,
        (starRingEnd ℂ (c i) * c j) • Vres r ((b i : U) : L2 d) ((b j : U) : L2 d)),
      ae_all_iff.2 fun i => coeFn_finset_sum_Lp Finset.univ (fun j =>
        (starRingEnd ℂ (c i) * c j) • Vres r ((b i : U) : L2 d) ((b j : U) : L2 d)),
      ae_all_iff.2 fun i => ae_all_iff.2 fun j => Lp.coeFn_smul (starRingEnd ℂ (c i) * c j)
        (Vres r ((b i : U) : L2 d) ((b j : U) : L2 d)),
      ae_all_iff.2 fun i => ae_all_iff.2 fun j =>
        coeFn_Vres r ((b i : U) : L2 d) ((b j : U) : L2 d)] with q h1 h2 h3 h4 h5
    rw [h1, h2]
    simp only [h3, h4, Pi.smul_apply, h5, smul_eq_mul]
    change stft v v (WithLp.toLp 2 q) = _
    conv_lhs => rw [hv']
    rw [stft_sum_sum]
    rfl
  rw [heq]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)

theorem infDist_Gz_sq_le (f : L2 d) (U : Submodule ℂ (L2 d)) [FiniteDimensional ℂ U]
    (hf : ‖f‖ = 1) (z : Phase d) :
    infDist (Gz r f z) (Wsp r U : Set (Lp ℂ 2 (muB (d := d) r))) ^ 2 ≤
      4 * (measureUnivNNReal (muB (d := d) r) : ℝ) *
        infDist (tfShift z f) (U : Set (L2 d)) ^ 2 := by
  set u := tfShift z f with hu_def
  set v := U.starProjection u with hv_def
  have hvU : v ∈ U := U.starProjection_apply_mem u
  have hu : ‖u‖ = 1 := by rw [hu_def, LinearIsometry.norm_map, hf]
  have hv1 : ‖v‖ ≤ 1 := (U.norm_starProjection_apply_le u).trans hu.le
  have hD : ‖u - v‖ = infDist u (U : Set (L2 d)) := by
    rw [← dist_eq_norm, U.dist_starProjection_eq_infDist]
  have h1 : infDist (Gz r f z) (Wsp r U : Set (Lp ℂ 2 (muB (d := d) r))) ≤
      ‖Gz r f z - Vres r v v‖ := by
    rw [← dist_eq_norm]; exact infDist_le_dist_of_mem (Vres_mem_Wsp r U hvU)
  have hbound : ∀ᵐ q ∂(muB (d := d) r),
      ‖((Gz r f z - Vres r v v : Lp ℂ 2 (muB (d := d) r)) : Rd d × Rd d → ℂ) q‖ ≤
        2 * ‖u - v‖ := by
    filter_upwards [Lp.coeFn_sub (Gz r f z) (Vres r v v), coeFn_Vres r u u,
      coeFn_Vres r v v] with q e1 e2 e3
    rw [e1, Pi.sub_apply]
    change ‖(Vres r u u : Rd d × Rd d → ℂ) q - (Vres r v v : Rd d × Rd d → ℂ) q‖ ≤ _
    rw [e2, e3]
    have hsplit : V u u q - V v v q =
        stft u (u - v) (WithLp.toLp 2 q) + stft (u - v) v (WithLp.toLp 2 q) := by
      change stft u u (WithLp.toLp 2 q) - stft v v (WithLp.toLp 2 q) = _
      simp only [stft, map_sub, inner_sub_left, inner_sub_right]
      ring
    rw [hsplit]
    calc ‖stft u (u - v) (WithLp.toLp 2 q) + stft (u - v) v (WithLp.toLp 2 q)‖
        ≤ ‖stft u (u - v) (WithLp.toLp 2 q)‖ + ‖stft (u - v) v (WithLp.toLp 2 q)‖ :=
          norm_add_le _ _
      _ ≤ ‖u‖ * ‖u - v‖ + ‖u - v‖ * ‖v‖ :=
          add_le_add (norm_stft_le _ _ _) (norm_stft_le _ _ _)
      _ ≤ 2 * ‖u - v‖ := by
          rw [hu]; linarith [mul_le_mul_of_nonneg_left hv1 (norm_nonneg (u - v))]
  have h2 := Lp.norm_le_of_ae_bound (by positivity) hbound
  set M := measureUnivNNReal (muB (d := d) r) with hM
  set A : ℝ := ((M ^ (2 : ENNReal).toReal⁻¹ : NNReal) : ℝ) with hA
  have hA0 : 0 ≤ A := NNReal.coe_nonneg _
  have hA2 : A ^ 2 = M := by
    rw [hA, NNReal.coe_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (NNReal.coe_nonneg M)]
    norm_num
  have h3 : infDist (Gz r f z) (Wsp r U : Set (Lp ℂ 2 (muB (d := d) r))) ≤ A * (2 * ‖u - v‖) :=
    h1.trans h2
  have h4 := pow_le_pow_left₀ infDist_nonneg h3 2
  rw [← hD]
  calc _ ≤ (A * (2 * ‖u - v‖)) ^ 2 := h4
    _ = 4 * A ^ 2 * ‖u - v‖ ^ 2 := by ring
    _ = _ := by rw [hA2]

/-- `h(z) = dist_{L²(B_r)}(G_z, W)²`. -/
def hfun (f : L2 d) (U : Submodule ℂ (L2 d)) [FiniteDimensional ℂ U] (z : Phase d) : ℝ :=
  infDist (Gz r f z) (Wsp r U : Set (Lp ℂ 2 (muB (d := d) r))) ^ 2

theorem analyticOnNhd_hfun (f : L2 d) (U : Submodule ℂ (L2 d)) [FiniteDimensional ℂ U] :
    AnalyticOnNhd ℝ (hfun r f U) Set.univ := by
  set bW := stdOrthonormalBasis ℂ (Wsp r U)
  have heq : hfun r f U = fun z => (∫ q, ‖V f f q‖ ^ 2 ∂(muB r)) -
      ∑ i, ((Complex.reCLM (inner ℂ ((bW i : Wsp r U) : Lp ℂ 2 (muB (d := d) r))
        (Gz r f z))) ^ 2 + (Complex.imCLM (inner ℂ ((bW i : Wsp r U) :
          Lp ℂ 2 (muB (d := d) r)) (Gz r f z))) ^ 2) := by
    funext z
    rw [hfun, infDist_sq_eq_sub, norm_Gz_sq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.reCLM_apply, Complex.imCLM_apply]
    ring
  rw [heq]
  refine analyticOnNhd_const.sub (Finset.analyticOnNhd_fun_sum _ fun i _ => ?_)
  have hi := analyticOnNhd_inner_Gz r f ((bW i : Wsp r U) : Lp ℂ 2 (muB (d := d) r))
  have hre := (Complex.reCLM.analyticOnNhd Set.univ).comp hi (Set.mapsTo_univ _ _)
  have him := (Complex.imCLM.analyticOnNhd Set.univ).comp hi (Set.mapsTo_univ _ _)
  exact (hre.pow 2).add (him.pow 2)

theorem sum_hfun_ge (hd : 1 ≤ d) (f : L2 d) {κ : ℝ} (hκ0 : 0 < κ) (hr : 0 < r)
    (hfr : ∀ w : Phase d, ‖w‖ ≤ r → κ ≤ ‖stft f f w‖) (U : Submodule ℂ (L2 d))
    [FiniteDimensional ℂ U] {m : ℕ} (hU : Module.finrank ℂ U ≤ m) {δ : ℝ} (hδ : 0 < δ)
    (Z : Fin (m ^ 2 + 1) → Phase d) (hZ : ∀ i j, i ≠ j → δ ≤ dist (Z i) (Z j)) :
    gramBeta d (m ^ 2 + 1) r κ δ ≤ ∑ j, hfun r f U (Z j) := by
  have h := sum_infDist_sq_ge_of_riesz (fun j => Gz r f (Z j))
    (riesz_Gz r f hd hκ0 hr hfr (by omega) hδ Z hZ) (Wsp r U) (finrank_Wsp_le r U hU)
    (by omega : m ^ 2 < m ^ 2 + 1)
  calc gramBeta d (m ^ 2 + 1) r κ δ =
      (((m ^ 2 + 1 : ℕ) : ℝ) - ((m ^ 2 : ℕ) : ℝ)) * gramBeta d (m ^ 2 + 1) r κ δ := by
        push_cast; ring
    _ ≤ _ := h

theorem finite_hfun_zero (hd : 1 ≤ d) (f : L2 d) {κ : ℝ} (hκ0 : 0 < κ) (hr : 0 < r)
    (hfr : ∀ w : Phase d, ‖w‖ ≤ r → κ ≤ ‖stft f f w‖) (U : Submodule ℂ (L2 d))
    [FiniteDimensional ℂ U] {m : ℕ} (hU : Module.finrank ℂ U ≤ m) :
    {z | hfun r f U z = 0}.Finite := by
  by_contra hinf
  obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (m ^ 2 + 1)
  obtain ⟨Z, hZinj, hZt⟩ := exists_injective_fin_of_le_card t (n := m ^ 2 + 1) hcard.ge
  obtain ⟨δ, hδ, hδZ⟩ := HRT.Provider.exists_pos_le_dist Z hZinj
  have h := sum_hfun_ge r hd f hκ0 hr hfr U hU hδ Z hδZ
  have h0 : ∑ j, hfun r f U (Z j) = 0 := Finset.sum_eq_zero fun j _ => ht (hZt j)
  have hpos := gramBeta_pos (N := m ^ 2 + 1) hd (by omega) hκ0 hr hδ
  linarith

end Thm51

end T51Loj

open HRT HRT.Moyal HRT.ExcDist HRT.Loj T51Loj

variable {d : ℕ}

/-- Theorem 5.1, assuming the Łojasiewicz gradient inequality (route PR-20). -/
theorem hausdorffEDist_effExceptionalSet_le_of_lojasiewicz (hL : LojasiewiczGradientInequality)
    (hd : 1 ≤ d) {m : ℕ} (hm : 2 ≤ m) {r κ : ℝ} (hr : 0 < r) (hκ0 : 0 < κ) (_hκ1 : κ < 1) :
    ∃ C > 0, ∀ f : L2 d, ‖f‖ = 1 → (∀ w : Phase d, ‖w‖ ≤ r → κ ≤ ‖stft f f w‖) →
      ∀ V : Submodule ℂ (L2 d), Module.finrank ℂ V = m → (exceptionalSet f V).Nonempty →
        ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
          hausdorffEDist (exceptionalSet f V) (effExceptionalSet f V ε) ≤
            ENNReal.ofReal (C * ε ^ (1 / (m ^ 2 : ℝ))) := by
  set N := m ^ 2 + 1 with hNdef
  set b := gramBeta d N r κ 1 with hbdef
  have hb : 0 < b := gramBeta_pos hd (by omega) hκ0 hr one_pos
  have hNpos : (0 : ℝ) < N := by positivity
  set K : ℝ := 4 * ((measureUnivNNReal (muB (d := d) r) : ℝ) + 1) with hKdef
  have hK : 0 < K := by positivity
  set ε₁ := Real.sqrt (b / (2 * K * N)) with hε₁def
  have hε₁ : 0 < ε₁ := Real.sqrt_pos.2 (by positivity)
  have hε₁sq : ε₁ ^ 2 = b / (2 * K * N) := Real.sq_sqrt (by positivity)
  set q : ℝ := (m ^ 2 : ℝ) with hqdef
  have hq : 0 < q := by positivity
  have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  set C := 2 * (m : ℝ) ^ 2 / ε₁ ^ (1 / q) with hCdef
  have hε₁q : 0 < ε₁ ^ (1 / q) := Real.rpow_pos_of_pos hε₁ _
  refine ⟨C, by positivity, fun f hf hfr V hV _ => ?_⟩
  have : FiniteDimensional ℂ V := Module.finite_of_finrank_pos (by omega)
  have : ContinuousSMul ℝ (Phase d) := IsBoundedSMul.continuousSMul
  set Φ := hfun r f V with hΦdef
  have hΦa : AnalyticOnNhd ℝ Φ Set.univ := analyticOnNhd_hfun r f V
  have hdiff : Differentiable ℝ Φ := differentiableOn_univ.1 hΦa.differentiableOn
  have hcont : Continuous Φ := hdiff.continuous
  have hnn : ∀ x, 0 ≤ Φ x := fun x => sq_nonneg _
  have hΦle : ∀ z, Φ z ≤ K * infDist (tfShift z f) (V : Set (L2 d)) ^ 2 := by
    intro z
    have h := infDist_Gz_sq_le r f V hf z
    have hM := NNReal.coe_nonneg (measureUnivNNReal (muB (d := d) r))
    have hD := sq_nonneg (infDist (tfShift z f) (V : Set (L2 d)))
    calc Φ z ≤ _ := h
      _ ≤ K * infDist (tfShift z f) (V : Set (L2 d)) ^ 2 := by
          rw [hKdef]; exact mul_le_mul_of_nonneg_right (by linarith) hD
  -- the packing cover of `{Φ ≤ K ε²}`
  have hcover : ∀ ε, 0 < ε → ε ≤ ε₁ → ∃ s : Finset (Phase d), s.card ≤ m ^ 2 ∧
      {z | Φ z ≤ K * ε ^ 2} ⊆ ⋃ x ∈ s, closedBall x ((ε / ε₁) ^ (1 / q)) := by
    intro ε hε hεle
    set δ := (ε / ε₁) ^ (1 / q) with hδdef
    have hεε₁ : 0 < ε / ε₁ := div_pos hε hε₁
    have hδ0 : 0 < δ := Real.rpow_pos_of_pos hεε₁ _
    have hδ1 : δ ≤ 1 := Real.rpow_le_one hεε₁.le ((div_le_one hε₁).mpr hεle) (by positivity)
    have hδpow : δ ^ (2 * (N - 1)) = (ε / ε₁) ^ 2 := by
      rw [hδdef, ← Real.rpow_natCast, ← Real.rpow_mul hεε₁.le]
      rw [show 1 / q * ((2 * (N - 1) : ℕ) : ℝ) = (2 : ℝ) by
        rw [hNdef, Nat.add_sub_cancel, hqdef]; push_cast; field_simp]
      norm_cast
    have hβ : 2 * K * N * ε ^ 2 ≤ gramBeta d N r κ δ := by
      refine le_trans (le_of_eq ?_) (gramBeta_one_mul_pow_le (by omega) hr hδ0 hδ1)
      rw [← hbdef, hδpow, div_pow, hε₁sq]
      field_simp
    have hpack : ∀ t : Finset (Phase d), (t : Set (Phase d)) ⊆ {z | Φ z ≤ K * ε ^ 2} →
        (t : Set (Phase d)).Pairwise (fun x y => δ ≤ dist x y) → t.card ≤ m ^ 2 := by
      intro t ht hsep
      by_contra hcard
      obtain ⟨Z, hZinj, hZt⟩ := exists_injective_fin_of_le_card t (n := N) (by omega)
      have hZsep : ∀ i j, i ≠ j → δ ≤ dist (Z i) (Z j) :=
        fun i j hij => hsep (hZt i) (hZt j) (hZinj.ne hij)
      have h : gramBeta d N r κ δ ≤ ∑ j, Φ (Z j) :=
        sum_hfun_ge r hd f hκ0 hr hfr V hV.le hδ0 Z hZsep
      have hup : ∑ j, Φ (Z j) ≤ N * (K * ε ^ 2) := by
        calc ∑ j, Φ (Z j) ≤ ∑ _j : Fin N, K * ε ^ 2 :=
              Finset.sum_le_sum fun j _ => ht (hZt j)
          _ = N * (K * ε ^ 2) := by simp
      have hKNε : 0 < K * N * ε ^ 2 := by positivity
      linarith
    obtain ⟨s, hs, -, hcov⟩ := exists_finset_cover_of_separated_card_le _ hδ0.le (m ^ 2) hpack
    exact ⟨s, hs, hcov⟩
  -- compactness of a sublevel set and the Łojasiewicz descent
  have hcpt : IsCompact {x | Φ x ≤ K * ε₁ ^ 2} := by
    obtain ⟨s, -, hs⟩ := hcover ε₁ hε₁ le_rfl
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_le hcont continuous_const) ?_
    exact ((Bornology.isBounded_biUnion_finset s).2 fun x _ => isBounded_closedBall).subset hs
  have hloj : ∀ z₀, Φ z₀ = 0 → ∀ᶠ x in 𝓝 z₀, Φ x ≠ 0 → fderiv ℝ Φ x ≠ 0 :=
    fun z₀ hz₀ => eventually_fderiv_ne_zero_of_lojasiewicz hL hΦa hz₀
  obtain ⟨η₀, hη₀, hdesc⟩ :=
    exists_zero_mem_connectedComponentIn hdiff hnn (by positivity) hcpt hloj
  -- the zero set, and its part away from `E`
  set Z₀ := {z | Φ z = 0} with hZ₀def
  have hZ₀fin : Z₀.Finite := finite_hfun_zero r hd f hκ0 hr hfr V hV.le
  have hEZ₀ : exceptionalSet f V ⊆ Z₀ := by
    intro x hx
    have h0 := (mem_exceptionalSet_iff_infDist f V x).1 hx
    have h1 := hΦle x
    rw [h0] at h1
    exact le_antisymm (by simpa using h1) (hnn x)
  set D := Z₀ \ exceptionalSet f V with hDdef
  have hDfin : D.Finite := hZ₀fin.sdiff
  have hEfin : (exceptionalSet f V).Finite := hZ₀fin.subset hEZ₀
  obtain ⟨ρ₀, hρ₀, hsepED⟩ := exists_pos_forall_lt_edist hEfin.isCompact hDfin.isClosed
    Set.disjoint_sdiff_right
  have hρ₀r : (0 : ℝ) < ρ₀ := hρ₀
  set W := ⋂ y ∈ D, {z : Phase d | (ρ₀ : ℝ) / 2 < dist z y} with hWdef
  have hWo : IsOpen W :=
    hDfin.isOpen_biInter fun y _ => isOpen_lt continuous_const (continuous_id.dist continuous_const)
  have hEW : exceptionalSet f V ⊆ W := by
    intro x hx
    refine Set.mem_iInter₂.2 fun y hy => ?_
    have h := hsepED x hx y hy
    rw [eDist_nnDist, ENNReal.coe_lt_coe] at h
    have h' : (ρ₀ : ℝ) < dist x y := by rw [← coe_nnDist]; exact_mod_cast h
    show (ρ₀ : ℝ) / 2 < dist x y
    linarith
  obtain ⟨u, hu, husub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (eventually_effExceptionalSet_subset f hf V hWo hEW)
  have hu0 : (0 : ℝ) < u := hu
  set a : ℝ := (ρ₀ : ℝ) / (4 * (m : ℝ) ^ 2) with hadef
  have ha : 0 < a := by positivity
  set ε₃ := ε₁ * a ^ q with hε₃def
  have hε₃ : 0 < ε₃ := mul_pos hε₁ (Real.rpow_pos_of_pos ha _)
  refine ⟨min (min u ε₁) (min (Real.sqrt (η₀ / K)) ε₃),
    lt_min (lt_min hu0 hε₁) (lt_min (Real.sqrt_pos.2 (div_pos hη₀ hK)) hε₃),
    fun ε hε hεlt => ?_⟩
  have hεu : ε < u := lt_of_lt_of_le hεlt ((min_le_left _ _).trans (min_le_left _ _))
  have hεε₁ : ε ≤ ε₁ := (lt_of_lt_of_le hεlt ((min_le_left _ _).trans (min_le_right _ _))).le
  have hεη : K * ε ^ 2 < η₀ := by
    have h := lt_of_lt_of_le hεlt ((min_le_right _ _).trans (min_le_left _ _))
    have h2 := pow_lt_pow_left₀ h hε.le two_ne_zero
    rw [Real.sq_sqrt (div_pos hη₀ hK).le, lt_div_iff₀ hK] at h2
    linarith
  have hεε₃ : ε < ε₃ := lt_of_lt_of_le hεlt ((min_le_right _ _).trans (min_le_right _ _))
  have hEεW : effExceptionalSet f V ε ⊆ W := husub ⟨hε, hεu⟩
  obtain ⟨s, hs, hscov⟩ := hcover ε hε hεε₁
  set δ := (ε / ε₁) ^ (1 / q) with hδdef
  have hεε₁' : 0 < ε / ε₁ := div_pos hε hε₁
  have hδ0 : 0 ≤ δ := (Real.rpow_pos_of_pos hεε₁' _).le
  have hδa : δ < a := by
    have h1 : ε / ε₁ < a ^ q := by rw [div_lt_iff₀ hε₁]; linarith [mul_comm ε₁ (a ^ q)]
    have h2 := Real.rpow_lt_rpow hεε₁'.le h1 (by positivity : (0 : ℝ) < 1 / q)
    rw [one_div, Real.rpow_rpow_inv ha.le hq.ne'] at h2
    rw [hδdef, one_div]
    exact h2
  have hrate : 2 * (m : ℝ) ^ 2 * δ = C * ε ^ (1 / q) := by
    rw [hδdef, Real.div_rpow hε.le hε₁.le, hCdef]
    field_simp
  have hCnn : 0 ≤ C * ε ^ (1 / q) := by rw [← hrate]; positivity
  have hsub : effExceptionalSet f V ε ⊆ {x | Φ x ≤ K * ε ^ 2} := by
    intro x hx
    have h1 : infDist (tfShift x f) (V : Set (L2 d)) ≤ ε := hx
    have h2 := pow_le_pow_left₀ infDist_nonneg h1 2
    show Φ x ≤ K * ε ^ 2
    exact (hΦle x).trans (mul_le_mul_of_nonneg_left h2 hK.le)
  refine hausdorffEDist_le_of_mem_edist (fun x hx => ⟨x, ?_, by simp⟩) (fun z hz => ?_)
  · show infDist (tfShift x f) (V : Set (L2 d)) ≤ ε
    rw [(mem_exceptionalSet_iff_infDist _ V x).1 hx]
    exact hε.le
  · have hzΦ : Φ z ≤ K * ε ^ 2 := hsub hz
    obtain ⟨z₀, hz₀K, hz₀⟩ := hdesc (K * ε ^ 2) hεη z hzΦ
    have hKcov : connectedComponentIn {x | Φ x ≤ K * ε ^ 2} z ⊆ ⋃ x ∈ s, closedBall x δ :=
      (connectedComponentIn_subset _ _).trans hscov
    have hdist := dist_le_of_isPreconnected_of_cover isPreconnected_connectedComponentIn hKcov
      hz₀K (mem_connectedComponentIn hzΦ)
    have hcard : (s.card : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast hs
    have hdist' : dist z z₀ ≤ 2 * (m : ℝ) ^ 2 * δ :=
      hdist.trans (by gcongr)
    have hz₀E : z₀ ∈ exceptionalSet f V := by
      by_contra hz₀E
      have hz₀D : z₀ ∈ D := ⟨hz₀, hz₀E⟩
      have hzW := Set.mem_iInter₂.1 (hEεW hz) z₀ hz₀D
      have h1 : (ρ₀ : ℝ) / 2 < dist z z₀ := hzW
      have h2 : 2 * (m : ℝ) ^ 2 * δ < (ρ₀ : ℝ) / 2 := by
        have : 2 * (m : ℝ) ^ 2 * δ < 2 * (m : ℝ) ^ 2 * a := by gcongr
        calc 2 * (m : ℝ) ^ 2 * δ < 2 * (m : ℝ) ^ 2 * a := this
          _ = (ρ₀ : ℝ) / 2 := by rw [hadef]; field_simp; ring
      linarith
    refine ⟨z₀, hz₀E, ?_⟩
    rw [edist_le_ofReal hCnn, ← hrate]
    exact hdist'

end HRT.Provider

end

end
