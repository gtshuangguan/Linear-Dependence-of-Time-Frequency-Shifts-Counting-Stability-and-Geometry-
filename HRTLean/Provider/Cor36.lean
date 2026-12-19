module

public import Mathlib
public import HRTLean.Frozen.Defs.DependentTuples
public import HRTLean.Infra.TFShift
public import HRTLean.Infra.Gabor
import HRTLean.Provider.Prop39

/-!
# Provider for `HRT.dependentTuples_isClosed_measure_zero` (Corollary 3.6)

Source `cor:ae` (statement L595–L601, proof L603–L617):

* Closedness: the set of linearly independent `N`-tuples of vectors is open in `L²(ℝ^d)^N`
  (Mathlib `isOpen_setOfPred_linearIndependent`), and `zs ↦ (π(zs i) f)_i` is continuous by
  strong continuity, so `D_N(f)` is closed. The source uses continuity of the Gram determinant.
* Measure zero, by induction on `N` from `N = 0` (`D_0(f) = ∅`): split off the first point,
  `(Phase d)^{N+1} ≅ Phase d × (Phase d)^N` (measure preserving). For `(z_1,…,z_N) ∉ D_N(f)`,
  `(z_0, z_1, …, z_N) ∈ D_{N+1}(f)` iff `π(z_0) f ∈ span{π(z_i) f}`, i.e. `z_0 ∈ E(f,V)`, a finite
  set (Theorem 3.5 via `HRT.Provider.finite_exceptionalSet`), hence null. Tonelli
  (`Measure.prod_apply_symm`) gives `|D_{N+1}(f)| = 0`. The source starts at `N = 1, 2` and
  splits off the last point; the `N = 2` case is covered by the same argument (dimension 1:
  `E(f,V)` has at most one point).
* The almost-everywhere statement is the complement form of `|D_N(f)| = 0`.
-/

public section

noncomputable section

open MeasureTheory Filter

namespace HRT.Provider

open HRT

variable {d : ℕ}

/-- `D_N(f)` is closed. -/
theorem isClosed_dependentTuples (f : L2 d) (N : ℕ) : IsClosed (dependentTuples f N) := by
  have hcont : Continuous fun zs : Fin N → Phase d => fun i => tfShift (zs i) f :=
    continuous_pi fun i => (continuous_tfShift_apply f).comp (continuous_apply i)
  have hopen := (isOpen_setOfPred_linearIndependent (𝕜 := ℂ) (E := L2 d) (ι := Fin N)).preimage
    hcont
  rw [← isOpen_compl_iff]
  convert hopen using 1
  ext zs
  simp [dependentTuples]

/-- The family `i ↦ π((Fin.cons x y) i) f` is `Fin.cons (π(x) f) (i ↦ π(y i) f)`. -/
theorem tfShift_cons (f : L2 d) {N : ℕ} (x : Phase d) (y : Fin N → Phase d) :
    (fun i => tfShift ((Fin.cons x y : Fin (N + 1) → Phase d) i) f) =
      Fin.cons (tfShift x f) (fun j => tfShift (y j) f) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- The slice of `D_{N+1}(f)` over an independent tuple `y` lies in `E(f, span{π(y i) f})`. -/
theorem slice_subset_exceptionalSet (f : L2 d) {N : ℕ} (y : Fin N → Phase d)
    (hy : LinearIndependent ℂ (fun i => tfShift (y i) f)) :
    {x : Phase d | (Fin.cons x y : Fin (N + 1) → Phase d) ∈ dependentTuples f (N + 1)} ⊆
      exceptionalSet f (Submodule.span ℂ (Set.range fun i => tfShift (y i) f)) := by
  intro x hx
  simp only [Set.mem_ofPred_eq, dependentTuples, tfShift_cons, linearIndependent_finCons,
    not_and, not_not] at hx
  exact hx hy

/-- `|D_N(f)| = 0` for every `N` (for `d ≥ 1`, `f ≠ 0`). -/
theorem volume_dependentTuples (hd : 1 ≤ d) (f : L2 d) (hf : f ≠ 0) (N : ℕ) :
    volume (dependentTuples f N) = 0 := by
  induction N with
  | zero =>
    have h : dependentTuples f 0 = ∅ := by
      ext zs
      simp [dependentTuples]
    rw [h, measure_empty]
  | succ N ih =>
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have : Nontrivial (Rd d) := inferInstance
    have : Nontrivial (Phase d) := inferInstance
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => Phase d) 0
    have hmp : MeasurePreserving e (Measure.pi fun _ => (volume : Measure (Phase d)))
        ((volume : Measure (Phase d)).prod (Measure.pi fun _ : Fin N => volume)) :=
      measurePreserving_piFinSuccAbove (fun _ => (volume : Measure (Phase d))) 0
    set S := e.symm ⁻¹' dependentTuples f (N + 1) with hSdef
    have hS : MeasurableSet S :=
      e.symm.measurable (isClosed_dependentTuples f (N + 1)).measurableSet
    have hpre : e ⁻¹' S = dependentTuples f (N + 1) := by
      rw [hSdef, ← Set.preimage_comp]
      simp
    have : SigmaFinite (Measure.pi fun _ : Fin N => (volume : Measure (Phase d))) :=
      Measure.pi.sigmaFinite _
    change (Measure.pi fun _ => (volume : Measure (Phase d))) (dependentTuples f (N + 1)) = 0
    rw [← hpre, hmp.measure_preimage_equiv, Measure.prod_apply_symm hS]
    rw [lintegral_congr_ae (g := fun _ => 0) ?_, lintegral_zero]
    have ih' : ∀ᵐ y ∂(Measure.pi fun _ : Fin N => (volume : Measure (Phase d))),
        y ∉ dependentTuples f N := measure_eq_zero_iff_ae_notMem.1 ih
    filter_upwards [ih'] with y hy
    have hy' : LinearIndependent ℂ (fun i => tfShift (y i) f) := by
      simpa [dependentTuples] using hy
    have hfd : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun i => tfShift (y i) f)) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    have hfin := finite_exceptionalSet hd f hf
      (Submodule.span ℂ (Set.range fun i => tfShift (y i) f))
    refine measure_mono_null ?_ (hfin.measure_zero _)
    intro x hx
    apply slice_subset_exceptionalSet f y hy'
    simpa [S, e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNth_zero'] using hx

/-- Corollary 3.6: `D_N(f)` is closed and null, and almost every `N`-tuple gives a linearly
independent Gabor system. -/
theorem dependentTuples_isClosed_measure_zero (hd : 1 ≤ d) (f : L2 d) (hf : f ≠ 0) {N : ℕ}
    (_hN : 1 ≤ N) :
    IsClosed (dependentTuples f N) ∧ volume (dependentTuples f N) = 0 ∧
      ∀ᵐ zs ∂(volume : Measure (Fin N → Phase d)),
        LinearIndependent ℂ (fun i => tfShift (zs i) f) := by
  have h0 := volume_dependentTuples hd f hf N
  refine ⟨isClosed_dependentTuples f N, h0, ?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with zs hzs
  simpa [dependentTuples] using hzs

end HRT.Provider

end

end
