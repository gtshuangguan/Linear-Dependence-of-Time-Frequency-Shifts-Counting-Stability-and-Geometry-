# Independent statement audit: Phase 3 draft (Gaussian windows)

- Draft: `/home/user/HRTLean/docs/approvals/2026-12-19-Phase3Draft.lean.txt` (3 definitions, 5 theorems with `sorry`)
- Proposal and rulings: `/home/user/HRTLean/docs/approvals/2026-12-19-phase3-proposal.md` (R13 to R18)
- Pinned source: `/home/user/HRTLean/source/arxiv_version.tex`, sha256 `365cb4a30e5d1f7148eb60503bce438b2a5b906d9ad3297bbef05c856be2dc18`. This matches the pinned `365cb4a3…dc18`.
- Toolchain: `leanprover/lean4:v4.37.1`. The Mathlib is the one in the project's `.lake`.
- Method: `/tmp/sk/lean-statement-audit/SKILL.md`, applied to a draft that has not been frozen yet. There is no manifest entry yet, so the manifest pinning steps do not apply. The checks run were: the five-bin binder test, definition body and carrier, the quantifier order of the constants, non-vacuity, and consumption.
- Reviewer: independent. I did not write the draft. Frozen Phase 1/2 definitions were read but not re-audited.

## Verdict summary

| Declaration | Paper | Verdict |
|---|---|---|
| `gaussWin` | g_d, l.873–876 | PASS WITH FINDINGS (F3) |
| `thetaGauss` | Θ_k(δ), l.879–882 | PASS WITH FINDINGS (F2) |
| `nondegMatrix` | M_{z₀}, l.218, l.1345–1355 | PASS WITH FINDINGS (F1 concerns the wording of R16; F5, F6) |
| `inv_le_gramEig_gaussWin` | Prop 4.2 (eq:gauss-k) + "in particular", l.884–889 | PASS |
| `exists_gramEig_gaussWin_le` | Prop 4.2 (eq:gauss-order), l.889–892 | PASS |
| `effExceptionalSet_gaussWin_cover_volume` | Thm 4.3 = Theorem C, l.944–948, l.190–196 | PASS |
| `exists_le_volume_effExceptionalSet_gaussWin` | Thm 4.3 last sentence + Rem 4.4, l.949, l.960–969, l.198 | PASS (INFO F8) |
| `exceptionalSet_gaborSpan_gaussWin` | Prop 5.5, l.1392–1394 | PASS (INFO F7, F11) |

```text
DECLARATION_FIDELITY: PASS
DRAFT_ALLOWLIST: PASS   (exactly 5 `sorry`, one per theorem; the 3 definitions are sorry-free,
                         axioms [propext, Classical.choice, Quot.sound])
PROOF_STATUS: FROZEN_UNPROVED (all five theorems)
```

Rulings:
- **R13: faithful.** It should be amended to record the δ ≤ 0 values of Θ (F2) and to land ‖g_d‖ = 1 as a proved lemma (F3).
- **R14: faithful.**
- **R15: faithful.**
- **R16: faithful for the definition.** Its last sentence should be reworded (F1).
- **R17: faithful.** It is a harmless strengthening, and I checked that it is true for #Λ ≤ 1.
- **R18: accurate.** l.1305 says "The Łojasiewicz argument in the proof of Theorem 5.1 applies to this function". The scope list is incomplete (F4).

There are no BLOCKER or HIGH findings and no EXCESS binders.

---

## 1. Definitions

### 1.1 `gaussWin` (g_d(x) = 2^{d/4} e^{−π|x|²}, l.873–876)

```text
BODY_MATCH: OK          x ↦ ((2:ℝ)^((d:ℝ)/4) * Real.exp (-π * ‖x‖^2) : ℂ). Real rpow 2^{d/4}; Real.pi;
                        ‖x‖ is the Euclidean norm on EuclideanSpace ℝ (Fin d); the L² class is taken for `volume`,
                        which is the same measure as in the frozen `L2 d`.
PUBLIC_CARRIER: OK      Defined for every d : ℕ by the literal formula (g_0 = 1 on the one-point space ℝ⁰):
                        no branch, no fallback. The MemLp proof is irrelevant to the value.
WELL_DEFINEDNESS: N/A_LITERAL
CHARACTERIZATION: N/A_LITERAL
CHOICE_INDEPENDENCE: N/A
DEFINITION_VERDICT: PASS
```

Probe P2 proved `‖gaussWin d‖ = 1` sorry-free for every `d`, from the a.e. formula and `GaussianFourier.integral_rexp_neg_mul_sq_norm`. This confirms the constant 2^{d/4} and the measure. The draft itself does not state the fact anywhere (F3).

### 1.2 `thetaGauss` (Θ_k(δ) = ∑_{ℓ=0}^k C(k,ℓ)² ℓ!/(π^ℓ δ^{2ℓ}), l.879–882)

```text
BODY_MATCH: OK          ∑ ℓ ∈ range (k+1), (k.choose ℓ : ℝ)^2 * ℓ! / (π^ℓ * δ^(2ℓ)); parsing ((C²·ℓ!)/(π^ℓ δ^{2ℓ})).
                        P2 checks Θ_0 = 1, Θ_1 = 1 + 1/(πδ²), Θ_2 = 1 + 4/(πδ²) + 2/(π²δ⁴).
PUBLIC_CARRIER: OK with finding F2   Carrier δ : ℝ is wider than the source domain δ > 0. Lean gives
                        Θ_k(0) = 1 (x/0 = 0) and Θ_k(−δ) = Θ_k(δ) (both proved in P2). Neither value is consumed:
                        every use in the draft is under 0 < δ or at δ = 1.
WELL_DEFINEDNESS: N/A_LITERAL
CHARACTERIZATION: N/A_LITERAL
CHOICE_INDEPENDENCE: N/A
DEFINITION_VERDICT: PASS (with F2)
```

### 1.3 `nondegMatrix` (M_{z₀}, Theorem D(2) l.218; §5.2 l.1345–1355)

Source: M_{z₀} is the real part of the 2d×2d Gram matrix of the first-order partial derivatives of z ↦ π(z₀+z)f at z = 0, projected onto V^⊥. §5.2 gives the equivalent form v_j = (I−P_V)(−∂_j g), v_{d+j} = (I−P_V)(2πi x_j g), M_ij = Re⟨v_i, v_j⟩. The two agree for z₀ ∈ E, by the unimodular factor c(0) (l.1350–1355).

```text
BODY_MATCH: OK          M i j = Re ⟪P_{Vᗮ} (D e_i), P_{Vᗮ} (D e_j)⟫ with D = fderiv ℝ (z ↦ tfShift (z₀+z) f) 0.
                        e_{inl l} = toLp (single l 1, 0) is the a_l (translation) direction and
                        e_{inr l} = toLp (0, single l 1) is the b_l (modulation) direction; this matches
                        tfShift z = M_{(ofLp z).2} ∘ T_{(ofLp z).1} and the paper's ordering (v_j time, then v_{d+j} frequency).
                        The real part makes the Gram orientation and Mathlib's inner-product convention irrelevant
                        (Re⟪x,y⟫ = Re⟪y,x⟫; P2 proves `IsSymm`). The projection is onto the closure of V's orthogonal
                        complement, i.e. I − P_V for every finite-dimensional V (the only V the source uses).
                        `HasOrthogonalProjection` is a Prop class, so the projection does not depend on the instance
                        (`Submodule.instHasOrthogonalProjectionOrthogonal`).
PUBLIC_CARRIER: OK with findings F1/F6   If the map is not differentiable at 0, fderiv = 0 and M = 0 (proved in P2).
                        R16 states this junk value explicitly. Prop 5.5 asserts differentiability as a conclusion, and its
                        PosDef conjunct alone already rules out the junk value (P2). Off E(f,V) the Lean M is the
                        literal Theorem D(2) formula, which the source never evaluates there.
WELL_DEFINEDNESS: N/A_LITERAL
CHARACTERIZATION: N/A_LITERAL
CHOICE_INDEPENDENCE: N/A
DEFINITION_VERDICT: PASS (with F1, F5, F6)
```

Under the source hypotheses f ∈ H¹ and |x|f ∈ L², the map z ↦ π(z₀+z)f is Fréchet differentiable at 0, not only partially differentiable. This follows from ρ(z)g = g + L_z g + o(|z|) (l.1322–1343) and π(z₀+z)f = c(z)ρ(z)g with c smooth. So `fderiv` equals the paper's partial derivatives wherever the paper defines M.

---

## 2. Theorems: five-bin binder tables

Bins: SOURCE / STANDING / TYPING / RULED / EXCESS. Conclusion-side existentials are listed for the quantifier-order check only.

### 2.1 `inv_le_gramEig_gaussWin` (Prop 4.2, (eq:gauss-k) and "in particular")

| # | Binder | Bin | Citation |
|---|---|---|---|
| 1 | `{d : ℕ}` | TYPING | §4.1 l.873 "For d ≥ 1" |
| 2 | `hd : 1 ≤ d` | SOURCE (+ R2) | l.873; R2. The statement is also true at d = 0, so this is harmless |
| 3 | `{N : ℕ}` | SOURCE | l.885 "Let N ≥ 1"; N ≥ 1 is forced by `k : Fin N` |
| 4 | `{δ : ℝ}` | SOURCE | l.885 |
| 5 | `hδ : 0 < δ` | SOURCE | l.885 "δ > 0" |
| 6 | `Z : Fin N → Phase d` | SOURCE (+ R9) | l.885 Z = {z_1..z_N} ⊂ ℝ^{2d} |
| 7 | `hZ : ∀ i j, i ≠ j → δ ≤ dist (Z i) (Z j)` | SOURCE (+ R9) | l.885 "δ-separated", §1.3 l.245 |
| 8 | `k : Fin N` | SOURCE (+ R7) | l.886 "for every 1 ≤ k ≤ N"; paper k = k.val + 1 |
| 9 | `δ ≤ 1 →` (2nd conjunct) | SOURCE | l.889 "for 0 < δ ≤ 1" |

Counts: SOURCE 8, STANDING 0, TYPING 1, RULED 0 (rows 2, 6, 7 and 8 also cite R2, R9, R9 and R7), **EXCESS 0**.

Conclusion check:
- The elaborated type, with `pp.numericTypes`, is `((↑↑k + 1) * thetaGauss ↑k δ)⁻¹ ≤ gramEig (fun i => tfShift (Z i) (gaussWin d)) k`. This is 1/(kΘ_{k−1}(δ)) ≤ λ_k with paper k = k.val + 1. The cast is taken in ℝ, not ℕ.
- The second conjunct is `((↑↑k+1) * thetaGauss ↑k 1)⁻¹ * δ^(2*↑k) ≤ λ_k`, that is c(k)δ^{2k−2} with c(k) = (kΘ_{k−1}(1))⁻¹.
- Gram convention: `Matrix.gram ℂ v` has entry (i, j) equal to the paper's ⟨v_j, v_i⟩, so it is G_{g_d}(Z) of l.813 (R7).
- Probe P2 instantiates k = `Fin.last N` and gets λ_{N+1} ≥ ((N+1)Θ_N(δ))⁻¹, so the index shift is right.

### 2.2 `exists_gramEig_gaussWin_le` (Prop 4.2, (eq:gauss-order))

| # | Binder | Bin | Citation |
|---|---|---|---|
| 1 | `{N k : ℕ}` | SOURCE | l.889 "for 2 ≤ k ≤ N" |
| 2 | `hk : 2 ≤ k` | SOURCE | l.889 |
| 3 | `hkN : k ≤ N` | SOURCE | l.889 |
| – | `∃ C > 0` (conclusion) | – | l.889 "C = C(N,k) > 0" |
| 4 | `∀ d, 1 ≤ d` (after C) | SOURCE (+ R11/R14 order) | l.873 "d ≥ 1" |
| 5 | `∀ δ, 0 < δ, δ ≤ 1` | SOURCE | l.891 "0 < δ ≤ 1" |
| – | `∃ Z, δ-separated ∧ λ_k ≤ Cδ^{2k−2}` (conclusion) | RULED R14 | existential form of inf_Z |

Counts: SOURCE 5, STANDING 0, TYPING 0, RULED 0 (the conclusion form is ruled by R14), **EXCESS 0**.

- **Order of C and d.** C = C(N,k) carries no d. The printed proof's C = π^{k−1}/(k−1)! · ∑_{j<N} j^{2k−2} (l.937–940) does not depend on d. Choosing C before d is therefore faithful, and it is stronger than choosing C per d.
- **Strength of the existential form.** Probe P5 derives the printed form `sInf {λ_k(Z) : Z δ-separated} ≤ Cδ^{2k−2}` from the anchor, using boundedness below by `gramEig_spec`. So the existential form is at least as strong as the printed statement. Conversely, the printed form gives the existential form with C replaced by 2C, so the two are equivalent up to constants.
- **Natural subtraction.** `2*k − 2` and `k − 1` are safe under `2 ≤ k`.

### 2.3 `effExceptionalSet_gaussWin_cover_volume` (Thm 4.3 = Theorem C)

| # | Binder | Bin | Citation |
|---|---|---|---|
| 1 | `{m : ℕ}`, `hm : 2 ≤ m` | SOURCE | l.945 / l.191 "Let m ≥ 2" |
| – | `∃ ε₀ > 0` (before d) | – | l.945 "ε₀ = ε₀(m)"; l.191 same |
| 2 | `∀ d, 1 ≤ d` | SOURCE (+ R11/R15 order) | l.191 "Fix d ≥ 1" |
| – | `∃ C > 0` (after d) | – | "C = C(d,m)" |
| 3 | `∀ V : Submodule ℂ (L2 d)` | SOURCE | l.945 "V ⊂ L²(ℝ^d) a subspace" |
| 4 | `FiniteDimensional ℂ V` | SOURCE (+ R9) | "of dimension at most m" |
| 5 | `finrank ℂ V ≤ m` | SOURCE (+ R9) | same |
| 6 | `∀ ε, 0 < ε, ε ≤ ε₀` | SOURCE | l.946 "0 < ε ≤ ε₀" |

Counts: SOURCE 6, STANDING 0, TYPING 0, RULED 0, **EXCESS 0**. §4's standing ‖f‖ = 1 (l.812) concerns a general window and is not needed here, because the window is the fixed g_d.

Conclusion:
- Covering: ∃ s with `s.card ≤ m` and `E_ε ⊆ ⋃ closedBall x ((ε/ε₀)^(1/m))`. This is "at most m balls of radius (ε/ε₀)^{1/m}", with closed balls by §1.3.
- Volume: `volume E_ε ≤ ofReal (C * ε^((2:ℝ)*↑d/↑m))`. The exponent elaborates in ℝ, so there is no ℕ division.
- The constants match the printed ε₀ = (2(m+1)²Θ_m(1))^{−1/2}, which is d-free, and C = mω_{2d}ε₀^{−2d/m}, which depends on (d, m).
- The volume measure on `Phase d` is `measureSpaceOfInnerProductSpace` (P4), which is Lebesgue measure on ℝ^{2d}. This is frozen and was used by `Thm410`.
- Theorem C (l.190–196) has the same text, so recording it as an alias of Theorem 4.3 is correct.
- Consumption: probe P3(1) composes the anchor of §2.1 at N = k = m+1 with the frozen Lemma 2.2 (`gramEig_le_sum_infDist_sq`). The result is exactly the printed chain ((m+1)Θ_m(1))⁻¹δ^{2m} ≤ λ_{m+1} ≤ ∑ dist². It type-checks.

### 2.4 `exists_le_volume_effExceptionalSet_gaussWin` (sharpness for d = 1)

| # | Binder | Bin | Citation |
|---|---|---|---|
| 1 | `{m : ℕ}`, `hm : 2 ≤ m` | SOURCE | Thm 4.3 l.945 "Let m ≥ 2" |
| – | `∃ V`, `FiniteDimensional`, `finrank = m`; `∃ c > 0, ∃ ε₁ > 0, ∀ ε ∈ (0, ε₁]`, `ofReal(cε^{2/m}) ≤ |E_ε(g_1,V)|` | RULED R15(b) | l.949, Rem 4.4 l.960–969, l.198 |

Counts: SOURCE 1, **EXCESS 0**.

Reading: the source says "for d = 1, the exponent 2/m is sharp". This means no α > 2/m can replace 2/m in the bound |E_ε(g_1,V)| ≤ Cε^{2/m} that holds uniformly over V of dimension at most m.
- Probe P3(3) proves this literal claim sorry-free from the anchor alone: no (ε₀, C, α > 2/m) can satisfy the uniform bound. So the anchor is strong enough.
- It is stronger than bare sharpness (one V works for all small ε), and that stronger form is exactly what Remark 4.4 proves: V_m = span{h_0..h_{m−1}}, with |E_ε| = t_ε ≥ (m!)^{1/m}ε^{2/m} on (0,1).
- The anchor is not trivially true. E(g_1,V) is finite (Theorem A) and E_ε is compact and decreases to it, so |E_ε| → 0 for every V. Any witness needs the genuine ε^{2/m} rate.
- Requiring `finrank = m` is right. V_m has dimension exactly m and belongs to the class of Thm 4.3; requiring ≤ m would also be sound but carries less information. The `FiniteDimensional` conjunct is implied by finrank = m ≥ 2. It is redundant but harmless.

### 2.5 `exceptionalSet_gaborSpan_gaussWin` (Prop 5.5)

| # | Binder | Bin | Citation |
|---|---|---|---|
| 1 | `{d : ℕ}` | TYPING | §5 l.1179 |
| 2 | `hd : 1 ≤ d` | STANDING (+ R2) | §5 standing assumptions, l.1179 "d ≥ 1"; also true at d = 0 |
| 3 | `Λ : Finset (Phase d)` | SOURCE, generalized by RULED R17 | l.1393 "distinct λ_1..λ_m ∈ ℝ^{2d}" |

Counts: SOURCE 1, STANDING 1, TYPING 1, RULED 0 (the generalization in row 3 is R17), **EXCESS 0**.

The §5 standing assumptions (l.1179–1195) are each either discharged or dropped:
- ‖f‖ = 1 holds for g_d (proved in P2).
- m ≥ 2 is dropped by R17. Λ = ∅ gives V = 0 and E = ∅, which is true. A singleton gives E = {λ} and M_λ positive definite, which is true by the same argument.
- dim V = m follows from linear independence.
- E ≠ ∅ follows when Λ ≠ ∅.

Conclusion:
- E(g_d, span G(g_d,Λ)) = Λ.
- For every w ∈ Λ, the map is differentiable at 0 and `(nondegMatrix g_d V w).PosDef`. Mathlib's `Matrix.PosDef` for real matrices means symmetric with ∑ x_i M_ij x_j > 0 for every nonzero finitely supported x, which is the standard notion.
- Consumption: probe P3(4) derives ∀ z₀ ∈ E(g_d,V), M_{z₀} positive definite, which is the form Theorem D(3) and Cor 5.4 need in Phase 4.

---

## 3. Findings

**F1 (MEDIUM): wording of R16 about differentiability. No current Lean text is affected.**
R16 says that where the map is not differentiable fderiv is 0, "so a theorem that uses M_{z₀} states differentiability explicitly". Prop 5.5 meets this by stating differentiability as a conclusion. In Phase 4, though, Theorem D (2)/(3), Prop 5.3 and Cor 5.4 have the source hypotheses f ∈ H¹ and |x|f ∈ L², and these already imply Fréchet differentiability (§5.2, l.1322–1343). As worded, R16 could later be cited to put `DifferentiableAt` as an extra hypothesis, which would be EXCESS under the five-bin test. It could also be cited to replace the source hypotheses by differentiability, which changes the theorem.
*Fix:* reword R16's last sentence as: "Differentiability of z ↦ π(z₀+z)f at 0 is never an added hypothesis. It is either a conclusion (as in Prop 5.5) or proved from the source hypotheses f ∈ H¹, |x|f ∈ L². Replacing those hypotheses by differentiability needs its own ruling together with a frozen theorem that f ∈ H¹ ∧ |x|f ∈ L² ⇒ the map is differentiable at 0."

**F2 (LOW): `thetaGauss` takes values outside the source domain at δ ≤ 0.**
Lean gives Θ_k(0) = 1, from division by zero, whereas the true limit is +∞ for k ≥ 1. It also gives Θ_k(−δ) = Θ_k(δ). Both are proved in P2. R13 says Θ is "defined for every real δ (the theorems assume δ > 0)" but does not name these values. No draft anchor uses them: every use is under `0 < δ` or at the literal `1`.
*Fix:* amend R13, or the docstring, to say: "Values at δ ≤ 0 are not source values (Lean gives Θ_k(0) = 1 and Θ_k(−δ) = Θ_k(δ)). Every anchor that applies `thetaGauss` to a variable must carry 0 < δ." Alternatively, restrict the carrier to positive δ.

**F3 (LOW): the normalization ‖g_d‖ = 1 (l.876, and claimed in the `gaussWin` docstring) is not stated as a theorem.**
R13 calls it "a fact to prove". It is needed whenever a result with the standing assumption ‖f‖ = 1 is applied to g_d, for example Theorem D in Phase 4 or the frozen Prop 4.1 and Theorem 4.10. It is also the cheapest check on the constant 2^{d/4}.
*Fix:* land a proved, sorry-free companion `norm_gaussWin : ‖gaussWin d‖ = 1` with the definition, like `decayRadius_lt_top` in Phase 2. A working proof, about 25 lines and valid for all d, is in `/tmp/audit3/scratch/P2.lean`.

**F4 (LOW): source claims dropped without mention in R13–R18.**
None of these is frozen, and none is listed as deferred or as a proof step:
- (i) Rem 4.4, l.969: "If V is spanned by m distinct Gaussian shifts, then |E_ε(g_d,V)| is of order ε^{2d} by Prop 5.5".
- (ii) l.1404: Prop 5.3 and Cor 5.4 apply to Gaussian-shift subspaces, d_H = O(ε), |E_ε| ~ ω_{2d}ε^{2d}∑(det M_{λ_j})^{−1/2}, and for V_m, M_0 = 0 and E_ε is a disk of radius ≍ ε^{1/m}.
- (iii) Intro l.234, which says the same as (ii).
- (iv) The cited fact at l.876 and l.1397, "every finite Gabor system generated by g_d is linearly independent [HRT96]", which the printed proof of Prop 5.5 uses.

*Fix:* extend R18's scope list. List (i)–(iii) explicitly as Phase 4 consequences, or as not formalized. List (iv) as a proof step that must be proved, not assumed. Because R17 generalizes Prop 5.5 to all finite Λ, (iv) follows from the first conjunct by induction on Λ, so it needs no separate anchor. The proof steps Θ_0 = 1 and Θ_k(δ) ≤ δ^{−2k}Θ_k(1) (l.882) could be listed as well.

**F5 (INFO): coordinates for `nondegMatrix`.**
The matrix is indexed by `Fin d ⊕ Fin d`, and det and PosDef do not depend on that choice. Phase 4's ellipsoid {y : yᵗMy ≤ 1} and det M_{z₀} will need a map y : Phase d ↦ (Fin d ⊕ Fin d → ℝ).
*Suggestion:* fix that map in R16 now, as `Sum.elim (ofLp y).1 (ofLp y).2`, consistent with the e_i in the body, so the project has only one coordinate convention.

**F6 (INFO): behaviour of `nondegMatrix` outside the source domain.**
For V that is not closed, the projection is onto (closure V)^⊥. Off E(f,V), the Lean M (the literal Theorem D formula) differs from the §5.2 M built from the v_j. Neither case occurs in the source or in any anchor.

**F7 (INFO): the `DifferentiableAt` conjunct of Prop 5.5 is implied by its `PosDef` conjunct for d ≥ 1.**
The proof (P2): if the map were not differentiable, M = 0, and 0 is not positive definite on a nonempty index set. The conjunct is redundant but harmless, and it keeps R16's contract visible.

**F8 (INFO): the sharpness anchor is stronger than bare sharpness.**
It gives one V for all small ε, as Remark 4.4 proves. P3(3) shows that it implies the literal "no better exponent" claim. The `FiniteDimensional` conjunct is redundant given finrank = m ≥ 2.

**F9 (INFO): Prop 4.2(b) and (a) together give the "exponent is optimal" reading of R14.**
P3(2) composes them: c(k)δ^{2k−2} ≤ λ_k(Z) ≤ Cδ^{2k−2} for the witness Z.

**F10 (INFO): `hd : 1 ≤ d` is not needed for truth in Prop 4.2(a) or Prop 5.5.**
Both statements hold at d = 0. Keeping the hypothesis follows the R2 convention.

**F11 (INFO): R17 is a harmless strengthening.**
I checked the cases m ≤ 1 by hand. Λ = ∅ gives V = 0 and E = ∅. A singleton gives L_z g_d = 2π((a+ib)·x)g_d ∉ span{g_d} for z ≠ 0.

**F12 (INFO): Prop 5.2 in Phase 4 will need a packing statement, not the covering anchor.**
The proof of Prop 5.2 (l.1305) uses "by the proof of Thm 4.3, every δ-separated subset of E_ε has at most m points". The frozen Thm 4.3 anchor gives a covering, not this packing bound. Phase 4 can obtain it from the anchor of §2.1 together with Lemma 2.2; P3(1) shows the chain type-checks.
*Suggestion:* put that packing lemma in a non-frozen provider so it can be reused.

**F13 (INFO, proof route only, outside this audit).**
The planned route for Prop 4.2(a) promises "no … Hölder". The bound ‖u_i‖² ≤ Θ_{N−1}(δ) for a product of N−1 linear factors is where the printed proof uses Hölder (l.925–928). The route ruling should check how the product is controlled.

---

## 4. Probes run

All probes were compiled with `cd /home/user/HRTLean && export PATH=$HOME/.elan/bin:$PATH && lake env lean /tmp/audit3/scratch/<file>.lean`. Each file is the draft, without its final `end HRT`, followed by the probes. Nothing under `/home/user/HRTLean` was created or changed; `git status` shows only the two expected untracked files. The probe files are kept under `/tmp/audit3/scratch/` for reproduction.

| File | Probe | Result |
|---|---|---|
| `Draft.lean` | the draft copied verbatim | compiles; exactly 5 `declaration uses 'sorry'` warnings (the 5 theorems) |
| `P1.lean` | `#check @…` of all 5 theorems with `pp.numericTypes`/`pp.coercions`; `#print thetaGauss`, `#print nondegMatrix`; `#print axioms` of the 3 definitions | casts are in ℝ (`(↑↑k + (1:ℝ))`, `(2:ℝ) * ↑d / ↑m`, `(1:ℝ)/↑m`); no phantom section binder `{d}` in theorems that bind d themselves; definitions use only `propext, Classical.choice, Quot.sound` |
| `P2.lean` | Θ_0 = 1, Θ_1, Θ_2 closed forms; Θ_k(0) = 1; Θ_k(−δ) = Θ_k(δ); a.e. formula for `gaussWin`; **‖gaussWin d‖ = 1 for every d**; `nondegMatrix = 0` when not differentiable; `¬ (0 : Matrix …).PosDef` for d ≥ 1; PosDef(M) ⇒ DifferentiableAt; `nondegMatrix` is symmetric; a 1-separated 2-point configuration exists in `Phase 1` (non-vacuity of the hypotheses of §2.1 and §2.2); index check at `Fin.last N` | all compile, sorry-free apart from the draft's own `sorry`s |
| `P3.lean` | (1) Prop 4.2(a) + frozen Lemma 2.2 ⇒ the packing chain of Thm 4.3; (2) composition of (a) and (b); (3) sharpness anchor ⇒ no α > 2/m works uniformly (full proof); (4) Prop 5.5 ⇒ ∀ z₀ ∈ E, M_{z₀} ≻ 0; (5) finrank(gaborSpan) ≤ #Λ | all compile |
| `P4.lean` | `#synth MeasureSpace (Phase 1)`; `#synth Vᗮ.HasOrthogonalProjection` | `measureSpaceOfInnerProductSpace` (Lebesgue); `Submodule.instHasOrthogonalProjectionOrthogonal`. One `exact?` timed out (irrelevant exploration, not used) |
| `P5.lean` | existential form (R14 b) ⇒ printed `sInf` bound (eq:gauss-order) | compiles |

## 5. Memory

Memory was not consulted. Nothing in this report comes from memory.

OVERALL: PASS

## Resolutions (orchestrator, after the review, before the draft went to the author)

- F1: R16's last sentence now says differentiability is never an added hypothesis; it is a
  conclusion (Prop 5.5) or is proved from f ∈ H¹, |x|f ∈ L², and replacing those hypotheses
  needs its own ruling.
- F2: R13 and the `thetaGauss` docstring state the values off the paper's domain (Θ_k(0) = 1,
  Θ_k(−δ) = Θ_k(δ)) and that every use on a variable assumes δ > 0.
- F3: the draft now contains `norm_gaussWin : ‖gaussWin d‖ = 1`, proved without `sorry`
  (adapted from the probe in this review), and the anchor table lists it.
- F4: R18 lists the claims left to Phase 4 (l.969, l.1404–1406, l.234) and says the
  linear independence of finite Gabor systems of g_d will be proved, not assumed.
- F5: R16 names the coordinate vectors: `Sum.inl j` ↦ (e_j, 0), `Sum.inr j` ↦ (0, e_j).
- F6 to F13: INFO, no change (F12 and F13 are notes for Phase 4 and the route ruling).
- The draft still elaborates with exactly five `sorry` warnings, one per unproved theorem.
