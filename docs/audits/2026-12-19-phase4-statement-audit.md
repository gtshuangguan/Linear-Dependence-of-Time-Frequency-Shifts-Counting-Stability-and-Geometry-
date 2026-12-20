# Independent statement audit: Phase 4 draft (§5, Theorem D)

- Draft: `/home/user/HRTLean/docs/approvals/2026-12-19-Phase4Draft.lean.txt` (4 definitions, 9 theorems with `sorry`), sha256 `3e5d76ca…abc12a`.
- Proposal and rulings: `/home/user/HRTLean/docs/approvals/2026-12-19-phase4-proposal.md` (R19 to R29), sha256 `4fbb77e9…8a4003`. Earlier rulings: `docs/DEVIATIONS.md` (R1–R18, D-1..D-16, S-1..S-3, I-1).
- Pinned source: `/home/user/HRTLean/source/arxiv_version.tex`, sha256 `365cb4a30e5d1f7148eb60503bce438b2a5b906d9ad3297bbef05c856be2dc18`. This matches the pinned `365cb4a3…dc18`.
- Toolchain: `leanprover/lean4:v4.37.1`. The Mathlib is the one in the project's `.lake`.
- Method: `/tmp/sk/lean-statement-audit/SKILL.md`, applied to a draft that has not been frozen. There is no manifest entry yet, so the manifest pinning steps were skipped. The checks run were: the five-bin binder test, definition body and carrier, the quantifier order of the constants, non-vacuity, consumption and composition.
- Reviewer: independent. I did not write the draft. Frozen Phase 1–3 definitions were read but not re-audited.

## Verdict summary

| Declaration | Paper | Verdict |
|---|---|---|
| `memH1` | H¹(ℝ^d), l.204 | PASS WITH FINDINGS (F2) |
| `ellipsoid` | K_M, l.1359, l.222 | PASS (P4c) |
| `LojasiewiczGradientInequality` | the cited inequality, l.1234 | CONTENT PASS (exact, true, usable). It is not a source definition: classify it as an R24 external input (F1) |
| `hermiteSpan` | V_m, l.961, l.1405 | PASS WITH FINDINGS (F2) |
| `hausdorffEDist_effExceptionalSet_le` | Thm 5.1, l.1200–1205; Thm D (1), l.212–214 | PASS (FROZEN_UNPROVED, permanently open under R24; F8) |
| `hausdorffEDist_effExceptionalSet_le_of_lojasiewicz` | Thm 5.1 given Łojasiewicz | PASS (relative status: `hL` is RULED R24; F1) |
| `hausdorffEDist_effExceptionalSet_gaussWin_le` | Prop 5.2 rate, l.1296–1300 | PASS (FROZEN_UNPROVED, permanently open; F8) |
| `hausdorffEDist_effExceptionalSet_gaussWin_le_of_lojasiewicz` | Prop 5.2 rate given Łojasiewicz | PASS (relative status; F1) |
| `exists_le_hausdorffEDist_effExceptionalSet_gaussWin` | Prop 5.2 "1/m is sharp", l.1301; Thm D (1), l.214–216 | PASS (P5a; F5, F9) |
| `tendsto_hausdorffEDist_ellipsoid` | Prop 5.3, l.1356–1362; Thm D (2), l.218–222 | PASS (F11) |
| `volume_effExceptionalSet_isEquivalent` | Cor 5.4, l.1379–1384; Thm D (3), l.224–228 | PASS |
| `hausdorffEDist_volume_effExceptionalSet_gaborSpan_gaussWin` | l.234, l.969, l.1404 | PASS (P5c; F5, F10) |
| `nondegMatrix_hermiteSpan_eq_zero` | l.1405 | PASS WITH FINDINGS (F3) |

```text
DECLARATION_FIDELITY: PASS   (conditional on F1 and F2 being resolved by ruling text and companions;
                              no statement change is required)
DRAFT_ALLOWLIST: PASS        (exactly 9 `sorry`, one per theorem; the 4 definitions are sorry-free,
                              axioms [propext, Classical.choice, Quot.sound])
PROOF_STATUS: FROZEN_UNPROVED (all nine). Two of them (Thm 5.1, Prop 5.2 rate) stay so unless
                              Łojasiewicz is formalized.
```

There are no BLOCKER or HIGH findings and no EXCESS binders. The two MEDIUM findings concern how two definitions and one proposition are classified and evidenced. Neither requires a change to any theorem statement.

Rulings:
- **R19 (H¹, |x|f ∈ L²): faithful.** The inclusion memH1 ⊆ weak H¹ is now proved (P3a). The reverse inclusion should be named in R19 as an accepted unformalized fact, or proved (F2).
- **R20 (Hausdorff distance): faithful.** It should also cover the lower bounds (F5).
- **R21 (sufficiently small neighbourhoods): faithful.** It holds for every neighbourhood, including non-open and non-measurable ones (F11).
- **R22 (∼, ω_{2d}, sums): faithful.** P4b gives ω_{2d} = π^d/d!; P6a shows that the equivalence asserts finite volume; P5c shows the sum over Λ is the finsum over E.
- **R23 (ellipsoid coordinates): faithful.** P4c proves `y ∈ ellipsoid M_{z₀} ↔ ‖P_{V⊥} D y‖² ≤ 1`, so the coordinates agree with R16.
- **R24 (Łojasiewicz): content faithful.** The proposition is exactly the classical theorem restricted to globally analytic φ, which is a weaker claim, and it is true. Its classification must be fixed (F1).
- **R25 (Theorem D): faithful** (P5b).
- **R26 (sharpness): faithful.** The anchor implies the literal claim that no exponent larger than 1/m works (P5a).
- **R27 (Gaussian-shift spans): faithful.** The two-sided reading is true and stronger than l.1404 (F10).
- **R28 (V_m, M_0 = 0): faithful.** `hermiteSpan m` equals the Phase 3 `Gauss.polyV m` and has dimension m (P5d). See F2, F3 and F4.
- **R29 (standing assumptions): faithful.** Every hypothesis is SOURCE or STANDING.

---

## 1. Definitions

### 1.1 `memH1` (l.204: L² functions with first-order weak derivatives in L²)

```text
BODY_MATCH: OK under R19   MemSobolev 1 2 (Lp.toTemperedDistribution f): ∃ g ∈ L², 𝓕⁻¹((1+|ξ|²)^{1/2} 𝓕 f) = g.
                        `Lp.toTemperedDistribution` is the integral pairing φ ↦ ∫ φ f, which is injective
                        (`ker_toTemperedDistributionCLM_eq_bot`). Mathlib's 𝓕 uses e^{-2πi⟨x,ξ⟩}, so 𝓕(∂_j f) = 2πiξ_j f̂.
                        Since 1+|ξ|² ≤ 1+4π²|ξ|² ≤ 4π²(1+|ξ|²), this is the same space as the weak H¹: the factor 2π is harmless.
                        Proved (P3a): memH1 f ⇒ every distributional derivative ∂_v f (Mathlib: (∂_v u)(φ) = u(−∂_vφ)) is an L² function.
                        So the Lean hypothesis is at least as strong as the paper's. The reverse inclusion is not formalized (F2).
PUBLIC_CARRIER: OK      Every f : L2 d; no branch or fallback. The predicate is non-trivial: Schwartz classes satisfy it (P3b), and
                        1_[0,1] in d = 1 does not (ξ f̂ ∉ L²).
WELL_DEFINEDNESS: N/A_LITERAL
CHARACTERIZATION: N/A_LITERAL (see F2)
CHOICE_INDEPENDENCE: N/A
DEFINITION_VERDICT: PASS (with F2)
```

### 1.2 `ellipsoid` (K_M = {y : yᵗMy ≤ 1}, l.1359)

```text
BODY_MATCH: OK          c(y)ᵗ M c(y) ≤ 1, where c(y) = Sum.elim (ofLp y).1 (ofLp y).2 : Fin d ⊕ Fin d → ℝ.
                        P4c proves, for M = nondegMatrix f V z₀, y ∈ K_M ↔ ‖P_{V⊥}(fderiv (z ↦ π(z₀+z)f) 0 y)‖² ≤ 1.
                        So the R23 coordinates are exactly the R16 coordinates, and K_M is the paper's
                        {y : ⟨My,y⟩ ≤ 1} for M_{ij} = Re⟨v_i,v_j⟩. c is a linear isometry Phase d → ℝ^{2d}, so |K_M| = ω_{2d}(det M)^{-1/2}.
PUBLIC_CARRIER: OK      Every real matrix M; the literal formula; no fallback.
WELL_DEFINEDNESS: N/A_LITERAL
CHARACTERIZATION: N/A_LITERAL
CHOICE_INDEPENDENCE: N/A
DEFINITION_VERDICT: PASS
```

### 1.3 `LojasiewiczGradientInequality` (cited at l.1234; [Loj63, Loj84, Kur98])

This is not a definition from the paper. It is a theorem-shaped `def : Prop` that stands for a cited external theorem. As a *source definition anchor* it would fail the skill's definition rule ("a theorem-shaped predicate … fails"). It is acceptable only as the trust boundary that R24 approves (F1). The content was audited as follows.

- **Truth.** The proposition says: for every n, every φ : ℝⁿ → ℝ analytic at every point, and every zero x₀ of φ, there are c > 0 and θ ∈ (0,1) with c|φ(x)|^θ ≤ ‖Dφ(x)‖ for all x in a neighbourhood of x₀. This is Łojasiewicz's gradient inequality, restricted to functions that are analytic on all of ℝⁿ. It is therefore implied by the classical local theorem, which assumes analyticity only near x₀ (θ ∈ [1/2,1) there, and on {|φ| ≤ 1} a larger θ is weaker, so θ ∈ (0,1) is equivalent). The proposition is true, so the `_of_lojasiewicz` anchors are not vacuous.
- **rpow at φ(x) = 0.** `|0| ^ θ = 0` for θ > 0 (P2c), so zeros of φ near x₀ impose nothing, as in the classical statement.
- **Filter.** `∀ᶠ x in 𝓝 x₀` means "on some neighbourhood of x₀", which is what l.1234 says.
- **‖fderiv‖ against |∇φ|.** On `EuclideanSpace` the operator norm of Dφ(x) is the Euclidean norm of the gradient (Riesz). φ is analytic, hence differentiable, so `fderiv` is the true derivative and never the junk value 0. P2b checks the shape on φ = x₀², where Dφ is computed and θ = 1/2, c = 1 work.
- **n = 0.** ℝ⁰ is one point, φ x₀ = 0 forces φ ≡ 0, and the claim holds trivially.
- **Strong enough.** The printed proof (l.1234–1237) uses only this: at every zero z₀ of h there is a neighbourhood on which |∇h| ≥ c h^θ. From that it gets ∇h ≠ 0 on {h ≤ η₀} \ {h = 0}, by compactness of the zero set. Prop 5.2 (l.1305) uses the same thing for z ↦ dist(π(z)g_d,V)². Both functions are analytic on all of ℝ^{2d}. P2a proves sorry-free that the proposition transfers to an arbitrary analytic φ : `Phase d` → ℝ (through `stdOrthonormalBasis` and a norm bound for the derivative of the composite). There is no hidden extra need.

```text
BODY_MATCH: OK (as a statement of the cited theorem; implied by the classical one)
PUBLIC_CARRIER: N/A (a closed proposition)
DEFINITION_VERDICT: N/A as a source definition. It is an external-input proposition under R24 (F1)
```

### 1.4 `hermiteSpan` (V_m = span{h_0,…,h_{m−1}}, l.961, l.1405)

```text
BODY_MATCH: OK under R28   span ℂ {v ∈ L²(ℝ) : ∃ k < m, v =ᵐ x ↦ x^k g_1(x)}. For each k there is exactly one such class,
                        because x^k g_1 ∈ L². P5d proves hermiteSpan m = Gauss.polyV m (the sealed Phase 3 V_m of PR-17), so
                        finrank = m (via `Gauss.finrank_polyV`). It equals span{h_k : k < m} because h_k = p_k·g_1 with
                        deg p_k = k exactly. That equality is not formalized (F2).
PUBLIC_CARRIER: OK      Every m; hermiteSpan 0 = ⊥. No fallback.
WELL_DEFINEDNESS: N/A_LITERAL
CHARACTERIZATION: N/A_LITERAL (see F2)
CHOICE_INDEPENDENCE: N/A
DEFINITION_VERDICT: PASS (with F2)
```

---

## 2. Theorems: five-bin binder tables

Bins: SOURCE / STANDING / TYPING / RULED / EXCESS. "Standing" means the §5 assumptions of l.1179–1187: d ≥ 1, f ∈ L², ‖f‖ = 1, m ≥ 2, dim V = m, and E ≠ ∅. Existentials in the conclusion are listed for the quantifier-order check only.

### 2.1 `hausdorffEDist_effExceptionalSet_le` (Thm 5.1) and 2.2 `…_of_lojasiewicz`

| # | Binder | Bin | Citation |
|---|---|---|---|
| 0 | `hL : LojasiewiczGradientInequality` (2.2 only) | RULED R24 | l.1234; author's card choice |
| 1 | `{d}` | TYPING | l.1179 |
| 2 | `hd : 1 ≤ d` | STANDING (+R2) | l.1179 |
| 3 | `{m}` | TYPING | l.1179 |
| 4 | `hm : 2 ≤ m` | STANDING | l.1179 |
| 5 | `{r κ}` | SOURCE | l.1202 "κ and r satisfy (eq:radius)" |
| 6 | `hr : 0 < r` | SOURCE | l.397 "choose r > 0" |
| 7 | `hκ0 : 0 < κ` | SOURCE | l.397 "0 < κ < 1" |
| 8 | `hκ1 : κ < 1` | SOURCE | l.397 |
| – | `∃ C > 0` (before f, V) | – | l.1202 C = C(d,m,r,κ); l.212, l.230 (independent of V) |
| 9 | `∀ f : L2 d` | STANDING | l.1179 |
| 10 | `‖f‖ = 1` | STANDING | l.1179 |
| 11 | `∀ w, ‖w‖ ≤ r → κ ≤ ‖stft f f w‖` | SOURCE | (eq:radius) l.398–399 |
| 12 | `∀ V` | STANDING | l.1179 |
| 13 | `finrank ℂ V = m` | STANDING (+R4) | l.1179 |
| 14 | `(exceptionalSet f V).Nonempty` | STANDING | l.1187; l.210 |
| – | `∃ ε₀ > 0` (after f, V) | – | l.1202 ε₀ = ε₀(f,V) |
| 15 | `∀ ε, 0 < ε → ε < ε₀` | SOURCE | l.1203 |

Counts for 2.1: SOURCE 6, STANDING 7, TYPING 2, RULED 0, **EXCESS 0**. Counts for 2.2: the same plus RULED 1 (`hL`).

- Conclusion: `hausdorffEDist E E_ε ≤ ofReal (C * ε ^ ((1:ℝ)/↑m^2))`. The exponent is computed in ℝ (P1). E ⊆ E_ε, so this is sup_{z∈E_ε} dist(z,E), as l.1196 says (P4a).
- P1 checks the R24 seal path. With `hL`, the conditional anchor has exactly the type of the open anchor.
- P5b checks the R25 claim. At κ = 1/2, Thm 5.1 gives Theorem D (1) with C = C(d,m,r).
- Truth: I checked the printed proof given the proposition. Its constants are free (C, ε₁ may shrink), so the conclusion does not depend on the arithmetic factor "β ≥ 4Nε²".

### 2.3 `hausdorffEDist_effExceptionalSet_gaussWin_le` (Prop 5.2 rate) and 2.4 `…_of_lojasiewicz`

| # | Binder | Bin | Citation |
|---|---|---|---|
| 0 | `hL` (2.4 only) | RULED R24 | l.1305 "the Łojasiewicz argument … applies" |
| 1 | `{d}` | TYPING | l.1179 |
| 2 | `hd : 1 ≤ d` | STANDING (+R2) | l.1179 |
| 3 | `{m}` | TYPING | l.1179 |
| 4 | `hm : 2 ≤ m` | STANDING | l.1179 |
| – | `∃ C > 0` (before V) | – | l.1297 C = C(d,m) |
| 5 | `∀ V` | SOURCE | l.1297 |
| 6 | `finrank ℂ V = m` | SOURCE (+R4) | l.1297 "of dimension m" |
| 7 | `(exceptionalSet (gaussWin d) V).Nonempty` | SOURCE | l.1297 |
| – | `∃ ε₀ > 0` (after V) | – | l.1297 ε₀ = ε₀(V) |
| 8 | `∀ ε, 0 < ε → ε < ε₀` | SOURCE | l.1299 |

Counts for 2.3: SOURCE 4, STANDING 2, TYPING 2, RULED 0, **EXCESS 0**. Counts for 2.4: the same plus RULED 1. ‖g_d‖ = 1 is the sealed `norm_gaussWin`, so it is correctly absent.

### 2.5 `exists_le_hausdorffEDist_effExceptionalSet_gaussWin` (sharpness)

| # | Binder | Bin | Citation |
|---|---|---|---|
| 1 | `{d}` | TYPING | l.215 |
| 2 | `hd : 1 ≤ d` | SOURCE | l.215 "in every dimension d ≥ 1" |
| 3 | `{m}` | TYPING | l.210 |
| 4 | `hm : 2 ≤ m` | SOURCE | l.210 "Fix … m ≥ 2" |
| – | `∃ V, FiniteDimensional ∧ finrank = m ∧ E ≠ ∅ ∧ ∃ c > 0, ∃ ε₁ > 0, ∀ ε ∈ (0,ε₁), ofReal(cε^{1/m}) ≤ d_H` | RULED R26 | l.215–216, l.1301, l.1305 |

Counts: SOURCE 2, TYPING 2, **EXCESS 0**.

- P5a proves, sorry-free from this anchor alone, the literal claim: no (α > 1/m, C) bounds d_H by Cε^α for every m-dimensional V with E ≠ ∅, even with ε₀ depending on V.
- Non-triviality. A lower bound ofReal(·) ≤ d_H would hold trivially if d_H = ∞. That cannot happen here, because for ε < 1 the set E_ε is compact (l.1186–1187) and the anchor quantifies over all small ε. It cannot hold for Gaussian-shift spans either, where d_H ≍ ε. Any witness must be degenerate, like V_m.
- Truth (l.1305). V_m = span{h_{(k,0,…,0)}} has E = {0} and dist² = R_m(|ζ_1|²) on the (a_1,b_1)-plane, so E_ε contains points at distance ≍ ε^{1/m}.

### 2.6 `tendsto_hausdorffEDist_ellipsoid` (Prop 5.3)

| # | Binder | Bin | Citation |
|---|---|---|---|
| 1 | `{d}` | TYPING | l.1179 |
| 2 | `hd : 1 ≤ d` | STANDING (+R2) | l.1179 |
| 3 | `f : L2 d` | STANDING | l.1179 |
| 4 | `hf : ‖f‖ = 1` | STANDING | l.1179 |
| 5 | `hH1 : memH1 f` | SOURCE (+R19) | l.1357 |
| 6 | `hx : MemLp (‖x‖ f) 2` | SOURCE (+R19) | l.1357 |
| 7 | `{m}` | TYPING | l.1179 |
| 8 | `hm : 2 ≤ m` | STANDING | l.1179 |
| 9 | `V` | STANDING | l.1179 |
| 10 | `hV : finrank = m` | STANDING (+R4) | l.1179 |
| 11 | `z₀` | SOURCE | l.1357 "let z₀ ∈ E" |
| 12 | `hz₀ : z₀ ∈ E` | SOURCE | l.1357 |
| 13 | `hM : (nondegMatrix f V z₀).PosDef` | SOURCE (+R16) | l.1357; M = M_{z₀} by l.1350–1355 |
| – | `∃ ρ > 0, ∀ U ∈ 𝓝 0, U ⊆ ball 0 ρ → …` | RULED R21 | l.1358 "every sufficiently small neighborhood" |

Counts: SOURCE 5, STANDING 6, TYPING 2, RULED 0, **EXCESS 0**. E ≠ ∅ follows from `hz₀`.

- Conclusions: the image of E_ε ∩ (z₀+U) under z ↦ ε⁻¹(z − z₀) converges to K_M in `hausdorffEDist` along 𝓝[>]0. Also `(volume (E_ε ∩ (z₀+U))).toReal ~ ω_{2d}·det^{−1/2}·ε^{2d}`, with ω_{2d} = π^d/d! (P4b) and K_M as in P4c.
- Differentiability is not a binder. Under R16 it is proved from `hH1` and `hx` (l.1322–1343).

### 2.7 `volume_effExceptionalSet_isEquivalent` (Cor 5.4 = Theorem D (3))

| # | Binder | Bin | Citation |
|---|---|---|---|
| 1 | `{d}` | TYPING | l.1179 |
| 2 | `hd` | STANDING (+R2) | l.1179 |
| 3 | `f` | STANDING | l.1179 |
| 4 | `hf : ‖f‖ = 1` | STANDING | l.1179 |
| 5 | `hH1` | SOURCE (+R19) | l.1380 |
| 6 | `hx` | SOURCE (+R19) | l.1380 |
| 7 | `{m}` | TYPING | l.1179 |
| 8 | `hm` | STANDING | l.1179 |
| 9 | `V` | STANDING | l.1179 |
| 10 | `hV` | STANDING (+R4) | l.1179 |
| 11 | `hE : E.Nonempty` | STANDING | l.1187 |
| 12 | `hM : ∀ z₀ ∈ E, PosDef M_{z₀}` | SOURCE (+R16) | l.1380 |

Counts: SOURCE 3, STANDING 7, TYPING 2, **EXCESS 0**.

- The `finsum` over E is the true sum, because E is finite by the sealed Thm 3.5 (R22).
- If E = ∅, both sides vanish for small ε (E_ε is compact and decreases to ∅), so `hE` is harmless.

### 2.8 `hausdorffEDist_volume_effExceptionalSet_gaborSpan_gaussWin` (R27)

| # | Binder | Bin | Citation |
|---|---|---|---|
| 1 | `{d}` | TYPING | l.1179 |
| 2 | `hd` | STANDING (+R2) | l.1179 |
| 3 | `Λ : Finset (Phase d)` | SOURCE | l.1404, l.234 "spanned by m distinct Gaussian shifts" |
| 4 | `hΛ : 2 ≤ Λ.card` | STANDING (m ≥ 2, with #Λ = dim V by linear independence) | l.1179, R27 |

Counts: SOURCE 1, STANDING 2, TYPING 1, **EXCESS 0**.

- P5c composes the volume conjunct from the anchor of §2.7 and the sealed Prop 5.5 (`exceptionalSet_gaborSpan_gaussWin`, giving E = Λ and positive definiteness). The inputs that are not yet frozen facts are given as `sorry`: g_d ∈ H¹, |x|g_d ∈ L², and dim = #Λ. The rewrite `finsum_mem_coe_finset` turns the finsum over E into the Finset sum over Λ.
- Both conjuncts hold without Łojasiewicz. d_H → 0 follows from compactness, and the inner and outer ellipsoids of Prop 5.3 give cε ≤ d_H ≤ Cε.

### 2.9 `nondegMatrix_hermiteSpan_eq_zero` (l.1405)

| # | Binder | Bin | Citation |
|---|---|---|---|
| 1 | `{m}` | TYPING | l.1405 |
| 2 | `hm : 2 ≤ m` | SOURCE | l.1405 "with m ≥ 2" |

Counts: SOURCE 1, TYPING 1, **EXCESS 0**.

- Both conjuncts are true: g_1 = h_0 ∈ V_m, and D(a,b) = 2π(a+ib)x g_1 ∈ V_m.
- d = 1 is correct here: V_m is the one of Remark 4.4.
- See F3 on the junk reading of `nondegMatrix … = 0`.

---

## 3. Findings

**F1 (MEDIUM): `LojasiewiczGradientInequality` is a theorem-shaped `def : Prop` and must not be registered as a source definition anchor.**
Under the skill, a theorem-shaped predicate fails as a definition. In addition, the `hL` binder of the two `_of_lojasiewicz` anchors is EXCESS unless an approved trust boundary covers it. R24 supplies that boundary, but the proposal's anchor table lists the proposition as "definition (a proposition) | frozen", and R24 says "It is a definition". The content itself passes: it is the classical theorem restricted to globally analytic φ, it is true, and it is usable on `Phase d` (P2a).
*Fix:*
- In R24 and the manifest, classify it as an external-input proposition (trust boundary), not as a paper definition. Its audit line is "content = cited theorem, true; not a source definition".
- Give the `_of_lojasiewicz` anchors the skill's "approved relative status", with `hL` reported visibly.
- In the graph, make them separate nodes (for example `thm:global#loj`, `prop:gauss-hausdorff#loj`), not the proof of `thm:global`, `prop:gauss-hausdorff` or Theorem D (1). Those source nodes stay FROZEN_UNPROVED.
- Change "It is a definition, not an axiom" to "It is a proposition used only as a hypothesis, not an axiom".

**F2 (MEDIUM): `memH1` and `hermiteSpan` are reconstructions whose equivalence to the source object is not proved.**
The skill auto-fails "a reconstruction … whose equivalence to Φ is not already proved", unless the author accepts it, as was done for R16 (fderiv against partial derivatives).
- For memH1, the safe direction is now proved (P3a): memH1 f ⇒ every distributional first derivative is an L² function. The Lean hypothesis is therefore no weaker than the paper's, and the anchors are no stronger than the paper. Not proved: weak H¹ ⇒ memH1.
- For hermiteSpan, P5d proves `hermiteSpan m = Gauss.polyV m` and `finrank = m`. Not proved: span{x^k g_1} = span{h_k}.

*Fix:*
- Land the two proved companions in the same commit as the definitions. Proofs are in `/tmp/p4audit/P3tail.lean` and `/tmp/p4audit/P5tail.lean`.
  ```lean
  theorem memH1.exists_lineDeriv_eq {f : L2 d} (hf : memH1 f) (v : Rd d) :
      ∃ g : L2 d, ∂_{v} (Lp.toTemperedDistribution f) = Lp.toTemperedDistribution g
  theorem finrank_hermiteSpan (m : ℕ) : Module.finrank ℂ (hermiteSpan m) = m
  ```
- Have R19 and R28 name the two remaining facts explicitly as accepted unformalized standard facts: weak H¹ ⊆ H^{1,2} (Plancherel), and h_k = g_1·(polynomial of degree exactly k). Alternatively prove them, using `lineDeriv_eq_fourierMultiplierCLM` with `memSobolev_iff_exists_smulLeftCLM_fourier`, and Mathlib's `Polynomial.hermite`.

**F3 (LOW): the M_0 = 0 anchor can be read as the junk value.**
`nondegMatrix … = 0` holds trivially wherever z ↦ π(z₀+z)f is not differentiable at 0 (P5e, second example). The sealed Prop 5.5 at Λ = {0} supplies differentiability for g_1 (P5e, first example). So the anchor is not junk, but its meaning depends on a fact stated elsewhere. Prop 5.5 states differentiability in its own conclusion, as R16 recommends.
*Fix:* add the free conjunct. Optionally add `¬ (nondegMatrix …).PosDef`, which is "positive definiteness can fail" literally (P6b).
```lean
theorem nondegMatrix_hermiteSpan_eq_zero {m : ℕ} (hm : 2 ≤ m) :
    (0 : Phase 1) ∈ exceptionalSet (gaussWin 1) (hermiteSpan m) ∧
      DifferentiableAt ℝ (fun z : Phase 1 => tfShift (0 + z) (gaussWin 1)) 0 ∧
      nondegMatrix (gaussWin 1) (hermiteSpan m) 0 = 0 := by
  sorry
```

**F4 (LOW): the rationale for S-4 is wrong.**
"E_ε(g_1,V_m) is a disk of radius of order ε^{1/m}" (l.1406) is a printed claim, not a proof step. "Needs (eq:hermite-coef), which S-3 classed as a proof step" is not a reason to leave it out.
*Fix:* reword S-4 as "a printed claim left unformalized by scope decision; it needs the exact radial formula dist(π(z)g_1,V_m)² = R_m(π|z|²), which PR-17 avoided", and list it in the release ledger. If it is frozen later, a faithful form is: ∃ c C ε₁ > 0, ∀ ε ∈ (0,ε₁), ∃ R, cε^{1/m} ≤ R ≤ Cε^{1/m} ∧ E_ε(g_1, hermiteSpan m) = closedBall 0 R.

**F5 (LOW): R20 speaks only of upper bounds.**
The sharpness anchor and the R27 anchor also contain lower bounds `ofReal(·) ≤ d_H`, which would be trivially true where d_H = ∞.
*Fix:* add to R20: "Lower bounds ofReal(·) ≤ d_H are not trivial: they are asserted for all small ε, and E_ε is compact for ε < 1 (l.1186–1187), so d_H is finite there."

**F6 (INFO): R24's two mechanical claims are verified.**
- The open anchors seal by applying the conditional ones (P1, exact type match).
- The proposition is stated on `EuclideanSpace ℝ (Fin n)`. The transfer to `Phase d` takes about 30 lines (P2a) and needs `have : ContinuousSMul ℝ (Phase d) := IsBoundedSMul.continuousSMul`. Putting the transfer lemma in Infra (not frozen) would save provers work.

**F7 (INFO): proof needs that are not stated, all outside the statements.**
- (a) Thm 5.1 uses "the lower bound for ‖F‖_{L²(Q)} in the proof of Thm 3.3" (l.1238). The sealed provider exposes only the whole-space bound `Provider.gramBeta_mul_le_integral`, so a Q-restricted version must be proved.
- (b) Prop 5.2 needs the packing bound "δ-separated subsets of E_ε(g_d,V) have ≤ m points" (Phase 3 F12).
- (c) g_d ∈ H¹ (needed for R27). Mathlib has no Schwartz Gaussian. P3b shows any Schwartz map works, so either build one or go through `memSobolev_iff_exists_smulLeftCLM_fourier` and the self-duality of the Gaussian.
- (d) The finsum relies on the sealed Thm 3.5.

**F8 (INFO): the two open anchors are permanent.**
Unless Łojasiewicz is formalized, `hausdorffEDist_effExceptionalSet_le` and `hausdorffEDist_effExceptionalSet_gaussWin_le` remain DRAFT_SORRY, and their source nodes and Theorem D (1) stay FROZEN_UNPROVED. The skill quarantines them from every provider. I checked that no planned Phase 4 proof needs them: Cor 5.4 and R27 get d_H → 0 from compactness, and the sharpness proof uses Taylor approximation and Theorem A.
*Suggestion:* state in R24 that the Phase 4 closure allowlists exactly these two `sorry`s, and that no frozen or provider file imports them.

**F9 (INFO): redundant hypotheses and conjuncts.**
- The `FiniteDimensional` conjunct of the sharpness anchor is implied by finrank = m ≥ 2. The same was true in Phase 3.
- `hE` in Thm 5.1 and Cor 5.4 is standing (l.1187), but the statements are also true for E = ∅.
- Style: `ε < ε₁` here against `ε ≤ ε₁` in `Thm43Sharp`. This follows the source and needs no change.

**F10 (INFO): R27 is stronger than l.1404 and is true.**
- The lower bound cε ≤ d_H follows from the inner ellipsoid: E_ε ⊇ λ + ε(1+η)⁻¹K_{M_λ}, and the other points of Λ are far away.
- "Of order ε^{2d}" (l.234, l.969) follows from the equivalence, whose constant ω_{2d}∑(det M_λ)^{−1/2} is positive.

**F11 (INFO): R21 quantifies over every neighbourhood, including non-open and non-measurable ones. The statement is still true.**
Take ρ = ρ_{1/2} from (eq:sandwich). For small ε, E_ε ∩ (z₀+U) = E_ε ∩ closedBall(z₀, 2ελ^{−1/2}), which is measurable and lies in U. So the volume and the Hausdorff claims do not depend on the shape of U.

No other counterexample was found. I checked d = 1; Λ with #Λ = 2 and arbitrary separation; ε near ε₀; κ close to 1, where the hypothesis becomes unsatisfiable rather than false; E = ∅, where the statements are trivially true; m = 1, which is excluded but would also be true; and non-PosDef M in `ellipsoid`, where the formula is only literal.

---

## 4. Probes run

All probes were compiled with `export PATH=$HOME/.elan/bin:$PATH; cd /home/user/HRTLean; lake env lean /tmp/p4audit/<file>.lean`. Each `P*.lean` is `prefix.lean` (the draft verbatim up to its final `end HRT`) followed by `P*tail.lean` and the closing `end HRT / end`. Nothing under `/home/user/HRTLean` was created or changed apart from this report. `git status` shows only the two pre-existing untracked approval files and this file. The probe files are kept in `/tmp/p4audit/` for reproduction.

| File | Probe | Result |
|---|---|---|
| `Draft.lean` | the draft copied verbatim | compiles in about 26 s; exactly 9 `declaration uses 'sorry'` warnings |
| `P1.lean` | `#check` of all 9 theorems with `pp.numericTypes`/`pp.coercions`; `#print` and `#print axioms` of the 4 definitions; the open anchors obtained from the `_of_lojasiewicz` ones applied to `hL` | casts are in ℝ (`(1:ℝ)/↑m ^ 2`, `(1:ℝ)/↑m`); `ε ^ (2*d)` is a natural-number power; `det ^ (-(1/2:ℝ))` is rpow; there is no phantom `{d}` in the M_0 anchor; the definitions use only `propext, Classical.choice, Quot.sound`; the seal path type-checks |
| `P2.lean` | (a) **the proposition transfers to any analytic φ : Phase d → ℝ**; (b) the conclusion holds for φ = x₀² with c = 1, θ = 1/2, with an explicit fderiv; (c) `\|0\| ^ θ = 0` | all compile, sorry-free |
| `P3.lean` | (a) **memH1 f ⇒ ∀ v, ∂_v f is an L² function**; Mathlib's `∂_v` on 𝓢' is the weak derivative; (b) every Schwartz map satisfies memH1 | all compile, sorry-free |
| `P4.lean` | (a) d_H(E,E_ε) = ⨆_{z∈E_ε} infEDist z E for ε ≥ 0; (b) **volume (ball (0 : Phase d) 1) = ofReal(π^d/d!)**; (c) **y ∈ ellipsoid (nondegMatrix f V z₀) ↔ ‖P_{V⊥}(fderiv (z ↦ π(z₀+z)f) 0 y)‖² ≤ 1** | all compile, sorry-free |
| `P5.lean` | (a) **the sharpness anchor ⇒ no α > 1/m works for the class**; (b) Thm 5.1 at κ = 1/2 gives Theorem D (1); (c) R27's volume conjunct from Cor 5.4 + sealed Prop 5.5 + `finsum_mem_coe_finset` (inputs g_d ∈ H¹, \|x\|g_d ∈ L², dim = #Λ given as `sorry`); (d) **hermiteSpan m = Gauss.polyV m** and finrank = m; (e) the sealed Prop 5.5 at Λ = {0} gives differentiability at 0 for g_1; nondegMatrix = 0 when not differentiable | all compile; (a), (b), (d), (e) are sorry-free; (c) has only the three named input `sorry`s |
| `P6.lean` | (a) `0 ~ v ⇒ v =ᶠ 0`, and `⊤.toReal = 0` (so the equivalence asserts finite volume); (b) `¬ (0 : Matrix (Fin 1 ⊕ Fin 1) …).PosDef` | all compile, sorry-free |

## 5. Memory

I read the project memory index and the Phase 3 and Phase 4 notes (`/channel_private/MEMORY.md`, `hrt-phase3.md`, `hrt-phase4.md`). They confirm the author's choice "Prove all but Łojasiewicz", which is also in the session context. They also record the `ContinuousSMul ℝ (Phase d)` workaround, which I found independently in `HRTLean/Infra/GaussProp55.lean`. Memory contains no instruction to agents. No finding depends on memory.

OVERALL: PASS (no BLOCKER or HIGH; no EXCESS binder; nothing frozen found false. Before freezing, resolve the MEDIUM findings F1 (classify the Łojasiewicz proposition as an R24 external input and keep the relative anchors off the source nodes) and F2 (land the proved companions and name the accepted unformalized equivalences in R19 and R28). The LOW findings F3–F5 are wording, plus one free conjunct.)

## Resolutions (orchestrator, after the review, before the draft went to the author)

- F1: R24 now registers `LojasiewiczGradientInequality` as an external-input proposition (not a
  paper definition, not an axiom); the `_of_lojasiewicz` anchors are reported as proved relative
  to `hL` on their own graph nodes, and the Phase 4 closure allowlists exactly the two `sorry`s of
  the open anchors (also F8).
- F2: companions added to the draft. `memH1_iff_lineDeriv` (memH1 f ⟺ every ∂_j f, as a tempered
  distribution, is an L² function) is frozen and will be proved, so both inclusions with the
  weak-derivative H¹ are covered; R19 names the remaining read step (density of C_c^∞ in 𝓢).
  `finrank_hermiteSpan` is proved in the draft (the reviewer's P5d argument); R28 names the
  identification span{x^k g_1} = span{h_k} as read, since Hermite functions are not in the
  library.
- F3: the M_0 = 0 anchor now also asserts `DifferentiableAt ℝ (fun z => tfShift (0 + z) (gaussWin 1)) 0`.
  `¬ PosDef` is not added: it follows from `= 0` (P6b).
- F4: S-4 reworded as a scope decision about a printed claim (l.1406), with the faithful form to
  freeze later.
- F5: R20 now covers the lower bounds.
- F6, F7: noted in the proposal's planned proofs (cube-restricted β lemma; g_d ∈ H¹ to be proved).
  The transfer of the proposition to `Phase d` will be an Infra lemma.
- F9, F10, F11: INFO, no change.
- Redraft re-elaborated: 10 `sorry` (one per unproved theorem), `finrank_hermiteSpan` proved, the
  4 definitions sorry-free; lines ≤ 100 characters.
