# Phase 4 proposal: statements for author approval (2026-12-19)

Status: PROPOSED (not frozen). Independent statement review: OVERALL PASS
(`docs/audits/2026-12-19-phase4-statement-audit.md`); its findings are resolved below and in
the audit's Resolutions section. Draft: `docs/approvals/2026-12-19-Phase4Draft.lean.txt`
(elaborates against the sealed Phase 1 to 3 library and Mathlib v4.37.1). Pinned source:
`source/arxiv_version.tex` (sha256 365cb4a3…dc18). Scope from the plan: §5 (Theorem D =
Theorem 5.1, Proposition 5.2, Proposition 5.3, Corollary 5.4) and the Gaussian consequences
that S-3 left to Phase 4.

The author chose "Prove all but Łojasiewicz" (decision card, 2026-12-19, 9:18 PM ET): freeze
all of Theorem D, prove parts (2), (3), the Gaussian results and the 1/m sharpness, and reduce
the Hausdorff rates to the Łojasiewicz gradient inequality, which stays an open item.

## Anchors proposed

| Lean name | Paper | Source lines | Kind | Planned state |
|---|---|---|---|---|
| `memH1` | f ∈ H¹(ℝ^d) | 204 | definition | frozen |
| `memH1_iff_lineDeriv` | memH1 f ⟺ every ∂_j f is in L² (companion, R19) | 204 | theorem | to be proved |
| `ellipsoid` | K_M = {y : yᵗMy ≤ 1} | 1359 (also 222) | definition | frozen |
| `LojasiewiczGradientInequality` | the inequality cited at l.1234 | 1234 | external-input proposition (R24) | frozen |
| `hermiteSpan` | V_m = span{h_0,…,h_{m−1}} | 960, 1405 | definition | frozen |
| `finrank_hermiteSpan` | dim V_m = m (companion, R28) | 960 | theorem | proved in the draft, sealed at freeze |
| `hausdorffEDist_effExceptionalSet_le` | Theorem 5.1 (Theorem D (1), general window) | 1200–1205, 210–214 | theorem | stays open (needs Łojasiewicz) |
| `hausdorffEDist_effExceptionalSet_le_of_lojasiewicz` | Theorem 5.1 assuming Łojasiewicz | as above | theorem | to be proved |
| `hausdorffEDist_effExceptionalSet_gaussWin_le` | Proposition 5.2, rate ε^{1/m} (Theorem D (1), Gaussian) | 1296–1300, 214 | theorem | stays open (needs Łojasiewicz) |
| `hausdorffEDist_effExceptionalSet_gaussWin_le_of_lojasiewicz` | Proposition 5.2 rate assuming Łojasiewicz | as above | theorem | to be proved |
| `exists_le_hausdorffEDist_effExceptionalSet_gaussWin` | Proposition 5.2, "1/m is sharp" (Theorem D (1)) | 1301, 1305, 214–216 | theorem | to be proved |
| `tendsto_hausdorffEDist_ellipsoid` | Proposition 5.3 (Theorem D (2)) | 1356–1362, 218–222 | theorem | to be proved |
| `volume_effExceptionalSet_isEquivalent` | Corollary 5.4 = Theorem D (3) | 1379–1384, 224–228 | theorem | to be proved |
| `hausdorffEDist_volume_effExceptionalSet_gaborSpan_gaussWin` | d_H of order ε and the volume asymptotics for Gaussian-shift spans | 234, 969, 1404 | theorem | to be proved |
| `nondegMatrix_hermiteSpan_eq_zero` | M_0 = 0 for V_m | 1405 | theorem | to be proved |

Standing conventions carried over: R1 (Euclidean norm on ℝ^{2d}), R2 (`1 ≤ d`), R4
("dimension m" = `Module.finrank ℂ V = m`; with m ≥ 2 this forces finite dimension), I-1
(inner products), R11 (dependence of constants by quantifier order), R16 (M_{z₀} is
`nondegMatrix`; differentiability is never an added hypothesis).

## Rulings requested

- **R19 H¹ and |x|f ∈ L².** The paper defines H¹(ℝ^d) by weak derivatives (l.204). `memH1 f`
  is Mathlib's Sobolev space H^{1,2} (`TemperedDistribution.MemSobolev 1 2` of the tempered
  distribution of f), defined through the Bessel potential: (1 + |ξ|²)^{1/2} f̂ ∈ L². The two
  definitions give the same space, and the companion anchor `memH1_iff_lineDeriv` proves it
  in this form: memH1 f holds iff each partial derivative ∂_j f, taken as a tempered
  distribution, is an L² function. (The paper's weak derivatives are tested against compactly
  supported smooth functions, tempered distributions against Schwartz functions; for L²
  functions the two agree because the first class is dense in the second. That density step is
  read, not formalized.) "|x|f ∈ L²" is `MemLp (fun x => (‖x‖ : ℂ) * f x) 2`.
- **R20 Hausdorff distance.** d_H is Mathlib's `Metric.hausdorffEDist` (values in [0, ∞]),
  and every bound is written `d_H ≤ ENNReal.ofReal (…)`. For nonempty compact sets this is
  the paper's d_H; for other sets the bound also asserts that d_H is finite. The lower bounds
  `ENNReal.ofReal (…) ≤ d_H` (R26, R27) are not trivially true either: E_ε is compact for
  ε < 1 (l.1186–1187), so d_H(E,E_ε) is finite and tends to 0.
- **R21 "For every sufficiently small neighbourhood U of 0".** Read as: there is ρ > 0 such
  that the conclusions hold for every neighbourhood U of 0 with U ⊆ B(0, ρ). z₀ + U is
  `{z | z - z₀ ∈ U}`, and the rescaled set ε⁻¹((E_ε ∩ (z₀ + U)) − z₀) is the image of that
  intersection under z ↦ ε⁻¹(z − z₀). Proposition 5.3 is one anchor with both conclusions
  (Hausdorff convergence and the volume asymptotics) for the same ρ.
- **R22 "∼", ω_{2d} and the sums.** a(ε) ∼ b(ε) as ε → 0 is Mathlib's
  `Asymptotics.IsEquivalent` along ε → 0⁺ (`𝓝[>] 0`). Volumes enter as `toReal`; since the
  right side is positive, the equivalence also asserts that the volumes are finite and
  positive for small ε. ω_{2d} is the volume of the unit ball of ℝ^{2d} (in the R1 norm);
  (det M)^{−1/2} is the real power `det M ^ (-(1/2))`. The sum over E in Corollary 5.4 is a
  `finsum` over the set E (finite by Theorem A); for Gaussian-shift spans it is the sum over
  Λ, since E = Λ (Proposition 5.5).
- **R23 The ellipsoid K_M.** `ellipsoid M` is {y : yᵗMy ≤ 1}, where the 2d coordinates of
  y = (a, b) are indexed by `Fin d ⊕ Fin d` exactly as in `nondegMatrix` (R16): `Sum.inl j`
  is a_j and `Sum.inr j` is b_j.
- **R24 Łojasiewicz (the author's choice above).** The cited inequality is frozen as the
  proposition `LojasiewiczGradientInequality`: for every n and every real-analytic
  φ : ℝⁿ → ℝ with φ(x₀) = 0 there are c > 0 and θ ∈ (0,1) with ‖∇φ(x)‖ ≥ c|φ(x)|^θ for x
  near x₀. (Real analytic on all of ℝⁿ, which is all the proofs need; the classical theorem
  only asks for analyticity near x₀.) It is registered as an external-input proposition, not
  as a paper definition and not as an axiom, and nothing in the library proves it. Theorem 5.1 and the rate in Proposition 5.2 are frozen exactly as printed and stay
  open (DRAFT_SORRY); each also gets an `_of_lojasiewicz` anchor with the same conclusion
  and this proposition as an extra hypothesis, and those are the ones Phase 4 proves. If the
  inequality is formalized later, the open anchors seal by applying the conditional ones.
  The `_of_lojasiewicz` anchors are reported as "proved relative to the external input
  `hL`", on their own graph nodes; they are not the proof of Theorem 5.1, Proposition 5.2 or
  Theorem D (1), which stay open, and the graph records Łojasiewicz as an external node that
  is not credited. The Phase 4 closure allowlists exactly the two `sorry`s of the open
  anchors; nothing else may depend on them.
- **R25 Theorem D.** No separate anchors, as for Theorems A to C: D (1) is Theorem 5.1 with
  κ = 1/2 (then C = C(d,m,r)) together with both Proposition 5.2 anchors; D (2) is the first
  conclusion of Proposition 5.3; D (3) is Corollary 5.4.
- **R26 Sharpness in Proposition 5.2.** "The exponent 1/m is sharp in every dimension d ≥ 1
  over the class of m-dimensional subspaces" is frozen as: for every d ≥ 1 and m ≥ 2 there
  is an m-dimensional V with E(g_d,V) ≠ ∅ and c, ε₁ > 0 such that d_H(E,E_ε) ≥ cε^{1/m} for
  0 < ε < ε₁. This rules out every exponent larger than 1/m. The witness (the paper's V_m in
  d variables) is not part of the statement, and the constant π^{−1/2}(m!)^{1/2m} is not
  frozen.
- **R27 Gaussian-shift spans (l.234, l.969, l.1404).** One anchor for V = span{π(λ)g_d :
  λ ∈ Λ}, Λ a finite set of #Λ = m ≥ 2 distinct points: cε ≤ d_H(E,E_ε) ≤ Cε for small
  ε > 0, and |E_ε| ∼ ω_{2d} ε^{2d} ∑_{λ∈Λ} (det M_λ)^{−1/2}. "Of order ε" (l.234) is read as
  both bounds; l.1404 states the upper one. "Of order ε^{2d}" (l.234, l.969) follows from the
  equivalence, whose constant is positive.
- **R28 The V_m remark (l.1404–1406).** V_m = span{h_0,…,h_{m−1}} is frozen as
  `hermiteSpan m`, the span of the L² classes of x^k g_1(x), k < m (the same space, since h_k
  is g_1 times a polynomial of degree exactly k; Hermite functions are not defined in the
  library, so this identification is read, not formalized). The companion
  `finrank_hermiteSpan` (dim V_m = m) is proved in the draft. Frozen: for m ≥ 2,
  0 ∈ E(g_1,V_m), z ↦ π(0 + z)g_1 is differentiable at 0 (so M_0 is a real derivative Gram
  matrix, not the value `fderiv` takes off differentiability), and M_0 = 0.
  Not frozen (scope decision S-4): the printed claim "E_ε(g_1,V_m) is a disk of radius of
  order ε^{1/m}" (l.1406). Proving it needs the Hermite expansion (eq:hermite-coef), which
  is a large separate piece of work; the claim is listed as not formalized in the release
  notes and can be frozen later as E_ε(g_1,V_m) = closed ball of radius r(ε) with
  cε^{1/m} ≤ r(ε) ≤ Cε^{1/m}.
- **R29 Standing assumptions of §5 (l.1179–1180; "We assume throughout that E ≠ ∅", l.1187).** Each anchor carries the standing
  hypotheses its source statement relies on: d ≥ 1, ‖f‖ = 1, m ≥ 2, dim V = m, E ≠ ∅ (in
  Proposition 5.3, z₀ ∈ E). Proposition 5.2 is about g_d, so ‖f‖ = 1 is not a hypothesis
  there (‖g_d‖ = 1 is sealed).

## Planned proofs (for information; route rulings come later, as in Phases 2 and 3)

- Theorem 5.1 from Łojasiewicz: the printed proof. h(z) is the squared distance in L²(Q) of
  V_{u_z}u_z to a fixed subspace; h ≤ 2 dist² by Moyal (sealed Phase 2 infrastructure); h is
  real analytic because each term is ∫_Q F(w) e^{−2πiω(z,w)} dw, whose exponential series
  converges for every z (an explicit power series, since Mathlib has no theorem on analytic
  integrals); h → ∫_Q|V_ff|² > 0 at infinity by Riemann–Lebesgue (Mathlib). The packing uses
  a version of the Theorem 4.7 lower bound restricted to the cube Q (the sealed Phase 2 lemma
  covers the whole space, so this needs a new lemma) and Lemma 2.2. Planned route change: the component bound is
  proved by connectedness (a component containing z and a point farther than Nδ from z would
  contain N + 1 points at mutual distance ≥ δ), giving Nδ instead of 2Nδ and no ball chains.
- Proposition 5.2 rate from Łojasiewicz: the paper uses the Hermite/Bargmann formula for
  analyticity; the planned route proves analyticity of z ↦ ⟨v, π(z)g_d⟩ by the same
  exponential series, with Gaussian decay in place of compact support.
- Sharpness: Taylor approximation of π(z)g_d along the first time axis by x_1^k g_d (as
  PR-17 in Phase 3, now in d variables), plus finiteness of E (Theorem A).
- Proposition 5.3: differentiability of z ↦ π(z₀ + z)f at 0 from R19 (translations through
  the Fourier transform, modulations by dominated convergence), then the printed sandwich.
- Corollary 5.4: as printed; d_H(E,E_ε) → 0 by compactness.
- Gaussian consequences: Proposition 5.5 (sealed), g_d ∈ H¹ (it is a Schwartz function),
  |x|g_d ∈ L², Corollary 5.4 and Proposition 5.3; the lower bound cε uses the inner
  ellipsoid. M_0 = 0: the derivative of z ↦ π(z)g_1 at 0 (sealed in Phase 3) is a multiple
  of x g_1 ∈ V_m.
