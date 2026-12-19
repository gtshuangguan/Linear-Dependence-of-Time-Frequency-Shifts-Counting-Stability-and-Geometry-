# Phase 3 proposal: statements for author approval (2026-12-19)

Status: PROPOSED (not frozen). Independent statement review: OVERALL PASS
(`docs/audits/2026-12-19-phase3-statement-audit.md`); its findings are resolved below. Draft: `docs/approvals/2026-12-19-Phase3Draft.lean.txt`
(elaborates against the sealed Phase 1 and Phase 2 library and Mathlib v4.37.1). Pinned source:
`source/arxiv_version.tex` (sha256 365cb4a3…dc18). Scope from the plan: Gaussian windows,
§4.1 and the Gaussian results of §5.

## Anchors proposed

| Lean name | Paper | Source lines | Kind |
|---|---|---|---|
| `gaussWin` | g_d(x) = 2^{d/4} e^{−π\|x\|²} | 874–876 | definition |
| `thetaGauss` | Θ_k(δ) | 879–882 | definition |
| `norm_gaussWin` | ‖g_d‖ = 1 (proved in the draft) | 876 | theorem |
| `nondegMatrix` | M_{z₀} | 218, 1345–1349 | definition |
| `inv_le_gramEig_gaussWin` | Proposition 4.2, (eq:gauss-k) and c(k)δ^{2k−2} | 884–888 | theorem |
| `exists_gramEig_gaussWin_le` | Proposition 4.2, (eq:gauss-order) | 888–892 | theorem |
| `effExceptionalSet_gaussWin_cover_volume` | Theorem 4.3 = Theorem C | 944–949, 190–196 | theorem |
| `exists_le_volume_effExceptionalSet_gaussWin` | Theorem 4.3, sharpness for d = 1 (Remark 4.4) | 950, 960–969 | theorem |
| `exceptionalSet_gaborSpan_gaussWin` | Proposition 5.5 | 1392–1394 | theorem |

Standing conventions carried over: R1 (Euclidean norm on ℝ^{2d}), R2 (`1 ≤ d` on every theorem
about L²(ℝ^d)), I-1 (inner products), R7 (λ_k = `gramEig v ⟨k-1, _⟩`), R9 (configurations,
closed balls, "dimension at most m" = finite-dimensional with finrank ≤ m), R11 (dependence of
constants by quantifier order).

## Rulings requested

- **R13 Gaussian window and Θ.** g_d is the L² class of x ↦ 2^{d/4} e^{−π|x|²}; ‖g_d‖ = 1 is
  the separate statement `norm_gaussWin`, already proved in the draft. Θ_k(δ) is the printed
  sum, defined for every real δ; the paper uses δ > 0, Lean gives Θ_k(0) = 1 (x/0 = 0) and
  Θ_k(−δ) = Θ_k(δ), and every statement that applies Θ to a variable assumes δ > 0. The
  Laguerre identity for Θ is not frozen.
- **R14 Proposition 4.2 as two anchors.** (a) For a δ-separated configuration of N ≥ 1 points
  and every 1 ≤ k ≤ N: λ_k ≥ 1/(kΘ_{k−1}(δ)), together with the "in particular" bound
  λ_k ≥ c(k)δ^{2k−2} for δ ≤ 1, c(k) = (kΘ_{k−1}(1))⁻¹. (b) (eq:gauss-order) in existential
  form: for every 0 < δ ≤ 1 some δ-separated configuration of N points has
  λ_k ≤ Cδ^{2k−2}, which implies the printed infimum bound; C = C(N,k) is chosen before d.
  "The exponent of δ is optimal" is (a) and (b) together, not a further anchor.
- **R15 Theorem 4.3 (Theorem C) as two anchors.** (a) Covering by at most m closed balls of
  radius (ε/ε₀)^{1/m} and |E_ε(g_d,V)| ≤ Cε^{2d/m}, with ε₀ = ε₀(m) chosen before d and
  C = C(d,m) after d. (b) "For d = 1, the exponent 2/m is sharp" as: some V ⊂ L²(ℝ) with
  dim V = m has |E_ε(g_1,V)| ≥ cε^{2/m} for 0 < ε ≤ ε₁ (c, ε₁ > 0). The exact value
  |E_ε(g_1,V_m)| = t_ε ~ (m!)^{1/m}ε^{2/m} in Remark 4.4 is a proof detail, not frozen.
- **R16 The matrix M_{z₀}.** Defined for every f, V, z₀: the Fréchet derivative (Mathlib's
  `fderiv`) of z ↦ π(z₀ + z)f from ℝ^{2d} to L² at z = 0, applied to the 2d coordinate
  vectors, projected onto V^⊥, then the real part of the Gram matrix. Indices are
  `Fin d ⊕ Fin d`: `Sum.inl j` is the coordinate vector (e_j, 0) of the time variable a_j and
  `Sum.inr j` is (0, e_j) for the frequency variable b_j. Where the map is not differentiable
  `fderiv` is 0. Differentiability is never an added hypothesis: it is a conclusion (as in
  Proposition 5.5) or is proved from the paper's hypotheses f ∈ H¹, |x|f ∈ L². Replacing
  those hypotheses by differentiability would need its own ruling. Phase 4 (Theorem D (2) and
  (3), Proposition 5.3, Corollary 5.4) will use this same definition.
- **R17 Proposition 5.5.** Stated for every finite set Λ ⊂ ℝ^{2d} (distinct points by
  construction, any m, including the cases m ≤ 1 that §5's standing m ≥ 2 excludes), with
  V = span{π(λ)g_d : λ ∈ Λ}. One anchor: E(g_d,V) = Λ, and for every λ ∈ Λ the map
  z ↦ π(λ + z)g_d is differentiable at 0 and M_λ is positive definite.
- **R18 Scope.** Proposition 5.2 (Hausdorff rate 1/m for Gaussian windows) moves to Phase 4:
  its proof reuses the Łojasiewicz step of Theorem 5.1 (l.1305). Also left to Phase 4, as
  consequences of Theorem D and Proposition 5.5: |E_ε(g_d,V)| of order ε^{2d} when V is spanned
  by Gaussian shifts (l.969), d_H = O(ε) and the volume asymptotics for such V, and M_0 = 0 with
  E_ε a disk for V_m (l.1404–1406; also l.234). (eq:hermite-coef), (eq:fock-orth), (eq:Rk),
  (eq:recover-for) and the Hermite functions are proof steps, not anchors. The linear
  independence of finite Gabor systems of g_d ([HRT96], l.876 and l.1397), which the printed
  proof of Proposition 5.5 cites, will be proved, not assumed.

## Planned proofs (for information; route rulings come later, as in Phase 2)

- Proposition 4.2 (a): an explicit formula for ⟨π(z)g_d, π(w)g_d⟩ (a Gaussian integral) and
  the exponential series of e^{π⟨Z_j, Z_i⟩} write ‖∑ c_j π(z_j)g_d‖² as a sum of squares of
  "moments"; the same polynomials p_i as in the paper then give |c_i|² ≤ Θ_{N−1}(δ)‖∑ c_j
  π(z_j)g_d‖² by Cauchy–Schwarz, with no Hermite functions, Fock-space integrals or Hölder.
  This would be a proof-route row for your ruling.
- Proposition 4.2 (b) and Theorem 4.3 (b): Taylor approximation of e^{2π(a+ib)x} by
  polynomials times g_d in place of the Hermite span; also a route row.
- Theorem 4.3 (a) follows the printed proof with Lemma 2.2 (sealed) and Proposition 4.2 (a).
- Proposition 5.5 follows the printed proof; differentiability is proved directly for g_d.
