# Phase 2 proposal: statements for author approval (2026-12-19)

Status: PROPOSED (not frozen). Independent statement review: OVERALL PASS
(`docs/audits/2026-12-19-phase2-statement-audit.md`); its two minor fixes are applied. Draft: `docs/approvals/2026-12-19-Phase2Draft.lean.txt`
(elaborates against the frozen Phase 1 library and Mathlib v4.37.1). Pinned source:
`source/arxiv_version.tex` (sha256 365cb4a3…dc18).

## Anchors proposed

| Lean name | Paper | Source lines | Kind |
|---|---|---|---|
| `gramEig` | λ_1 ≥ … ≥ λ_N of a Gram matrix | 321–323 | definition |
| `gramEig_spec` | characterization of `gramEig` (proved in the draft) | 321–323 | theorem |
| `gramEig_unique` | uniqueness for that characterization (proved in the draft) | 321–323 | theorem |
| `effExceptionalSet` | E_ε(f,V) | 816–818 | definition |
| `decayRadius` | R_f(t) | 825–829 | definition |
| `decayRadius_lt_top` | "nonempty and compact, so R_f(t) < ∞" (proved in the draft) | 828–829 | theorem |
| `sigmaSep` | σ_f(m,δ) | 999–1002 | definition |
| `gramBeta` | β(d,N,r,κ,δ) of (eq:beta) | 408–411 | definition |
| `gramEig_le_sum_infDist_sq` | Lemma 2.2 | 325–330 | theorem |
| `posSemidef_projGram_sub_gramBeta` | Theorem 3.3 with (eq:beta) | 395–411 | theorem |
| `effExceptionalSet_subset_iUnion_closedEBall` | Proposition 4.1 | 831–842 | theorem |
| `tfae_linearIndependent_sigmaSep_cover` | Proposition 4.6 | 1004–1011 | theorem |
| `effExceptionalSet_cover_volume_of_sigmaSep` | Theorem 4.7 | 1028–1037 | theorem |
| `countingFn_eq_least_cover` | Proposition 4.8 | 1047–1049 | theorem |
| `sum_infDist_sq_ge_gramBeta` | Corollary 4.9, (eq:dist-sum) | 1110–1114 | theorem |
| `card_le_of_separated_subset_effExceptionalSet` | Corollary 4.9, "in particular" | 1115–1116 | theorem |
| `effExceptionalSet_cover_volume` | Theorem 4.10 = Theorem B (κ = 1/2) | 1134–1139, 179–184 | theorem |

Standing conventions carried over from Phase 1: R1 (Euclidean norm on ℝ^{2d}), R2 (`1 ≤ d`
on every theorem about L²(ℝ^d), except `decayRadius_lt_top`, which holds for every d), the inner-product convention I-1, and `‖f‖ = 1` wherever
§4's standing assumption (l.812) or eq:radius applies.

## Rulings requested

- **R7 Eigenvalues.** λ_k(G) is Mathlib's sorted eigenvalue list of the Gram matrix
  (`Matrix.gram ℂ v`, entry (i,j) = ⟪v_i, v_j⟫, which is the paper's ⟨v_j, v_i⟩), indexed
  from 0: the paper's λ_k is `gramEig v ⟨k-1, _⟩`, so λ_{m+1} is `gramEig v ⟨m, _⟩` and
  λ_min = λ_m. `gramEig_spec` and `gramEig_unique` (both proved) pin it down: it is the unique
  nonincreasing tuple over which the characteristic polynomial splits, and it is nonnegative.
- **R8 Extended values.** R_f(t) is the supremum in [0, ∞] and σ_f(m,δ) the infimum in
  the extended reals, so neither carries a junk value; R_f(t) < ∞ for 0 < t ≤ 1 is the
  separate proved statement `decayRadius_lt_top`. The balls in Prop 4.1 are closed balls
  with radius in [0, ∞].
- **R9 Configurations, balls, dimension.** A δ-separated configuration of N points is a
  family Z : Fin N → ℝ^{2d} with |z_i − z_j| ≥ δ for i ≠ j (§1.3, l.245; distinct since
  δ > 0). "Covered by at most K balls of radius ρ" = there are at most K centers whose
  closed balls (§1.3, l.245–246: B(z,r) is closed) cover the set. "Subspace of dimension
  at most m" = finite-dimensional with finrank ≤ m (finrank alone would admit
  infinite-dimensional V, for which every statement fails). Prop 4.1 assumes m ≥ 1, which
  λ_min needs.
- **R10 Theorem 3.3 constant.** Theorem 3.3 is frozen with the explicit β of (eq:beta)
  (the proof's "one may take"), together with β > 0, because Corollary 4.9 and the proof
  of Theorem 4.10 use that β. The existential form follows. The proof's arithmetic gives
  exactly this β (checked).
- **R11 Dependence of constants.** "ε₀ = ε₀(…)", "C = C(…)", "β = β(…)", "ε = ε(…)" are
  encoded by quantifier order: the constants are chosen before f and V (Thm 4.10,
  Cor 4.9 second part); in Thm 4.7, ε₀ = ε₀(m,c) is chosen before d and q, and
  C = C(d,m,c,q) after them.
- **R12 What is frozen.** Lemma 4.5 (block compactness) is proved as a step of
  Props 4.6 and 4.8, not frozen: its statement (subsequences, a permutation, diagonal
  unitaries) is used only inside those proofs. Corollary 4.9 is frozen as two statements.
  Theorem B is recorded as an alias of Theorem 4.10 at κ = 1/2 (as Cor 3.7 was for
  Thm 3.5 under R5). Lemma 2.1(3), Remarks 3.4 and 4.11, the remark after (eq:beta) (β ≥ cδ^{2(N−1)}, l.411)
  and "E_ε is closed" (l.818–819) are not anchors; they enter as proof steps where needed
  and go in the Scope table of `docs/DEVIATIONS.md`. §4.1 (Gaussian:
  Prop 4.2, Thm 4.3 = Theorem C, Rem 4.4) stays in Phase 3.
