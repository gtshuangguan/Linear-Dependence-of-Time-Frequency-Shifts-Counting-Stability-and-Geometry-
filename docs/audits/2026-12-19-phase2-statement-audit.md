# Pre-freeze statement audit, Phase 2 (2026-12-19)

Auditor: independent reviewer agent (did not write the draft), refute-first, following
`lean-statement-audit`. Reviewed draft: `docs/approvals/2026-12-19-Phase2Draft.lean.txt` before the fixes below.

## Resolution of findings
- D1 (uniqueness of the `gramEig` characterization): FIXED. `gramEig_unique` added to the draft, proved (the reviewer's proof), to be frozen with `gramEig` and `gramEig_spec`.
- D2 (unused `hd` in `decayRadius_lt_top`): FIXED by dropping `hd` (strictly stronger, still true; proof unchanged).
- Name note: Prop 4.1 renamed `effExceptionalSet_subset_iUnion_closedEBall`.
- R12 note: unfrozen source items listed in the proposal, to go in the DEVIATIONS Scope table at freeze.
- After the fixes the draft elaborates with only the 9 expected `sorry` warnings.

## Reviewer report (verbatim)

# Phase 2 statement review (refute-first): `docs/approvals/2026-12-19-Phase2Draft.lean.txt`

Source `source/arxiv_version.tex`: the sha256 is 365cb4a30e5d…2dc18, which matches the pin. The anchor line ranges in the proposal table match the source.

## How I checked
- **Draft compile.** I copied the draft verbatim to `/tmp/review2/Draft.lean` and compiled it with `lake env lean`. There were no errors. It gives 9 `declaration uses sorry` warnings (Lemma 2.2 through Thm 4.10), plus **1 extra warning**: an unused variable `hd` at l.76 (`decayRadius_lt_top`).
- **Axioms.** `#print axioms` on `gramEig_spec` and on `decayRadius_lt_top` returns `[propext, Classical.choice, Quot.sound]` for each. Both are sorry-free.
- **Probes**, all in `/tmp/review2/`:
  - `Probe1.lean`: what `volume` is on `Phase d`, plus the edist and enorm checks.
  - `Probe2.lean`: the elaborated signatures, `#print` of the defs and the axioms.
  - `Probe3.lean`: non-vacuity at d = 1.
  - `Probe4.lean`: a gramEig uniqueness lemma.
  - `Probe5.lean`: composition checks: the Thm B alias, Lemma 2.2 feeding `sigmaSep`, and Cor 4.9(1) feeding Thm 4.10 at N = m²+1.
  - Probe1 has two unsolved goals, both in throwaway checks: finrank is `d + d`, and a norm `rfl` mismatch. Probes 2–5 compile with no errors.

## Verdict table

| Declaration | Paper | Verdict | Reason |
|---|---|---|---|
| `gramEig` | l.321–323 | PASS-with-notes | `Matrix.gram ℂ v i j = ⟪v i, v j⟫` (GramMatrix.lean:43). That equals the paper's ⟨v_j,v_i⟩ with the first slot linear, so it is G itself. The value is Mathlib's sorted eigenvalue tuple. It does not depend on the eigenbasis choice: Mathlib's `IsHermitian.sort_roots_charpoly_eq_eigenvalues₀` (Spectrum.lean:177) gives a choice-free equivalent. Indexing is from 0. The uniqueness theorem is not in the draft (D1). |
| `gramEig_spec` | l.323 | PASS-with-notes | Sorry-free, standard axioms. Proves antitone, nonnegative, and that the charpoly splits over these values. It does not state uniqueness (D1). |
| `effExceptionalSet` | l.816–818 | PASS | Literal `{z | infDist (π(z)f) V ≤ ε}`. Defined for every real ε; the paper defines it for ε>0, and Prop 4.1 also uses ε=0. No branches. |
| `decayRadius` | l.825–829 | PASS (R8) | Sup in [0,∞] of `‖w‖ₑ` over `t ≤ ‖V_ff(w)‖`. For ‖f‖=1 and 0<t≤1 the set is nonempty and bounded, so the value equals the paper's real sup. No junk value is used anywhere in the domain. |
| `decayRadius_lt_top` | l.828–829 | PASS-with-notes | Sorry-free. Nonempty ∧ compact ∧ < ⊤, as the paper says. `hd` is unused and triggers a linter warning (D2). |
| `sigmaSep` | l.999–1002 | PASS (R8, R9) | Infimum in EReal over δ-separated `Fin (m+1)` families of `gramEig … (Fin.last m)`, i.e. λ_{m+1}. Eigenvalues do not depend on the order of Z. For d≥1 and δ>0 the index set is nonempty, so the value is never ⊤. |
| `gramBeta` | eq:beta l.408–411 | PASS | `#print` shows `κ^2/↑N * (2r/(√(2↑d)(↑N+1)^2))^(2d:ℕ) * (1 + ↑d↑N/(2rδ))^(-(2*((↑N:ℤ)-1)))`. All casts are applied to the leaves. The exponent is an integer zpow with no truncation. The d=1, N=2 instance unfolds to the printed formula (Probe5). |
| `gramEig_le_sum_infDist_sq` | Lemma 2.2 l.325–330 | PASS | 0-indexed: λ_{m+1} is `⟨m,hm⟩`, and Σ_{i=m+1}^N is the sum over `m ≤ i.val`. H is a complete space, matching "Hilbert". `m < N` matches 0≤m≤N−1. "Dimension ≤ m" is `[FiniteDimensional]` + finrank (R9). |
| `posSemidef_projGram_sub_gramBeta` | Thm 3.3 l.395–411 | PASS (RULED R10, pending) | A has entries `|⟨π(z_i)f,π(z_j)f⟩|²`. `(A − βI).PosSemidef` over ℂ is Hermitian plus a nonnegative form, i.e. A ≥ βI. eq:radius uses a closed ball, which is needed because Q=[−s,s]^{2d} touches \|w\|=r. β is explicit, and I checked the arithmetic below. |
| `effExceptionalSet_subset_iUnion_closedBall` | Prop 4.1 l.831–842 | PASS | (eq:localization-eps) holds for all 0≤ε<1 with closed e-balls. (eq:localization-exact) uses infEDist to range z. λ_min is `gramEig ⟨m−1,_⟩`. The `decayRadius` arguments lie in (0,1]: λ_min>0 by independence, and λ_min ≤ G_kk = 1. So R_f is never evaluated off-domain. |
| `tfae_linearIndependent_sigmaSep_cover` | Prop 4.6 l.1004–1011 | PASS | (1) is: injective `Fin (m+1)` family ⇒ independent. (2) is: 0 < σ_f(m,δ) for all δ>0. (3) is: ∀δ ∃ε, with ε chosen before ∀V, a cover by ≤ m closed balls. All three match. |
| `effExceptionalSet_cover_volume_of_sigmaSep` | Thm 4.7 l.1028–1037 | PASS-with-notes | ε₀ comes before d and q (ε₀(m,c)); C comes after d,q and before f,V (C(d,m,c,q)). `#check` shows no stray section `{d}` binder. Non-vacuity rests on the Gaussian, which I argued but did not compile. |
| `countingFn_eq_least_cover` | Prop 4.8 l.1047–1049 | PASS | `countingFn = ↑K` ∧ `IsLeast {K' | 0<K' ∧ property} K`. That is exactly "N is the smallest positive integer K with …". The finiteness it asserts is implied by "is a positive integer". |
| `sum_infDist_sq_ge_gramBeta` | Cor 4.9 (eq:dist-sum) l.1110–1114 | PASS | `((N:ℝ)−m²)/2·β ≤ Σ infDist²`, with `m^2 < N` and dim ≤ m. m=0 is allowed, as in the paper. |
| `card_le_of_separated_subset_effExceptionalSet` | Cor 4.9 "in particular" l.1115–1116 | PASS-with-notes | ε comes after (d,m,r,κ,δ) and before f,V, which is ε(d,N,r,κ,δ) with N=m²+1. Using Finset S is equivalent to arbitrary subsets: an infinite separated set contains m²+1 points. `hm : 1≤m` is just N≥2. |
| `effExceptionalSet_cover_volume` | Thm 4.10 l.1134–1139; Thm B l.179–184 | PASS | ε₀ and C come before f and V (ε₀,C(d,m,r,κ)). l.202 says outright that the ε₀ of Thms B and C is uniform in V. ≤ m² closed balls of radius (ε/ε₀)^{1/m²}. Volume ≤ C ε^{2d/m²}. `volume` is Lebesgue (see notes). The Thm B alias at κ=1/2 typechecks (Probe5). |

### Definition audit lines
- **gramEig.** BODY_MATCH OK; PUBLIC_CARRIER OK; WELL_DEFINEDNESS N/A_LITERAL (sorted eigenvalues); CHARACTERIZATION OK but uniqueness is not frozen (D1); CHOICE_INDEPENDENCE OK (Mathlib `sort_roots_charpoly_eq_eigenvalues₀`, plus Probe4); DEFINITION_VERDICT PASS.
- **effExceptionalSet, decayRadius, sigmaSep, gramBeta.** Each one: BODY_MATCH OK; PUBLIC_CARRIER OK (the extended codomains are RULED R8); WELL_DEFINEDNESS N/A_LITERAL; CHARACTERIZATION N/A_LITERAL; CHOICE_INDEPENDENCE N/A; DEFINITION_VERDICT PASS.

## Binder tables
Bins: S = SOURCE, T = TYPING, R = RULED, E = EXCESS. Inner universal premises are counted; existential witnesses are not.

| Theorem | Binders (bin) | S | T | R | E |
|---|---|---|---|---|---|
| gramEig_spec | H, NACG, IPS, N (T); v (S) | 1 | 4 | 0 | 0 |
| decayRadius_lt_top | d (T); hd (R2); f, hf (l.812), t, 0<t, t≤1 (l.825) (S) | 5 | 1 | 1 | 0 |
| Lemma 2.2 | H, NACG, IPS, CompleteSpace (Hilbert, l.323), N (T); v, m, m<N, V, finrank≤m (S); [FiniteDimensional] (R9) | 5 | 5 | 1 | 0 |
| Thm 3.3 | d (T); hd (R2); f, hf, κ, r, 0<κ, κ<1, 0<r, eq:radius, N, N≥2, δ, δ>0, Z, hZ (S; hZ encoded per R9) | 14 | 1 | 1 | 0 |
| Prop 4.1 | d (T); hd (R2), 1≤m (R9); f, hf, m, z, hz, ε, 0≤ε, ε<1, z₀, z₀∈E (S) | 10 | 1 | 2 | 0 |
| Prop 4.6 | d (T); hd (R2); f, hf, m, 1≤m (S) | 4 | 1 | 1 | 0 |
| Thm 4.7 | d (T); 1≤d (R2), FiniteDimensional (R9); m, 1≤m, c, c>0, q, q>0, f, hf, eq:sigma-rate, V, finrank≤m, ε, ε>0, ε≤ε₀ (S) | 14 | 1 | 2 | 0 |
| Prop 4.8 | d (T); hd (R2); f, hf, m, 1≤m (S) | 4 | 1 | 1 | 0 |
| Cor 4.9(1) | d (T); hd (R2), [FiniteDimensional] (R9); f, hf, κ, r, 0<κ, κ<1, 0<r, eq:radius, N, N≥2, δ, δ>0, Z, hZ, V, m, finrank≤m, m²<N (S) | 18 | 1 | 2 | 0 |
| Cor 4.9(2) | d (T); hd (R2), FiniteDimensional (R9); m, 1≤m (=N≥2), κ, r, δ, 0<κ, κ<1, 0<r, δ>0, f, hf, eq:radius, V, finrank≤m, S, S⊆E_ε, S δ-separated (S) | 17 | 1 | 2 | 0 |
| Thm 4.10 | d (T); hd (R2, also Thm B "Fix d≥1" l.180), FiniteDimensional (R9); m, 2≤m, r, κ, 0<r, 0<κ, κ<1, f, hf, eq:radius, V, finrank≤m, ε, ε>0, ε≤ε₀ (S) | 15 | 1 | 2 | 0 |

There is no EXCESS anywhere. Every RULED binder is R2 (approved) or R9 (pending).

## Truth sanity: the proofs against the frozen forms
- **eq:beta arithmetic (Thm 3.3).** From eq:intphi, eq:dual, eq:psinorm and |c_i|² ≥ ‖c‖²/N:
  - ‖F‖² ≥ (‖c‖²/N) · (2s/(N+1))^{4d} / [(2s)^{2d} (1+dN/(2rδ))^{2(N−1)}]
  - = (‖c‖²/N) · (2s/(N+1)²)^{2d} · (1+dN/(2rδ))^{−2(N−1)}, with 2s = 2r/√(2d).
  - Multiplying by κ² (eq:cube) gives exactly eq:beta.
  - The side bounds also check: |ξ_q| ≤ √(2d)·N/(4s) = dN/(2r); Q ⊆ B̄(0,r); ∫_{−s}^{s}(1−|t|/s)^N = 2s/(N+1); ψ̂_i(ν_k) = δ_ik ∫φ by integration by parts with φ ∈ C^{N−1}_c.
- **Thm 4.10 with this β.** Take N=m²+1, so 2(N−1)=2m², and set a=dN/(2r), b=β(1).
  - β(δ) = b((1+a)/(1+a/δ))^{2m²} ≥ bδ^{2m²} for δ≤1.
  - ε₀ = √(b/(4N)) and δ = (ε/ε₀)^{1/m²} ∈ (0,1], so β(δ) ≥ 4Nε².
  - Then Cor 4.9(1) gives Σ dist² ≥ β/2 ≥ 2Nε², while Σ dist² ≤ Nε². This is a contradiction for ε>0.
  - So a maximal δ-separated subset of E_ε has ≤ m² points. The closed δ-balls around it cover E_ε; they in fact cover it with open distance <δ.
  - The constants are C = m²ω_{2d}ε₀^{−2d/m²}, with ε₀ and C independent of f and V. ✓
- **Thm 4.7.** ε₀ = (c/(2(m+1)))^{1/2} contains no d and no q. C = mω_{2d}ε₀^{−2d/q}. The contradiction is 2(m+1)ε² ≤ (m+1)ε². ✓
- **Cor 4.9.** ‖P_z − P_VP_zP_V‖²_HS = 1−‖v‖⁴ ≤ 2dist². End(V) has dim ≤ m², and Lemma 2.2 needs m² ≤ N−1. Part 2 uses ε = √(β/(4N)), which is uniform in f and V. ✓
- **Prop 4.8.** The proof needs N(m) ≥ m, which is `natCast_le_countingFn` in Infra. It also needs Prop 3.9 superadditivity and monotonicity (frozen in Phase 1), and the sup being attained, which holds because the sup is over naturals bounded by m²−1 (m≥2) or equal to 1 (m=1). For K=1, any K' ≥ 1 works. ✓
- **Prop 4.6.** (3)⇒(1): choose 2δ < min distance; a closed δ-ball holds ≤ 1 point. (1)⇒(2): needs Lemma 4.5, and needs a U_ℓ with ≤ m+1 points extended to m+1 distinct points, which uses d≥1. ✓
- **Boundary cases.**
  - d=0 is excluded everywhere: at d=0 `gramBeta` degenerates because √0=0.
  - m=0 is excluded where λ_min needs it.
  - ε=0 is allowed only in Prop 4.1, where the paper uses it.
  - Infinite-dimensional V is excluded by FiniteDimensional.
  - I found no frozen form that is false.

## Non-vacuity (d = 1)
- **Compiled in Probe3, sorry-free:**
  - a unit-norm `f : L2 1` (normalized `indicatorConstLp` of the unit ball);
  - `∃ r>0, ∀ w, ‖w‖≤r → 1/2 ≤ ‖stft f f w‖` (from `continuous_stft` and `stft_self_zero`);
  - a 1-separated `Z : Fin 2 → Phase 1`;
  - independence of `Fin 1 ↦ tfShift z f`;
  - and the conjunction of all the Thm 3.3 / Cor 4.9 / Thm 4.10 hypotheses with κ=1/2, δ=1.
- **Satisfiable by inspection:** V=⊥ is finite-dimensional with finrank 0. Props 4.6 and 4.8 need only a unit f and m≥1. Lemma 2.2 is satisfied by H=ℂ, m=0, V=⊥.
- **Argued, not compiled:** the Thm 4.7 hypothesis eq:sigma-rate. The Gaussian satisfies it with q=m (l.1039, from eq:gauss-k, Phase 3). For m=1: σ_g(1,δ) = 1−e^{−πδ²/2} ≥ (π/2)e^{−π/2}δ² on (0,1].

## Defects (each with a fix)
- **D1 (minor, recommended before freezing; not a semantic error).** The characterization unit for `gramEig` does not state uniqueness, which the audit procedure asks the characterization theorem to cover. Add the theorem below next to `gramEig_spec` and freeze it with it. I compiled it sorry-free in `/tmp/review2/Probe4.lean`, lines 53–76; the proof is there and runs about 20 lines, using `roots_multiset_prod_X_sub_C`, `Multiset.coe_eq_coe`, `List.Perm.eq_of_sortedGE` and `List.ofFn_injective`.
  ```lean
  theorem gramEig_unique {N : ℕ} (v : Fin N → H) (μ : Fin N → ℝ) (hμ : Antitone μ)
      (hchar : (Matrix.gram ℂ v).charpoly = ∏ k, (Polynomial.X - Polynomial.C ((μ k : ℝ) : ℂ))) :
      μ = gramEig v
  ```
  An alternative is to add this as a fourth conjunct of `gramEig_spec`.
- **D2 (minor, cosmetic).** In `decayRadius_lt_top`, `hd : 1 ≤ d` is unused. It produces an `unusedVariables` warning, so the draft does not meet "only `sorry` warnings". The fix is either of:
  - rename the binder to `_hd`, keeping R2 uniform; or
  - drop `hd`. The statement then stays true and becomes strictly stronger, and the proof is unchanged.

## Notes (not defects)
- **Measure.** `volume : Measure (Phase d)` is `measureSpaceOfInnerProductSpace`, i.e. `(stdOrthonormalBasis ℝ (Phase d)).toBasis.addHaar`. I checked this by `rfl` in Probe1. It is Lebesgue measure on Euclidean ℝ^{2d} and `IsAddHaarMeasure`, so the ball-volume scaling used in Thms 4.7 and 4.10 is available.
- **Metric.** `edist = ofReal ∘ dist` and `‖w‖ₑ = ofReal ‖w‖` on `Phase d`, so `closedEBall` with a finite radius is the paper's closed Euclidean ball (R1).
- **Coercions.** `#check` output confirms the real-cast forms `(2:ℝ)*↑d/↑m^2`, `1/q` and `c*δ^(2q)` (rpow). Thm 4.7 binds its own d, and the section `{d}` is not included.
- **Composition (Probe5).** `iInf₂_le` together with Lemma 2.2 at index `⟨m, lt_succ⟩` gives `sigmaSep ≤ Σ dist²`, because `Fin.last m = ⟨m,_⟩` holds by `rfl`. Cor 4.9(1) at N=m²+1 gives β/2 ≤ Σ dist². Lemma 2.2's H is universe-polymorphic and requires CompleteSpace. Cor 4.9's proof can use a finite-dimensional, hence complete, model of the HS space, such as matrices in an orthonormal basis of span{π(z_j)f} ⊔ V.
- **Rulings.**
  - R7: agree. The orientation of G does not affect eigenvalues anyway.
  - R8: agree. No junk value is used in any domain.
  - R9: agree. Without FiniteDimensional, V = L² makes every covering and volume statement false.
  - R10: agree, and it hides no change of meaning. Theorem 3.3's printed form is existential, but l.408 claims explicitly that this β works, Cor 4.9 says "the constant in eq:beta", and the arithmetic checks.
  - R11: agree. l.202 confirms that ε₀ is uniform in V for Thms B and C.
  - R12: acceptable as scope. Recommend recording it in the DEVIATIONS "Scope" table, alongside S-1, the unfrozen source items: Lemma 4.5 (l.975–996), Rem 3.4, Rem 4.11, the remark after eq:beta (β ≥ cδ^{2(N−1)}, l.411), and "E_ε is closed/measurable" (l.818–819).
- **Redundant but harmless.**
  - `0 < gramBeta` in Thm 3.3 follows from the binders.
  - `hm : 1 ≤ m` in Cor 4.9(2) is implied by N ≥ 2 and is not needed for truth: at m=0, E_ε = ∅ for ε<1.
- **Name.** `effExceptionalSet_subset_iUnion_closedBall` actually uses `closedEBall`. This is cosmetic only.

OVERALL: PASS
