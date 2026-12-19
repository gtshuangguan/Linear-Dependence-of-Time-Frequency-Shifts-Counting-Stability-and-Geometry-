# Deviations ledger (pinned source `source/arxiv_version.tex`, sha256 365cb4a3…dc18)

Deliberate differences between the Lean development and the printed source that
are not defects of the source (errata candidates are in `ERRATA.md`). At release
the two ledgers become `docs/ERRATA-AND-DEVIATIONS.md`. Only the orchestrator
edits this file. Status: RULED (author approval recorded), INTERPRETED, SCOPE,
HARMLESS WEAKENING, HARMLESS STRENGTHENING, SOURCE CONVENTION, or ROUTE (a different
proof of an unchanged frozen statement; no author ruling needed).

Author rulings R1–R6 were approved by Shuang Guan in the project thread on
2026-12-19 ("I agree with the 6 rulings").

## Statement deviations

| # | Where | Lean reads | Effect on the formal statement | Status |
|---|---|---|---|---|
| D-1 (R1) | §1.3 Notation; balls, separation, R_f in §4–5 | Phase space `WithLp 2 (ℝ^d × ℝ^d)` (Euclidean norm), not Mathlib's default sup norm on products | Matches the paper's Euclidean |z|; fixes constants in Theorems B–D | RULED 2026-12-19 |
| D-2 (R2) | Theorem A ("Fix d ≥ 1"); all of §3 | Hypothesis `hd : 1 ≤ d` on every Phase 1 theorem | Required: at d = 0, ℝ^0 is one point of measure 1 and Cor 3.6 and Prop 3.9 are false | RULED 2026-12-19 |
| D-3 (R3) | Thm 3.5 / Theorem A, "#E(f,V)" | `Set.encard` (ℕ∞), not `Set.ncard` | `encard` makes the bound also assert finiteness; `ncard` = 0 on infinite sets would make it vacuous | RULED 2026-12-19 |
| D-4 (R4) | "subspace of dimension m" | `V : Submodule ℂ L²` with `Module.finrank ℂ V = m` | finrank of an infinite-dimensional space is 0, so m ≥ 2 forces finite dimension | RULED 2026-12-19 |
| D-5 (R5) | §3 standing assumption V = span G(f,Λ) vs Thm 3.5 statement | Thm 3.5 frozen for every m-dimensional subspace V; Cor 3.7 recorded as an alias, not a separate anchor | Matches Theorem A; the proof does not use the spanning assumption | RULED 2026-12-19 |
| D-6 (R6) | Definition of N_{d,f}(m), §3 | Supremum taken in ℕ∞ | Finiteness of N_{d,f}(m) is proved (from Theorem A), not built in | RULED 2026-12-19 |

## Proof-route deviations (the frozen statement is unchanged)

| # | Where | What replaces the printed argument | Reason and cost | Status |
|---|---|---|---|---|
| PR-1 | Prop 3.1 proof, L370–L382 (node `prop:indep#expsum`) | From `∑ cᵢ e^{2πi σ(zᵢ,w)} = 0` near `w = 0`: the sum is real-analytic on the connected phase space, so it vanishes everywhere (identity theorem); Dedekind independence of the distinct characters `w ↦ e^{2πi σ(zᵢ,w)}` (σ nondegenerate) gives `c = 0`. The source instead restricts to a generic line and differentiates at 0 (Vandermonde). | Uses Mathlib's `AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero` and `linearIndependent_monoidHom`; avoids choosing a generic direction and iterated derivatives. Same hypotheses and conclusion. | ROUTE (statement unchanged) |
| PR-2 | Prop 3.1 proof, L362–L368 (node `prop:indep#trace`) | The trace of `P_{zᵢ} π(w)` on L² is replaced by `LinearMap.trace` on the finite-dimensional span of the `π(zᵢ)f` and `π(w)π(zᵢ)f` | Same value on these rank-one operators; Mathlib has no trace-class trace on L² | ROUTE (statement unchanged) |
| PR-3 | Thm 3.5 proof, L529–L572 (nodes `thm:count#translate`, `thm:count#pq`) | No translation to make `0 ∈ E`: for any distinct `z₀, z₁ ∈ E` the rank-one map `x ↦ ⟪π(z₀)f, x⟫ π(z₁)f` is expanded in the basis `{P_z}` and paired with `π(w)` (trace on a finite span, as in PR-2), giving `S(w + (z₁ − z₀)) = p(w) S(w)` with `S(w) = ⟪f, π(w)f⟫ = conj V_ff(w)`; the second relation comes from the same lemma with `z₀, z₁` swapped (independent coefficients) rather than from `R*` with conjugated coefficients. | Same two relations up to the conjugation `S = conj V_ff`, which preserves moduli; avoids the translation lemma `E(f, π(z)V) = z + E(f,V)` and a second phase computation. | ROUTE (statement unchanged) |
| PR-4 | Thm 3.5 proof, L578–L589 (nodes `thm:count#analytic`, `ext:reciprocal-exppoly`, `lem:chi.2`) | `q'·p = 1` is proved in the group algebra `AddMonoidAlgebra ℂ (ℝ^{2d} →L[ℝ] ℝ)` (identity theorem plus Dedekind independence, as in PR-1); then `p` is a single term because the frequency group is a ℚ-vector space, hence has unique two-element sums (Mathlib `TwoUniqueSums`), instead of the extreme-frequency argument. Only `k = ±1` is used: `|S(w + δ)| = |c| |S(w)|` at `w = 0` and `w = −δ` with `|S| ≤ 1` forces `|c| = 1` and `|S(δ)| = 1`, so `δ = 0` by Lemma 2.1(2); the source iterates over all `k` and uses vanishing at infinity directly. | Same conclusion; the cited reciprocal-exponential-polynomial fact (Fornasiero–Terzo) is proved in Lean, not assumed. | ROUTE (statement unchanged) |
| PR-5 | Lemma 2.1(4), L300 (node `lem:chi.4`), cited to [Gr01, BAKO20] | Vanishing at infinity of `V_g f` by a half-period trick: for `z ≠ 0` put `w = (2‖z‖²)⁻¹ J z`, so `σ(z,w) = 1/2` and `V_g f(z) = −V_{π(w)g} π(w)f(z)`, whence `2|V_g f(z)| ≤ ‖g − π(w)g‖ ‖f‖ + ‖g‖ ‖f − π(w)f‖ → 0` by strong continuity. | Replaces the cited density argument (C_c dense in L², Riemann–Lebesgue type decay), which Mathlib does not package for the STFT. | ROUTE (statement unchanged) |
| PR-6 | Prop 3.9 proof, L680–L688 (node `prop:superadd#decay`) | Instead of the Gram matrix of `{u_j} ∪ {π(z)v_k}` tending to the identity: for `x ∈ V₁ ∩ π(z)V₂`, expanding in orthonormal bases gives `‖x‖² = |⟪x, x⟫| ≤ ‖x‖² ∑_{j,k} |⟪u_j, π(z)v_k⟫|`, and the sum tends to 0 (Lemma 2.1(4)), so `V₁ ∩ π(z)V₂ = 0` for `|z|` large; then `dim(V₁ + π(z)V₂) = m + n` by the dimension formula. | Same input (the entries tend to 0); avoids determinants and matrix limits. | ROUTE (statement unchanged) |
| PR-7 | Prop 3.9 proof, L663–L704 (node `sec3#N1`) | The suprema `N_{d,f}(m)`, `N_{d,f}(n)` are not shown to be attained: every pair of admissible `Λ₁, Λ₂` is glued far apart, giving `#E(f,V₁) + #E(f,V₂) ≤ N_{d,f}(m+n)` (disjointness from finiteness of `E`: Theorem 3.5 when `dim ≥ 2`, at most one point when `dim ≤ 1`). Existence of an admissible `Λ` of each dimension `m ≥ 1` (needed when one side is empty) is obtained by gluing copies of `{0}`, not from Corollary 3.6. The second assertion uses `N_{d,f}(1) ≥ 1` only. | Same conclusion in ℕ∞ (ruling D-6); no appeal to Corollary 3.6. | ROUTE (statement unchanged) |
| PR-8 | Cor 3.6 proof, L603–L617 (node `cor:ae`) | Closedness: the set of linearly independent `N`-tuples in `L²` is open (Mathlib `isOpen_setOfPred_linearIndependent`) and `zs ↦ (π(zs i) f)_i` is continuous, instead of continuity of the Gram determinant. Measure zero: induction from `N = 0` (`D_0(f) = ∅`) splitting off the first point rather than the last, so the source's separate `N = 1, 2` cases are covered by the general step (the slice over an independent tuple is contained in `E(f,V)`, finite by Theorem 3.5 when `dim V ≥ 2` and at most one point when `dim V ≤ 1`). | Same Tonelli argument; avoids Gram determinants. | ROUTE (statement unchanged) |

## Scope

| # | Where | Decision | Status |
|---|---|---|---|
| S-1 | §2–3 results not among the Phase 1 anchors: Theorem 3.3 (`thm:gram-projections`), Remarks 3.2 and 3.4, Lemma 2.1(3), Lemma 2.2 (`lem:kyfan`) | Not frozen and not graph nodes in Phase 1; they are used only in §4–5 and are deferred to Phase 2. Phase 1 = the six anchors approved on 2026-12-19 (π(z) characterization, Prop 3.1, Thm 3.5, Cor 3.6, Cor 3.8, Prop 3.9). | SCOPE |

## Readings of undetermined text

| # | Where | Reading | Status |
|---|---|---|---|
| I-1 | §1.3 l.249, inner product convention | The source states ⟨·,·⟩ is linear in the first slot; Mathlib's `inner` is conjugate-linear in the first slot, so ⟨f, π(w)g⟩ is `inner ℂ (tfShift w g) f` | SOURCE CONVENTION (translation only) |
