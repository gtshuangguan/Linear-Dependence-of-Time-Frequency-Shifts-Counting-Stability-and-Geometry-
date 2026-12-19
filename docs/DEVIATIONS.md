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

## Readings of undetermined text

| # | Where | Reading | Status |
|---|---|---|---|
| I-1 | §1.3 l.249, inner product convention | The source states ⟨·,·⟩ is linear in the first slot; Mathlib's `inner` is conjugate-linear in the first slot, so ⟨f, π(w)g⟩ is `inner ℂ (tfShift w g) f` | SOURCE CONVENTION (translation only) |
