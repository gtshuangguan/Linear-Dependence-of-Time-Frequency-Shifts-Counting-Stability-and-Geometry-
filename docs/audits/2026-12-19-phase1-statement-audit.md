# Pre-freeze statement audit, Phase 1 (2026-12-19)

Auditor: independent reviewer agent (did not write the code), refute-first, following
`lean-statement-audit`. Inputs: source sha256 365cb4a3…dc18; draft
`docs/approvals/2026-12-19-Phase1Draft.lean.txt` (then `review/Phase1Draft.lean`).

## Verdicts
| Declaration | Paper | Verdict |
|---|---|---|
| `Rd`, `L2`, `Phase` | l.72, 244–247 | PASS (Lebesgue measure; Euclidean norm on Phase; product topology) |
| `character`, `modulation`, `translation` | l.74 | PASS |
| `tfShift`, `tfShift_apply_ae` | l.72–74 | PASS (π(a,b) = M_b ∘ T_a; a.e. characterization proved) |
| `stft` | l.284, l.249 | PASS (linear in f, conjugate-linear in g, the paper's convention) |
| `exceptionalSet` | l.83 | PASS |
| `projTF` | l.251, 350 | PASS (idempotent, self-adjoint, range = span; probe) |
| `gaborSpan` | l.94, 97 | PASS |
| `countingFn` | l.641–644 | PASS (ℕ∞ sup; index nonempty on the source domain) |
| `dependentTuples` | l.596–599 | PASS |
| `projTF_linearIndependent` (Prop 3.1) | l.349–351 | PASS |
| `exceptionalSet_encard_le` (Thm 3.5) | l.514–523, 150–154 | PASS |
| `dependentTuples_isClosed_measure_zero` (Cor 3.6) | l.595–601 | PASS |
| `ceil_sqrt_le_finrank_gaborSpan` (Cor 3.8) | l.633–635 | PASS |
| `countingFn_superadditive` (Prop 3.9) | l.654–660 | PASS |

Binders: every theorem binder classified SOURCE, TYPING or RULED (R2); EXCESS = 0.
Non-vacuity probes: a unit-norm f in L²(ℝ¹); a 2-dimensional subspace of L²(ℝ¹).
R2 premise confirmed: at d = 0 the volume on `Rd 0` is a Dirac mass.

## Notes (not defects)
- (a) Cor 3.7 alias (R5) lives in the manifest and ledger only, not as a Lean alias.
- (b) The inner-product convention is stated in the source (l.249), so ledger item I-1
  is a source convention rather than undetermined text.
- (c) `hd` is needed only for Cor 3.6 and Prop 3.9; elsewhere it is a harmless weakening
  covered by R2.
- (d) Values outside the paper's domain (m = 0, f = 0) are the formula's literal values;
  no frozen theorem uses them.
- (e) Cor 3.6 is stated over ordered tuples; equivalent under Lebesgue measure.

OVERALL: PASS
