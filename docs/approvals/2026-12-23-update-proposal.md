# Update of 23 December 2026: statements for author approval

Status: APPROVED by the author on 2026-12-23 and frozen (record: `docs/approvals/2026-12-23-update.md`).
The links now point to the frozen files. Every theorem below is already proved in Lean, without `sorry` and
with the standard axioms only. The independent review found no failure
(`docs/audits/2026-12-23-update-audit.md`).

Source: the authors' draft of 23 December 2026 (37 pages, PDF, sha256
`b62d729daccbd4a58a713795a115bc911c846c2bb7c8dd5df4cb2de920d62328`). The draft is not in this
repository. Places are given by the numbers of the draft. Compared with the pinned version
`source/arxiv_version.tex`, Sections 4 and 5 state the same results; the new material is the
definition of essential exceptional points in Section 1.1 and the part of Section 3 from (3.6) on.

## Anchors proposed

| Lean name (namespace `HRT`) | Content | Place | Kind | File |
|---|---|---|---|---|
| `sympForm` | ω((x,y),(u,v)) = x·v − y·u | §2 | definition | [`Defs/SympForm.lean`](../../HRTLean/Frozen/Defs/SympForm.lean) |
| `phasePt` | the point (x, y) of ℝ² | notation | definition | [`Defs/PhasePt.lean`](../../HRTLean/Frozen/Defs/PhasePt.lean) |
| `essExceptionalSet` | E_ess(f,Λ), essential exceptional points | §1.1, §3 | definition | [`Defs/EssExceptionalSet.lean`](../../HRTLean/Frozen/Defs/EssExceptionalSet.lean) |
| `essCountingFn` | N^ess_{d,f}(m) | end of §3 | definition | [`Defs/EssCountingFn.lean`](../../HRTLean/Frozen/Defs/EssCountingFn.lean) |
| `mem_essExceptionalSet_iff` | "Equivalently, G(f, Λ ∪ {z}) is linearly dependent, whereas each of its proper subsets is linearly independent" | §1.1 | theorem | [`EssCharacterization.lean`](../../HRTLean/Frozen/EssCharacterization.lean) |
| `linearIndepOn_tfShift_of_lattice` | Linnell's theorem for (translates of) lattices, cited as [27] | §3 | theorem (cited fact, proved here) | [`LinnellLattice.lean`](../../HRTLean/Frozen/LinnellLattice.lean) |
| `linearIndepOn_tfShift_of_collinear` | shifts at collinear points are independent | before Thm 3.9 | theorem (cited fact, proved here) | [`CollinearShifts.lean`](../../HRTLean/Frozen/CollinearShifts.lean) |
| `linearIndepOn_tfShift_of_card_le_three` | three distinct shifts are independent, cited as [20] | before Thm 3.9 | theorem (cited fact, proved here) | [`ThreeShifts.lean`](../../HRTLean/Frozen/ThreeShifts.lean) |
| `exists_int_sympForm_eq` | ω(z − λ₀, w − μ₀) ∈ ℤ | Lemma 3.8 | theorem | [`SympInteger.lean`](../../HRTLean/Frozen/SympInteger.lean) |
| `four_le_finrank_gaborSpan` | five distinct shifts span dimension at least 4 (d = 1) | Thm 3.9 | theorem | [`FiveShifts.lean`](../../HRTLean/Frozen/FiveShifts.lean) |
| `countingFn_three` | N_{1,f}(3) = 4 or 3 | Thm 3.9 | theorem | [`CountingFnThree.lean`](../../HRTLean/Frozen/CountingFnThree.lean) |
| `iSup_countingFn_three` | sup_f N_{1,f}(3) ≤ 4, with equality iff a four-point counterexample exists | Thm 3.9 | theorem, relative to [36, 7] | [`CountingFnThreeSup.lean`](../../HRTLean/Frozen/CountingFnThreeSup.lean) |
| `exceptionalSet_diff_of_card_eq_three` | E(f,V) ∖ Λ has at most one point, and it is essential (#Λ = 3) | after Thm 3.9 | theorem | [`ThreePointSpan.lean`](../../HRTLean/Frozen/ThreePointSpan.lean) |
| `exceptionalSet_of_four_dependent` | E of the span of any three of four dependent shifts is those four points | after Thm 3.9 | theorem | [`FourDependent.lean`](../../HRTLean/Frozen/FourDependent.lean) |
| `countingFn_two_and_lower_bound` | N_{1,f}(2) = 2, and N_{1,f}(m) ≥ m + ⌊m/3⌋ in the dependent case | after Thm 3.9 | theorem | [`CountingFnLower.lean`](../../HRTLean/Frozen/CountingFnLower.lean) |
| `tendsto_countingFn_div` | lim N_{d,f}(m)/m = sup N_{d,f}(m)/m, equal to 1 or ∞ | §3 | theorem | [`CountingLimit.lean`](../../HRTLean/Frozen/CountingLimit.lean) |
| `essExceptionalSet_eq_singleton` | E_ess(f,Λ) = {z} | Prop 3.10 | theorem | [`EssUnique.lean`](../../HRTLean/Frozen/EssUnique.lean) |
| `essExceptionalSet_twelvePoint` | the origin is the only essential exceptional point of the twelve-point example | after Prop 3.10 | theorem, relative to [13] | [`TwelvePoint.lean`](../../HRTLean/Frozen/TwelvePoint.lean) |
| `essCountingFn_attained` | the maximum N^ess_{d,f}(m) exists and is at most N_{d,f}(m) − m | end of §3 | theorem | [`EssCounting.lean`](../../HRTLean/Frozen/EssCounting.lean) |
| `essCountingFn_three` | N^ess_{1,f}(3) = N_{1,f}(3) − 3 ∈ {0,1} | end of §3 | theorem | [`EssCountingThree.lean`](../../HRTLean/Frozen/EssCountingThree.lean) |
| `exceptionalSet_fourPoint` | dim V = 3, E(g,V) = {0,p₁,p₂,p₃}, N_{1,g}(3) = 4 | Example 6.2 | theorem, relative to [36] | [`FourPoint.lean`](../../HRTLean/Frozen/FourPoint.lean) |

## Rulings requested

- **R30 Lattices.** "Contained in a translate of a lattice" is: all points lie in `z₀ + L`, where
  `L` is a ℤ-submodule of phase space with the discrete topology. This includes full-rank lattices.
- **R31 Cited facts and dimensions.** The three facts that the paper cites or states without proof
  (Linnell for lattices, three points, collinear points) are proved, in every dimension d. Lemma 3.8
  and Proposition 3.10 are also stated for every d; the paper states Proposition 3.10 for d = 1.
- **R32 Dependence.** "Some four distinct shifts of f are linearly dependent" is: there is a
  `Finset` of four points on which `z ↦ π(z) f` is not `LinearIndepOn`. The value
  sup_f N_{1,f}(3) = 4 uses the counterexamples of [36] and [7], which are not formalized; the Lean
  statement is that the supremum is at most 4, and equals 4 if and only if such an f exists.
- **R33 Essential exceptional points.** `essExceptionalSet f Λ` is defined for every finite Λ. For
  linearly independent G(f,Λ), the case of the paper, the coefficients are unique. `essCountingFn` is
  a supremum in ℕ∞, and `essCountingFn_attained` says that it is a finite maximum.
- **R34 The limit.** The quotient N_{d,f}(m)/m and its limit are taken in [0,∞], the supremum is over
  m ≥ 1, and d ≥ 1 is assumed as in R2.
- **R35 The two examples.** The windows of [13] and [36] are not formalized. The twelve-point
  statement assumes that the origin is an essential exceptional point relative to Λ, and Example 6.2
  assumes 0 ∈ E(g,V); both are the results of the cited papers. The draft does not print the
  eleven-point index set I, so it was taken from [13, Eq. (8.2)] (arXiv 2608.05044):
  (0,−4), (0,−2), (0,−1), (0,0), (0,1), (−1,−3), (−1,−2), (−1,−1), (−1,0), (−1,1), (−1,2). Its hull
  has the four vertices that the draft names. The provider also covers every I between those vertices
  and the lattice points of their hull (`HRT.Provider.essExceptionalSet_twelvePoint_of_subset`).
- **R36 Vertices.** "Vertex of the convex hull" is `Set.extremePoints ℝ (convexHull ℝ Λ)`.

## Proof routes that differ from the draft

- **PR-24 Linnell for lattices** (cited as [27]). Elementary proof. A relation with coefficients
  c_s ≠ 0 (s ∈ S) turns, for almost every small z, into a twisted convolution equation for the
  square-summable sequence μ ↦ V_f f(z + μ) on L. The translates of the relation over n·S are
  linearly independent, so a nonzero solution would force #(n·S) ≤ q #((n+1)·S) with a fixed q < 1,
  against #(n·S) ≤ (n+1)^#S.
- **PR-25 Collinear points and three points.** A chirp turns the shifts along a line into
  translations, the Fourier transform turns those into an exponential sum in ⟨a, ξ⟩, and that sum
  vanishes only on a null set. Three points are collinear or lie in a translate of a discrete
  subgroup.
- **PR-26 The limit.** The independence of the translated relations comes from Mathlib's `UniqueSums`
  instead of a linear functional with distinct values, the growth bound is #(n·S) ≤ (n+1)^#S, and the
  limit is obtained directly from superadditivity instead of Fekete's lemma.

## Not included

- Remark 3.7 (tensor products and N_{d,f^⊗d}(3^d) ≥ 4^d), which was already in the pinned version and
  is not formalized.
- The existence of the four-point and twelve-point counterexamples ([36], [7], [13]).
- The numerical statements of Section 6.
