# Independent audits of the update of 23 December 2026

Two independent reviewers (Claude Sonnet 5.6), neither of whom wrote the proofs: one checked the
statements against the draft (sha256 `b62d729daccbd4a58a713795a115bc911c846c2bb7c8dd5df4cb2de920d62328`),
the other checked the proofs. Both were asked to refute. Verdicts: PASS_WITH_NOTES and
PASS_WITH_NOTES, no FAIL. The reports are reproduced below, after the resolutions.

## Resolutions

- Statement audit, uncovered assertions 1, 2 and 5: added after the audit. `exceptionalSet_fourPoint`
  now also states dim V = 3 and E_ess(g,Λ) = {0}, and `tendsto_countingFn_div` also states
  N_{d,f}(m) = m for m ≥ 1 in the independent case. Both only add conclusions.
- Recheck of these two amended statements by a third reviewer (Claude Sonnet 5.6):
  `tendsto_countingFn_div` PASS; `exceptionalSet_fourPoint` PASS_WITH_NOTES (conditional on
  0 ∈ E(g,V), as disclosed). Axioms of both: `propext`, `Classical.choice`, `Quot.sound`.
- Kernel replay after the last change: `lake env leanchecker` on each of the 31 new modules, all
  with exit code 0.
- Full `lake build` of the library with the new modules (20172 jobs, including TauCeti and the
  vendored PaperLib): success. Every public theorem, old and new, uses only `propext`,
  `Classical.choice` and `Quot.sound`.
- Uncovered assertion 3, (3.6): it is `HRT.tfShift_comm` in `HRTLean/Infra/TFShift.lean`, a
  recollection from Section 2 used in the proofs. Assertion 4 is a remark without a formal statement.
- Eleven-point set I: taken from [13, Eq. (8.2)], see R35 in the proposal.
- Proof audit: `HRTLean.lean` now imports the new modules, and the unused instance argument of
  `sq_mul_card_le_finrank_span` is removed.

---

# Statement audit: HRTLean/Proposed (17 theorems, 4 definitions)

Scope: statements only, not proofs. Source: the draft of 23 December 2026. Short names are used for the Lean declarations.

Checks made across the board:
- sympForm is x·v − y·u (paper §2.1).
- tfShift(a,b) = M_b T_a. A direct computation gives π(z)π(w) = e^{-2πiω(z,w)} π(w)π(z), which matches (3.6).
- The coercions ℕ∞ → ℝ≥0∞, ℤ → ℝ and `p.2/2` were checked by `#check` to be the honest ones (real division).
- The eleven pairs in the twelve-point theorem are distinct (`decide`).

| Declaration | Paper place | Verdict | Notes |
|---|---|---|---|
| sympForm (def) | §2.1, p.6 | PASS | Sign and normalisation match. |
| phasePt (def) | points of R², d=1 | PASS | (x,y) = (time, frequency). |
| essExceptionalSet (def) | §1.1 p.3, p.14 | PASS_WITH_NOTES | z∉Λ, all coefficients nonzero. Also defined for dependent G(f,Λ), where it means "some relation with all coefficients nonzero". This agrees with the paper in the independent case (disclosed, harmless). |
| essCountingFn (def) | p.15 | PASS | #Λ=m and independent. The sup is in ℕ∞; attainment is stated in essCountingFn_attained. The empty sup (0) cannot occur for f≠0. |
| mem_essExceptionalSet_iff | §1.1 p.3 "Equivalently" | PASS | Has z∉Λ, dependence of Λ∪{z}, and independence of every proper subset. The independence hypothesis is the paper's. |
| exists_int_sympForm_eq | Lemma 3.8 | PASS | Pointwise Λ₁+Λ₂, unique-representation hypothesis and conclusion all match. No extra hypothesis. |
| linearIndepOn_tfShift_of_card_le_three | p.13, first fact [20] | PASS | ≤3 and every d; a harmless strengthening. |
| linearIndepOn_tfShift_of_collinear | p.13, second fact | PASS | Every d; Collinear over ℝ. |
| linearIndepOn_tfShift_of_lattice | Linnell [27] | PASS | A translate of a discrete ℤ-submodule. A lower-rank discrete group lies in a full lattice, so this is no stronger than the lattice form. |
| four_le_finrank_gaborSpan | Thm 3.9, first assertion | PASS | d=1, f≠0, five distinct points. |
| countingFn_three | Thm 3.9, cases | PASS | The two hypotheses are exact complements. |
| iSup_countingFn_three | Thm 3.9, "sup = 4" | PASS_WITH_NOTES | Weaker than the paper by design: gives sup ≤ 4 and "sup = 4 iff a four-point counterexample exists". Existence is cited from [36],[7] and not formalised. The index f≠0 is nonempty and the equivalence is not trivial. |
| exceptionalSet_diff_of_card_eq_three | p.13, consequences | PASS | At most one point, and E\Λ = E_ess. |
| exceptionalSet_of_four_dependent | p.13, consequences | PASS | Any three of the four points; E equals Λ. |
| countingFn_two_and_lower_bound | p.14 top | PASS | The hypothesis "some four shifts are dependent" covers the paper's counterexample window (slightly more general). m+m/3 uses natural-number floor division. |
| tendsto_countingFn_div | p.14 | PASS | Existence, equality with the sup over m≥1, and both cases. "Limit in [1,∞]" follows from the exhaustive cases (1 or ∞). |
| essExceptionalSet_eq_singleton | Prop. 3.10 | PASS | extremePoints of the convex hull = vertices; the quantifier over w is correct; every d (allowed). Satisfiability of hz under the lattice hypothesis needs a counterexample window (cited literature), as in the paper. |
| essExceptionalSet_twelvePoint | p.15 after Prop. 3.10; Ex. 6.1 | PASS_WITH_NOTES | Conditional on 0∈E_ess (cited [13]). The paper does not list I, so it cannot be checked against [13, (8.2)] from here. It is consistent with the paper: 11 points; hull vertices (0,−4),(0,1),(−1,2),(−1,−3); differences (0,5/2), (1,−1/2). The eleven dots of Figure 2 (read by eye) match: m=0, n∈{−4,−2,−1,0,1}; m=−1, n∈{−3..2}. |
| essCountingFn_attained | p.15, "The maximum exists" | PASS | Attained and finite; N^ess+m ≤ N. |
| essCountingFn_three | p.15 | PASS | N^ess+3 = N and N^ess ∈ {0,1}. |
| exceptionalSet_fourPoint | Ex. 6.2, first paragraph | PASS_WITH_NOTES | Conditional on 0∈E(g,V) (cited [36]). Points match. The paper's "dim V = 3" is not in the conclusion (it follows from linearIndepOn_tfShift_of_card_le_three but is not stated). g∈S(R) is rightly not assumed. |

## Assertions with no Lean counterpart
1. Ex. 6.2: "Then dim V = 3". No statement; an easy corollary of the three-shift independence.
2. p.14: "in the first case N_{d,f}(m) = m for every m ≥ 1". No Frozen or Proposed statement; only an internal lemma at HRTLean/Provider/CountingLimit.lean:98.
3. (3.6) itself (a recall from §2): no Frozen or Proposed statement. It exists as `tfShift_comm` in HRTLean/Infra/TFShift.lean:172, and its sign agrees.
4. §1.1 remark "this notion depends on the choice of Λ": no counterpart.
5. §1.1, four-point example, "η₀ is the only essential exceptional point, and the only point of E\Λ": not stated as one theorem. It follows from exceptionalSet_fourPoint with exceptionalSet_diff_of_card_eq_three.

Not counted: steps inside proofs (e.g. m_n ≤ a_n − a_{n−1} and independence of the translated relations on p.14; ω(z_j,z_k)∈Z in the proof of Thm 3.9), remarks on what an argument does not give, and the open questions on p.15.

## Overall verdict
PASS_WITH_NOTES. No FAIL. No unintended extra hypothesis, vacuity or sign error found. The conditional forms (sup = 4, four-point, twelve-point) are weaker than the paper exactly where it relies on cited, unformalised results.

---

# Proof audit: 17 proposed theorems (refute-first)

## Verdicts
| HRT.<name> | verdict | note |
|---|---|---|
| linearIndepOn_tfShift_of_lattice | PASS | |
| linearIndepOn_tfShift_of_collinear | PASS | |
| linearIndepOn_tfShift_of_card_le_three | PASS | |
| exists_int_sympForm_eq | PASS | |
| mem_essExceptionalSet_iff | PASS | |
| essExceptionalSet_eq_singleton | PASS | every d; that hz ever holds is not established in Lean (it needs a dependent system) |
| essCountingFn_attained | PASS | "≤ N - m" is stated as essCountingFn + m ≤ countingFn |
| essCountingFn_three | PASS | |
| four_le_finrank_gaborSpan | PASS | |
| countingFn_three | PASS | |
| countingFn_two_and_lower_bound | PASS | the lower bound is conditional on a dependent 4-tuple, as stated |
| exceptionalSet_diff_of_card_eq_three | PASS | |
| exceptionalSet_of_four_dependent | PASS | conditional on a dependent 4-tuple, as stated |
| iSup_countingFn_three | PASS_WITH_NOTES | existence of a dependent quadruple ([36],[7]) is not formalized; only "≤4, and =4 iff exists" (documented) |
| tendsto_countingFn_div | PASS | |
| exceptionalSet_fourPoint | PASS_WITH_NOTES | relative to h0 : 0 ∈ E(g,V); satisfiability rests on [36] (documented) |
| essExceptionalSet_twelvePoint | PASS_WITH_NOTES | relative to h0 : 0 ∈ E_ess(f,Λ); satisfiability rests on [13] (documented) |

## 1. Axioms
`#print axioms` (collectAxioms) on all 17 HRT.<name> and all 17 HRT.Provider.<name>: exactly propext, Classical.choice, Quot.sound.
The same holds for every constant declared in RelationGrowth and the 9 new Provider modules.

## 2. Forbidden constructs
None of sorry/admit/axiom/native_decide/implemented_by/extern/unsafe/set_option/notation/macro/attribute/local in the new files.
One instance: `instUniqueSumsPhase : UniqueSums (Phase d)` (Prop-valued, proved; uses a local `Module ℚ`; cannot change a meaning).
`@[expose]`: provider defs `ee`, `cocyc` (they occur in no statement) and the public sections of the 4 Proposed/Defs files.
All 10 Infra/Provider files and 21 Proposed files re-elaborate with exit 0 (style warnings only); oleans are not older than sources.
Note: the umbrella HRTLean.lean does not import any of the new modules.

## 3. Statement types and instances
For all 17, the types of HRT.x and HRT.Provider.x are syntactically identical (hence defeq), with no universe parameters or extra hypotheses.
Elaborated statements: DiscreteTopology L uses instTopologicalSpaceSubtype over WithLp.instProdTopologicalSpace (standard);
ℕ∞ ⨆ uses instCompleteLinearOrderENat; ℝ≥0∞ division is ENNReal.instDivInvMonoid; topology ENNReal.instTopologicalSpace;
convex hull and extreme points are Mathlib's over ℝ. The instance constants listed from the 17 types and the core definitions include no project instance.

## 4. Unused hypotheses
Checked 100 theorems of the new modules (binder occurs in neither proof term nor conclusion) plus linters.
Only `[DecidableEq ι]` in `sq_mul_card_le_finrank_span` is unused (harmless instance).
The linter also notes `[DecidableEq G]` in `eq_zero_of_twisted_relation` is absent from the type (used by the proof; harmless).
No mathematical hypothesis is unused.

## 5. Key arguments (read, no gap found)
- RelationGrowth: unique sums make the translated relations independent, so dim span ≤ #(T+S) - #T; twisted translates of a nonzero ℓ² solution have a large diagonal, giving dim ≥ α²/N·#(T+S); hence #(nS) ≤ (1-α²/N)#((n+1)S), contradicting #(nS) ≤ (n+1)^#S.
- LatticeIndependence: ∫|V_f f|² < ∞ gives a translate z near 0 with V_f f(z) ≠ 0 and square-summable along z+L; a relation, translated and tested against f, is a twisted equation for μ ↦ V_f f(z+μ) extended by 0, which the growth lemma kills.
- CollinearIndependence: a chirp e(q) turns shifts along a line with a ≠ 0 into translations (identity q(x-ta)+αt² = q(x)+t b·x checked by hand), Fourier gives an exponential sum, which is nonzero a.e.; a = 0 is direct.
- Integrality (Lemma 3.8): π(w)π(z)f is expanded in both orders; independence on Λ1+Λ2 and the uniquely represented l0+m0 force e(ω(z-l0, w-m0)) = 1.
- Five points: if dim ≤ 3, a hull vertex p and the lemma give ω(z-p, w-p) ∈ ℤ for all z,w in Λ; then Λ is collinear or lies in a translate of a discrete dual lattice in ℝ², so is independent, a contradiction.
- Limit: if all systems are independent then N(m) = m; otherwise the growth bound shows N(m)/m is unbounded and superadditivity gives the limit ∞, equal to the supremum.
No misleading definition found: essExceptionalSet, essCountingFn, sympForm, phasePt, countingFn mean what their docstrings say.

## 6. Non-vacuity (scratch /tmp/audit-proof/c.lean, compiles with exit 0)
- a nonzero f ∈ L²(ℝ) exists (indicator of the unit ball);
- essExceptionalSet f ∅ = ∅ for f ≠ 0;
- sympForm (phasePt 1 0) (phasePt 0 1) = 1, and the swapped pair gives -1;
- the lattice theorem applied to span ℤ {(1,0),(0,1)} gives an independent system on 4 distinct points;
- ∃ f ≠ 0 with countingFn f 2 = 2.

## Overall
PASS_WITH_NOTES: the proofs prove the stated theorems; the notes are documented conditionality on literature results and the missing umbrella imports.
