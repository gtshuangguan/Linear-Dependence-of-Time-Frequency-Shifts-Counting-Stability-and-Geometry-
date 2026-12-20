# Global root-closure review: global-review-2 (Section 5 roots)

Reviewer tag: global-review-2. Date: 2026-12-20. Graph: DEPGRAPH-stripped.md (GRAPH_VERSION 4,
131 nodes). Root set: prop:gauss-nondeg, thm:global, thm:global#loj, prop:gauss-hausdorff,
prop:gauss-hausdorff#loj, prop:gauss-hausdorff#sharp, prop:ellipsoid, cor:total-volume,
sec5.2#gauss-shift-order, sec5.2#hermite-M0, sec1#H1-weak, sec5.2#Vm-dim.
Union of the closures (DEPS and every ROUTES, followed transitively): 89 nodes.

Summary: no major (topology) error found. Every root is an author-frozen anchor whose frozen
declaration matches the recorded statement fields in strength and quantifier order. Defects are
minor: a systematic omission of the positivity of existential constants in SOURCE_QUANTIFIERS
(finding S1, 13 nodes), missing direct edges or gap markers on five nodes, two cited displays
not modeled as externals, and coverage gaps in the Theorem D discussion and Section 6 prose.

## 1. Source spans read

- arxiv_version.tex: L1-L1521 read in full (the file ends at L1521 without a newline).
  Read closely against the graph: L72-L75, L204-L230, L232-L238, L249-L342, L349-L383,
  L395-L498, L514-L590, L811-L829, L871-L958, L960-L970, L1134-L1165, L1176-L1404,
  L1407-L1512.
- DEPGRAPH-stripped.md: header, all 89 node blocks of the closure, generated sections.
- DEPGRAPH_COVERAGE.md: every item, with full blocks for the 39 items in my scope.
- DEVIATIONS.md: in full (D-1..D-26, PR-1..PR-23, S-1..S-4, I-1).
- Frozen Lean, docstring and signature only, cut at the proof marker: Frozen/Thm51.lean,
  Thm51Loj.lean, Prop52Rate.lean, Prop52RateLoj.lean, Prop52Sharp.lean, Prop53.lean,
  Cor54.lean, Prop55.lean, GaborSpanGaussOrder.lean, HermiteM0.lean, MemH1IffLineDeriv.lean,
  FinrankHermiteSpan.lean, NormGaussWin.lean, Thm35.lean, Lemma22.lean, Thm43.lean,
  Prop42Lower.lean, Prop31.lean, GramEigSpec.lean. Definition statements in Frozen/Defs:
  Lojasiewicz, HermiteSpan, GaborSpan, EffExceptionalSet, ExceptionalSet, MemH1, NondegMatrix,
  Ellipsoid. Nothing under Provider, Infra or vendor; no proof body, README, audit, approval,
  manifest or proof-status material was opened.

Structural checks run over the closure (all clean): every DEPS/ROUTES target exists; every
ROUTES entry is KIND route with ROUTE_FOR naming its owner and vice versa; no external node has
DEPS or ROUTES; the EDGE targets of every node equal its DEPS plus ROUTES; every EDGE has three
fields; all 35 FROZEN_ANCHORS have FROZEN_FILE/DECL/ANCHOR_ID/ABI_SHA256 filled and every other
node has all four set to `-`; FROZEN_DECL names match the theorem names in the frozen files.

## 2. Root verdicts

| root | verdict | identity, four fields, closure |
|---|---|---|
| prop:gauss-nondeg | PASS | Prop55 matches; any finite Lambda per R17; both routes complete |
| thm:global | FAIL | minor S1: C > 0, eps_0 > 0 missing in QUANTIFIERS; Thm51 matches |
| thm:global#loj | FAIL | minor S1, and CONSTANT_SCOPE omits eps_0(f,V); Thm51Loj matches |
| prop:gauss-hausdorff | FAIL | minor S1 (C, eps_0 positivity); Prop52Rate matches; closure ok |
| prop:gauss-hausdorff#loj | FAIL | minor S1; Prop52RateLoj matches; PR-21 route complete |
| prop:gauss-hausdorff#sharp | FAIL | minor S1: c > 0, eps_1 > 0 missing; Prop52Sharp matches |
| prop:ellipsoid | PASS | Prop53 matches (exists rho, U in nhds inside ball); routes complete |
| cor:total-volume | PASS | Cor54 matches; DEPS prop:ellipsoid, thm:count, sec5#Eeps-limit |
| sec5.2#gauss-shift-order | FAIL | minor S1: c, C, eps_0 > 0 missing; lower bound only at L234 |
| sec5.2#hermite-M0 | PASS | HermiteM0 matches (d = 1, V_m read as hermiteSpan, R28) |
| sec1#H1-weak | PASS | MemH1IffLineDeriv matches the L204 weak-derivative definition (R19) |
| sec5.2#Vm-dim | FAIL | minor: dim V_m = m is never stated; NOTE wrong, no SOURCE_GAP |

Counts: 12 roots; 5 PASS, 7 FAIL (all minor).

Field reconstruction notes (from the source, compared with the graph):
- thm:global: hyps d >= 1, norm(f) = 1, m >= 2, dim V = m, E nonempty (L1179, L1187),
  0 < kappa < 1, r > 0, (eq:radius) (L396-L398, L1201); quantifiers C(d,m,r,kappa) > 0 before
  f, V, then eps_0(f,V) > 0 (L1201, L232); conclusion d_H <= C eps^{1/m^2}, 0 < eps < eps_0.
- prop:gauss-hausdorff: hyps d >= 1, m >= 2, dim V = m, E(g_d,V) nonempty (L1297); C(d,m) > 0
  before V, eps_0(V) > 0; conclusion d_H <= C eps^{1/m}. Sharpness (L1301, L214-L216): over
  m-dimensional V in every d >= 1 (D-23 reading).
- prop:ellipsoid: hyps as Section 5 plus f in H^1, abs(x) f in L^2, z_0 in E, M positive
  definite (L1357); "every sufficiently small U" = exists rho > 0, all U inside the ball (R21).
- cor:total-volume (L1380-L1383), prop:gauss-nondeg (L1393, strengthened by R17),
  sec5.2#gauss-shift-order (L234, L969, L1404, R27), sec5.2#hermite-M0 (L1404, R28),
  sec1#H1-weak (L204, R19), sec5.2#Vm-dim (L961, implicit; R28): fields agree with the
  source under the cited rulings, except as listed.

## 3. Node table (89 nodes)

| node | verdict | reason |
|---|---|---|
| cor:gauss-measure.bound | FAIL | minor S1: eps_0 > 0 and C > 0 missing; DEPS and edges correct |
| cor:measure#beta | PASS | beta(delta) >= beta(1) delta^{2m^2} and eps_0 choice match L1142-L1148 |
| cor:total-volume | PASS | root; finiteness from thm:count, containment from sec5#Eeps-limit |
| eq:Rk | PASS | L933-L935 integral form and bound; SOURCE_GAP correctly marked |
| eq:first-order | FAIL | minor: SOURCE_CONCLUSION vague ("first-order expansion"); DEPS fine |
| eq:fock-orth | FAIL | minor: cited standard fact (L899) modeled as display, not external |
| eq:hermite-coef | FAIL | minor: cited standard fact (L899) modeled as display, not external |
| eq:stft-shift | PASS | L1224-L1226 verified from the L364 computation; dep sec2.1#weyl |
| ext:exppoly-indep | PASS | uncited fact at L1401; statement matches the use |
| ext:hermite-onb | PASS | L895-L899 ONB assertion; consumed only by source routes |
| ext:hrt96 | PASS | L876 citation, uncited use at L1397; only consumer the source route |
| ext:kyfan | PASS | [Fan49] at L337; consumed only by lem:kyfan#fan |
| ext:lojasiewicz | PASS | L1234 citations; statement implies the frozen D-22 proposition |
| ext:moyal | PASS | [Gr01, Thm 3.2.1] at L311, used at L1215 |
| ext:poincare-separation | PASS | named at L926; common DEP of both Prop 4.2 routes |
| ext:reciprocal-exppoly | PASS | cited p.302; NOTE records the L581 argument (open q. 3) |
| ext:riemann-lebesgue | PASS | named at L1232; source route of Thm 5.1 only |
| ext:strong-continuity | PASS | uncited at L1330 (modulations); statement covers the use |
| lem:chi.1 | PASS | V_ff(0) = 1; trivial, documented in NOTE |
| lem:chi.2 | PASS | L303 argument: weyl and lem:chi.4 |
| lem:chi.4 | PASS | C_0 property; two routes; consumed by sec5#Eeps-limit at L1187 |
| lem:chi.4#cited | FAIL | nit: citation-only route; citation not an external node |
| lem:chi.4#pr5 | PASS | PR-5 deps strong continuity and weyl, as the row says |
| lem:kyfan | PASS | Lemma22 matches; used in L^2(Q) at L1245-L1247 with dim <= m^2 |
| lem:kyfan#fan | PASS | ttstar, ext:kyfan, gram-eig; edge to L328 for the first inequality |
| lem:kyfan#pr9 | PASS | PR-9 needs only the eigen-characterization |
| lem:kyfan#ttstar | PASS | L333-L335; SOURCE_GAP marked |
| prop:ellipsoid | PASS | root, see section 2 |
| prop:ellipsoid#KM-volume | PASS | L1373 unproved volume formula; SOURCE_GAP marked |
| prop:ellipsoid#fourier | PASS | PR-19 uses only the composition law beyond Mathlib inputs |
| prop:ellipsoid#source | PASS | eq:first-order, M-ident, KM-volume cover L1365-L1373 |
| prop:gauss-eig#hermite | PASS | L911-L926: hermite-coef, fock-orth, weyl, ONB |
| prop:gauss-eig#moments | PASS | PR-15: gauss-moments and weyl |
| prop:gauss-eig.lower | PASS | Prop42Lower matches; common DEPS needed by both routes |
| prop:gauss-hausdorff | FAIL | minor S1 |
| prop:gauss-hausdorff#analytic | FAIL | minor S1; DEPS match PR-21 (1)-(3) |
| prop:gauss-hausdorff#loj | FAIL | minor S1 |
| prop:gauss-hausdorff#pr23 | FAIL | minor S1; DEPS match PR-23 |
| prop:gauss-hausdorff#sharp | FAIL | minor S1 (c > 0, eps_1 > 0) |
| prop:gauss-hausdorff#sharp-source | FAIL | minor: Remark 4.4 dep, weyl phase missing; locator |
| prop:gauss-hausdorff#sharp-witness | FAIL | minor: premise f != 0 unsourced; fields not owner's |
| prop:gauss-hausdorff#source | FAIL | minor S1; entire-function/analyticity step lacks SOURCE_GAP |
| prop:gauss-hausdorff#witness-dim | PASS | finrank = m and Theorem A's hypothesis |
| prop:gauss-nondeg | PASS | root, see section 2 |
| prop:gauss-nondeg#coeff | PASS | PR-18 (1)-(3): coeff-bound and weyl |
| prop:gauss-nondeg#coeff-bound | PASS | PR-18 (1) bound; deps gauss-moments, weyl |
| prop:gauss-nondeg#source | PASS | L1397-L1401: hrt96, first-order, exppoly, weyl, M, gauss-H1 |
| prop:indep | PASS | Prop31 matches; trace, expsum, chi.1, chi.4 |
| prop:indep#expsum | PASS | L371-L382; no prerequisites on either route |
| prop:indep#trace | PASS | L362-L365 via weyl |
| sec1#H1-weak | PASS | root, see section 2 |
| sec2.1#weyl | PASS | L262-L282; SOURCE_GAP marked |
| sec2.3#gram-eig | PASS | frozen non-root anchor; GramEigSpec matches |
| sec4#ballvol | PASS | L957, L1161-L1164 ball-volume step |
| sec4#packing | PASS | maximal separated subset cover; reused at L1258 |
| sec4.1#gauss-moments | PASS | PR-15 explicit Gram formula; Lean-only step |
| sec4.1#gauss-norm | PASS | NormGaussWin matches; SOURCE_GAP at L876 marked |
| sec4.1#theta-bound | PASS | L882 assertion; SOURCE_GAP marked |
| sec5#Eeps-limit | PASS | L1184-L1198; dep lem:chi.4; SOURCE_GAP for d_H -> 0 |
| sec5.1#chain-diam | PASS | L1253-L1258 chain argument; covers PR-20 (5) |
| sec5.1#loj-components | PASS | L1234-L1235 descent with the gradient inequality as hypothesis |
| sec5.2#M-ident | PASS | L1348-L1354; SOURCE_GAP for c(z) smoothness and differentiability |
| sec5.2#Vm-dim | FAIL | minor: implicit claim, NOTE says L961 asserts it; gap marker missing |
| sec5.2#gauss-H1 | PASS | implicit hypotheses for g_d; SOURCE_GAP marked |
| sec5.2#gauss-shift-order | FAIL | minor S1 |
| sec5.2#hermite-M0 | PASS | root, see section 2 |
| sec5.2#rho-expansion | PASS | L1313-L1341: H1-weak, strong continuity, weyl; gaps marked |
| thm:count | PASS | Thm35 matches; two routes |
| thm:count#analytic | PASS | L573-L581 continuation from a neighbourhood of 0 |
| thm:count#le-msq | PASS | L527 End(V) dimension count |
| thm:count#pq | PASS | L535-L572 relations (eq:pq) |
| thm:count#pr3-4 | PASS | DEPS match PR-3 and PR-4 |
| thm:count#source | PASS | L525-L590 printed argument; all premises sourced |
| thm:count#translate | PASS | L529-L533 via weyl |
| thm:global | FAIL | minor S1 |
| thm:global#h-analytic | PASS | L1222-L1232; SOURCE_GAP (Paley-Wiener type claim) marked |
| thm:global#l2ball | FAIL | minor S1; missing #nu edge (PR-20 (4)); hypothesis ball wording |
| thm:global#loj | FAIL | minor S1; CONSTANT_SCOPE omits eps_0 |
| thm:global#pr23 | FAIL | minor S1; DEPS match PR-23 |
| thm:global#source | FAIL | minor S1; missing #nu edge at L1207/L1238; stale "(corrected in 4.5)" |
| thm:gram-projections#Fbound | PASS | L494-L497 bound verified; independent of f |
| thm:gram-projections#dual | PASS | owner of two routes for (eq:dual) |
| thm:gram-projections#dual-ibp | PASS | L451-L462; phi-smooth gives the no-boundary-terms premise |
| thm:gram-projections#dual-pr14 | PASS | PR-14 (b) uses the cosine expansion only |
| thm:gram-projections#intphi | PASS | L434-L447 concavity bound |
| thm:gram-projections#nu | PASS | L419 rotation and Q in B(0,r) |
| thm:gram-projections#phi-expansion | PASS | L464-L479 binomial expansion |
| thm:gram-projections#phi-smooth | PASS | L433 assertion; SOURCE_GAP marked |
| thm:gram-projections#psinorm | PASS | L464-L492 pointwise and L^2 bound |

Counts: 89 nodes; 69 PASS, 20 FAIL (19 minor, 1 nit). No major.

Checks behind the PASS verdicts on Section 5 topology:
- Theorem 5.1 printed route: every premise of the conditional results is supplied: Lemma 2.2
  (dimension of span w_j is at most m^2 = N - 1), the F-bound (needs delta-separated
  frequencies and Q in B(0,r), see FAIL F2), the Lojasiewicz descent (h real analytic and small
  sublevel sets compact: thm:global#h-analytic; gradient inequality: ext:lojasiewicz), the
  packing cover (sec4#packing), the gap step (sec5#Eeps-limit needs E nonempty: hypothesis).
  #{h = 0} <= m^2 follows from the packing bound for every delta in (0,1]; no node needed.
- Proposition 5.3/5.4 and the Gaussian-shift root: every hypothesis of prop:ellipsoid and
  cor:total-volume is supplied for g_d (gauss-norm, gauss-H1, prop:gauss-nondeg for E = Lambda,
  positive definiteness and, applied to Lambda minus one point, independence, so dim V =
  #Lambda >= 2). The lower bound c eps follows from the Hausdorff limit K_M (positive definite
  M gives a nondegenerate K_M) and the upper bound from the same limit plus sec5#Eeps-limit.
- AND/OR: every owner with ROUTES carries in DEPS only what all routes need. Each Lean route
  (PR-18..PR-23) has exactly the inputs its ledger row names (PR-20 (4) also uses #nu, F2).
- External boundaries: ext:moyal, ext:riemann-lebesgue, ext:lojasiewicz, ext:hrt96,
  ext:exppoly-indep, ext:hermite-onb, ext:strong-continuity sit on source routes or on routes
  whose ledger row proves them; the relative anchors thm:global#loj and
  prop:gauss-hausdorff#loj carry hL as a hypothesis and do not reach ext:lojasiewicz.

## 4. Coverage items

| item | verdict | reason |
|---|---|---|
| thm:global | PASS | NODE list covers printed route, relative anchor and both Lean routes |
| sec5#Eeps-limit | PASS | L1184-L1198 standing facts and d_H -> 0 |
| sec5.1#loj-components | PASS | L1234-L1235 |
| sec5.1#chain-diam | PASS | L1253-L1258 |
| prop:gauss-hausdorff | PASS | rate, relative rate, sharpness and all routes listed |
| prop:ellipsoid | PASS | both routes and the L1373 volume step listed |
| sec5.2#rho-expansion | PASS | L1313-L1341 |
| sec5.2#M-ident | PASS | L1348-L1354 |
| prop:ellipsoid#KM-volume | PASS | L1373 |
| cor:total-volume | PASS | L1379-L1384 |
| prop:gauss-nondeg | PASS | routes, externals and the PR-18 step listed |
| ex:fpvv | PASS | Section 6, outside graph scope; no in-scope proof uses it |
| ex:oussa | PASS | Section 6, outside graph scope; no in-scope proof uses it |
| sec5.2#gauss-shift-order | PASS | L1404 (with L969 under rem:sharp); L234 is a missing item, C1 |
| sec5.2#gauss-H1 | PASS | implicit hypotheses, L1397 and L1404 |
| sec5.2#hermite-M0 | PASS | L1404 M_0 = 0 |
| sec5.2#disk | PASS | EXCLUDED by S-4 |
| eq:stft-shift | PASS | L1224 |
| eq:residual-dist | PASS | folded into eq:first-order (weyl edge at L1309-L1311) |
| eq:first-order | PASS | L1345 |
| eq:sandwich | PASS | inside prop:ellipsoid#source |
| heading#local-geometry-of-effective-exceptional-sets | PASS | heading; facts itemized |
| heading#hausdorff-convergence | PASS | heading; L1198 claim itemized |
| heading#local-shape-at-a-nondegenerate-point | PASS | heading; paragraphs itemized |
| heading#numerical-experiments | FAIL | minor: REASON false; L1408-L1410, L1471 uninventoried |
| heading#comparison-with-proposition-prop-localization | PASS | excludes L1486-L1490 bound |
| heading#details-of-the-computations | FAIL | nit: REASON "inventoried separately" is false |
| heading#ai-disclosure | PASS | heading; no mathematical content |
| heading#acknowledgement | PASS | heading; no mathematical content |
| thm:D | PASS | alias mapping (1) Thm 5.1 at kappa = 1/2 and Prop 5.2, (2) 5.3, (3) 5.4 |
| sec1#H1-weak | PASS | L204 H^1 definition |
| cite:Loj63 | PASS | ext:lojasiewicz (L1234) |
| cite:Loj84 | PASS | ext:lojasiewicz (L1234) |
| cite:Kur98 | PASS | ext:lojasiewicz (L1234) |
| cite:Gr01 | PASS | includes Moyal at L1215 |
| cite:FPVV26 | PASS | EXCLUDED; line list includes 1177, 1408, 1421, 1433, 1498, 1512 |
| cite:Ou26a | PASS | EXCLUDED; line list includes 1177, 1408, 1463, 1498, 1512 |
| cite:Li99 | PASS | EXCLUDED; L1410 use is Section 6 |
| cite:HRT96 | PASS | ext:hrt96 for Prop 5.5; L99/L101 omitted from REASON (question 5) |
| (missing) L232-L238 Theorem D discussion | FAIL | minor C1: no item; L234 sources the R27 bound |
| (missing) d_H definition L204 | FAIL | nit C2: definition used by four roots has no item |
| (missing) labeled figures L1190-L1479 | FAIL | nit C3: fig:concentration etc. have no item |

Counts: 39 existing items (37 PASS, 2 FAIL) plus 3 missing items (FAIL): 42 rows, 37 PASS,
5 FAIL.

## 5. Corrections for each FAIL

### F1 (minor, systematic S1): positivity of existential constants

The source states C > 0, eps_0 > 0, c > 0 (L1201, L1297, L210, L234 "of order") and every
frozen declaration has `∃ C > 0`, `∃ ε₀ > 0`, `∃ c > 0`, `∃ ε₁ > 0`. The graph writes
"exists eps_0" without "> 0" in these nodes, although it writes "exists rho > 0" and
"exists eta_0(phi) > 0" elsewhere. With eps_0 <= 0 or c <= 0 allowed, the recorded field reads
as a vacuous statement. Replace the SOURCE_QUANTIFIERS lines:

```
thm:global, thm:global#source, thm:global#pr23, thm:global#l2ball, thm:global#loj:
SOURCE_QUANTIFIERS: all d,m,r,kappa; exists C > 0; all f,V; exists eps_0 > 0; all 0<eps<eps_0
prop:gauss-hausdorff, #loj, #source, #pr23, #analytic:
SOURCE_QUANTIFIERS: all d, m; exists C(d,m) > 0; all V; exists eps_0(V) > 0; all 0<eps<eps_0
prop:gauss-hausdorff#sharp:
SOURCE_QUANTIFIERS: all d, m; exists V, c > 0, eps_1 > 0; all 0 < eps < eps_1
sec5.2#gauss-shift-order:
SOURCE_QUANTIFIERS: all d, Lambda; exists c > 0, C > 0, eps_0 > 0; all 0 < eps < eps_0
cor:gauss-measure.bound:
SOURCE_QUANTIFIERS: all m; exists eps_0(m) > 0; all d >= 1; exists C(d,m) > 0; all V, eps
thm:global#loj:
CONSTANT_SCOPE: C depends on d, m, r, kappa; eps_0 on f and V
prop:gauss-hausdorff#loj, prop:gauss-hausdorff#analytic, prop:gauss-hausdorff#pr23:
CONSTANT_SCOPE: C depends on d and m; eps_0 on V
```

If the orchestrator prefers a convention instead, add to the header CONVENTIONS: "every
existential constant in SOURCE_QUANTIFIERS is positive unless stated otherwise".

### F2 (minor) thm:global#source

Fbound assumes delta-separated frequencies nu_j; L1207 (Q in B(0,r)) and L1238 (the F-bound
with (eq:radius)) need the rotation z_j -> J z_j and Q in B(0,r), as thm:gram-projections
does through a direct edge. Today #nu is reached only through #psinorm.

```
DEPS: ext:moyal, eq:stft-shift, thm:global#h-analytic, ext:lojasiewicz, sec5.1#loj-components,
  thm:gram-projections#Fbound, thm:gram-projections#nu, cor:measure#beta, lem:kyfan,
  sec4#packing, sec5.1#chain-diam, sec5#Eeps-limit
EDGE: thm:gram-projections#nu | source/arxiv_version.tex#thm:global-proof@L1207-L1240 | Q in
  B(0,r) for (eq:radius); J z_j delta-separated for the F-bound
SOURCE_HYPOTHESES: as thm:global
```
(The DEPS and EDGE lines are wrapped here for the 100-character limit; each is one line.)
Plus the S1 line of F1.

### F3 (minor) thm:global#l2ball

PR-20 (4) uses the cube bound "because Q in B_r" and PR-14 (c) (the isometry sending J z_j to
nu_j): add the same dependency. The hypothesis ball must be the Euclidean ball of (eq:radius)
(R1; frozen `‖w‖ ≤ r` on Phase d), not PR-20's max-norm integration domain B_r.

```
DEPS: eq:stft-shift, thm:gram-projections#Fbound, thm:gram-projections#nu, lem:kyfan,
  cor:measure#beta, sec4#packing, sec5.1#chain-diam, sec5.1#loj-components, sec5#Eeps-limit
EDGE: thm:gram-projections#nu | external:HRTLean-DEVIATIONS#PR-20 | (4) Q in B_r; J z_j
  delta-separated via the PR-14 (c) isometry
SOURCE_HYPOTHESES: hL; d >= 1; m >= 2; r > 0; 0 < kappa < 1 (kappa < 1 unused, PR-20);
  norm(f) = 1; kappa <= abs(V_f f) on the Euclidean closed ball B(0,r); dim V = m; E nonempty
```
Plus the S1 line of F1.

### F4 (minor) prop:gauss-hausdorff#source

L1305 asserts that sum_alpha conj(<v,h_alpha>) zeta^alpha / sqrt(alpha!) is an entire function
and that dist(pi(z)g_d,V)^2 is real analytic. The convergence (Cauchy-Schwarz with
sum_alpha abs(zeta^alpha)^2/alpha! = e^{abs(zeta)^2}) and real analyticity of the squared
modulus are unstated; the parallel claim for h (thm:global#h-analytic) is a SOURCE_GAP.

```
NOTE: The printed argument, split out of prop:gauss-hausdorff (alternative to PR-23).
  SOURCE_GAP: L1305 asserts without argument that the Hermite series of <rho(z)g_d,v> is
  e^{-abs(zeta)^2/2} times an entire function and that dist(pi(z)g_d,V)^2 is real analytic.
```
Plus the S1 line of F1.

### F5 (minor) prop:gauss-hausdorff#sharp-source

The printed proof says "By Remark 4.4, E_eps(g_d,V_m) contains points at distance
~ pi^{-1/2}(m!)^{1/2m} eps^{1/m}": the asymptotic uses t_eps of Remark 4.4 (rem:sharp#Rm), not
only the bound (eq:Rk), and the route's SOURCE_CONCLUSION asserts that asymptotic. The
distance formula is for pi(z)g_d while (eq:hermite-coef) is for rho(z)g_d (the phase is
sec2.1#weyl, as on the rate route). The statement locator is the rate, not L1301.

```
STATEMENT_SOURCE: source/arxiv_version.tex#prop:gauss-hausdorff@L1301-L1301
SOURCE_HYPOTHESES: d >= 1; m >= 2; V_m = span{h_{(k,0,...,0)} : k < m}
DEPS: eq:hermite-coef, eq:Rk, rem:sharp#Rm, ext:hermite-onb, sec2.1#weyl, sec4.1#gauss-norm
EDGE: rem:sharp#Rm | source/arxiv_version.tex#prop:gauss-hausdorff-proof@L1305-L1305 | By
  Remark 4.4: R_m(t_eps) = eps^2 with t_eps ~ (m!)^{1/m} eps^{2/m}
EDGE: sec2.1#weyl | source/arxiv_version.tex#prop:gauss-hausdorff-proof@L1305-L1305 | pi(z)g_d
  is a unimodular multiple of rho(z)g_d, so the Hermite coefficients have the same modulus
```

### F6 (minor) prop:gauss-hausdorff#sharp-witness

The route applies Theorem A to g_d, whose hypothesis f != 0 has no supplier (elsewhere the
graph supplies such premises with sec4.1#gauss-norm). Its STATEMENT_SOURCE is the rate lines
and its SOURCE_CONCLUSION is an intermediate fact, not the owner's conclusion.

```
STATEMENT_SOURCE: source/arxiv_version.tex#prop:gauss-hausdorff@L1301-L1301
SOURCE_HYPOTHESES: d >= 1; m >= 2; V_m = span{x_1^k g_d : k < m}
SOURCE_CONCLUSION: dim V_m = m; 0 in E(g_d,V_m); d_H(E,E_eps) >= c eps^{1/m} for
  0 < eps < eps_1, from dist(pi(t e_1,0)g_d, V_m) <= K abs(t)^m for abs(t) <= 1
DEPS: thm:count, prop:gauss-hausdorff#witness-dim, sec4.1#gauss-norm
EDGE: sec4.1#gauss-norm | external:HRTLean-DEVIATIONS#PR-22 | g_d is nonzero, the hypothesis
  f != 0 of Theorem A
```

### F7 (minor) eq:first-order

```
SOURCE_HYPOTHESES: norm(f) = 1; f in H^1; abs(x) f in L^2; dim V = m; z_0 in E(f,V)
SOURCE_QUANTIFIERS: for all f, V, z_0; as z -> 0
SOURCE_CONCLUSION: dist(pi(z_0+z)f, V) = norm((I-P_V) L_z g) + o(abs(z)), g = rho(z_0)f,
  L_z g = -a.grad g + 2 pi i (b.x) g for z = (a,b)
```

### F8 (minor) sec5.2#Vm-dim

L961 only defines V_m = span{h_0, ..., h_{m-1}}; dim V_m = m is never stated (it is implicit
in the sharpness claims at L949 and L1301/L216). Keep DEPS -, correct the NOTE and mark the gap.

```
NOTE: Companion of the frozen definition hermiteSpan (ruling R28, D-25). SOURCE_GAP: dim V_m = m
  is never stated: L961 defines V_m and the dimension is implicit; for the printed V_m it
  follows from orthonormality of the h_k, for hermiteSpan from independence of x^k g_1 (PR-17).
```
Add sec5.2#Vm-dim to the generated "Explicit source gaps" list.

### F9 (minor) eq:hermite-coef, eq:fock-orth

Both are "standard facts; see [Fo89, Chapter 1] and [Gr01, Chapter 3]" (L899) with external
PROOF_SOURCE and no in-source proof. EXTERNAL_POLICY makes cited results external nodes;
every other cited input in the closure (ext:moyal, ext:kyfan, ext:hrt96, ...) is one. As
displays they are missing from the external boundary leaves.

```
eq:hermite-coef: KIND: external
eq:fock-orth: KIND: external
```
(Ids unchanged; both have no DEPS or ROUTES, so the schema holds.)

### F10 (nit) lem:chi.4#cited

The route is the citation itself (L292). Model the citation as an external leaf:

```
lem:chi.4#cited: DEPS: ext:stft-c0
EDGE: ext:stft-c0 | source/arxiv_version.tex#lem:chi@L292-L300 | Lemma 2.1(4) recorded in
  [Gr01, Ch. 3] and [BAKO20, Ch. 1]

NODE: ext:stft-c0
KIND: external
TITLE: V_g f is in C_0(R^{2d}) for f, g in L^2(R^d)
STATEMENT_SOURCE: external:Gr01#ch3
PROOF_SOURCE: external:Gr01#ch3
CONTRACT_ID: src.ext:stft-c0
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: f, g in L^2(R^d)
SOURCE_QUANTIFIERS: for all f, g
SOURCE_CONCLUSION: V_g f is continuous and vanishes at infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: global-review-2
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Cited at L292 ([Gr01, Ch. 3], [BAKO20, Ch. 1]); only consumer lem:chi.4#cited.
```
(Wrapped EDGE line is one line.) The coverage items cite:Gr01 and cite:BAKO20 then add
ext:stft-c0.

### F11 (minor) coverage heading#numerical-experiments; (nit) heading#details-of-the-computations

```
ITEM: heading#numerical-experiments
REASON: section heading; Section 6 is outside the graph scope (Sections 2-5). The prose at
  L1408-L1410 and L1471 (numerical observations; the rigorous L1410 claims rest on [Li99] and
  the cited relations of [FPVV26, Ou26a]) is used by no in-scope proof; the examples are
  items ex:fpvv and ex:oussa
ITEM: heading#details-of-the-computations
REASON: subsection heading; L1498-L1506 describe the numerical method only and are used by
  no in-scope proof
```

### F12 (minor C1, nit C2, nit C3) missing coverage items

```
ITEM: sec1#thmD-gauss-order
KIND: claim
SOURCE: source/arxiv_version.tex#sec:1.2@L234-L234
DISPOSITION: NODE sec5.2#gauss-shift-order
REASON: "the Hausdorff distance ... is of order eps, and the volume ... of order eps^{2d}" for
  Gaussian-shift spans; source of the frozen lower bound c eps (R27, D-24)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: global-review-2
REVIEWER: -

ITEM: sec1#thmD-sketch
KIND: claim
SOURCE: source/arxiv_version.tex#sec:1.2@L232-L238
DISPOSITION: EXCLUDED
REASON: proof sketch of Theorem D (restated by the Section 5 proofs, which are itemized) and
  numerical remarks (L234 last sentence, L236-L238) about Section 6; the L234 order claims are
  item sec1#thmD-gauss-order
COVERAGE_STATUS: PROPOSED
EXTRACTOR: global-review-2
REVIEWER: -

ITEM: sec1#hausdorff-dist
KIND: definition
SOURCE: source/arxiv_version.tex#sec1-H1@L204-L204
DISPOSITION: NODE thm:global, prop:gauss-hausdorff, prop:gauss-hausdorff#sharp,
  sec5.2#gauss-shift-order
REASON: d_H (L204, recalled at L1198), read as Metric.hausdorffEDist (R20, D-18)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: global-review-2
REVIEWER: -

ITEM: figures
KIND: claim
SOURCE: source/arxiv_version.tex#fig:concentration@L1190-L1195
DISPOSITION: EXCLUDED
REASON: figure captions (fig:concentration L1190-L1195; fig:fpvv, fig:fpvv-local,
  fig:oussa-global, fig:oussa-local, fig:cover L1418-L1479) illustrate Theorem 5.1, Props
  4.1, 5.3, 5.5 and Section 6 numerics; no in-scope proof uses them
COVERAGE_STATUS: PROPOSED
EXTRACTOR: global-review-2
REVIEWER: -
```
(Wrapped DISPOSITION and REASON lines are one line each.) Per the "exactly one disposition"
rule the L232-L238 paragraph is split into the two items above.

## 6. Out-of-closure nodes and open questions

Nodes outside my closure (42; all lie in the global-review-1 closures, and the generated
section "Nodes outside every root closure" is empty, which I confirm for my part): cor:ae,
cor:gauss-measure.sharp, cor:gauss-measure.sharp#taylor, cor:measure, cor:quant#hs,
cor:quant.dist-sum, cor:quant.in-particular, cor:rank, eq:fwp, eq:modulus,
ext:eig-continuity, lem:blocks, lem:chi.3, prop:counting-covering,
prop:counting-covering#blocks, prop:counting-covering#riesz, prop:gauss-eig.order,
prop:gauss-eig.order#hermite, prop:gauss-eig.order#moments, prop:hrt-equiv,
prop:hrt-equiv#blocks, prop:hrt-equiv#riesz, prop:localization, prop:localization#ginv,
prop:localization#proj, prop:localization#rayleigh, prop:superadd, prop:superadd#decay,
prop:superadd#pr7, prop:superadd#source, rem:sharp, rem:sharp#Rm, sec1#tfshift,
sec2.3#gram-eig-unique, sec3#N1, sec4#Rf, sec4.1#courant-fischer, thm:gram-projections,
thm:gram-projections#cAc, thm:gram-projections#hs, thm:gram-projections#moyal,
thm:hrt-volume. Every Section 5 node of the graph is in my closure. After F5, rem:sharp#Rm
(and through it eq:Rk only) joins my closure.

Open questions:
1. S1: is "exists X" meant to imply X > 0 by convention? If so, state it in CONVENTIONS and
   F1 reduces to that header line; the graph is currently inconsistent on this point.
2. F9/F10: should every cited standard fact be KIND external (eq:hermite-coef, eq:fock-orth,
   the citation route of Lemma 2.1(4); lem:chi.1 is also "recorded in [Gr01]" but immediate)?
3. ext:reciprocal-exppoly is KIND external but its PROOF_SOURCE is the in-source argument at
   L581, which uses unique coefficients of exponential sums (prop:indep#expsum, recorded only
   in NOTE). Both consumers reach prop:indep#expsum anyway, so no obligation is lost; a split
   into an external citation and a source step would make the dependency explicit.
4. sec5.2#hermite-M0 and sec5.2#Vm-dim record V_m as span{x^k g_1 : k < m} (R28) where the
   source has span{h_0, ..., h_{m-1}}; the identification is "read, not formalized" (D-25).
   I accepted the ruled reading in SOURCE_HYPOTHESES; confirm this convention.
5. cite:HRT96 REASON omits the uses at L99 and L101 (global-review-1 lines).
6. sec5#Eeps-limit's conclusion omits the L1198 identity d_H(E,E_eps) = sup over E_eps of
   dist(z,E), which the sharpness and rate routes use (trivial from E in E_eps).
7. prop:ellipsoid's field says "inside B(0,rho)" (closed ball by L245) while Prop53 uses the
   open `ball 0 ρ`; harmless because rho is existential.

Confirmation: I read no implementation Lean (Provider, Infra, vendor), no proof body, no
README, audit, approval, manifest state or Lean proof-status material, and changed no file
other than this report.
