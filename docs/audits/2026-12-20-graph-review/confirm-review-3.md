# confirm-review-3: confirmation review of global-fixes.diff

Reviewer tag: confirm-review-3. Inputs: /tmp/graphrev/cpacket/ only, plus declaration
statements (up to the first `:=`) of the Frozen files listed in section 1.
Wrapping convention: a field or EDGE line longer than 100 characters is wrapped here; its
continuation lines are indented by four spaces. Join them with one space when applying.

## 0. Result

- Changed or added nodes: 32 checked. 24 PASS, 8 FAIL (1 minor, 7 nit).
- Header row EXTERNAL_POLICY (changed in the diff): FAIL (nit).
- Coverage items: 19 added or changed in the diff, plus eq:cAc = 20 checked.
  15 PASS, 5 FAIL (all nit).
- Further findings under points 3 and 4 and one pre-existing coverage gap: 3 FAIL (all minor).
- Total: 17 FAIL = 0 major, 4 minor, 13 nit.
- Blocking issues: none. No FAIL changes a root closure, a route owner, a Lean route
  obligation or a frozen statement; all are field, edge or coverage-manifest repairs.
- Dashboard recount (my own script over DEPGRAPH-stripped.md and DEPGRAPH_COVERAGE.md):
  132 nodes, 276 edges (= DEPS + ROUTES, every EDGE target is in DEPS or ROUTES and vice
  versa), 36 routes with ROUTE_FOR consistent both ways, no external with DEPS or ROUTES,
  no missing target, no cycle, root closure = all 132 nodes, 41 leaves, 16 external
  leaves, 18 SOURCE_GAP markers; 169 coverage items, 74 EXCLUDED, no duplicate ITEM,
  every DISPOSITION node exists, every node named by some item. All match the diff's stats.

## 1. Source spans read

arxiv_version.tex: L1-L1521 read once in full. Read closely for the changed material:
- L72-L75 (definition of pi), L91-L113 (introduction, [HRT96] cites, eq:linearboundEg),
  L129-L137, L186, L204-L238 (d_H, Theorem D, its sketch and Gaussian-span remarks).
- L242-L342: notation (L244-L257), Weyl shifts (L260-L282), STFT (L284-L291), Lemma 2.1
  and its proof (L292-L303), Fourier-Wigner (L306-L319).
- L345-L659: Prop 3.1 proof (L370-L382), HS Gram matrix (L389-L393), (cAc) L415-L423,
  Theorem 3.5 proof (L575-L590), L604, Remark 3.10 (L759-L800), L706-L757.
- L811-L1173: Section 4 definitions (L812-L822), Gaussian g_d (L872-L876), L899, L924,
  Theorem 4.3 and Remark 4.4 (L944-L969), sigma (L999-L1002), L1023, Theorem 4.3 proof
  (L1035-L1041), L1102.
- L1176-L1406: Section 5 opening and standing facts (L1176-L1198), Theorem 5.1 and proof
  (L1200-L1292, closely L1207, L1215, L1232-L1238, L1273), Prop 5.2 and proof (L1299-L1306),
  (eq:first-order) L1308-L1347, Prop 5.3 and proof (to L1380), Cor 5.4 and proof (to
  L1388), Prop 5.5 and proof (L1390-L1406).
- L1407-L1506: Section 6 (headings L1407, L1497; figures L1418-L1479; L1498-L1506).
Other inputs: BRIEF.md; global-fixes.diff (full); DEPGRAPH-stripped.md (header, all 32
changed nodes, every consumer and dependency of them, generated sections);
DEPGRAPH_COVERAGE.md (header, all changed items, eq:cAc, every item overlapping
L242-L310 and L1176-L1198); DEVIATIONS.md (full); global-review-1.md sections 5-6;
global-review-2.md sections 1, 4, 5, 6.
Frozen declaration statements only: Thm43, Thm43Sharp, FinrankHermiteSpan, Thm47, Thm410,
Prop42Order, Thm51, Thm51Loj, Prop52Rate, Prop52RateLoj, Prop52Sharp, GaborSpanGaussOrder,
Prop53 (all .lean under HRTLean/Frozen/).

## 2. Node table (every node changed or added in the diff)

| node | verdict | reason |
|---|---|---|
| sec2.1#weyl | PASS | new sec1#tfshift edge: rho computed from pi (L262-L268, L72-L75) |
| lem:chi.1 | PASS | Lemma 2.1(1), recorded from [Gr01] at L292, no printed proof: external |
| ext:stft-c0 | PASS | Lemma 2.1(4) cited at L292; sole consumer lem:chi.4#cited |
| lem:chi.4#cited | PASS | citation route now rests on ext:stft-c0 (F10); locator L292-L300 |
| lem:chi.2 | PASS | cosmetic abs(V_ff(..)) EDGE rewrite; L303 use sites unchanged |
| thm:count#source | PASS | prop:indep#expsum edge needed at L581 (only frequency 0 survives) |
| cor:ae | PASS | cosmetic EDGE rewrite only; use site L604 unchanged |
| cor:rank | PASS | cosmetic EDGE rewrite only |
| lem:chi.3 | PASS | Lemma 2.1(3), cited, no printed proof: external; consumer L845 |
| prop:hrt-equiv#riesz | PASS | NOTE true: lem:blocks is consumed only by the #blocks routes |
| thm:hrt-volume | PASS | three EDGE locators now in its own proof, L1039-L1041 (see K11) |
| eq:hermite-coef | PASS | cited (L899), not proved in the source: external (F9) |
| eq:fock-orth | PASS | cited (L899), not proved in the source: external (F9) |
| cor:gauss-measure.bound | FAIL minor | rewritten quantifier line drops 0 < eps <= eps_0 (L945) |
| eq:fwp | FAIL nit | SOURCE_GAP misplaced: L315 argues the HS extension; L319 is bare |
| eq:first-order | PASS | F7 premises match L1179 and L1308-L1347; see K10 for a consumer |
| sec5.2#Vm-dim | FAIL nit | NOTE cites L949, where only dim V_m <= m is needed (L945) |
| sec5#Eeps-limit | PASS | L1198 identity added and true since E is contained in E_eps |
| thm:global | PASS | F1 positivity; order C, then f, V, then eps_0 as in L1200-L1205, Thm51 |
| thm:global#source | PASS | nu edge needed: Q in B(0,r) at L1207, delta-separation at L1238 |
| thm:global#l2ball | PASS | F3 wording (Euclidean closed ball); PR-20 (6) edge present |
| thm:global#loj | FAIL nit | still "on B_r", which PR-20 uses for a max-norm ball |
| thm:global#pr23 | FAIL nit | same as thm:global#loj |
| prop:gauss-hausdorff | PASS | F1 positivity; matches L1299 and frozen Prop52Rate |
| prop:gauss-hausdorff#source | PASS | SOURCE_GAP at L1305 accurate (F4) |
| prop:gauss-hausdorff#pr23 | PASS | F1 positivity; fields match the PR-23 row |
| prop:gauss-hausdorff#analytic | FAIL nit | its C uses Thm 4.3's eps_0(m), not eps_0(V) |
| prop:gauss-hausdorff#loj | PASS | F1 positivity; matches frozen Prop52RateLoj |
| prop:gauss-hausdorff#sharp-source | FAIL nit | conclusion lacks the owner's d_H >= c eps^{1/m} |
| prop:gauss-hausdorff#sharp-witness | FAIL nit | c, eps_1, K in the conclusion unquantified |
| prop:gauss-hausdorff#sharp | PASS | owner fields match L1301 and frozen Prop52Sharp (F5, F6) |
| sec5.2#gauss-shift-order | PASS | matches L234 and L1404 and frozen GaborSpanGaussOrder (D-24) |
| (header) EXTERNAL_POLICY | FAIL nit | omits SOURCE_GAP-in-step facts; cited-with-proof unstated |

Notes on the PASS verdicts that needed reconstruction:
- eq:first-order: SOURCE_HYPOTHESES norm(f) = 1; f in H^1; abs(x) f in L^2; dim V = m;
  z_0 in E(f,V) is exactly the Section 5 standing hypotheses (L1179) plus the regularity of
  L1308. It omits the standing d >= 1 and m >= 2 harmlessly. Do not add m >= 2: the frozen
  statement consumed through prop:gauss-nondeg is stated for every m.
- thm:global#source: the new edge to the nu step is used twice (Q in B(0,r) at L1207 and the
  delta-separation of the nu_j that the F-bound at L1238 needs); both are necessary.
- sec5#Eeps-limit: d_H(E,E_eps) = sup over z in E_eps of dist(z,E) needs only E subset
  E_eps (L1198); the consumers named in the NOTE do use it.

## 3. Coverage item table (point 2)

| item | verdict | reason |
|---|---|---|
| figures | PASS | EXCLUDED; captions L1190-L1195, L1418-L1479 are read by no proof |
| sec1#hausdorff-dist | FAIL nit | omits prop:ellipsoid (L1361) and sec5#Eeps-limit (L1198) |
| sec1#thmD-sketch | PASS | EXCLUDED; L232-L238 sketch and numerics, proved in Section 5 |
| sec1#thmD-gauss-order | FAIL nit | L234 first sentence is Prop 5.5; prop:gauss-nondeg unmapped |
| sec1.3#notation | FAIL nit | L249-L310 overlaps 8 items and maps L288-L292, L303 wrongly |
| sec1#proof-idea | PASS | EXCLUDED; L186 sketch of Theorem B; proof is cor:measure |
| sec1#thickening | PASS | EXCLUDED; E in E_eps restated where used (L1023, L1102, L1198) |
| sec4#augmented | PASS | EXCLUDED; L822 motivating remark, used by no proof |
| sec3#hs-gram | FAIL nit | read at L415 by route thm:gram-projections#hs, not the owner |
| sec4#sigma | PASS | L999-L1002 sigma_f(m,delta) (D-8); prop:hrt-equiv, thm:hrt-volume |
| sec4#defs | PASS | L812-L819 norm(f) = 1, G_f(Z), E_eps(f,V); every Section 4 root |
| sec1#eff-exceptional-set | PASS | C1: points at the covered operative span L812-L819 |
| rem:tensor-counting | PASS | C2: Remark 3.10 numbering checked; S-1..S-4 do not name it |
| eq:linearboundEg | PASS | C4: L104-L113 is the whole display with its sentence |
| cite:HRT96 | FAIL nit | REASON still omits the cite at L91 |
| cite:Gr01 | PASS | adds ext:stft-c0 (L292); cites L292, L311, L899, L1215 mapped |
| cite:BAKO20 | PASS | adds ext:stft-c0; co-cited only at L292 |
| heading#numerical-experiments | PASS | F11: prose L1408-L1410, L1471 used by no proof |
| heading#details-of-the-computations | PASS | F11: L1498-L1506 numerical method only |
| eq:cAc | PASS | display L416 = step thm:gram-projections#cAc, consumed at L423 |

eq:cAc detail: the display (cAc) at L416 is the step whose conclusion the owner route
thm:gram-projections uses at L423 through its edge to thm:gram-projections#cAc; its later
reuse in Remark 3.4 is outside scope (S-1), so mapping it only to that step is right.

## 4. Adjudication verdicts (point 3)

global-review-1:
- N1, N2, N3, N6, C1, C4, M1, M2, M4, M5, M6 and the cosmetic EDGE fixes: applied
  faithfully; each reconstructed from the source above.
- N4: superseded by global-review-2 F8 and applied; the new NOTE still misreads L949 (K3).
- N5: applied, but the SOURCE_GAP sentence names the argued part, not the unargued one (K2).
- C2: REASON now records the open scope question; agree it is an author question, not a
  topology failure.
- C3: applied as proposed; the proposal itself missed the cite at L91 (K17).
- M3: applied with the wrong primary owner (K16). M8: applied with an over-wide span (K15).
- M7: merged into global-review-2's split of L232-L238; the merge dropped the Prop 5.5
  sentence of L234 (K14).
- Q2: policy text applied; incomplete (K9). Q3: applied correctly; lem:chi.1 and lem:chi.3
  have no printed proof (L292 records them from [Gr01], [BAKO20]).
- Deferred Q1 (sec4#Rf, sec2.3#gram-eig-unique unconsumed roots): agree, non-blocking; a
  definition anchor with no consumer loses no obligation.
- Deferred Q4 (R_f presuppositions under the D-8 extended-real reading): agree.
- Deferred Q5: agree it is harmless, but the brief's reason ("both routes need dim V = m")
  holds for the frozen witness only; the printed route rem:sharp gets the dimension from
  orthonormality (ext:hermite-onb), as #sharp-source does. Remark, not a FAIL.
- Deferred Q7 and C2 (no scope row for sec3#growth and Remark 3.10): author scope
  question; not a source-topology failure.
- sec3#N1 over-approximation under prop:counting-covering: harmless (adds, never drops,
  obligations).

global-review-2:
- F1: applied to the Section 5 nodes and cor:gauss-measure.bound; not applied to the
  Section 4 nodes that have the same defect (K11); the rewritten cor:gauss-measure.bound
  line also carries over a dropped eps range (K1).
- F2, F4, F9, F10, F11: applied faithfully.
- F3: applied to thm:global#l2ball only; not propagated to #loj and #pr23 (K4, K5).
- F5, F6: applied; the two sharpness routes are left mutually inconsistent (K7, K8).
- F7: applied faithfully to eq:first-order; it leaves prop:gauss-nondeg#source without a
  supplier for the new norm premise (K10).
- F8: applied; L949 mis-citation (K3). F12: applied; K13 and K14 are residual nits.
- Question 6 (L1198 identity in sec5#Eeps-limit): applied faithfully.
- Deferred question 4 (D-25 reading of V_m): agree; the graph records the ruled reading
  span{x^k g_1 : k < m} (R28, D-25) and states the identification as read, not formalized.
- Deferred question 7 (closed versus open ball in prop:ellipsoid): agree, harmless; the
  frozen Prop53 statement uses `ball 0 ρ` and rho is existential.
- Questions 1-3, 5: question 1 is K11; question 2 was settled by F9, F10 and Q3; question 3
  (ext:reciprocal-exppoly) is harmless, both consumers reach prop:indep#expsum, and only the
  header wording needs to say so (K9); question 5 was applied, except L91 (K17).

No rejected or deferred item is a source-topology failure. None blocks publication.

## 5. Breakage elsewhere (point 4)

- K10 (minor): F7 added norm(f) = 1 and dim V = m to eq:first-order. Its consumer
  prop:gauss-nondeg#source applies it with f = g_d at L1397 but has no dependency that
  supplies norm(g_d) = 1: sec5.2#gauss-H1 concludes only memH1 g_d and abs(x) g_d in L^2,
  although its EDGE rationale says "g_d meets (eq:first-order)'s hypotheses". dim V = m is
  supplied by ext:hrt96 (independence of the m shifts), but the rationale does not say so.
- KIND changes to external (lem:chi.1, lem:chi.3, eq:hermite-coef, eq:fock-orth): none
  carries DEPS; no former dependency became unreachable (closure = 132).
- Route owners: no ROUTE_FOR changed; every route still lists its owner and vice versa.
- No node became unreachable; no cycle introduced; leaf and external counts as stated.

## 6. Further finding (pre-existing coverage gap)

- K12 (minor): L1177 (overview paragraph) and L1179-L1183 (the Section 5 standing
  hypotheses d >= 1, norm(f) = 1, m >= 2, dim V = m, the definitions of E and E_eps, and
  "By Corollary 3.7, E is finite") are covered by no coverage item. The heading item
  heading#local-geometry-of-effective-exceptional-sets points only at L1184-L1198. This is
  the Section 5 analogue of global-review-1 M1 (sec4#defs), which was accepted. Finiteness
  of E is consumed at L1387 (cor:total-volume has the thm:count edge); the standing
  hypotheses are D-26.

## 7. Corrections for each FAIL

K1 (minor) cor:gauss-measure.bound. L945 states the bound for 0 < eps <= eps_0 and frozen
Thm43 binds the same range; without it the line claims the bound for eps >= 1, where
E_eps = R^{2d}.
```
SOURCE_QUANTIFIERS: for all m; exists eps_0(m) > 0; for all d >= 1; exists C(d,m) > 0;
    for all V; for all 0 < eps <= eps_0
```

K2 (nit) eq:fwp. Replace the last sentence of NOTE by:
```
SOURCE_GAP: L319 asserts without argument that the extended S X equals tr(X pi(w)) for
    trace-class X; the HS extension itself is the one-line density argument at L315.
```

K3 (nit) sec5.2#Vm-dim. Replace NOTE by:
```
NOTE: Companion of the frozen definition hermiteSpan (ruling R28, D-25). SOURCE_GAP:
    dim V_m = m is never stated. L961 defines V_m; Theorem 4.3 (L945) admits dim V <= m, so
    the sharpness at L949 needs only that, while Prop 5.2 (standing dim V = m, L1179) and the
    frozen D-14 witness need = m (L1301, L1404); for the printed V_m it follows from
    orthonormality of the h_k, for hermiteSpan from independence of the x^k g_1 (PR-17).
```

K4 (nit) thm:global#loj.
```
SOURCE_HYPOTHESES: LojasiewiczGradientInequality; d >= 1; m >= 2; 0 < r; 0 < kappa < 1;
    ||f|| = 1; kappa <= abs(V_f f) on the Euclidean closed ball B(0,r); dim V = m;
    E nonempty
```

K5 (nit) thm:global#pr23.
```
SOURCE_HYPOTHESES: d >= 1; m >= 2; 0 < r; 0 < kappa < 1; ||f|| = 1; kappa <= abs(V_f f)
    on the Euclidean closed ball B(0,r); dim V = m; E nonempty
```

K6 (nit) prop:gauss-hausdorff#analytic.
```
SOURCE_CONCLUSION: d_H <= C eps^{1/m}, C = 2 m eps_0(m)^{-1/m} with eps_0(m) the constant
    of Theorem 4.3 (cor:gauss-measure.bound), not the eps_0(V) bound above
```

K7 (nit) prop:gauss-hausdorff#sharp-witness.
```
SOURCE_QUANTIFIERS: for all d, m; exists c > 0, eps_1 > 0, K > 0; for all 0 < eps < eps_1
```

K8 (nit) prop:gauss-hausdorff#sharp-source.
```
SOURCE_QUANTIFIERS: for all d, m; exists c > 0, eps_1 > 0; for all 0 < eps < eps_1
SOURCE_CONCLUSION: dim V_m = m; E(g_d,V_m) = {0}; E_eps(g_d,V_m) has points at distance
    ~ pi^{-1/2} (m!)^{1/2m} eps^{1/m} from 0; hence d_H(E,E_eps) >= c eps^{1/m}
```

K9 (nit) header EXTERNAL_POLICY. Append:
```
    ; uncited standard facts asserted without argument inside one step (entire extension
    L1232, H^1 differentiability L1318, change of variables L1373) are not nodes and are
    marked SOURCE_GAP on that step; a cited result whose proof is printed in the source is
    a claim carrying that proof (lem:chi.2), the one exception being ext:reciprocal-exppoly,
    whose printed argument (L581) depends on prop:indep#expsum, recorded on its consumers
```

K10 (minor) prop:gauss-nondeg#source.
```
DEPS: ext:hrt96, eq:first-order, ext:exppoly-indep, sec2.1#weyl, sec5.2#M-ident,
    sec5.2#gauss-H1, sec4.1#gauss-norm
EDGE: sec4.1#gauss-norm | source/arxiv_version.tex#prop:gauss-nondeg-proof@L1397-L1397 |
    norm(g_d) = 1, the premise norm(f) = 1 under which (eq:first-order) is applied to g_d
EDGE: sec5.2#gauss-H1 | source/arxiv_version.tex#prop:gauss-nondeg-proof@L1397-L1397 |
    g_d in H^1 and abs(x) g_d in L^2, the regularity premises of (eq:first-order)
EDGE: ext:hrt96 | source/arxiv_version.tex#prop:gauss-nondeg-proof@L1397-L1397 |
    E(g_d,V) = Lambda and dim V = #Lambda by linear independence
```
Effect: edges 276 -> 277; sec4.1#gauss-norm already has consumers and no DEPS, so the leaf
count and every root closure are unchanged.

K11 (minor) F1 residual in Section 4. Either add one CONVENTIONS line ("every existential
constant in SOURCE_QUANTIFIERS is positive unless stated otherwise", global-review-2
question 1) or rewrite the lines below. The frozen Thm47, Thm410, Prop42Order and
Thm43Sharp statements bind these constants positive.
```
thm:hrt-volume
SOURCE_QUANTIFIERS: m, c; exists eps_0 > 0; d, q; exists C > 0; f, V with dim V <= m;
    0 < eps <= eps_0
cor:measure
SOURCE_QUANTIFIERS: d, m, r, kappa; exists eps_0 > 0, C > 0; then f, V;
    for all 0 < eps <= eps_0
prop:gauss-eig.order
SOURCE_QUANTIFIERS: for all N, k; exists C(N,k) > 0; for all d, 0 < delta <= 1; exists Z
cor:gauss-measure.sharp
SOURCE_QUANTIFIERS: for all m; exists V, c > 0, eps_1 > 0; for all 0 < eps <= eps_1
cor:gauss-measure.sharp#taylor
SOURCE_QUANTIFIERS: for all m; exists c > 0, eps_1 > 0; for all 0 < eps <= eps_1
```

K12 (minor) new coverage item, and the heading item's REASON:
```
ITEM: sec5#standing
KIND: definition
SOURCE: source/arxiv_version.tex#sec:locgeo@L1179-L1183
DISPOSITION: NODE thm:global, prop:gauss-hausdorff, prop:ellipsoid, cor:total-volume,
    eq:first-order, sec5#Eeps-limit
REASON: Section 5 standing hypotheses d >= 1, norm(f) = 1, m >= 2, dim V = m and the
    definitions of E and E_eps, carried by each Section 5 statement (D-26; not norm(f) = 1
    in Prop 5.2); E finite by Corollary 3.7 (L1183) is the thm:count edge of
    cor:total-volume at L1387
COVERAGE_STATUS: PROPOSED
```
In heading#local-geometry-of-effective-exceptional-sets:
```
REASON: section heading; L1177 is an overview paragraph used by no proof; L1179-L1183 is
    item sec5#standing and the standing facts L1184-L1198 are item sec5#Eeps-limit
```

K13 (nit) sec1#hausdorff-dist.
```
DISPOSITION: NODE thm:global, prop:gauss-hausdorff, prop:gauss-hausdorff#sharp,
    sec5.2#gauss-shift-order, prop:ellipsoid, sec5#Eeps-limit
REASON: d_H (L204, recalled at L1198; "in Hausdorff distance" in Prop 5.3, L1361), read
    as Metric.hausdorffEDist (R20, D-18)
```

K14 (nit) sec1#thmD-gauss-order.
```
DISPOSITION: NODE prop:gauss-nondeg, sec5.2#gauss-shift-order
REASON: first sentence restates Proposition 5.5 (nondegeneracy for spans of distinct
    Gaussian shifts); then "the Hausdorff distance ... is of order eps, and the volume ...
    of order eps^{2d}" for such spans, source of the frozen lower bound c eps (R27, D-24)
```

K15 (nit) sec1.3#notation. Of L249-L310, only L249, L284 and L307-L310 belong to it; L288,
L290-L292 and L303 (the proof of the equality case of Lemma 2.1(2)) are covered only by this
item and mapped to the wrong nodes, although nodes eq:modulus (L288-L291) and lem:chi.2
(proof L303) already cite them. Narrow it, add two items, widen two existing ones:
```
ITEM: sec1.3#notation
SOURCE: source/arxiv_version.tex#notation@L249-L249
DISPOSITION: NODE eq:fwp, thm:gram-projections#hs, cor:quant#hs
REASON: operator, HS and trace notation (L249)
ITEM: sec2.1#stft
KIND: definition
SOURCE: source/arxiv_version.tex#sec2.1-stft@L284-L284
DISPOSITION: NODE eq:modulus, lem:chi.1, lem:chi.2, lem:chi.3, lem:chi.4, ext:stft-c0
REASON: definition of the STFT V_g f(w) = <f, pi(w)g>
ITEM: sec2.4#fw-def
KIND: definition
SOURCE: source/arxiv_version.tex#sec2.4-fw@L307-L310
DISPOSITION: NODE eq:fwp, thm:gram-projections#hs
REASON: definition of the Fourier-Wigner transform S X(w) = tr(X pi(w))
```
and set `SOURCE: source/arxiv_version.tex#eq:modulus@L288-L291` in item eq:modulus and
`SOURCE: source/arxiv_version.tex#lem:chi@L292-L303` in item lem:chi.

K16 (nit) sec3#hs-gram.
```
DISPOSITION: NODE thm:gram-projections#hs, cor:quant#hs
REASON: A is the HS Gram matrix of the P_{z_j} (L389-L393); read at L415 by the source
    route thm:gram-projections#hs and by cor:quant#hs
```

K17 (nit) cite:HRT96.
```
REASON: linear independence of Gaussian Gabor systems, used by Proposition 5.5 (fact at
    L876, used without citation at L1397); the uses at L91, L93, L99, L101 (introduction)
    and L713, L715 (other [HRT96] results in the unused growth discussion) are used by no
    in-scope proof
```

## 8. Blocking issues

None. The four minor FAILs (K1, K10, K11, K12) are field, edge and coverage repairs that
leave every root closure, route owner, Lean route obligation and frozen anchor unchanged;
recommend applying them in the next writer pass before freezing the graph. The 13 nits are
wording, mapping and consistency repairs.

## 9. Process confirmation

I read no implementation Lean (HRTLean/Provider, HRTLean/Infra, vendor/), no proof body
(only declaration statements up to the first `:=` of HRTLean/Frozen files), no README,
audit, approval, project memory or Lean proof-status material. I used no network and
spawned no agent. Python ran only from stdin and wrote no file. The only file I created or
changed is this report.
