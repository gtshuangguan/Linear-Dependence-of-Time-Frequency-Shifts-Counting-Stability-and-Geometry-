# final-check-4: final check of final-fixes.diff (application of K1-K17)

Reviewer tag: final-check-4. Inputs: /tmp/graphrev/fpacket/ only, plus declaration statements
(up to the first `:=`) of the ten Frozen files listed in section 1.
Wrapping convention: a field or EDGE line longer than 100 characters is wrapped here; its
continuation lines are indented by four spaces. Join them with one space when applying.

## 0. Result

- Diff content: header EXTERNAL_POLICY, 14 changed nodes, 2 dashboard lines; 8 changed and
  3 new coverage items. Every one of K1-K17 is applied. Deviations from the K text are
  cosmetic: K4 and K5 write norm(f) = 1 instead of ||f|| = 1 (as the owner thm:global and the
  route thm:global#l2ball already do), K11 inserts "for all", K10 reorders the EDGE lines.
- Point 1 (header and nodes): 15 checked, 14 PASS, 1 FAIL (nit). Dashboard lines: PASS.
- Point 2 (eleven coverage items): 8 PASS, 3 FAIL (all nit).
- Point 3 (breakage elsewhere): no premise lost, no route owner changed; 1 FAIL (nit), a
  cross-reference in sec1#thmD-sketch left stale by K14.
- Total: 5 FAIL = 0 major, 0 minor, 5 nit. Blocking issues: none.
- Recount (my own Python, stdin only, over DEPGRAPH-stripped.md and DEPGRAPH_COVERAGE.md):
  132 nodes; 277 edges = DEPS + ROUTES, and for every node the EDGE targets equal DEPS plus
  ROUTES; 36 routes, ROUTE_FOR consistent both ways; no external node with DEPS or ROUTES;
  no missing target; no cycle; root closure = all 132; 41 leaves, 16 external leaves;
  35 frozen anchors; 18 SOURCE_GAP notes; 172 coverage items, 74 EXCLUDED, no duplicate
  ITEM, every DISPOSITION node exists, every node is named by some item. All match the
  regenerated dashboard (edges 276 -> 277 from K10, items 169 -> 172 from K12 and K15).

## 1. Spans read

arxiv_version.tex, read line by line:
- L60-L140 (pi at L72-L75, [HRT96] at L91-L101, (eq:linearboundEg), E_eps at L129-L137).
- L144-L196 (Theorems A-C), L196-L257 (d_H and H^1 at L204, Theorem D L206-L230, sketch
  L232-L238, notation L242-L257).
- L258-L345 (Weyl shifts L260-L282, STFT L284, (equi:chi), (eq:modulus) L288-L291, Lemma 2.1
  and L303, Fourier-Wigner L306-L319, Lemma 2.2 and proof L322-L342).
- L345-L432 (Prop 3.1 and proof, HS Gram matrix L389-L393, Thm 3.3, L415-L426).
- L560-L660 (end of Thm 3.5 proof, L581; Cor 3.6-3.8; N_{d,f}), L700-L720 ([HRT96] L713, L715).
- L811-L1045 (Section 4 defs L812-L822, Prop 4.1, g_d L872-L876, Prop 4.2 and proof,
  (eq:hermite-coef), (eq:fock-orth), Thm 4.3 L944-L958, Remark 4.4 L960-L970, Lemma 4.5,
  sigma L999-L1002, Prop 4.6, Thm 4.7 L1028-L1041, L1042).
- L1107-L1166 (Cor 4.9 and proof, Thm 4.10 and proof).
- L1174-L1406 (Section 5 opening L1176-L1198, Thm 5.1 and proof L1200-L1292, Prop 5.2 and
  proof L1294-L1306, L1308-L1354, Prop 5.3 and proof, Cor 5.4 and proof, Prop 5.5 and proof
  L1390-L1402, L1404).
- Whole-file searches: all \label lines; every \cite in L258-L1406; every HRT96 cite;
  every "Hausdorff" and d_H; every tr, HS and op-norm use. A line-coverage script over all
  SOURCE ranges of the coverage manifest.
DEPGRAPH-stripped.md: header; all 14 changed nodes; their consumers and dependencies and
the route siblings (prop:gauss-nondeg, sec4.1#gauss-norm, sec5.2#gauss-H1, ext:hrt96,
eq:first-order, sec5#Eeps-limit, prop:ellipsoid, prop:ellipsoid#KM-volume, cor:total-volume,
thm:global, thm:global#source, thm:global#l2ball, every prop:gauss-hausdorff node, rem:sharp,
sec5.2#hermite-M0, sec5.2#gauss-shift-order, thm:gram-projections, #cAc, #hs, cor:quant#hs,
cor:measure#beta, lem:chi.1, lem:chi.2, ext:reciprocal-exppoly, thm:count#source,
thm:count#pr3-4, sec1#tfshift, sec2.1#weyl, eq:modulus); every SOURCE_GAP note; dashboard.
DEPGRAPH_COVERAGE.md: header; the 11 items of point 2; equi:chi, eq:fwp, cor:subspace,
rem:sharp, prop:gauss-nondeg, thm:D, sec1#H1-weak, sec1#thmD-sketch, sec1#eff-exceptional-set,
sec1.3#Pz, sec4#defs, figures, cite:Gr01, cite:BAKO20, and the headings near the changes.
DEVIATIONS.md: D-1, D-14, D-15, D-16, D-18, D-21, D-24, D-25, D-26, PR-17, PR-18, PR-19,
PR-20, PR-21, PR-22, PR-23, S-3, S-4. confirm-review-3.md and final-fixes.diff in full.
Frozen declaration statements only (file start to the first `:=`): Thm43, Thm43Sharp, Thm47,
Thm410, Prop42Order, Thm51, Thm51Loj, FinrankHermiteSpan, Prop52Rate, Prop52Sharp.

## 2. Node table (every node changed in the diff)

| node | verdict | reason |
|---|---|---|
| (header) EXTERNAL_POLICY | PASS | K9 verbatim; every named case checked (note a) |
| eq:fwp | PASS | K2: L315 is the density argument, L319 is unargued |
| thm:hrt-volume | PASS | K11: L1033 eps_0(m,c) > 0, C > 0; frozen Thm47 order |
| cor:measure | PASS | K11: L1135; frozen Thm410 binds eps_0 > 0, C > 0 |
| prop:gauss-eig.order | PASS | K11: C(N,k) > 0 at L889; Prop42Order picks C before d |
| cor:gauss-measure.bound | PASS | K1: 0 < eps <= eps_0 at L945, as frozen Thm43 |
| cor:gauss-measure.sharp#taylor | PASS | K11: c, eps_1 > 0 (PR-17 disk radius) |
| cor:gauss-measure.sharp | PASS | K11: as frozen Thm43Sharp (c > 0, eps_1 > 0) |
| prop:gauss-nondeg#source | PASS | K10: three EDGEs at L1397, where eq:first-order is used |
| sec5.2#Vm-dim | FAIL nit | NOTE puts the D-14 witness at L1301, L1404 (F1) |
| thm:global#pr23 | PASS | K5: Euclidean closed ball, as Thm51 (norm w <= r, D-1) |
| thm:global#loj | PASS | K4: same, as frozen Thm51Loj; PR-20 B_r is max-norm |
| prop:gauss-hausdorff#analytic | PASS | K6: L1305 delta = (eps/eps_0(m))^{1/m}; PR-21 (3) |
| prop:gauss-hausdorff#sharp-source | PASS | K8: E = {0}; distance ~ c eps^{1/m} (L1305) |
| prop:gauss-hausdorff#sharp-witness | PASS | K7: PR-22 rho = (eps/K)^{1/m}, c = K^{-1/m} |
| (dashboard) edges, items | PASS | 277 and 172/74 confirmed by recount |

Notes on PASS verdicts that needed reconstruction:
a. EXTERNAL_POLICY: L1232 (entire extension) is SOURCE_GAP on thm:global#h-analytic, L1318
   (H^1 differentiability) on sec5.2#rho-expansion, L1373 (|K_M| formula) on the step
   prop:ellipsoid#KM-volume. lem:chi.2 is a claim with PROOF_SOURCE L303. ext:reciprocal-exppoly
   (cited at L581) has its printed argument as PROOF_SOURCE L581, and both consumers
   (thm:count#source, thm:count#pr3-4) carry prop:indep#expsum. Of the other cites in
   L258-L1406, the results used by in-scope proofs (L311, L337, L876, L899, L1215, L1234,
   and L292 apart from the lem:chi.2 argument at L303) have no printed proof; the rest
   (L386, L511, L619, L713, L715, L822, L1168, L1177) are remarks or background. So the
   "one exception" wording is exact.
b. eq:fwp: L315 "By sesquilinearity and the density of finite-rank operators, S extends";
   L319 "and SX(w) = tr(X pi(w)) for every w when X is trace class" has no argument.
c. K11 nodes: L1033 eps_0 = eps_0(m,c), C = C(d,m,c,q); the proof (L1040) gives
   eps_0 = (c/(2(m+1)))^{1/2}, independent of d and q, so "exists eps_0; for all d, q" is
   right. L1135 eps_0, C depend on d, m, r, kappa. L889 C = C(N,k); the proof constant at
   L938 does not involve d.
d. prop:gauss-nondeg#source: (eq:first-order) is invoked at L1397 for f = g_d; its recorded
   hypotheses are norm(f) = 1 (sec4.1#gauss-norm, L876), H^1 and |x|f in L^2
   (sec5.2#gauss-H1), dim V = m (independence, ext:hrt96, used at L1397) and z_0 in E
   (trivial). The norm premise is a standing hypothesis (L1179) that the derivation
   L1309-L1347 does not itself use, but since eq:first-order records it, the edge is
   needed. sec4.1#gauss-norm has no DEPS, so no cycle, and it already had seven consumers.
e. Route quantifiers now agree with their owners: #sharp-source and #sharp-witness with
   prop:gauss-hausdorff#sharp and frozen Prop52Sharp (0 < eps < eps_1); #taylor with
   cor:gauss-measure.sharp (0 < eps <= eps_1); #loj and #pr23 with thm:global.

## 3. Coverage items of point 2

| item | verdict | reason |
|---|---|---|
| sec5#standing | FAIL nit | range, mapping right; REASON overstates (F2) |
| sec2.1#stft | PASS | L284 defines V_g f in Section 2.1; consumers listed |
| sec2.4#fw-def | FAIL nit | range, mapping right; Fourier-Wigner is 2.2, L306 (F3) |
| sec1.3#notation | FAIL nit | L249 also fixes the inner-product convention (F4) |
| eq:modulus | PASS | L288 lead-in plus display L289-L291 = node source |
| lem:chi | PASS | L292 cite, L294-L302 lemma, L303 proof of (2) |
| sec1#hausdorff-dist | PASS | adds L1198 and L1361 uses; mapping complete |
| sec1#thmD-gauss-order | PASS | L234: Prop 5.5 sentence, then the D-24 order claims |
| sec3#hs-gram | PASS | a_ij read at L415 by #hs and at L1123 by cor:quant#hs |
| cite:HRT96 | PASS | all seven cites plus the uncited use at L1397 |
| heading#local-geometry-of-effective-exceptional-sets | PASS | see note h |

Notes:
f. The K15 narrowing leaves no gap: L249 notation, L251 sec1.3#Pz, L253-L256
   sec1.3#fourier, L258 and L260 headings, L262-L282 sec2.1#weyl, L284 sec2.1#stft,
   L285-L287 equi:chi, L288-L291 eq:modulus, L292-L303 lem:chi, L306 heading, L307-L310
   sec2.4#fw-def. The only uncovered non-blank lines in L242-L325 are L311-L315 (the proof
   of eq:fwp, covered by its PROOF_SOURCE as for every proof) and L317-L319 (observation 1).
g. sec1#hausdorff-dist: d_H or "Hausdorff distance" at L204, L212, L222, L1198, L1203,
   L1273, L1299, L1361, L1387, L1404; each is in a listed node or in thm:D (own item), and
   the L1387 use goes through sec5#Eeps-limit. sec3#hs-gram: #hs is the source route of the
   step thm:gram-projections#cAc, which is what "the source route" means here. cite:HRT96:
   the cites are L91, L93, L99, L101, L713, L715, L876.
h. The heading item's SOURCE is L1176 only and its REASON accounts for L1177; this is the
   convention of heading#numerical-experiments (L1408-L1410 named in REASON, not in SOURCE).
   L1179-L1183 is exactly the standing paragraph (no line overlaps sec5#Eeps-limit; L1183
   also holds the clause "For an orthonormal basis ... of V," that leads into the L1184
   display, which is harmless). L1183 cites
   Corollary 3.7 (cor:subspace, an alias of thm:count by R5), and cor:total-volume carries
   the thm:count edge at L1387 as the REASON says.

## 4. Point 3: breakage elsewhere

- K1 restricts cor:gauss-measure.bound to 0 < eps <= eps_0(m). Its consumers
  prop:gauss-hausdorff#source (L1305) and prop:gauss-hausdorff#analytic (PR-21 (3)) use the
  cover only for small eps, below their own eps_0(V); no premise is lost.
- K10 adds one edge to a leaf with no DEPS: leaves 41, closure 132, no cycle (recounted).
- K11 and K4-K8 change no DEPS, ROUTES or ROUTE_FOR; ROUTE_FOR checked both ways.
- K15 and K16 remove eq:modulus and thm:gram-projections from two DISPOSITION lists; both
  are still named by their own items, and every node is still named by some item.
- K14 extends sec1#thmD-gauss-order to the first sentence of L234, but the overlapping
  EXCLUDED item sec1#thmD-sketch (L232-L238) still assigns only "the L234 order claims" to
  it, so the Prop 5.5 sentence reads as excluded there: FAIL nit (F5).

## 5. Corrections for each FAIL

F1 (nit) sec5.2#Vm-dim. The NOTE puts "the frozen D-14 witness" beside "(L1301, L1404)", but
D-14 is Theorem 4.3 and Remark 4.4 (L944-L969; its sole consumer cor:gauss-measure.sharp
takes this node at L961), L1404 is the D-25 remark on M_0, and Prop 5.2 states dim V = m
itself at L1297, not only through the standing L1179. Replace NOTE by:
```
NOTE: Companion of the frozen definition hermiteSpan (ruling R28, D-25). SOURCE_GAP: dim V_m = m
    is never stated. L961 defines V_m; Theorem 4.3 (L945) admits dim V <= m, so the printed
    sharpness at L949 needs only that. Equality is needed by the frozen D-14 witness
    (Thm43Sharp), which the sole consumer cor:gauss-measure.sharp takes from this node at L961,
    and by the Section 5 uses of V_m for d = 1: Prop 5.2 sharpness (dim V = m at L1297, V_m at
    L1305) and the M_0 = 0 remark (L1404, standing dim V = m at L1179); for the printed V_m it
    follows from orthonormality of the h_k, for hermiteSpan from independence of the x^k g_1
    (PR-17).
```

F2 (nit) sec5#standing. "carried by each Section 5 statement" is too strong: Proposition 5.5
is stated for every m (R17, D-16), and two nodes in this item's own DISPOSITION,
eq:first-order and sec5#Eeps-limit, do not carry m >= 2 (confirm-review-3 itself advised not
to add it to eq:first-order). D-26 says each anchor carries the hypotheses it relies on.
```
REASON: Section 5 standing hypotheses d >= 1, norm(f) = 1, m >= 2, dim V = m and the
    definitions of E and E_eps; each Section 5 statement carries those it relies on (D-26):
    not norm(f) = 1 in Prop 5.2, not m >= 2 in Prop 5.5 (R17, D-16) or in the steps
    eq:first-order and sec5#Eeps-limit; E finite by Corollary 3.7 (L1183) is the thm:count
    edge of cor:total-volume at L1387
```

F3 (nit) sec2.4#fw-def. Section 2 has three subsections (L260, L306, L322); the
Fourier-Wigner transform is Section 2.2, and node eq:fwp already uses the anchor
sec2.2-fourier-wigner for these lines. KIND, DISPOSITION and REASON are right.
```
ITEM: sec2.2#fw-def
SOURCE: source/arxiv_version.tex#sec2.2-fourier-wigner@L307-L310
```

F4 (nit) sec1.3#notation. L249 has two sentences; the second fixes the inner product as
linear in the first variable, which the header CONVENTIONS line cites as source L249 and
which no other item covers. The narrowed REASON names only the first. DISPOSITION is right.
```
REASON: operator, HS and trace notation, and the convention that the inner product is linear
    in the first variable and conjugate-linear in the second (L249; header CONVENTIONS line)
```

F5 (nit) sec1#thmD-sketch (not in the diff; stale after K14).
```
REASON: proof sketch of Theorem D (restated by the Section 5 proofs, which are itemized) and
    numerical remarks (L234 last sentence, L236-L238) about Section 6; the rest of L234 (the
    Proposition 5.5 sentence and the order claims) is item sec1#thmD-gauss-order
```

## 6. Observations outside the brief's scope (not counted, not blocking)

1. Coverage item eq:fwp has SOURCE L316-L316, while node eq:fwp has STATEMENT_SOURCE
   L316-L319; L317-L319, including the L319 clause that K2 now marks SOURCE_GAP, lie in no
   item. This predates the diff. Suggested: `SOURCE: source/arxiv_version.tex#eq:fwp@L316-L319`.
2. Item lem:chi keeps the REASON "items 1, 3, 4 are cited from [Gr01]"; L292 records all four
   items from [Gr01] and [BAKO20], and item 2 is cited too (its equality case is argued at
   L303). cite:Gr01 and cite:BAKO20 map all four, so nothing is lost; wording only.

## 7. Blocking issues

None. All five FAILs are nits in NOTE, REASON or item naming. None changes a DEPS, ROUTES,
ROUTE_FOR or EDGE line, a root closure, a route owner, a Lean route obligation or a frozen
anchor. Every K1-K17 correction is applied faithfully and is right by the source. Applying
F1-F5 is recommended before freezing but is not required for publication.

## 8. Process confirmation

I read no implementation Lean (HRTLean/Provider, HRTLean/Infra, vendor/) and no proof body:
for the ten Frozen files named in section 1 I printed only the text from the start of the
file to the first `:=`. I read no README, audit, approval, project memory or Lean
proof-status material. I used no network and spawned no agent. Python ran with -I from stdin.
At the start I wrote one scratch table to /tmp/cov_items.tsv (outside the packet and the
repository) and deleted it a few steps later; no other file was created or changed besides
this report.
