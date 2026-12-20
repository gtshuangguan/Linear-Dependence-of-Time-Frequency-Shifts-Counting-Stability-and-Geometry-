# Slice C topology review (reviewer tag: slice-review-C)

Slice: source Section 5 (L1176-L1406), Section 6 (L1407-L1521, exclusions), intro Theorem D and
the H^1 definition (L198-L240). Owned files: slice-C-nodes.md (26 nodes), slice-C-coverage.md
(28 items). Verdict totals: nodes 12 PASS / 14 FAIL; coverage items 20 PASS / 8 FAIL.

## 1. Source spans actually read

arxiv_version.tex, read in full:
- L1176-L1406 (Section 5: standing assumptions, Thm 5.1 + proof, Prop 5.2 + proof, Section 5.2
  preamble L1308-L1354, Prop 5.3 + proof, Cor 5.4 + proof, Prop 5.5 + proof, L1404).
- L1407-L1521 (Section 6 to end of file, incl. examples, comparison, computations, AI
  disclosure, acknowledgement).
- L190-L245 (end of Theorem C, L198 remark, L204 H^1 definition, Theorem D L206-L230,
  L232-L238 commentary, start of notation).
Cross-references read: L175-L189 (Theorem B), L255-L304 (Section 2.1, rho/pi, Lemma 2.1),
L349-L383 (Prop 3.1 + proof; L364 computation), L395-L500 (Thm 3.3, eq:radius, eq:beta, eq:cube,
eq:intphi, eq:dual, eq:psinorm, L494-L498 F-bound), L618-L630 (Cor 3.7), L706-L720 (HRT96
citations at L713/L715), L870-L970 (Section 4.1: g_d, L876 HRT96, Hermite basis L894-L899,
eq:hermite-coef, eq:Rk, Prop 4.2, Thm 4.3, Rem 4.4), L1015-L1025 (packing step), L1130-L1170
(Thm 4.10 + proof, L1142-L1148 beta and eps_0 choice).
Packet: BRIEF.md, slice-C-nodes.md, slice-C-coverage.md, DEVIATIONS.md (whole), all-nodes.md
(blocks of every cross-slice node my slice touches, plus a consumer scan of the whole graph),
DEPGRAPH_COVERAGE.md (header, all items in my ranges, related citation/display items).
Frozen declaration statements only (to identify anchors): Thm51, Thm51Loj, Prop52Rate,
Prop52RateLoj, Prop52Sharp, Prop53, Cor54, Prop55, GaborSpanGaussOrder, HermiteM0,
MemH1IffLineDeriv, FinrankHermiteSpan, Defs/Lojasiewicz. Memory was not consulted.

## 2. Node verdicts

| node id | verdict | reason |
|---|---|---|
| ext:hrt96 | PASS | statement matches L876; nit: NOTE says "cited at L1397" (used uncited there) |
| eq:first-order | FAIL | DEPS empty; proof L1309-L1341 uses rho/pi law, strong continuity, gap |
| ext:exppoly-indep | PASS | matches L1401; nit: NOTE locator L1399 should be L1401 |
| prop:gauss-nondeg#source | FAIL | misses weyl (L1397), M bridge, g_d in H^1, diff. conjunct |
| prop:gauss-nondeg#coeff | FAIL | PR-18 replaces [HRT96]; ext:hrt96 edge mislabels the bound |
| prop:gauss-nondeg | PASS | fields match L1392-L1394 + R17/D-15/D-16; routes OR-modeled correctly |
| ext:lojasiewicz | PASS | matches L1234 and Defs/Lojasiewicz; PR-23 discharge recorded in NOTE |
| sec1#H1-weak | PASS | companion of memH1 (R19/D-17); nit: no source proof, say so in NOTE |
| sec5.2#Vm-dim | PASS | companion of hermiteSpan (R28); nit: its only consumer edge is spurious |
| thm:global | FAIL | source DEPS conjoined with ROUTES (AND/OR); Moyal missing; wrong targets |
| thm:global#pr23 | PASS | DEPS #loj + ext:lojasiewicz exactly as PR-23 says |
| thm:global#l2ball | FAIL | depends on ext:lojasiewicz though PR-20 uses hL; misses PR-20 inputs |
| thm:global#loj | PASS | matches frozen Thm51Loj; relative anchor (D-22) |
| prop:gauss-hausdorff | FAIL | source DEPS conjoined with PR-23 route (AND/OR) |
| prop:gauss-hausdorff#pr23 | PASS | DEPS #loj + ext:lojasiewicz exactly as PR-23 says |
| prop:gauss-hausdorff#analytic | FAIL | ext:lojasiewicz dep though PR-21 uses hL; inputs missing |
| prop:gauss-hausdorff#loj | PASS | matches frozen Prop52RateLoj |
| prop:gauss-hausdorff#sharp-source | FAIL | dim V = m obligation; Hermite basis, norm missing |
| prop:gauss-hausdorff#sharp-witness | FAIL | DEPS empty; PR-22 uses Theorem A; dim V_m hidden |
| prop:gauss-hausdorff#sharp | PASS | matches L1301 + R26/D-23 and frozen Prop52Sharp |
| prop:ellipsoid#source | FAIL | misses M = M_{z_0} bridge (L1350-L1354), abs(K_M) gap (L1373) |
| prop:ellipsoid#fourier | FAIL | sec1#H1-weak not used by PR-19 (it uses memH1 itself) |
| prop:ellipsoid | PASS | matches L1356-L1362 + R21/D-19; routes OR-modeled correctly |
| cor:total-volume | FAIL | proof uses d_H(E,E_eps) -> 0 (L1387, from L1198); no node/edge |
| sec5.2#gauss-shift-order | FAIL | L1404 bridge is a SOURCE_GAP; misses norm, g_d in H^1, limit |
| sec5.2#hermite-M0 | FAIL | Vm-dim edge unneeded; misses M bridge, g_1 in H^1; drops 0 in E |

## 3. Coverage verdicts

| coverage item | verdict | reason |
|---|---|---|
| thm:global | FAIL | printed proof has no route node; Moyal (L1215) and L1198 unrepresented |
| prop:gauss-hausdorff | FAIL | printed rate argument (L1305) has no route node |
| prop:ellipsoid | FAIL | REASON's PR-19/l.204 claim unsupported; L1348-L1354, L1373 unmapped |
| cor:total-volume | PASS | NODE cor:total-volume is right |
| prop:gauss-nondeg | PASS | mapping right (add #coeff-bound if section 4 is accepted) |
| ex:fpvv | PASS | unused by in-scope proofs (L1410: numerical observations); see 5.10 |
| ex:oussa | PASS | as ex:fpvv |
| thm:D | PASS | alias per S-4 checked against L206-L230: D(1)=5.1 at kappa=1/2 + 5.2, D(2), D(3) |
| sec1#H1-weak | PASS | L204 definition; used by Prop 5.3 hypotheses |
| sec5.2#gauss-shift-order | PASS | L1404 (also L234, L969 per R27); mapping right |
| sec5.2#hermite-M0 | PASS | L1404 M_0 = 0; mapping right |
| sec5.2#disk | PASS | S-4 excludes it; no in-scope proof uses it |
| eq:stft-shift | FAIL | own derivation (L1222-L1223) unrepresented; source owner not listed |
| eq:residual-dist | PASS | inside eq:first-order's proof; S-4 true |
| eq:first-order | PASS | display mapped to its node |
| eq:sandwich | PASS | inside prop:ellipsoid#source (L1366) |
| cite:HRT96 | PASS | ext:hrt96 right; nit: REASON's "intro" is the conjecture, L715 omitted |
| cite:Loj63 | PASS | ext:lojasiewicz |
| cite:Loj84 | PASS | ext:lojasiewicz |
| cite:Kur98 | PASS | ext:lojasiewicz |
| heading#local-geometry-of-effective-exceptional-sets | FAIL | L1184-L1187 used claims |
| heading#hausdorff-convergence | FAIL | L1198 claim d_H(E,E_eps) -> 0 is used but not inventoried |
| heading#local-shape-at-a-nondegenerate-point | FAIL | L1313-L1341, L1348-L1354 not inventoried |
| heading#numerical-experiments | PASS | results ex:fpvv, ex:oussa, cite:Li99 inventoried |
| heading#comparison-with-proposition-prop-localization | FAIL | L1486-L1490 bound not inventoried |
| heading#details-of-the-computations | PASS | no results; nothing used in scope |
| heading#ai-disclosure | PASS | no results |
| heading#acknowledgement | PASS | no results |

Notes to table 3: the FAILed heading#local-geometry item's REASON ("its results are inventoried
separately") is false for the standing facts L1184-L1187, which are used at L1273 and L1387 and
by PR-20 (6), PR-21 (2). The heading#comparison FAIL is low severity (out of scope, reason text
only).

## 4. Replacement fragments

Format: a line that starts with two spaces continues the previous field (keeps lines <= 100
chars). `@` locators abbreviate `source/arxiv_version.tex#` as `S#` and
`external:HRTLean-DEVIATIONS#PR-n` as `PR-n` ONLY in EDGE lines below; expand them when merging.
All new node blocks carry TOPOLOGY_STATUS: PROPOSED, EXTRACTOR: slice-review-C, REVIEWER: -,
LEAN_STATUS: NOT_STARTED, LEAN_REF: -, LEAN_NOTE: -, CONTRACT_VERSION: 1, FROZEN_*: -,
ROUTES: - and ROUTE_FOR: - unless stated; these lines are written out in the first block and
abbreviated as "(standard tail)" afterwards.

### 4.1 Main defects, in one paragraph each

(a) AND/OR. thm:global and prop:gauss-hausdorff list the printed proof's prerequisites as DEPS
(conjunctive) next to ROUTES: #pr23. In this graph DEPS are required by every route
(cf. prop:hrt-equiv), so PR-23 would also need cor:measure, eq:hermite-coef, etc., which
PR-20/PR-21 do not use (eq:hermite-coef "is not a proof obligation unless a printed route is
chosen"). Fix: route nodes thm:global#source and prop:gauss-hausdorff#source; owners DEPS: -.

(b) Relative anchors depend on the external. thm:global#l2ball (PR-20) and
prop:gauss-hausdorff#analytic (PR-21) are routes of the _of_lojasiewicz anchors, whose statement
carries hL; PR-20/PR-21 are "proved relative to the external input hL only (D-22)". Their
DEPS on ext:lojasiewicz make the relative anchors wait on the external and double-count it in
#pr23. Remove; hL is a hypothesis of the owner, not a graph prerequisite.

(c) Proof-internal targets. Thm 5.1 uses "the lower bound for ||F||_{L^2(Q)} in the proof of
Theorem 3.3" (L1238) and "the constant eps_0 of Theorem 4.10" with "beta(delta) >= 4N eps^2 by
the choice of eps_1" (L1237-L1242). The statement of Thm 3.3 bounds the full-space form, which
does not bound the Q-restricted one (wrong direction); Thm 4.10's statement is existential in
eps_0. Targets must be a new step thm:gram-projections#Fbound (L494-L497) and cor:measure#beta.
PR-20 (4) uses the same cube bound ("cube-Q exponential-sum bound of PR-14").

(d) Missing citation. L1215 cites Moyal [Gr01, Thm 3.2.1]; no edge to ext:moyal.

(e) Unmodeled source claims used by in-scope proofs: L1184-L1198 (E_eps compact, decreasing to
E, d_H -> 0; used L1273, L1387, L1404, PR-20 (6), PR-21 (2)); L1313-L1341 (first-order
expansion of rho(z)g, with uncited differentiability of translations/modulations); L1348-L1354
(M of l.1348 = M_{z_0} of Theorem D = frozen nondegMatrix, and differentiability, D-15);
L1373 (abs(K_M) formula, unproved); shared Thm 5.1 steps reused at L1305 (Lojasiewicz descent,
chain-of-balls diameter); g_d in H^1 and |x| g_d in L^2 (never stated, needed L1397, L1404).

### 4.2 New nodes owned by this slice

```
NODE: sec5#Eeps-limit
KIND: claim
TITLE: Standing facts of Section 5: dist formula, E_eps compact and decreasing to E, d_H -> 0
STATEMENT_SOURCE: source/arxiv_version.tex#sec:locgeo@L1184-L1198
PROOF_SOURCE: source/arxiv_version.tex#sec:locgeo@L1184-L1198
CONTRACT_ID: src.sec5#Eeps-limit
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d >= 1; ||f|| = 1; V finite-dimensional, orthonormal basis v_1..v_m
SOURCE_QUANTIFIERS: for all f, V
SOURCE_CONCLUSION: dist(pi(z)f,V)^2 = 1 - sum_j abs(V_f v_j(z))^2; z -> dist(pi(z)f,V)
  continuous and -> 1 at infinity; E_eps compact for eps < 1, decreasing to E as eps -> 0;
  if E nonempty then d_H(E,E_eps) -> 0 as eps -> 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:chi.4
ROUTES: -
ROUTE_FOR: -
EDGE: lem:chi.4 | source/arxiv_version.tex#sec:locgeo@L1187-L1187 | V_f v_j in C_0(R^{2d})
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-review-C
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: L1198 asserts d_H(E,E_eps) -> 0 from L1187 without argument. Finiteness of E
  (L1183, Cor 3.7 = thm:count) is deliberately left out: no consumer below needs it.
  Consumers: thm:global#source (L1273), prop:gauss-hausdorff#source (L1305), cor:total-volume
  (L1387), sec5.2#gauss-shift-order (L1404), thm:global#l2ball (PR-20 (6)),
  prop:gauss-hausdorff#analytic (PR-21 (2)).
```

```
NODE: eq:stft-shift
KIND: display
TITLE: V_{u_z}u_z(w) = e^{-2 pi i omega(z,w)} V_ff(w) for u_z = pi(z)f
STATEMENT_SOURCE: source/arxiv_version.tex#eq:stft-shift@L1224-L1226
PROOF_SOURCE: source/arxiv_version.tex#thm:global-proof@L1222-L1223
CONTRACT_ID: src.eq:stft-shift
SOURCE_HYPOTHESES: f in L^2(R^d)
SOURCE_QUANTIFIERS: for all z, w in R^{2d}
SOURCE_CONCLUSION: V_{pi(z)f} pi(z)f (w) = e^{-2 pi i omega(z,w)} V_ff(w)
CONSTANT_SCOPE: none
DEPS: sec2.1#weyl
EDGE: sec2.1#weyl | S#thm:global-proof@L1222-L1223 | the L364 computation
  pi(z)^* pi(w) pi(z) = e^{2 pi i omega(z,w)} pi(w) ("computation in the proof of Prop 3.1")
NOTE: Reused at L1229 and L1238; PR-20 (3) uses it as G_z(w) = e^{2 pi i sigma(w,z)} V_ff(w).
  sec2.1#weyl rather than prop:indep#trace: only the inner-product step of L364 is used, not the
  trace (whose Lean route PR-2 is a trace on a finite span).
(standard tail)
```

```
NODE: thm:global#h-analytic
KIND: step
TITLE: h is real analytic, h -> int_Q abs(V_ff)^2 > 0 at infinity, small sublevel sets compact
STATEMENT_SOURCE: source/arxiv_version.tex#thm:global-proof@L1222-L1232
PROOF_SOURCE: source/arxiv_version.tex#thm:global-proof@L1222-L1232
CONTRACT_ID: src.thm:global#h-analytic
SOURCE_HYPOTHESES: hypotheses of thm:global; Q, w_1..w_k and h as at L1207-L1213
SOURCE_QUANTIFIERS: for all f, V
SOURCE_CONCLUSION: h real analytic on R^{2d}; h(z) -> int_Q abs(V_ff)^2 > 0 as abs(z) -> inf;
  {h <= eta} compact for small eta > 0 and decreasing to {h = 0} as eta -> 0
CONSTANT_SCOPE: none
DEPS: eq:stft-shift, ext:riemann-lebesgue
EDGE: eq:stft-shift | S#thm:global-proof@L1227-L1231 | h rewritten with e^{-2 pi i omega(z,w)}
EDGE: ext:riemann-lebesgue | S#thm:global-proof@L1232-L1232 | each integral -> 0 at infinity
NOTE: SOURCE_GAP: L1232 asserts without proof or citation that the Fourier transform of a
  compactly supported integrable function extends to an entire function. Positivity of
  int_Q abs(V_ff)^2 is from (eq:radius). Source route only (PR-20 (3), (4) replace it).
(standard tail)
```

```
NODE: ext:riemann-lebesgue
KIND: external
TITLE: Riemann-Lebesgue lemma
STATEMENT_SOURCE: external:standard#riemann-lebesgue
PROOF_SOURCE: external:standard#riemann-lebesgue
CONTRACT_ID: src.ext:riemann-lebesgue
SOURCE_HYPOTHESES: F in L^1(R^n)
SOURCE_QUANTIFIERS: for all n, F
SOURCE_CONCLUSION: the Fourier transform of F tends to 0 at infinity
CONSTANT_SCOPE: none
DEPS: -
NOTE: Named without citation at L1232. Consumed only by the source route of thm:global.
(standard tail)
```

```
NODE: sec5.1#loj-components
KIND: step
TITLE: Lojasiewicz descent: every component of a small sublevel set meets the zero set
STATEMENT_SOURCE: source/arxiv_version.tex#thm:global-proof@L1234-L1235
PROOF_SOURCE: source/arxiv_version.tex#thm:global-proof@L1234-L1235
CONTRACT_ID: src.sec5.1#loj-components
SOURCE_HYPOTHESES: phi: R^{2d} -> [0,inf) C^1 (real analytic in all uses); {phi <= eta} compact
  for small eta and decreasing to {phi = 0}; near each zero, abs(grad phi) >= c phi^theta
  with c > 0, theta in (0,1)
SOURCE_QUANTIFIERS: for all phi; exists eta_0(phi) > 0; for all 0 < eta < eta_0
SOURCE_CONCLUSION: grad phi != 0 on {phi <= eta_0} minus {phi = 0}; every connected component
  of {phi <= eta} meets {phi = 0}
CONSTANT_SCOPE: eta_0 depends on phi
DEPS: -
NOTE: Proved for h at L1234-L1235; reused for phi = dist(pi(z)g_d,V)^2 at L1305 ("the
  Lojasiewicz argument in the proof of Theorem 5.1 applies to this function in place of h").
  The gradient inequality is a hypothesis so that the hL-relative routes PR-20 (7), PR-21 (2)
  share the step; the source routes discharge it with ext:lojasiewicz.
(standard tail)
```

```
NODE: sec5.1#chain-diam
KIND: step
TITLE: A connected set covered by n closed delta-balls has diameter at most 2 n delta
STATEMENT_SOURCE: source/arxiv_version.tex#thm:global-proof@L1253-L1258
PROOF_SOURCE: source/arxiv_version.tex#thm:global-proof@L1258-L1258
CONTRACT_ID: src.sec5.1#chain-diam
SOURCE_HYPOTHESES: S in R^{2d} covered by n closed balls of radius delta
SOURCE_QUANTIFIERS: for all S, n, delta
SOURCE_CONCLUSION: every connected component of S has diameter <= 2 n delta
CONSTANT_SCOPE: none
DEPS: -
NOTE: Reused at L1305 ("every component has diameter at most 2 m delta"). PR-20 (5) and
  PR-21 (3) use the preconnected form. Distinct from sec4#packing (the cover itself).
(standard tail)
```

```
NODE: sec5.2#rho-expansion
KIND: step
TITLE: rho(z)g = g + L_z g + o(abs(z)) in L^2 for g = rho(z_0)f, z_0 in E
STATEMENT_SOURCE: source/arxiv_version.tex#subsec:schwartz-local@L1309-L1341
PROOF_SOURCE: source/arxiv_version.tex#subsec:schwartz-local@L1313-L1341
CONTRACT_ID: src.sec5.2#rho-expansion
SOURCE_HYPOTHESES: f in H^1 (weak derivatives, l.204); abs(x) f in L^2; z_0 in E(f,V)
SOURCE_QUANTIFIERS: for all f, V, z_0; as z -> 0
SOURCE_CONCLUSION: g := rho(z_0)f lies in V, g in H^1, abs(x) g in L^2; rho(z)g = g + L_z g
  + o(abs(z)) in L^2 with L_z g = -a.grad g + 2 pi i (b.x) g
CONSTANT_SCOPE: none
DEPS: sec1#H1-weak, ext:strong-continuity, sec2.1#weyl
EDGE: sec1#H1-weak | S#subsec:schwartz-local@L1313-L1320 | frozen memH1 f read as the weak
  gradient H^1 of l.204 that T_a g = g - a.grad g + o(abs(a)) uses
EDGE: ext:strong-continuity | S#subsec:schwartz-local@L1330-L1330 | modulations strongly
  continuous
EDGE: sec2.1#weyl | S#subsec:schwartz-local@L1336-L1337 | rho(z) = e^{-pi i a.b} M_b T_a; also
  g a unimodular multiple of pi(z_0)f (L1309)
NOTE: SOURCE_GAP: L1313 ("the same holds for g") and L1318-L1325 (translations differentiable
  on H^1, modulations differentiable when abs(x) g in L^2) are asserted without proof or
  citation. Lean route PR-19 (1) replaces this step.
(standard tail)
```

```
NODE: sec5.2#M-ident
KIND: step
TITLE: M of l.1348 equals M_{z_0} of Theorem D; z -> pi(z_0+z)f differentiable at 0
STATEMENT_SOURCE: source/arxiv_version.tex#subsec:schwartz-local@L1348-L1354
PROOF_SOURCE: source/arxiv_version.tex#subsec:schwartz-local@L1348-L1354
CONTRACT_ID: src.sec5.2#M-ident
SOURCE_HYPOTHESES: as sec5.2#rho-expansion
SOURCE_QUANTIFIERS: for all f, V, z_0
SOURCE_CONCLUSION: (I-P_V) L_z g = sum_i z_i v_i and ||(I-P_V) L_z g||^2 = <Mz,z>;
  z -> pi(z_0+z)f differentiable at 0; M = M_{z_0} of l.218 (frozen nondegMatrix, D-15)
CONSTANT_SCOPE: none
DEPS: sec5.2#rho-expansion, sec2.1#weyl
EDGE: sec5.2#rho-expansion | S#subsec:schwartz-local@L1348-L1354 | derivative of rho(z)g at 0
  is L_z g
EDGE: sec2.1#weyl | S#subsec:schwartz-local@L1350-L1352 | pi(z_0+z)f = c(z) rho(z) g, abs(c) = 1
NOTE: SOURCE_GAP: smoothness of c and the vanishing of the c-derivative terms after I - P_V
  are asserted (L1352-L1354); differentiability of z -> pi(z_0+z)f is implicit. Needed by each
  source route whose frozen statement uses nondegMatrix: prop:ellipsoid#source,
  prop:gauss-nondeg#source, sec5.2#hermite-M0.
(standard tail)
```

```
NODE: prop:ellipsoid#KM-volume
KIND: step
TITLE: abs(K_M) = omega_{2d} det(M)^{-1/2} for M positive definite
STATEMENT_SOURCE: source/arxiv_version.tex#prop:ellipsoid-proof@L1373-L1373
PROOF_SOURCE: source/arxiv_version.tex#prop:ellipsoid-proof@L1373-L1373
CONTRACT_ID: src.prop:ellipsoid#KM-volume
SOURCE_HYPOTHESES: M real symmetric positive definite of size 2d
SOURCE_QUANTIFIERS: for all M
SOURCE_CONCLUSION: volume of {y : y^t M y <= 1} = omega_{2d} det(M)^{-1/2}
CONSTANT_SCOPE: none
DEPS: -
NOTE: SOURCE_GAP: asserted without proof at L1373 (PR-19 (2): "the printed (unproved) volume
  formula for K_M"). Source route only.
(standard tail)
```

```
NODE: sec5.2#gauss-H1
KIND: step
TITLE: g_d in H^1(R^d) and abs(x) g_d in L^2(R^d)
STATEMENT_SOURCE: source/arxiv_version.tex#sec5.2-gauss-shift@L1404-L1404
PROOF_SOURCE: source/arxiv_version.tex#sec5.2-gauss-shift@L1404-L1404
CONTRACT_ID: src.sec5.2#gauss-H1
SOURCE_HYPOTHESES: d >= 1
SOURCE_QUANTIFIERS: for all d
SOURCE_CONCLUSION: memH1 g_d and abs(x) g_d in L^2
CONSTANT_SCOPE: none
DEPS: -
NOTE: SOURCE_GAP: never stated. Implicit where (eq:first-order) is applied to g_d (L1397), where
  Prop 5.3 and Cor 5.4 are applied to Gaussian-shift spans (L1404), and in M_0 = 0 (L1404,
  d = 1). Hypotheses hH1 and hx of the frozen Prop53/Cor54 must be discharged for gaussWin.
(standard tail)
```

```
NODE: prop:gauss-nondeg#coeff-bound
KIND: step
TITLE: Gaussian coefficient bound with separate distances (Lean route PR-18 (1))
STATEMENT_SOURCE: external:HRTLean-DEVIATIONS#PR-18
PROOF_SOURCE: external:HRTLean-DEVIATIONS#PR-18
CONTRACT_ID: src.prop:gauss-nondeg#coeff-bound
SOURCE_HYPOTHESES: z_1..z_N distinct in R^{2d}; c in C^N
SOURCE_QUANTIFIERS: for all N, z, c, i
SOURCE_CONCLUSION: abs(c_i)^2 <= 4^{N-1} N! prod_{j != i} max(1, dist(z_j,z_i)^{-2})
  ||sum_j c_j pi(z_j) g_d||^2; in particular finite Gaussian Gabor systems are independent
CONSTANT_SCOPE: none
DEPS: sec4.1#gauss-moments, sec2.1#weyl
EDGE: sec4.1#gauss-moments | PR-18 | moment expansion of PR-15
EDGE: sec2.1#weyl | PR-18 | translate z_i to 0 as in PR-15 (cf. prop:gauss-eig#moments)
NOTE: Not in the source; added for the Lean proof (ledger row PR-18). It replaces ext:hrt96 on
  the Lean route ("instead of citing [HRT96]").
(standard tail)
```

```
NODE: prop:gauss-hausdorff#witness-dim
KIND: step
TITLE: dim span{x_1^k g_d : k < m} = m
STATEMENT_SOURCE: external:HRTLean-DEVIATIONS#PR-22
PROOF_SOURCE: external:HRTLean-DEVIATIONS#PR-22
CONTRACT_ID: src.prop:gauss-hausdorff#witness-dim
SOURCE_HYPOTHESES: d >= 1; m >= 1
SOURCE_QUANTIFIERS: for all d, m
SOURCE_CONCLUSION: finrank span{x_1^k g_d : k < m} = m
CONSTANT_SCOPE: none
DEPS: -
NOTE: Obligation of the frozen conclusion finrank V = m and of Theorem A's hypothesis used by
  PR-22. PR-22 does not say how it is proved; for d = 1 it is sec5.2#Vm-dim (PR-17).
(standard tail)
```

### 4.3 New nodes proposed for other slices (cross-slice)

```
NODE: thm:gram-projections#Fbound
KIND: step
TITLE: Lower bound for ||F||_{L^2(Q)}, F an exponential sum with delta-separated frequencies
STATEMENT_SOURCE: source/arxiv_version.tex#thm:gram-projections-proof@L494-L497
PROOF_SOURCE: source/arxiv_version.tex#thm:gram-projections-proof@L494-L497
CONTRACT_ID: src.thm:gram-projections#Fbound
SOURCE_HYPOTHESES: N >= 2; delta > 0; nu_1..nu_N delta-separated; s = r/sqrt(2d); Q = [-s,s]^{2d}
SOURCE_QUANTIFIERS: for all c in C^N
SOURCE_CONCLUSION: ||sum_j c_j e^{2 pi i nu_j.w}||^2_{L^2(Q)} >= (1/N)(2s/(N+1)^2)^{2d}
  (1 + dN/(2 r delta))^{-2(N-1)} ||c||^2
CONSTANT_SCOPE: none
DEPS: thm:gram-projections#intphi, thm:gram-projections#dual, thm:gram-projections#psinorm
EDGE: thm:gram-projections#intphi | S#thm:gram-projections-proof@L494-L496 | int phi bound
EDGE: thm:gram-projections#dual | S#thm:gram-projections-proof@L494-L496 | abs(c_i) bound
EDGE: thm:gram-projections#psinorm | S#thm:gram-projections-proof@L494-L496 | ||psi_i|| bound
NOTE: Used at L1238 ("the lower bound for ||F||_{L^2(Q)} in the proof of Theorem 3.3") and by
  PR-20 (4). thm:gram-projections should then depend on it and #cAc (via eq:cube) instead of
  #intphi, #dual, #psinorm directly. Owner: slice holding thm:gram-projections.
(standard tail)
```

```
NODE: ext:hermite-onb
KIND: external
TITLE: Hermite functions h_alpha form an orthonormal basis of L^2(R^d), h_0 = g_d
STATEMENT_SOURCE: external:Fo89#ch1
PROOF_SOURCE: external:Fo89#ch1
CONTRACT_ID: src.ext:hermite-onb
SOURCE_HYPOTHESES: d >= 1
SOURCE_QUANTIFIERS: for all d
SOURCE_CONCLUSION: {h_alpha : alpha in N_0^d} is an orthonormal basis of L^2(R^d); h_0 = g_d
CONSTANT_SCOPE: none
DEPS: -
NOTE: Asserted at L894-L898; the facts cited at L899 are only (eq:hermite-coef), (eq:fock-orth).
  Used at L1305 (Hermite expansion of v; orthonormal h_{(k,0..0)} give the dist formula and
  dim V_m = m). Also used by rem:sharp and the Hermite routes of Prop 4.2. Owner: Section 4.1
  slice. Source routes only (PR-15..PR-17, PR-21, PR-22 avoid Hermite functions).
(standard tail)
```

### 4.4 New route nodes for the AND/OR fix

```
NODE: thm:global#source
KIND: route
TITLE: Theorem 5.1, source route: analytic h, Lojasiewicz descent, packing in L^2(Q), gap step
STATEMENT_SOURCE: source/arxiv_version.tex#thm:global@L1200-L1205
PROOF_SOURCE: source/arxiv_version.tex#thm:global-proof@L1207-L1292
CONTRACT_ID: src.thm:global#source
SOURCE_HYPOTHESES: as thm:global (corrected in 4.5)
SOURCE_QUANTIFIERS: for all d, m, r, kappa; exists C; for all f, V; exists eps_0; for all
  0 < eps < eps_0
SOURCE_CONCLUSION: d_H(E,E_eps) <= C eps^{1/m^2} with C = 2 m^2 eps_1^{-1/m^2}
CONSTANT_SCOPE: C depends on d, m, r, kappa; eps_0 on f and V
DEPS: ext:moyal, eq:stft-shift, thm:global#h-analytic, ext:lojasiewicz, sec5.1#loj-components,
  thm:gram-projections#Fbound, cor:measure#beta, lem:kyfan, sec4#packing, sec5.1#chain-diam,
  sec5#Eeps-limit
ROUTES: -
ROUTE_FOR: thm:global
EDGE: ext:moyal | S#thm:global-proof@L1215-L1218 | h <= ||V_{u_z}u_z - V_v v||^2 = 1 - ||v||^4
EDGE: eq:stft-shift | S#thm:global-proof@L1238-L1238 | Gram matrix A of V_{u_{z_j}}u_{z_j} on Q
EDGE: thm:global#h-analytic | S#thm:global-proof@L1234-L1235 | {h <= eta} compact, -> {h = 0}
EDGE: ext:lojasiewicz | S#thm:global-proof@L1234-L1234 | gradient inequality at zeros of h
EDGE: sec5.1#loj-components | S#thm:global-proof@L1260-L1261 | component through z meets {h=0}
EDGE: thm:gram-projections#Fbound | S#thm:global-proof@L1238-L1240 | with (eq:radius):
  lambda_N(A) >= beta(delta)
EDGE: cor:measure#beta | S#thm:global-proof@L1237-L1242 | beta(delta) >= 4 N eps^2 with
  eps_1 = (beta(1)/(4N))^{1/2} (the value fixed in the proof of Thm 4.10, L1146)
EDGE: lem:kyfan | S#thm:global-proof@L1243-L1248 | lambda_N(A) <= sum_j h(z_j)
EDGE: sec4#packing | S#thm:global-proof@L1258-L1258 | m^2 delta-balls cover {h <= 2 eps^2}
EDGE: sec5.1#chain-diam | S#thm:global-proof@L1253-L1258 | components: diameter <= 2 m^2 delta
EDGE: sec5#Eeps-limit | S#thm:global-proof@L1273-L1277 | d_H -> 0 gives dist(z,E) < a/3
NOTE: The printed argument, split out of thm:global so that it is an alternative to PR-23.
(standard tail)
```

```
NODE: prop:gauss-hausdorff#source
KIND: route
TITLE: Proposition 5.2 rate, source route: Hermite expansion, Lojasiewicz descent, Thm 4.3 cover
STATEMENT_SOURCE: source/arxiv_version.tex#prop:gauss-hausdorff@L1296-L1300
PROOF_SOURCE: source/arxiv_version.tex#prop:gauss-hausdorff-proof@L1305-L1305
CONTRACT_ID: src.prop:gauss-hausdorff#source
SOURCE_HYPOTHESES: d >= 1; m >= 2; dim V = m; E(g_d,V) nonempty
SOURCE_QUANTIFIERS: for all d, m; exists C(d,m); for all V; exists eps_0(V); for all
  0 < eps < eps_0
SOURCE_CONCLUSION: d_H(E(g_d,V), E_eps(g_d,V)) <= 2 m delta, delta = (eps/eps_0(m))^{1/m}
CONSTANT_SCOPE: C depends on d and m; eps_0 on V
DEPS: eq:hermite-coef, ext:hermite-onb, sec2.1#weyl, sec4.1#gauss-norm, sec5#Eeps-limit,
  ext:lojasiewicz, sec5.1#loj-components, cor:gauss-measure.bound, sec5.1#chain-diam
ROUTES: -
ROUTE_FOR: prop:gauss-hausdorff
EDGE: eq:hermite-coef | S#prop:gauss-hausdorff-proof@L1305-L1305 | <rho(z)g_d,v> entire in zeta
EDGE: ext:hermite-onb | S#prop:gauss-hausdorff-proof@L1305-L1305 | expansion of v in h_alpha
EDGE: sec2.1#weyl | S#prop:gauss-hausdorff-proof@L1305-L1305 | rho(z) vs pi(z): unimodular phase
EDGE: sec4.1#gauss-norm | S#prop:gauss-hausdorff-proof@L1305-L1305 | dist^2 = 1 - sum, ||g_d||=1
EDGE: sec5#Eeps-limit | S#prop:gauss-hausdorff-proof@L1305-L1305 | sublevel sets E_eps compact
EDGE: ext:lojasiewicz | S#prop:gauss-hausdorff-proof@L1305-L1305 | inequality for dist^2
EDGE: sec5.1#loj-components | S#prop:gauss-hausdorff-proof@L1305-L1305 | components meet E
EDGE: cor:gauss-measure.bound | S#prop:gauss-hausdorff-proof@L1305-L1305 | E_eps in m balls of
  radius delta (the source cites the proof's "delta-separated sets have <= m points")
EDGE: sec5.1#chain-diam | S#prop:gauss-hausdorff-proof@L1305-L1305 | diameter <= 2 m delta
NOTE: The printed argument, split out of prop:gauss-hausdorff (alternative to PR-23).
(standard tail)
```

### 4.5 Corrected field lines for FAILed owned nodes

thm:global:
```
SOURCE_HYPOTHESES: d >= 1; ||f|| = 1; m >= 2; dim V = m; E(f,V) nonempty; 0 < kappa < 1; r > 0;
  kappa <= abs(V_f f) on B(0,r) (eq:radius)
DEPS: -
ROUTES: thm:global#source, thm:global#pr23
EDGE: thm:global#source | S#thm:global-proof@L1207-L1292 | source route
EDGE: thm:global#pr23 | PR-23 | Lean route
```
(Remove the five source EDGE lines; they move, retargeted, to thm:global#source. The dropped
premises 0 < kappa < 1, r > 0 are part of (eq:radius) at L396 and of frozen Thm51.)

prop:gauss-hausdorff:
```
DEPS: -
ROUTES: prop:gauss-hausdorff#source, prop:gauss-hausdorff#pr23
EDGE: prop:gauss-hausdorff#source | S#prop:gauss-hausdorff-proof@L1304-L1306 | source route
EDGE: prop:gauss-hausdorff#pr23 | PR-23 | Lean route
```

thm:global#l2ball:
```
SOURCE_HYPOTHESES: hL; d >= 1; m >= 2; r > 0; 0 < kappa < 1 (kappa < 1 unused, PR-20);
  ||f|| = 1; kappa <= abs(V_f f) on the closed ball B_r; dim V = m; E nonempty
SOURCE_QUANTIFIERS: for all d, m, r, kappa; exists C; for all f, V; exists eps_0(f,V); for all
  0 < eps < eps_0
DEPS: eq:stft-shift, thm:gram-projections#Fbound, lem:kyfan, cor:measure#beta, sec4#packing,
  sec5.1#chain-diam, sec5.1#loj-components, sec5#Eeps-limit
EDGE: eq:stft-shift | PR-20 | (3) G_z(w) = e^{2 pi i sigma(w,z)} V_ff(w)
EDGE: thm:gram-projections#Fbound | PR-20 | (4) cube-Q bound of PR-14, Q in B_r: Riesz bound
EDGE: lem:kyfan | PR-20 | (4) beta(delta) <= sum_j h(z_j)
EDGE: cor:measure#beta | PR-20 | beta(delta) >= beta(1) delta^{2 m^2}
EDGE: sec4#packing | PR-20 | (4) m^2 balls cover; {h = 0} finite; sublevel set compact
EDGE: sec5.1#chain-diam | PR-20 | (5) preconnected set in n balls: diameter <= 2 n rho
EDGE: sec5.1#loj-components | PR-20 | (7) descent, hL transported to h
EDGE: sec5#Eeps-limit | PR-20 | (6) E_eps inside any open neighbourhood of E, "as printed"
```
(Remove ext:lojasiewicz: hL is a hypothesis of the owner thm:global#loj (D-22), so the edge made
the relative anchor wait on the external. Remove thm:gram-projections: its statement bounds the
full-space form, not the B_r-restricted one PR-20 (4) needs.)

prop:gauss-hausdorff#analytic:
```
SOURCE_HYPOTHESES: hL; d >= 1; m >= 2; dim V = m; E(g_d,V) nonempty
SOURCE_QUANTIFIERS: for all d, m; exists C(d,m); for all V; exists eps_0(V); for all
  0 < eps < eps_0
DEPS: sec4.1#gauss-norm, sec5#Eeps-limit, sec5.1#loj-components, cor:gauss-measure.bound,
  sec5.1#chain-diam
EDGE: sec4.1#gauss-norm | PR-21 | (1) phi = 1 - sum_j abs(<v_j, pi(z)g_d>)^2 needs ||g_d|| = 1
EDGE: sec5#Eeps-limit | PR-21 | (2) {phi <= 1/4} compact: dist -> 1 at infinity (STFT decay)
EDGE: sec5.1#loj-components | PR-21 | (2) the descent of PR-20 (7), with hL
EDGE: cor:gauss-measure.bound | PR-21 | (3) E_eps in m balls of radius (eps/eps_0)^{1/m}
EDGE: sec5.1#chain-diam | PR-21 | (3) by PR-20 (5): every point within 2 m rho of E
```
(Remove ext:lojasiewicz, as for #l2ball. The old quantifier line "for all V, eps" dropped the
threshold eps_0(V) and made the conclusion read for every eps.)

prop:gauss-hausdorff#sharp-source:
```
SOURCE_CONCLUSION: dim V_m = m; E(g_d,V_m) = {0}; E_eps(g_d,V_m) has points at distance
  ~ pi^{-1/2} (m!)^{1/2m} eps^{1/m} from 0
DEPS: eq:hermite-coef, eq:Rk, ext:hermite-onb, sec4.1#gauss-norm
EDGE: ext:hermite-onb | S#prop:gauss-hausdorff-proof@L1305-L1305 | h_{(k,0..0)} orthonormal:
  dist formula and dim V_m = m (owner asserts finrank V = m)
EDGE: sec4.1#gauss-norm | S#prop:gauss-hausdorff-proof@L1305-L1305 | dist^2 = 1 - ...
```

prop:gauss-hausdorff#sharp-witness:
```
DEPS: thm:count, prop:gauss-hausdorff#witness-dim
EDGE: thm:count | PR-22 | "E(g_d,V_m) is finite (Theorem A) and contains 0": dist(z,E) >= rho
EDGE: prop:gauss-hausdorff#witness-dim | PR-22 | finrank V_m = m (owner conclusion, Thm A input)
```

prop:ellipsoid#source:
```
DEPS: eq:first-order, sec5.2#M-ident, prop:ellipsoid#KM-volume
EDGE: sec5.2#M-ident | S#prop:ellipsoid-proof@L1365-L1368 | <Mz,z> = ||(I-P_V) L_z g||^2 and
  M = M_{z_0} = frozen nondegMatrix (the statement's M)
EDGE: prop:ellipsoid#KM-volume | S#prop:ellipsoid-proof@L1373-L1373 | abs(K_M) formula
```
(Its SOURCE_* lines describe the sandwich, as route nodes in other slices describe their key
claim; not failed for that.)

prop:ellipsoid#fourier:
```
DEPS: sec2.1#weyl
```
(Remove sec1#H1-weak: PR-19 (1) takes abs(xi) F g in L^2 from "H^1 (Mathlib's Sobolev space,
R19)", i.e. from memH1 itself; it never uses memH1_iff_lineDeriv. Keep the edge only if the
PR-19 row is amended to say the route goes through the weak-derivative characterization.)

cor:total-volume:
```
DEPS: prop:ellipsoid, thm:count, sec5#Eeps-limit
EDGE: sec5#Eeps-limit | S#cor:total-volume-proof@L1387-L1387 | d_H(E,E_eps) -> 0, so E_eps lies
  in the union of the z_0 + U_{z_0} for small eps
```

sec5.2#gauss-shift-order:
```
DEPS: prop:gauss-nondeg, prop:ellipsoid, cor:total-volume, sec4.1#gauss-norm, sec5.2#gauss-H1,
  sec5#Eeps-limit
EDGE: prop:gauss-nondeg | S#sec5.2-gauss-shift@L1404-L1404 | E = Lambda, M_lambda positive
  definite; applied to subsets of Lambda it gives independence, so dim V = #Lambda >= 2
EDGE: sec4.1#gauss-norm | S#sec5.2-gauss-shift@L1404-L1404 | hypothesis ||f|| = 1 for f = g_d
EDGE: sec5.2#gauss-H1 | S#sec5.2-gauss-shift@L1404-L1404 | hypotheses f in H^1, abs(x) f in L^2
EDGE: sec5#Eeps-limit | S#sec5.2-gauss-shift@L1404-L1404 | E_eps inside the local neighbourhoods
NOTE: Also stated at L234 and L969 (ruling R27, D-24). SOURCE_GAP: L1404 asserts
  d_H(E,E_eps) = O(eps) as a consequence of Prop 5.3 without argument; the lower bound c eps
  (R27) is only asserted ("of order eps") at L234.
```

sec5.2#hermite-M0:
```
SOURCE_CONCLUSION: 0 in E(g_1,V_m); z -> pi(0+z)g_1 differentiable at 0;
  nondegMatrix g_1 V_m 0 = 0
DEPS: sec5.2#M-ident, sec5.2#gauss-H1
EDGE: sec5.2#M-ident | S#sec5.2-hermite-M0@L1404-L1404 | M_0 is the real Gram matrix of
  (I-P_V) L_z g_1, and L_z g_1 = 2 pi ((a+ib) x) g_1 lies in V_m; differentiability
EDGE: sec5.2#gauss-H1 | S#sec5.2-hermite-M0@L1404-L1404 | g_1 in H^1, abs(x) g_1 in L^2
```
(Remove sec5.2#Vm-dim: x g_1 in V_m needs only m >= 2, not dim V_m = m. The frozen HermiteM0
also asserts 0 in E(g_1, V_m), which the old SOURCE_CONCLUSION dropped.)

eq:first-order:
```
DEPS: sec5.2#rho-expansion, sec2.1#weyl
EDGE: sec5.2#rho-expansion | S#subsec:schwartz-local@L1339-L1346 | rho(z)g = g + L_z g + o
EDGE: sec2.1#weyl | S#subsec:schwartz-local@L1309-L1311 | (eq:residual-dist): rho(z)g is a
  unimodular multiple of pi(z_0+z)f
```

prop:gauss-nondeg#source:
```
SOURCE_HYPOTHESES: d >= 1; lambda_j distinct; V = span pi(lambda_j) g_d
SOURCE_CONCLUSION: E(g_d,V) = Lambda; for each i, z -> pi(lambda_i+z)g_d differentiable at 0
  and M_{lambda_i} positive definite
DEPS: ext:hrt96, eq:first-order, ext:exppoly-indep, sec2.1#weyl, sec5.2#M-ident, sec5.2#gauss-H1
EDGE: sec2.1#weyl | S#prop:gauss-nondeg-proof@L1397-L1397 | dist(pi(lambda_i+z)g_d,V) =
  dist(pi(z)g_d, rho(lambda_i)^*V), shifts at lambda_j - lambda_i
EDGE: sec5.2#M-ident | S#prop:gauss-nondeg-proof@L1397-L1401 | <M_0 z,z> = ||(I-P_V) L_z g_d||^2;
  differentiability; M = frozen nondegMatrix
EDGE: sec5.2#gauss-H1 | S#prop:gauss-nondeg-proof@L1397-L1397 | g_d meets (eq:first-order)'s
  hypotheses
```
(The owner's conclusion has the differentiability conjunct (R17, D-15/D-16); the route must
supply it.)

prop:gauss-nondeg#coeff:
```
DEPS: prop:gauss-nondeg#coeff-bound, sec2.1#weyl
EDGE: prop:gauss-nondeg#coeff-bound | PR-18 | (1) pi(z)g_d not in V for z not in Lambda;
  (3) applied to {lambda + s v} with Lambda: dist >= c s ||v||
EDGE: sec2.1#weyl | PR-18 | (2) pi(lambda+z) = phase pi(lambda) pi(z) for the derivative
```
(Remove ext:hrt96 and the direct sec4.1#gauss-moments edge (moved to #coeff-bound). PR-18 proves
E = Lambda "instead of citing [HRT96]", and step (3) needs the quantitative bound, which is not
the statement of ext:hrt96.)

### 4.6 Coverage replacements

```
ITEM: thm:global
DISPOSITION: NODE thm:global, thm:global#source, thm:global#loj, thm:global#l2ball,
  thm:global#pr23, thm:global#h-analytic, sec5.1#loj-components, sec5.1#chain-diam,
  ext:lojasiewicz, ext:moyal, ext:riemann-lebesgue
REASON: Theorem 5.1; printed route thm:global#source (Moyal at L1215, Riemann-Lebesgue at
  L1232); relative anchor #loj (R24) with Lean route PR-20; unconditional route PR-23
REVIEWER: slice-review-C

ITEM: prop:gauss-hausdorff
DISPOSITION: NODE prop:gauss-hausdorff, prop:gauss-hausdorff#source, prop:gauss-hausdorff#loj,
  prop:gauss-hausdorff#analytic, prop:gauss-hausdorff#pr23, prop:gauss-hausdorff#sharp,
  prop:gauss-hausdorff#sharp-source, prop:gauss-hausdorff#sharp-witness,
  prop:gauss-hausdorff#witness-dim
REASON: Proposition 5.2: rate (printed route, #loj with PR-21, PR-23) and sharpness (printed
  route and PR-22)

ITEM: prop:ellipsoid
DISPOSITION: NODE prop:ellipsoid, prop:ellipsoid#source, prop:ellipsoid#fourier,
  prop:ellipsoid#KM-volume
REASON: Proposition 5.3; printed route (eq:first-order, M = M_{z_0} bridge, abs(K_M) formula
  asserted at L1373) and Lean route PR-19. The l.204 H^1 definition enters the printed route
  (sec5.2#rho-expansion via sec1#H1-weak), not PR-19.

ITEM: eq:stft-shift
DISPOSITION: NODE eq:stft-shift
REASON: reused display (L1229, L1238; PR-20 (3)); derived from the L364 computation (L1222)

ITEM: heading#local-geometry-of-effective-exceptional-sets
REASON: section heading; its theorem-like units are inventoried separately and the standing
  facts L1184-L1198 are item sec5#Eeps-limit

ITEM: heading#hausdorff-convergence
REASON: subsection heading; the claim d_H(E,E_eps) -> 0 (L1198) is item sec5#Eeps-limit

ITEM: heading#local-shape-at-a-nondegenerate-point
REASON: subsection heading; L1313-L1341 is item sec5.2#rho-expansion, L1348-L1354 is item
  sec5.2#M-ident, displays are itemized

ITEM: heading#comparison-with-proposition-prop-localization
REASON: subsection heading; numerical comparison, and the tail bound for abs(V_f f) at
  L1486-L1490 serves only the computations; no in-scope proof uses them
```

New items (KIND claim unless noted; COVERAGE_STATUS: PROPOSED; EXTRACTOR: slice-review-C):
```
ITEM: sec5#Eeps-limit        SOURCE: S#sec:locgeo@L1184-L1198            NODE sec5#Eeps-limit
ITEM: sec5.1#loj-components  SOURCE: S#thm:global-proof@L1234-L1235     NODE (same)
ITEM: sec5.1#chain-diam      SOURCE: S#thm:global-proof@L1253-L1258     NODE (same)
ITEM: sec5.2#rho-expansion   SOURCE: S#subsec:schwartz-local@L1313-L1341 NODE (same)
ITEM: sec5.2#M-ident         SOURCE: S#subsec:schwartz-local@L1348-L1354 NODE (same)
ITEM: prop:ellipsoid#KM-volume  SOURCE: S#prop:ellipsoid-proof@L1373-L1373  NODE (same)
ITEM: sec5.2#gauss-H1        SOURCE: S#sec5.2-gauss-shift@L1404-L1404  NODE (same); implicit
```
REASONs: proof paragraphs reused by other proofs or carrying a SOURCE_GAP (see 4.2).

## 5. Cross-slice observations and open questions

1. thm:gram-projections#Fbound (4.3) belongs to the Theorem 3.3 slice; both Thm 5.1's printed
   proof (L1238) and PR-20 (4) use the internal cube bound, never Thm 3.3's statement.
2. ext:hermite-onb (4.3) belongs to the Section 4.1 slice; rem:sharp and the Hermite routes of
   Prop 4.2 use the orthonormal basis (L894-L898) but list only eq:hermite-coef / eq:fock-orth.
3. sec5.2#Vm-dim has no correct consumer. cor:gauss-measure.sharp's frozen conclusion asserts
   dim V = m and PR-17 says "dim V_m = m is proved", so cor:gauss-measure.sharp#taylor (and
   rem:sharp) should depend on it.
4. sec4.1#gauss-norm has no consumer anywhere in all-nodes.md; Section 5 needs it (4.4, 4.5).
5. cor:measure: after the fix nothing in Section 5 depends on its statement; the source uses
   the proof's value eps_0 = (beta(1)/(4N))^{1/2} (L1146). Consider stating that value inside
   cor:measure#beta's conclusion so thm:global#source's edge is self-contained.
6. cite:Gr01's REASON should add the Moyal use at L1215 (thm:global#source). NOTE updates:
   ext:strong-continuity is also used at L1330; lem:chi.4 at L1187 (sec5#Eeps-limit).
7. ext:hrt96 is consumed only by the printed route after the #coeff fix, like eq:hermite-coef.
   If R18 ("proved, not assumed") is meant to require a Lean proof of the ext:hrt96 statement
   itself, the orchestrator should record how (the PR-18 coefficient bound implies it), since
   external nodes cannot carry ROUTES.
8. Same schema limit for ext:lojasiewicz: its Lean proof under PR-23 (vendored PaperLib on
   TauCeti, a larger trust base) is recorded only in NOTE and DEVIATIONS. Open: does the graph
   need an explicit node for that external Lean input?
9. thm:global#loj's PROOF_SOURCE cites the printed proof while its only route is PR-20; fine as
   a relative anchor, but a source route (thm:global#source minus ext:lojasiewicz) could be added
   if the graph wants the printed proof to support #loj too.
10. Section 6 exclusions cite "the project plan"; no S-row covers Section 6. The graph header
    scopes "Sections 2-5", and L1410 says the example claims are numerical observations. Suggest
    an S-row or citing those two facts in the REASONs of ex:fpvv and ex:oussa.
11. Nits: ext:hrt96 NOTE "cited at L1397" (uncited there); ext:exppoly-indep NOTE L1399 -> L1401;
    cite:HRT96 REASON "intro" is the conjecture (L91, L93), L713/L715 cite other HRT96 results
    in remarks; thm:global#pr23 CONSTANT_SCOPE omits eps_0(f,V); sec1#H1-weak and sec5.2#Vm-dim
    have no source proof (definition lines as PROOF_SOURCE), worth a NOTE.
12. Figures (L1190-L1195 etc.) are not inventoried; captions only restate results. Harmless.
13. No cycles found, before or after the proposed changes. Theorem D alias checked.
