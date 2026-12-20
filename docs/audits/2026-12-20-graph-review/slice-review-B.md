# Slice B topology review (reviewer tag: slice-review-B)

Scope: source Section 4 (L811-L1175, including Section 4.1) and Theorems B and C (L179-L196).
Files reviewed: slice-B-nodes.md (35 nodes), slice-B-coverage.md (32 items).

## 1. Source spans actually read

- arxiv_version.tex L170-L210: Theorems B and C, the text around them, start of Theorem D.
- L240-L345: notation (closed balls, delta-separation, |E| for measurable sets, inner product
  convention), rho versus pi (L262-L282), (eq:modulus), Lemma 2.1, Gram matrices, Lemma 2.2.
- L388-L413: matrix A (L391), Theorem 3.3, (eq:radius), (eq:beta) and the remark after it.
- L640-L662 and L700-L706: definition of N_{d,f} (L643), L649 facts, Proposition 3.9.
- L811-L1180: all of Section 4 (every line) and the first lines of Section 5.
- L1179-L1240: Section 5 setup (compactness of E_eps at L1183-L1187) and the Theorem 5.1 proof
  start, to check cross-references and whether Section 5 uses the L820 closedness claim.
- Grep hits for slice-B labels and citations elsewhere: L162, L198, L1294, L1305, L1404,
  L1477-L1484 (no in-scope proof outside Section 4 cites rem:covering, Ver18 or Gr15).
- Also read: BRIEF.md, DEVIATIONS.md (D-rows, PR-1..PR-23, S-1..S-4), the slice-A and slice-C
  blocks of all-nodes.md that my nodes reference or that reference my nodes, and the coverage
  manifest entries for cite:Gr01, cite:HRT96, sec5.2#gauss-shift-order.
- Frozen declaration statements only (docstring + signature, no proof bodies):
  HRTLean/Frozen/{DecayRadiusLtTop, Prop41, Prop46, Thm47, Prop48, Cor49Ineq, Cor49Card,
  Thm410, NormGaussWin, Prop42Lower, Prop42Order, Thm43, Thm43Sharp}.lean.

## 2. Node verdicts (35 nodes: 12 PASS, 23 FAIL)

| node | verdict | reason |
|---|---|---|
| sec4#Rf | PASS | L825-L829 = frozen; lem:chi.1 (nonempty), lem:chi.4 (compact) used at L829 |
| prop:localization#proj | FAIL | drops norm(f) = 1, needed for 1 - dist^2 = norm(P_V pi(z)f)^2 |
| prop:localization | FAIL | PR-10 route unmodeled (Lean drops lem:chi.3); L857 uses only R_f def |
| ext:eig-continuity | PASS | uncited fact at L996, rightly external; 'Weyl' label noted in 5 |
| lem:blocks | FAIL | drops the standing premise norm(f) = 1 (L812); edges L992-L996 correct |
| sec4#packing | PASS | L1021 maximality argument; reused at L957, L1052-L1055, L1161 |
| sec4#ballvol | PASS | L1161-L1164 union bound with Euclidean ball volume (R1) |
| prop:hrt-equiv | PASS | (2)=>(3) kyfan + packing; (3)=>(1) needs nothing; routes own (1)=>(2) |
| prop:hrt-equiv#blocks | PASS | L1015 uses lem:blocks; optional gram-eig edge noted in 5 |
| prop:hrt-equiv#riesz | FAIL | PR-11 bounds lambda_{m+1} via a unit eigenvector: no gram-eig |
| thm:hrt-volume | FAIL | CONSTANT_SCOPE none vs eps_0(m,c), C(d,m,c,q) (L1033); drops norm(f) = 1 |
| prop:counting-covering | FAIL | routes not parallel; superadd belongs in routes; N1 rationale |
| prop:counting-covering#blocks | FAIL | proof uses prop:superadd (L1089-L1094), not in DEPS |
| prop:counting-covering#riesz | FAIL | concludes a lemma, not the cover claim; uses Prop 3.9 |
| cor:quant#hs | FAIL | TITLE has HS Gram identity a_ij (L391), SOURCE_CONCLUSION omits it |
| cor:quant.dist-sum | FAIL | lambda_i(A) >= beta from A >= beta I (L1125, PR-13): no gram-eig |
| cor:quant.in-particular | FAIL | CONSTANT_SCOPE none; source fixes eps = eps(d,N,r,kappa,delta) |
| cor:measure#beta | PASS | algebra on (eq:beta) at L1142-L1145; needs no theorem |
| cor:measure | FAIL | CONSTANT_SCOPE none vs eps_0, C = (d,m,r,kappa) (L1135); deps right |
| sec4.1#gauss-norm | FAIL | source has d >= 1 (L872), not d >= 0; L876 unproved, no SOURCE_GAP |
| eq:hermite-coef | PASS | cited display L900-L902 ([Fo89], [Gr01]); external proof source |
| eq:fock-orth | PASS | cited display L904-L906 |
| eq:Rk | FAIL | identity and bound at L934 asserted without proof; no SOURCE_GAP |
| ext:poincare-separation | PASS | named without citation at L926; statement matches the use |
| sec4.1#gauss-moments | PASS | matches PR-15 Gram formula and moment expansion; no source deps |
| prop:gauss-eig#hermite | FAIL | L920 uses Hermite orthonormality (L895): no node; weyl at L917 |
| prop:gauss-eig#moments | PASS | matches PR-15; same conclusion as #hermite |
| prop:gauss-eig.lower | FAIL | c(k) bound uses the unproved L882 Theta inequality: no node |
| prop:gauss-eig.order#hermite | FAIL | no ONB/norm edges; Z not in hypotheses; range L888-L892 |
| prop:gauss-eig.order#moments | FAIL | PR-16 Courant-Fischer step missing; range drops L893 |
| prop:gauss-eig.order | FAIL | range should be L889-L893; gram-eig edge merely transitive |
| cor:gauss-measure.bound | FAIL | STATEMENT_SOURCE L944-L949 includes the sharpness sentence L949 |
| rem:sharp | FAIL | eq:Rk locator L964 is a display end; L965 facts unproved; missing edges |
| cor:gauss-measure.sharp#taylor | FAIL | concludes the distance bound, not the volume bound |
| cor:gauss-measure.sharp | FAIL | L950 is end-of-theorem (claim is L949); dim V = m needs Vm-dim |

## 3. Coverage verdicts (32 items: 27 PASS, 5 FAIL)

| item | verdict | reason |
|---|---|---|
| prop:localization | PASS | L831-L842; nodes and R_f (L825-L829) right |
| prop:gauss-eig | FAIL | REASON cites ruling R13; the split is R14 (D-13) |
| cor:gauss-measure | PASS | L944-L950 split into bound and sharpness (R15) |
| rem:sharp | FAIL | L969 Gaussian-shift claim unmapped (sec5.2#gauss-shift-order) |
| lem:blocks | PASS | Lemma 4.5 + its uncited eigenvalue continuity |
| prop:hrt-equiv | PASS | nodes and routes right |
| thm:hrt-volume | PASS | Theorem 4.7 + ball volume |
| prop:counting-covering | PASS | owner + two routes |
| cor:quant | PASS | two anchors (S-2) + HS step |
| cor:measure | PASS | Theorem 4.10 + beta step |
| rem:covering | PASS | Remark 4.11 not frozen (S-2); cited nowhere else; Ver18 only there |
| thm:B | PASS | L179-L184 = Theorem 4.10 at kappa = 1/2; constants (d,m,r) match |
| thm:C | FAIL | Theorem C (L190-L196) has no sharpness sentence; bound node only |
| sec4.1#gauss-norm | PASS | L874-L876 (L872 would add d >= 1) |
| sec4#closed | FAIL | claim is L820, not L818-L819; no step node exists anywhere |
| eq:localization-eps | PASS | label L833, conclusion display |
| eq:localization-exact | PASS | label L838, conclusion display |
| eq:gauss-k | PASS | label L886 |
| eq:gauss-order | PASS | label L890 |
| eq:hermite-coef | PASS | label L900 |
| eq:fock-orth | PASS | label L904 |
| eq:recover-for | PASS | L916, inside the Hermite route |
| eq:Rk | PASS | label L933 |
| eq:sigma-rate | FAIL | REASON 'conclusion display'; it is Theorem 4.7's rate hypothesis |
| eq:dist-sum | PASS | label L1112, conclusion display |
| cite:Gr15 | PASS | L876 only, motivation |
| cite:Fo89 | PASS | L899 only; supports the two displays |
| cite:Ver18 | PASS | L1168 only, inside rem:covering |
| heading#uniform-stability | PASS | L811 |
| heading#eigenvalue-and-volume-estimates-for-gaussian-windows | PASS | L871 |
| heading#a-linear-independence-criterion-based-on-the-effective-exceptional-set | PASS | L972 |
| heading#quantitative-stability-and-volume-estimates-for-general-windows | PASS | L1107 |


## 4. Replacement fragments

Conventions for this section, to keep lines short: `src:` abbreviates
`source/arxiv_version.tex#` and `PR:` abbreviates `external:HRTLean-DEVIATIONS#`; expand both
when applying. For an existing node, only the changed field lines are shown; every other field
is unchanged. Every new node carries TOPOLOGY_STATUS: PROPOSED, EXTRACTOR: slice-review-B,
LEAN_STATUS: NOT_STARTED, LEAN_REF: -, LEAN_NOTE: -.

### F1. prop:localization#proj (dropped premise)

The step's first equality 1 - dist(pi(z)f,V)^2 = norm(P_V pi(z)f)^2 (L847-L848) needs
norm(pi(z)f) = 1, i.e. the standing assumption norm(f) = 1 (L812).

```
NODE: prop:localization#proj
SOURCE_HYPOTHESES: norm(f) = 1 (L812); pi(z_1)f..pi(z_m)f linearly independent; V their span
NOTE: Source step; consumed by the source route prop:localization#ginv (F2).
```

### F2. prop:localization (PR-10 as a route; sec4#Rf edge)

As modeled, crediting prop:localization requires lem:chi.3, whose only consumer is this node
(slice-A NOTE), although PR-10 says the Lean proof gets the orientation from (eq:modulus) and
conjugate symmetry, not Lemma 2.1(3), and uses no G^{-1}. lem:chi.3 is not frozen (S-2), so it
can block credit with no Lean proof needing it. Separately, the sec4#Rf EDGE says "definition and
finiteness of R_f" at L857, but L857 uses only the definition ("By the definition of R_f");
finiteness is a presupposition of the printed statement (Euclidean-ball radius), and R8 makes
decayRadius total, so no proof uses it (PR-10 says so too). Remove the edge.

```
NODE: prop:localization
DEPS: -
ROUTES: prop:localization#ginv, prop:localization#rayleigh
EDGE: prop:localization#ginv | src:prop:localization-proof@L845-L851 | source route: G^{-1} bound
EDGE: prop:localization#rayleigh | PR:PR-10 | Lean route: Rayleigh bound, no G^{-1}
NOTE: Owner proof is pigeonhole (L853-L856), def of R_f (L857), eps = 0 (L857).

NODE: prop:localization#ginv
KIND: route
TITLE: Proposition 4.1 key bound, source route: P_V = T G^{-1} T^* and Lemma 2.1(3)
STATEMENT_SOURCE: src:prop:localization-proof@L845-L851
PROOF_SOURCE: src:prop:localization-proof@L845-L851
CONTRACT_ID: src.prop:localization#ginv
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: norm(f) = 1; pi(z_1)f..pi(z_m)f linearly independent; V their span
SOURCE_QUANTIFIERS: for all z
SOURCE_CONCLUSION: lambda_min(G) (1 - dist(pi(z)f,V)^2) <= sum_k |V_ff(z - z_k)|^2
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:localization#proj, eq:modulus, lem:chi.3
ROUTES: -
ROUTE_FOR: prop:localization
EDGE: prop:localization#proj | src:prop:localization-proof@L847-L850 | 1-dist^2 <= |b|^2/lambda_min
EDGE: eq:modulus | src:prop:localization-proof@L845-L845 | |b_k| = |V_ff(z_k - z)|
EDGE: lem:chi.3 | src:prop:localization-proof@L845-L845 | |V_ff(z_k - z)| = |V_ff(z - z_k)|
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-review-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The printed argument (L845-L851), multiplied through by lambda_min(G) > 0.

NODE: prop:localization#rayleigh
KIND: route
TITLE: Proposition 4.1 key bound, Lean route PR-10: Cauchy-Schwarz and Rayleigh bound
STATEMENT_SOURCE: src:prop:localization@L831-L842
PROOF_SOURCE: PR:PR-10
CONTRACT_ID: src.prop:localization#rayleigh
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: norm(f) = 1; z_1..z_m in R^{2d}; V = span{pi(z_k)f}; G = G_f(Lambda)
SOURCE_QUANTIFIERS: for all z
SOURCE_CONCLUSION: lambda_min(G) (1 - dist(pi(z)f,V)^2) <= sum_k |V_ff(z - z_k)|^2
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec2.3#gram-eig, eq:modulus
ROUTES: -
ROUTE_FOR: prop:localization
EDGE: sec2.3#gram-eig | PR:PR-10 | Rayleigh bound lambda_min |c|^2 <= norm(sum c_k pi(z_k)f)^2
EDGE: eq:modulus | PR:PR-10 | with conjugate symmetry, |<pi(z_k)f, pi(z)f>| = |V_ff(z - z_k)|
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-review-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Not in the source (ledger PR-10); linear independence and d >= 1 are not used.
```

Coverage consequence: add the two route nodes to item prop:localization.

### F3. lem:blocks (dropped standing premise)

```
NODE: lem:blocks
SOURCE_HYPOTHESES: norm(f) = 1 (L812); n >= 1; delta > 0; Z^{(k)} delta-separated, #Z^{(k)} = n
```

### F4. prop:hrt-equiv#riesz (missing eigenvalue edge)

PR-11: "The Riesz bound bounds lambda_{m+1}(G) below through a unit eigenvector." The step
from eta |c|^2 <= <Gc,c> to lambda_{m+1}(G) >= eta needs the eigenvalue characterization; no
other prerequisite of this route provides it.

```
NODE: prop:hrt-equiv#riesz
DEPS: lem:chi.4, sec2.1#weyl, ext:strong-continuity, eq:modulus, sec2.3#gram-eig
EDGE: sec2.3#gram-eig | PR:PR-11 | Riesz bound gives lambda_{m+1}(G) >= eta via a unit eigenvector
```

### F5. thm:hrt-volume (premise, quantifiers, constant scope)

L1033 fixes eps_0 = eps_0(m,c) and C = C(d,m,c,q); the record has CONSTANT_SCOPE none and
quantifiers that never bind eps_0 or C. The standing norm(f) = 1 (L812) is a source premise
(the frozen anchor has it).

```
NODE: thm:hrt-volume
SOURCE_HYPOTHESES: norm(f) = 1 (L812); m >= 1; c, q > 0; (eq:sigma-rate) for 0 < delta <= 1
SOURCE_QUANTIFIERS: m, c; exists eps_0; d, q; exists C; f, V with dim V <= m; 0 < eps <= eps_0
SOURCE_CONCLUSION: E_eps(f,V) in <= m balls of radius (eps/eps_0)^{1/q}; |E_eps| <= C eps^{2d/q}
CONSTANT_SCOPE: eps_0 depends on m and c only; C depends on d, m, c and q only
```

### F6. prop:counting-covering and its two routes

Problems: (a) #blocks concludes the whole covering part, #riesz only an intermediate Riesz
lemma, so the OR at the owner is between different claims; after #riesz the steps "points of V
within 2 eps of the shifts indexed by S are independent, so #S <= dim V <= m" and
"K + 1 <= N(#S) <= N(m) = K" (PR-12) sit in no node. (b) Both routes use superadditivity
inside their own proofs (L1089-L1094; PR-12 "N(#S1) + N(#S2) <= N(#S1 + #S2) (Prop 3.9)"), so a
route node could be credited without prop:superadd. (c) The owner's sec3#N1 EDGE says
"monotonicity ... from superadditivity and N(1) >= 1", but monotonicity already follows from
prop:superadd (N(m+n) >= N(m) + N(n) >= N(m)); sec3#N1 is needed instead for K being a positive
integer (N(1) = 1 when m = 1, where Theorem A does not apply; N(m) >= m >= 1), which the frozen
"exists K : Nat, countingFn f m = K" requires. Fix: both routes conclude the same claim; the
owner keeps finiteness, minimality and the packing step.

```
NODE: prop:counting-covering
DEPS: thm:count, sec3#N1, sec4#packing
ROUTES: prop:counting-covering#blocks, prop:counting-covering#riesz
EDGE: prop:counting-covering#blocks | src:prop:counting-covering-proof@L1052-L1096 | source
EDGE: prop:counting-covering#riesz | PR:PR-12 | Lean route
EDGE: thm:count | src:prop:counting-covering-proof@L1098-L1100 | N(m) finite (m>=2), attained
EDGE: sec3#N1 | src:prop:counting-covering-proof@L1098-L1102 | N(1) = 1, N(m) >= m: K >= 1 finite
EDGE: sec4#packing | src:prop:counting-covering-proof@L1052-L1055 | no K+1 separated pts: K balls

NODE: prop:counting-covering#blocks
SOURCE_HYPOTHESES: norm(f) = 1; m >= 1; K = N_{d,f}(m) a finite positive integer
SOURCE_QUANTIFIERS: for all delta > 0, exists eps > 0, for all V with dim V <= m
SOURCE_CONCLUSION: every delta-separated subset of E_eps(f,V) has at most K points
CONSTANT_SCOPE: eps depends on f, m, delta
DEPS: lem:kyfan, lem:blocks, prop:superadd
EDGE: lem:kyfan | src:prop:counting-covering-proof@L1059-L1063 | lambda_{m+1} <= (K+1) eps_k^2
EDGE: lem:blocks | src:prop:counting-covering-proof@L1067-L1075 | block limit, rank <= m
EDGE: prop:superadd | src:prop:counting-covering-proof@L1089-L1094 | K+1 <= sum N(r_l) <= N(m)

NODE: prop:counting-covering#riesz
SOURCE_HYPOTHESES: d >= 1; f != 0; m >= 1; K = N_{d,f}(m) a finite positive integer
SOURCE_QUANTIFIERS: for all delta > 0, exists eps > 0, for all V with dim V <= m
SOURCE_CONCLUSION: every delta-separated subset of E_eps(f,V) has at most K points
CONSTANT_SCOPE: eps depends on f, m, delta (through eta(f, K+1, delta))
DEPS: lem:chi.4, sec2.1#weyl, ext:strong-continuity, eq:modulus, prop:superadd
EDGE: prop:superadd | PR:PR-12 | N(#S1) + N(#S2) <= N(#S1 + #S2), and N(#S) <= N(m)
NOTE: Not in the source (PR-12): Riesz subset lemma, then 2 eps perturbation gives #S <= dim V.
```

(The four existing EDGE lines of #riesz stay.)

### F7. cor:quant#hs (title versus conclusion)

The TITLE asserts <P_{z_j}, P_{z_i}>_HS = a_ij, which cor:quant.dist-sum needs to apply
Lemma 2.2 to the P_{z_j} and read off A (L1123-L1125; identity printed at L391). The
SOURCE_CONCLUSION omits it, and no other node holds it (PR-13 makes it an explicit Lean lemma).

```
NODE: cor:quant#hs
SOURCE_CONCLUSION: dist_HS(P_z,End V)^2 <= 2 dist(pi(z)f,V)^2; dim End V <= m^2; HS Gram = A
NOTE: HS Gram = A means <P_zj, P_zi>_HS = a_ij (printed at L391, used at L1123-L1125); PR-13.
```

### F8. cor:quant.dist-sum (missing eigenvalue edge)

```
NODE: cor:quant.dist-sum
DEPS: thm:gram-projections, lem:kyfan, cor:quant#hs, sec2.3#gram-eig
EDGE: thm:gram-projections | src:cor:quant-proof@L1119-L1119 | A >= beta I_N
EDGE: sec2.3#gram-eig | src:cor:quant-proof@L1123-L1125 | A >= beta I_N gives lambda_i(A) >= beta
```

### F9. cor:quant.in-particular (constant scope)

```
NODE: cor:quant.in-particular
CONSTANT_SCOPE: eps depends on d, N = m^2 + 1, r, kappa and delta only (not on f or V)
```

### F10. cor:measure (constant scope, explicit premises)

```
NODE: cor:measure
SOURCE_HYPOTHESES: norm(f) = 1; 0 < kappa < 1, r > 0 with (eq:radius); m >= 2; dim V <= m
SOURCE_QUANTIFIERS: d, m, r, kappa; exists eps_0, C; then f, V; for all 0 < eps <= eps_0
CONSTANT_SCOPE: eps_0 and C depend on d, m, r and kappa only (not on f or V)
```

### F11. sec4.1#gauss-norm (source premise, gap marker)

```
NODE: sec4.1#gauss-norm
STATEMENT_SOURCE: src:sec:gauss@L872-L876
PROOF_SOURCE: src:sec:gauss@L876-L876
SOURCE_HYPOTHESES: d >= 1 (L872)
NOTE: SOURCE_GAP: L876 asserts the norm ('so that') without proof. Lean anchor: all d (D-12).
```

### F12. eq:Rk (gap marker)

```
NODE: eq:Rk
NOTE: SOURCE_GAP: the integral identity and the bound s^n/n! are asserted without proof (L934).
```

### F13. New external ext:hermite-onb; prop:gauss-eig#hermite

L895 asserts that the h_alpha form "the orthonormal basis of L^2(R^d)" and L899 that h_0 = g_d,
with no citation (the L899 citations cover the two displays). Same status as
ext:poincare-separation. Consumers: L920 (norm(u_i)^2 = sum alpha! |A_{i alpha}|^2), L928-L930,
L961-L963. The weyl EDGE should point to L915, where the text uses it.

```
NODE: ext:hermite-onb
KIND: external
TITLE: The Hermite functions h_alpha are an orthonormal basis of L^2(R^d), and h_0 = g_d
STATEMENT_SOURCE: external:standard#hermite-onb
PROOF_SOURCE: external:standard#hermite-onb
CONTRACT_ID: src.ext:hermite-onb
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d >= 1; h_alpha as defined at L895-L899
SOURCE_QUANTIFIERS: for all d
SOURCE_CONCLUSION: {h_alpha : alpha in N_0^d} is an orthonormal basis of L^2(R^d); h_0 = g_d
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-review-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Asserted without citation at L895, L899. Source routes only; PR-15/16/17 avoid it (S-3).

NODE: prop:gauss-eig#hermite
DEPS: eq:hermite-coef, eq:fock-orth, sec2.1#weyl, ext:hermite-onb
EDGE: sec2.1#weyl | src:prop:gauss-eig-proof@L915-L915 | pi(z_i)^* pi(z_j) = phase rho(z_j - z_i)
EDGE: ext:hermite-onb | src:prop:gauss-eig-proof@L920-L920 | norm(u_i)^2 = sum alpha! |A_ia|^2
```

### F14. New step sec4.1#theta-bound; prop:gauss-eig.lower

L926: "The bound lambda_k(G) >= c(k) delta^{2k-2} follows from
Theta_{k-1}(delta) <= delta^{-2(k-1)} Theta_{k-1}(1)", an inequality asserted with "so that" at
L882 and proved nowhere. The frozen anchor's second conjunct needs it.

```
NODE: sec4.1#theta-bound
KIND: step
TITLE: Theta_0(delta) = 1 and Theta_k(delta) <= delta^{-2k} Theta_k(1) for 0 < delta <= 1
STATEMENT_SOURCE: src:sec:gauss@L878-L882
PROOF_SOURCE: src:sec:gauss@L882-L882
CONTRACT_ID: src.sec4.1#theta-bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: k >= 0; delta > 0 (the bound for 0 < delta <= 1)
SOURCE_QUANTIFIERS: for all k, delta
SOURCE_CONCLUSION: Theta_0(delta) = 1; Theta_k(delta) <= delta^{-2k} Theta_k(1) if delta <= 1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-review-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: asserted ('so that') at L882 without proof. Laguerre identity unused (D-12).

NODE: prop:gauss-eig.lower
DEPS: sec2.3#gram-eig, ext:poincare-separation, sec4.1#theta-bound
EDGE: sec4.1#theta-bound | src:prop:gauss-eig-proof@L926-L926 | gives c(k) delta^{2k-2}
```

### F15. prop:gauss-eig.order#hermite

The (eq:gauss-order) statement is L889-L893 (L888 is the end of (eq:gauss-k); L893 says over
which Z the infimum runs). The route bounds lambda_k for one explicit Z, which the record never
names. The distance formula at L930 needs orthonormality of the h_(l,0,..,0) and
norm(pi(t e_1,0)g_d) = 1, and (eq:hermite-coef) is stated for rho, so pi = rho at b = 0 (L268)
is used. The eq:Rk EDGE should cite where this proof uses it (L930, L938), not where R_n is
displayed.

```
NODE: prop:gauss-eig.order#hermite
STATEMENT_SOURCE: src:prop:gauss-eig@L889-L893
SOURCE_HYPOTHESES: 2 <= k <= N; 0 < delta <= 1; Z = {(j delta e_1, 0) : 0 <= j <= N-1}
DEPS: eq:hermite-coef, eq:Rk, lem:kyfan, ext:hermite-onb, sec4.1#gauss-norm, sec2.1#weyl
EDGE: eq:Rk | src:prop:gauss-eig-proof@L930-L938 | R_{k-1}(s) <= s^{k-1}/(k-1)!
EDGE: ext:hermite-onb | src:prop:gauss-eig-proof@L928-L930 | projection onto orthonormal h's
EDGE: sec4.1#gauss-norm | src:prop:gauss-eig-proof@L930-L930 | norm(pi(t e_1,0)g_d) = 1
EDGE: sec2.1#weyl | src:prop:gauss-eig-proof@L928-L928 | pi(t e_1,0) = rho(t e_1,0) (L268)
```

### F16. New step sec4.1#courant-fischer; prop:gauss-eig.order#moments

PR-16 uses "the upper half of Courant-Fischer (proved in Lean)" on a coefficient subspace of
codimension at most k - 1. That is a separate Lean lemma about gramEig and no node holds it.
Same range fix as F15.

```
NODE: sec4.1#courant-fischer
KIND: step
TITLE: Courant-Fischer, upper half, for Gram eigenvalues
STATEMENT_SOURCE: PR:PR-16
PROOF_SOURCE: PR:PR-16
CONTRACT_ID: src.sec4.1#courant-fischer
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: v_1..v_N in a Hilbert space; 1 <= k <= N; W in C^N with codim W <= k-1
SOURCE_QUANTIFIERS: for all N, v, k, W
SOURCE_CONCLUSION: lambda_k(G(v)) <= sup{norm(sum_j c_j v_j)^2 : c in W, |c| = 1}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec2.3#gram-eig
ROUTES: -
ROUTE_FOR: -
EDGE: sec2.3#gram-eig | PR:PR-16 | eigenbasis of the Gram matrix, nonincreasing eigenvalues
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-review-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Not in the source; added for route PR-16 ('proved in Lean').

NODE: prop:gauss-eig.order#moments
STATEMENT_SOURCE: src:prop:gauss-eig@L889-L893
DEPS: sec4.1#gauss-moments, sec4.1#courant-fischer
EDGE: sec4.1#courant-fischer | PR:PR-16 | lambda_k <= Rayleigh max on vanishing-moment vectors
```

### F17. prop:gauss-eig.order (range; transitive edge)

The owner only picks Z and C = C(N,k); it does no eigenvalue reasoning. Its gram-eig EDGE
(L938, "eigenvalue indexing") is inside the source route and reaches gram-eig through
lem:kyfan there, and through sec4.1#courant-fischer in the Lean route (F16).

```
NODE: prop:gauss-eig.order
STATEMENT_SOURCE: src:prop:gauss-eig@L889-L893
DEPS: -
```

(Remove `EDGE: sec2.3#gram-eig | ...@L938-L938 | eigenvalue indexing`.)

### F18. cor:gauss-measure.bound (range)

```
NODE: cor:gauss-measure.bound
STATEMENT_SOURCE: src:cor:gauss-measure@L944-L948
```

### F19. rem:sharp; new step rem:sharp#Rm

The eq:Rk EDGE points to L964, which is the closing `\]` of the display; "with R_m as in
(eq:Rk). The function R_m is strictly increasing ... R_m(s)/s^m -> 1/m!" is L965. Those
properties and the existence of t_eps with R_m(t_eps) = eps^2 are asserted without proof and are
not in eq:Rk's SOURCE_CONCLUSION. The L963 formula also needs Hermite orthonormality,
norm(pi(z)g_1) = 1, and rho = phase times pi (L268), because (eq:hermite-coef) is stated for
rho(z) and here z = (a,b) is general. L969 belongs to another claim (Gaussian-shift spans).

```
NODE: rem:sharp
STATEMENT_SOURCE: src:rem:sharp@L960-L968
PROOF_SOURCE: src:rem:sharp@L961-L968
SOURCE_HYPOTHESES: d = 1; m >= 1; V_m = span{h_0..h_{m-1}}; 0 < eps < 1
DEPS: eq:hermite-coef, eq:Rk, ext:hermite-onb, sec4.1#gauss-norm, sec2.1#weyl, rem:sharp#Rm
EDGE: eq:hermite-coef | src:rem:sharp@L961-L963 | |<pi(z)g_1,h_l>|^2 = e^{-s} s^l/l!, s = pi|z|^2
EDGE: eq:Rk | src:rem:sharp@L963-L965 | the L963 expression is R_m(pi|z|^2) by definition
EDGE: ext:hermite-onb | src:rem:sharp@L961-L963 | dist^2 = 1 - sum_{l<m} |<pi(z)g_1, h_l>|^2
EDGE: sec4.1#gauss-norm | src:rem:sharp@L963-L963 | norm(pi(z)g_1) = 1
EDGE: sec2.1#weyl | src:rem:sharp@L961-L961 | (eq:hermite-coef) is for rho(z) = phase pi(z)
EDGE: rem:sharp#Rm | src:rem:sharp@L965-L967 | E_eps is the disk pi|z|^2 <= t_eps; asymptotics

NODE: rem:sharp#Rm
KIND: step
TITLE: R_m strictly increasing, R_m(0) = 0, R_m(s)/s^m -> 1/m!; R_m(t_eps) = eps^2 solvable
STATEMENT_SOURCE: src:rem:sharp@L965-L965
PROOF_SOURCE: src:rem:sharp@L965-L965
CONTRACT_ID: src.rem:sharp#Rm
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m >= 1; R_m as in (eq:Rk); 0 < eps < 1
SOURCE_QUANTIFIERS: for all m, eps
SOURCE_CONCLUSION: R_m increasing on [0,inf), R_m(0) = 0, R_m(s)/s^m -> 1/m!; unique t_eps > 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:Rk
ROUTES: -
ROUTE_FOR: -
EDGE: eq:Rk | src:rem:sharp@L965-L965 | R_m as in (eq:Rk)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-review-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: asserted at L965 without proof; existence of t_eps for eps < 1 not argued.
```

### F20. cor:gauss-measure.sharp#taylor (route conclusion)

The owner's conclusion is a volume lower bound; this route stops at the distance bound, and
the owner (DEPS -) has no step from it to |E_eps| >= c eps^{2/m}. PR-17 contains that step (the
disk of radius (eps/sqrt K)^{1/m}/(2 pi) lies in E_eps).

```
NODE: cor:gauss-measure.sharp#taylor
SOURCE_HYPOTHESES: d = 1; m >= 2; V_m = span{t^l g_1 : l < m}
SOURCE_QUANTIFIERS: for all m; exists c, eps_1 > 0; for all 0 < eps <= eps_1
SOURCE_CONCLUSION: |E_eps(g_1,V_m)| >= c eps^{2/m} (from dist^2 <= K (2 pi |z|)^{2m}, |z| <= 1)
NOTE: Not in the source (PR-17); E_eps contains the disk of radius (eps/sqrt K)^{1/m}/(2 pi).
```

### F21. cor:gauss-measure.sharp (locator; dimension)

L950 is `\end{theorem}`; the claim is L949. The frozen conclusion includes finrank V = m, which
both routes need for the witness V_m (PR-17: "dim V_m = m is proved ..."). The frozen companion
sec5.2#Vm-dim (L961) has no consumer in this slice.

```
NODE: cor:gauss-measure.sharp
STATEMENT_SOURCE: src:cor:gauss-measure@L949-L949
PROOF_SOURCE: src:rem:sharp@L960-L968
DEPS: sec5.2#Vm-dim
EDGE: sec5.2#Vm-dim | src:rem:sharp@L961-L961 | the witness V_m has dimension m
```

### Coverage fragments

```
ITEM: prop:gauss-eig
DISPOSITION: <current list> + sec4.1#theta-bound, ext:hermite-onb, sec4.1#courant-fischer
REASON: Proposition 4.2 split by ruling R14 (D-13); Hermite routes; Lean routes PR-15, PR-16

ITEM: rem:sharp
DISPOSITION: NODE rem:sharp, rem:sharp#Rm, cor:gauss-measure.sharp#taylor, sec5.2#Vm-dim,
  sec5.2#gauss-shift-order
REASON: as before; plus L969 (Gaussian-shift spans, order eps^{2d}) is sec5.2#gauss-shift-order

ITEM: thm:C
DISPOSITION: NODE cor:gauss-measure.bound
REASON: Theorem C (L190-L196) is Theorem 4.3 without L949; sharpness is prose at L198 only

ITEM: sec4#closed
SOURCE: src:sec4-closed@L820-L820
DISPOSITION: EXCLUDED
REASON: closedness only makes |E_eps| defined (L247); no in-scope proof uses it (Lean volume
  is an outer measure; Section 5 proves compactness itself at L1183-L1187); not frozen (S-2)

ITEM: eq:sigma-rate
REASON: hypothesis display (rate assumption) of Theorem 4.7
```

(The rem:sharp DISPOSITION and sec4#closed REASON wrap only to respect the 100-column limit;
they are single lines in the schema.) If the D-14 wording "Theorem 4.3 = Theorem C" is meant to
keep thm:C mapped to both anchors, record that in the REASON instead of "alias".

## 5. Cross-slice observations and open questions

1. Slice C, prop:gauss-hausdorff: its conjunctive DEPS include eq:hermite-coef (L1305), but its
   only route is the Lean route #pr23 and PR-21 says (eq:hermite-coef) "is not formalized". As
   modeled, the owner cannot be credited. This contradicts eq:hermite-coef's NOTE ("not a proof
   obligation unless a printed route is chosen"). The source-route deps should move into a
   source route node, as F2 and F6 do here.
2. Slice C, thm:global and thm:global#l2ball cite sec4#packing for the "2 n rho cover-diameter
   lemma" (a preconnected set covered by n balls of radius rho has diameter <= 2 n rho, PR-20
   (5)). That is not in sec4#packing's SOURCE_CONCLUSION. prop:gauss-hausdorff#analytic reuses
   it (PR-21 (3)) with no edge. A separate step node is needed in slice C.
3. sec5.2#Vm-dim (slice C) is consumed only by sec5.2#hermite-M0; F21 adds
   cor:gauss-measure.sharp.
4. cite:Gr01 (another slice) does not list eq:hermite-coef or eq:fock-orth, although L899 cites
   [Gr01, Ch. 3] for both. Both nodes give only external:Fo89#ch1 as PROOF_SOURCE.
5. lem:chi.3 (slice A): after F2, its only consumer is the source route prop:localization#ginv,
   consistent with PR-10. Its NOTE should say it is not a Lean obligation.
6. DEVIATIONS S-2 gives "E_eps is closed (l.818-819)"; the sentence is L820. S-2 also says such
   items are "proved as steps where the frozen proofs need them", but no such step exists for
   closedness and none is needed (coverage fix above).
7. PR-16's node list names `prop:gauss-eig#order`, which does not exist (the ids are
   prop:gauss-eig.order and prop:gauss-eig.order#hermite).
8. Inventory gaps near my range (not items in my file): L882 (Theta_0 = 1, the delta bound, the
   Laguerre identity) and L895-L899 (Hermite ONB, h_0 = g_d) are used by in-scope proofs and
   should be items mapped to F14 and F13. L860-L864 (sharper inclusion), L1026, L1042 (g_d
   satisfies (eq:sigma-rate) with q = m, so Theorem 4.7 reduces to 4.3) and L1105 (consequences
   of Prop 4.8) are prose claims no proof uses, so they would be EXCLUDED. Definitions
   L812-L815 (G_f), L825-L828 (R_f) and L999-L1002 (sigma_f) may be inventoried elsewhere as
   frozen definitions.
9. Open question (not filled): Proposition 4.1 evaluates R_f at
   t = sqrt((1 - eps^2) lambda_min(G)/m), but R_f is defined only for 0 < t <= 1 (L825), and the
   source never checks t <= 1. This is moot in Lean because R8 makes decayRadius total. If
   statement presuppositions are to be recorded, it is a SOURCE_GAP step candidate.
10. Source-only routes prop:hrt-equiv#blocks (L1015: lambda_{m+1}(G_inf) = 0 => a singular
    block) and prop:counting-covering#blocks (L1075: => rank <= m), and lem:blocks (L996:
    unitary conjugation keeps eigenvalues), reason about eigenvalues without a sec2.3#gram-eig
    edge. These are optional consistency edges; there is no Lean consequence (S-2, PR-11, PR-12).
11. prop:hrt-equiv#blocks, L1015: "#U_l <= m + 1 contradicts (1)" needs (1) for fewer than m + 1
    points, which is implicit (PR-11 handles it by adding far points). prop:gauss-eig#hermite
    also uses, without citation, the unitary invariance of mu_d (L920) and a generalized Hoelder
    inequality (L924). These are standard and limited to the source route.
12. ext:eig-continuity's STATEMENT_SOURCE/PROOF_SOURCE label `external:Weyl#...` names a source
    the paper does not cite. ext:poincare-separation uses `external:standard#...`, and
    `external:standard#eigenvalue-continuity` would be consistent with it.
13. rem:sharp works with span{h_0..h_{m-1}}, while the frozen witness is hermiteSpan
    (span{x^k g_1}). D-25 says their equality is read, not formalized, so it is a reading bridge
    for the source route only.
14. prop:gauss-eig.order's SOURCE_CONCLUSION records the R14 existential form, which is stronger
    than the printed infimum bound. I accepted it under D-13 and did not fail it for this.
15. thm:hrt-volume's EDGE locators cite L955 and L957 in Theorem 4.3's proof. This is acceptable,
    because L1040 says that proof "applies verbatim".
16. Frozen anchors match the records except where noted (Prop41 m >= 1 per D-9; Thm47
    quantifier order per D-11, which F5 copies).
