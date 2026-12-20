# Global root-closure review: global-review-1 (Sections 1-4 roots)

Reviewer tag: global-review-1. Graph: DEPGRAPH-stripped.md (GRAPH_VERSION 4, 131 nodes).
Coverage: DEPGRAPH_COVERAGE.md. Rulings: DEVIATIONS.md. Source: arxiv_version.tex (pinned).

Verdict rule for roots: a root FAILs if its own node block fails or its closure has a major
defect. Minor or nit defects in shared nodes are reported on those nodes and do not fail every
root that reaches them. No major defect was found.

## 1. Source spans actually read

- arxiv_version.tex L1-L1180, every line (statements, proofs, remarks, notation, headings).
  Targeted grep hits past L1175 only: L1305, L1392, L1404 (V_m, prop:gauss-nondeg, HRT96 uses).
  All \cite, \label, \begin/\end environment and heading lines in L1-L1180 were enumerated by
  grep and matched against the coverage manifest.
- DEPGRAPH-stripped.md: header (ROOTS, CONVENTIONS, EXTERNAL_POLICY, FROZEN_ANCHORS) and every
  node block of the 92-node closure below; statement fields of sec1#H1-weak, thm:global,
  prop:gauss-hausdorff, prop:gauss-hausdorff#sharp, prop:ellipsoid, cor:total-volume (for the
  thm:D alias item); the amendments/dashboard tail.
- DEPGRAPH_COVERAGE.md: every item; full text of my 126 items.
- DEVIATIONS.md: in full (R1-R29, D-1..D-26, PR-1..PR-23, S-1..S-4, I-1).
- Frozen declaration statements only (docstring and signature, cut at the first `:=` by
  script; no proof bodies): TfShiftApplyAe, Prop31, Thm35, Cor36, Cor38, Prop39, GramEigSpec,
  GramEigUnique, Lemma22, Thm33, DecayRadiusLtTop, Prop41, Prop46, Thm47, Prop48, Cor49Ineq,
  Cor49Card, Thm410, NormGaussWin, Prop42Lower, Prop42Order, Thm43, Thm43Sharp,
  FinrankHermiteSpan (all under /home/user/HRTLean/HRTLean/Frozen/). Only their import lines
  mention HRTLean.Provider; no Provider, Infra or vendor file was opened.

Mechanical checks (script over the graph): closure from my 23 roots/anchor = 92 nodes; closure
from all 34 ROOTS = all 131 nodes; no cycle; every DEP and ROUTE has exactly one EDGE line and
no EDGE lacks a DEP/ROUTE; every EDGE line has exactly two `|`; ROUTE_FOR/ROUTES consistent and
every route is KIND route; no external has DEPS or ROUTES; all 35 FROZEN_ANCHORS carry
FROZEN_FILE, FROZEN_DECL, FROZEN_ANCHOR_ID (= <decl>_v1) and a 64-hex FROZEN_ABI_SHA256, the
files exist and contain the declared theorem name; no non-anchor has a FROZEN_* field set.

## 2. Root-by-root verdicts

Each line: identity (frozen file matches node), the four fields (re-derived from LaTeX), closure.

| root | verdict | identity / four fields / closure |
|---|---|---|
| sec1#tfshift | PASS | TfShiftApplyAe; L72-L75 a.e. formula, no constants; leaf, no consumer (Q1) |
| prop:indep | PASS | Prop31; L349-L351 d>=1, distinct z, f!=0; trace+expsum+chi.1/chi.4 closure |
| thm:count | PASS | Thm35; L514-L523 m>=2 bound m^2-1 for any V (R5); both routes complete |
| cor:ae | PASS | Cor36; L595-L601 closed and null; strong continuity, chi.2, modulus, Thm 3.5 |
| cor:rank | PASS | Cor38; L633-L635 ceil(sqrt(N+1)) <= dim; chi.2, modulus, Thm 3.5 supply it |
| prop:superadd | PASS | Prop39; L654-L660 ENat superadditivity (R6); source and PR-6/7 routes ok |
| lem:kyfan | PASS | Lemma22; L325-L330 both inequalities, 0-indexed (R7); fan and PR-9 routes |
| thm:gram-projections | PASS | Thm33; L395-L409 explicit gramBeta (R10), indep of f, Z; steps ok |
| prop:localization | PASS | Prop41; L831-L842 closedEBall, decayRadius ENNReal (D-8); ginv/PR-10 |
| prop:hrt-equiv | PASS | Prop46; L1004-L1011 TFAE, norm(f)=1, m>=1; blocks and PR-11 routes |
| thm:hrt-volume | FAIL | Thm47; fields, R11 order right; EDGE locators not at own proof |
| prop:counting-covering | PASS | Prop48; L1047-L1049 IsLeast over K:N; blocks and PR-12 routes |
| cor:quant.dist-sum | PASS | Cor49Ineq; L1110-L1114 (N-m^2)beta/2; Thm 3.3, Lemma 2.2, HS step |
| cor:quant.in-particular | PASS | Cor49Card; L1115 eps uniform in f, V (R12); dist-sum, Thm 3.3 |
| cor:measure | PASS | Thm410; L1134-L1139 eps_0, C on d,m,r,kappa only; beta, packing, vol |
| prop:gauss-eig.lower | PASS | Prop42Lower; L884-L888 1/(k Theta_{k-1}(1)) delta^{2(k-1)} |
| prop:gauss-eig.order | PASS | Prop42Order; L889-L893 exists C(N,k), inf_Z form (R14); two routes |
| cor:gauss-measure.bound | PASS | Thm43; L944-L948 eps_0(m), C(d,m), m balls; eq:gauss-k at k=m+1 |
| cor:gauss-measure.sharp | PASS | Thm43Sharp; L949 d=1, exists V, c, eps_1 (R15); see Vm-dim |
| sec4.1#gauss-norm | PASS | NormGaussWin; L872-L876 norm(g_d)=1, SOURCE_GAP marked; leaf |
| sec4#Rf | PASS | DecayRadiusLtTop; L825-L829 R_f(t) < top for 0<t<=1 (D-8); chi.1, chi.4 |
| sec2.3#gram-eig-unique | PASS | GramEigUnique; L322-L323 sorted spectrum unique; no consumer |
| sec2.3#gram-eig | PASS | GramEigSpec (non-root anchor); L322-L323 Hermitian PSD, nonincreasing |

Counts: 23 rows (22 roots + the non-root anchor): 22 PASS, 1 FAIL (thm:hrt-volume, minor).

## 3. Node table (union of my closures, 92 nodes)

| node | verdict | reason |
|---|---|---|
| sec1#tfshift | PASS | definition L72-L75; anchor fields set; no DEPS needed |
| sec2.1#weyl | FAIL | minor: no reconstruction edge to the pi definition sec1#tfshift |
| eq:modulus | PASS | L288-L291 from equi:chi and Weyl covariance; SOURCE_GAP marked |
| ext:strong-continuity | PASS | uncited standard fact used L604, L992; external without DEPS |
| lem:chi.1 | PASS | Lemma 2.1(1) cited L292; V_ff(0) = norm(f)^2 = 1 (KIND claim, Q3) |
| lem:chi.4 | PASS | Lemma 2.1(4) C_0; ROUTES cited and PR-5 |
| lem:chi.4#cited | PASS | citation route [Gr01 Ch.3], [BAKO20 Ch.1] at L292 |
| lem:chi.4#pr5 | PASS | DEPS strong continuity and weyl match PR-5 row |
| lem:chi.2 | PASS | L303: Cauchy-Schwarz, equality case excluded off 0 by C_0 |
| prop:indep#trace | PASS | L362-L365; Weyl phase sign checked |
| prop:indep#expsum | PASS | L371-L382 generic direction, Vandermonde (uncited, Q2) |
| prop:indep | PASS | owner L353-L383; premises f!=0 (chi.1) and decay (chi.4) supplied |
| thm:count#le-msq | PASS | L527 projections are independent elements of End(V) |
| thm:count#translate | PASS | L529-L533 E(f, pi(z)V) = z + E(f,V) by Weyl law |
| thm:count#pq | PASS | L535-L572 trace identities (eq:trRRs1/2) give (eq:pq) |
| thm:count#analytic | PASS | L573-L581 nonvanishing near 0, analytic continuation (Q2) |
| ext:reciprocal-exppoly | PASS | [FornasieroTerzo2025 p.302] at L581; hidden dep (Q6) |
| thm:count | PASS | owner with two ROUTES; no owner DEPS needed |
| thm:count#source | FAIL | minor: L581 argument uses prop:indep#expsum; only recorded in a NOTE |
| thm:count#pr3-4 | PASS | DEPS match PR-3 and PR-4 rows |
| cor:ae | PASS | L603-L617; premises of Thm 3.5 (m>=2, f!=0) supplied in the proof |
| cor:rank | PASS | L637-L639; N <= m^2 - 1 from Thm 3.5, chi.2 for N=1 case |
| sec3#N1 | PASS | L649 first two clauses; third clause correctly left to thm:count |
| prop:superadd#decay | PASS | L680-L683 matrix-coefficient decay from C_0 |
| prop:superadd | PASS | owner L662-L704; two ROUTES |
| prop:superadd#source | PASS | printed route; DEPS cover every invoked result |
| prop:superadd#pr7 | PASS | DEPS match PR-6/PR-7 rows (chi.2, modulus for dim <= 1) |
| ext:moyal | PASS | [Gr01 Thm 3.2.1] at L311-L313 |
| eq:fwp | FAIL | nit: trace-class formula at L319 unargued, no SOURCE_GAP marker |
| lem:chi.3 | PASS | Lemma 2.1(3) cited; consumed only by prop:localization#ginv |
| sec2.3#gram-eig | PASS | anchor, convention L322-L323 (R7) |
| sec2.3#gram-eig-unique | PASS | anchor, uniqueness companion; no consumer (Q1) |
| ext:kyfan | PASS | [Fan49] at L337 |
| lem:kyfan | PASS | owner L332-L342; two ROUTES |
| lem:kyfan#fan | PASS | DEPS gram-eig, ttstar, ext:kyfan; locators at L333-L341 |
| lem:kyfan#ttstar | PASS | L333-L335; SOURCE_GAP marked for spectra of TT^* vs T^*T |
| lem:kyfan#pr9 | PASS | DEP gram-eig matches PR-9 row |
| thm:gram-projections#cAc | PASS | (eq:cAc) L415-L418; two ROUTES |
| thm:gram-projections#hs | PASS | source route via trace identity and eq:fwp |
| thm:gram-projections#moyal | PASS | DEPS ext:moyal, weyl, modulus match PR-14 |
| thm:gram-projections#intphi | PASS | L434-L447 concavity bound; arithmetic checked |
| thm:gram-projections#phi-smooth | PASS | L429-L433; SOURCE_GAP marked |
| thm:gram-projections#dual | PASS | (eq:dual) L451-L462; two ROUTES |
| thm:gram-projections#dual-ibp | PASS | printed integration by parts; DEP phi-smooth |
| thm:gram-projections#dual-pr14 | PASS | PR-14(b); DEP phi-expansion |
| thm:gram-projections#phi-expansion | PASS | L464-L479 cos^N expansion, a_q >= 0 summing to 1 |
| thm:gram-projections#psinorm | PASS | (eq:psinorm) L490-L492; DEPS phi-expansion, nu |
| thm:gram-projections#nu | PASS | L419 nu_j = J z_j, separation preserved |
| thm:gram-projections#Fbound | PASS | L494-L497; beta arithmetic of (eq:beta) checked |
| thm:gram-projections | PASS | owner L414-L499; hypotheses (eq:radius), separation supplied |
| sec4#Rf | PASS | L825-L829; nonempty by chi.1, compact by chi.4 |
| prop:localization#proj | PASS | L845-L851 P_V via Gram inverse |
| prop:localization | PASS | owner L844-L858 pigeonhole; Q4 on presuppositions |
| prop:localization#ginv | PASS | source route; DEPS proj, modulus, chi.3 |
| prop:localization#rayleigh | PASS | DEPS gram-eig, modulus match PR-10 |
| ext:eig-continuity | PASS | uncited fact used at L996 |
| lem:blocks | PASS | L983-L997; DEPS cover translation, continuity, decay, eigenvalues |
| sec4#packing | PASS | L1021 (also L957, L1161) maximal separated subset |
| sec4#ballvol | PASS | L1161-L1164 volume of k balls, Euclidean (R1) |
| prop:hrt-equiv | PASS | owner L1014-L1024; Lemma 2.2 and packing for (2)=>(3)=>(1) |
| prop:hrt-equiv#blocks | PASS | source route (1)=>(2) at L1015 via Lemma 4.5 |
| prop:hrt-equiv#riesz | FAIL | nit: NOTE says Prop 4.8 uses Lemma 4.5 (only its source route) |
| thm:hrt-volume | FAIL | minor: EDGE locators cite cor:gauss-measure proof, not L1039-L1041 |
| prop:counting-covering | PASS | owner L1051-L1103; Thm 3.5, N1 and packing at owner level |
| prop:counting-covering#blocks | PASS | source route L1052-L1096 via Lemma 2.2, 4.5, Prop 3.9 |
| prop:counting-covering#riesz | PASS | DEPS match PR-12 row |
| cor:quant#hs | PASS | L1119-L1123 HS distance bound; computation checked |
| cor:quant.dist-sum | PASS | L1118-L1127; Thm 3.3 premises (separation, radius) supplied |
| cor:quant.in-particular | PASS | Cor49Card; L1115 eps uniform in f, V (R12); dist-sum, Thm 3.3 |
| cor:measure#beta | PASS | L1142-L1145 beta(delta) >= beta(1) delta^{2 m^2} checked |
| cor:measure | PASS | L1141-L1164; eps_0 choice verified |
| sec4.1#gauss-norm | PASS | L876 'so that'; SOURCE_GAP marked |
| sec4.1#theta-bound | PASS | L882; SOURCE_GAP marked; Laguerre identity unused (D-12) |
| eq:hermite-coef | PASS | cited [Fo89 Ch.1] at L899-L902 (KIND display, Q3) |
| eq:fock-orth | PASS | cited [Fo89 Ch.1] at L904-L906 (KIND display, Q3) |
| ext:hermite-onb | PASS | L894-L899 uncited standard fact |
| eq:Rk | PASS | L932-L935; SOURCE_GAP marked |
| ext:poincare-separation | PASS | named without citation at L926 |
| sec4.1#gauss-moments | PASS | PR-15 step, shared by PR-15/16/18 |
| sec4.1#courant-fischer | PASS | PR-16 step; DEP gram-eig |
| prop:gauss-eig#hermite | PASS | source route L910-L926; DEPS cover Hermite, Fock, ONB, Weyl |
| prop:gauss-eig#moments | PASS | DEPS match PR-15 |
| prop:gauss-eig.lower | PASS | owner; Poincare separation and theta-bound at owner level |
| prop:gauss-eig.order#hermite | PASS | source route L928-L938; Lemma 2.2 with V_{k-1} |
| prop:gauss-eig.order#moments | PASS | DEPS match PR-16 |
| prop:gauss-eig.order | PASS | owner with two ROUTES |
| cor:gauss-measure.bound | PASS | L952-L958; eps_0 and delta choices verified |
| rem:sharp | PASS | source route L961-L968 |
| rem:sharp#Rm | PASS | L965; SOURCE_GAP marked (t_eps existence) |
| cor:gauss-measure.sharp#taylor | PASS | PR-17 route, no DEPS per row |
| cor:gauss-measure.sharp | PASS | owner; Vm-dim at owner level (Q5) |
| sec5.2#Vm-dim | FAIL | minor: L961 defines V_m only; no SOURCE_GAP marker; NOTE misreads |

Counts: 92 nodes: 86 PASS, 6 FAIL (4 minor, 2 nit; 0 major).

## 4. Coverage table (my 126 items)

| item | verdict | reason |
|---|---|---|
| conj:hrt | PASS | background conjecture L93-L95; unused |
| sec1#bijection | PASS | intro remark L85-L89; unused |
| sec1#gabor-system | PASS | G(f,Lambda) L94-L97 in cor:ae, cor:rank |
| sec1#eff-exceptional-set | FAIL | minor: defers to L816-L819, which no item covers |
| sec1#exceptional-set | PASS | E(f,V) L81-L84 in thm:count, cor:rank, sec3#N1 |
| sec1#tfshift | PASS | anchor node |
| lem:chi | PASS | four items and both routes of item 4 |
| lem:kyfan | PASS | statement, convention, Ky Fan, both routes |
| prop:indep | PASS | statement, trace and expsum steps |
| rem:mishra | PASS | Remark 3.2 named in S-1; unused |
| thm:gram-projections | PASS | every step of L414-L499 and both routes mapped |
| rem:riesz | PASS | Remark 3.4 named in S-1/S-2; unused |
| thm:count | PASS | every step of L525-L590 mapped |
| sec3#standing | PASS | standing V = span G (R5, D-5) |
| cor:ae | PASS | Cor 3.6 and strong continuity |
| sec3#after-cor-ae | PASS | L619 refinement; unused |
| cor:subspace | PASS | alias of general-V Thm 3.5 (R5) |
| cor:rank | PASS | Cor 3.8 |
| prop:superadd | PASS | Prop 3.9, decay step, both routes |
| sec3#counting-fn | PASS | N_{d,f} L641-L644 (R6) |
| rem:tensor-counting | FAIL | minor: cites S-1..S-4, none of which names Remark 3.10 |
| sec3#growth | PASS | excluded, unused, flagged Q-3 in its reason (see Q7) |
| prop:localization | PASS | Prop 4.1, proj step, R_f, both routes |
| prop:gauss-eig | PASS | R14 split, routes, steps, externals |
| cor:gauss-measure | PASS | bound and sharpness split (R15) |
| rem:sharp | PASS | source sharpness route, Vm-dim, L969 node |
| lem:blocks | PASS | Lemma 4.5 and eigenvalue continuity (S-2) |
| prop:hrt-equiv | PASS | Prop 4.6, routes, packing (sigma_f def: see M2) |
| thm:hrt-volume | PASS | Thm 4.7 and ball-volume step |
| prop:counting-covering | PASS | Prop 4.8 with both routes |
| cor:quant | PASS | two anchors (R12) and HS step |
| cor:measure | PASS | Thm 4.10 and beta step |
| rem:covering | PASS | Remark 4.11 named in S-2; unused |
| thm:A | PASS | L150-L154 equals Thm 3.5 statement (R5 alias) |
| thm:B | PASS | L179-L184 equals Thm 4.10 at kappa = 1/2 |
| thm:C | PASS | L190-L196 equals Thm 4.3 bound; sharpness is prose at L198 |
| thm:D | PASS | S-4 aliases; fields match targets (shared with global-review-2) |
| sec2.1#weyl | PASS | node sec2.1#weyl |
| sec2.3#gram-eig | PASS | spec and uniqueness anchors |
| sec1#H1-weak | PASS | L204 H^1 definition node (R19; shared with global-review-2) |
| sec4.1#gauss-norm | PASS | node |
| sec4.1#theta-bound | PASS | node with SOURCE_GAP |
| sec4.1#hermite-onb | PASS | ext:hermite-onb |
| sec4#closed | PASS | closedness only for measurability; named in S-2 |
| sec4#after-prop48 | PASS | L1105 consequences; unused |
| sec4#gauss-rate | PASS | L1042 specialization; unused |
| sec4#after-prop46 | PASS | L1026 restatement; unused |
| sec4#sharper-inclusion | PASS | L860-L864; unused |
| eq:linearboundEg | FAIL | nit: SOURCE is L105 only; equivalence proof is L104-L113 |
| eq:modulus | PASS | node |
| equi:chi | PASS | consumed by trace, pq, modulus |
| eq:fwp | PASS | node |
| eq:radius | PASS | hypothesis display of Thm 3.3 |
| eq:beta | PASS | explicit beta (R10); delta-power bound in cor:measure#beta |
| eq:cube | PASS | Thm 3.3 owner and #nu |
| eq:intphi | PASS | step node |
| eq:dual | PASS | step node |
| eq:psinorm | PASS | step node |
| eq:trRRs1 | PASS | inside thm:count#pq |
| eq:trRRs2 | PASS | inside thm:count#pq |
| eq:pq | PASS | thm:count#pq |
| eq:recip | PASS | thm:count#analytic |
| eq:abs | PASS | closing display of Thm 3.5 proof |
| eq:localization-eps | PASS | conclusion of Prop 4.1 |
| eq:localization-exact | PASS | conclusion of Prop 4.1 |
| eq:gauss-k | PASS | prop:gauss-eig.lower |
| eq:gauss-order | PASS | prop:gauss-eig.order |
| eq:hermite-coef | PASS | node |
| eq:fock-orth | PASS | node |
| eq:recover-for | PASS | inside prop:gauss-eig#hermite |
| eq:Rk | PASS | node |
| eq:sigma-rate | PASS | hypothesis of Thm 4.7 |
| eq:dist-sum | PASS | conclusion of Cor 4.9 |
| cite:HRT96 | FAIL | nit: reason omits the intro citations at L99 and L101 |
| cite:Li99 | PASS | L99, L101, L1410 only; no proof use |
| cite:Ba08 | PASS | L99 only |
| cite:BS13 | PASS | L99 only |
| cite:DZ12 | PASS | L99 only |
| cite:Liu19 | PASS | L99 only |
| cite:Ou26d | PASS | L99 only |
| cite:He06 | PASS | L99 only |
| cite:HS15 | PASS | L99 only |
| cite:FPVV26 | PASS | motivation and Section 6 only |
| cite:Ou26a | PASS | motivation and Section 6 only |
| cite:WDDSY26 | PASS | L99, L117, L715 only |
| cite:JM26 | PASS | L99 only |
| cite:Ou26b | PASS | L99 only |
| cite:BS16 | PASS | L101 only |
| cite:DemZub13 | PASS | L101 only |
| cite:EnvV25 | PASS | L101 only |
| cite:Kre17 | PASS | L101 only |
| cite:LiPuRo17 | PASS | L101 only |
| cite:Ou23 | PASS | L101 only |
| cite:Ou26c | PASS | L101 only |
| cite:Ok19 | PASS | L120 only |
| cite:GO26 | PASS | L120, L122, L822 only |
| cite:Mishra2025LinearIO | PASS | L158 and Remark 3.2 only |
| cite:DePalma2017TheWE | PASS | L198 only |
| cite:Abreu2026TheII | PASS | L198 only |
| cite:Gr01 | PASS | Lemma 2.1, Moyal, Hermite/Fock nodes |
| cite:BAKO20 | PASS | co-cited for Lemma 2.1 at L292 |
| cite:Fan49 | PASS | ext:kyfan |
| cite:BDGY20 | PASS | Remark 3.4 and Section 6 only |
| cite:LL21 | PASS | Remark 3.4 and Section 6 only |
| cite:KN20 | PASS | Remark 3.4 and Section 6 only |
| cite:FornasieroTerzo2025 | PASS | ext:reciprocal-exppoly at L581 |
| cite:Gr15 | PASS | L876 remark; no proof use |
| cite:Fo89 | PASS | eq:hermite-coef, eq:fock-orth |
| cite:Ver18 | PASS | Remark 4.11 only |
| heading#introduction | PASS | heading |
| heading#background-and-motivations | PASS | heading |
| heading#contributions-and-outline | PASS | heading |
| heading#notation | PASS | heading |
| sec1.3#fourier | PASS | Fourier convention used at L456-L457 |
| sec1.3#Pz | PASS | P_z in Prop 3.1 statement |
| sec1.3#separation | PASS | separation and closed balls (R9) |
| heading#preliminaries | PASS | heading |
| heading#time-frequency-shifts-and-weyl-shifts | PASS | heading |
| heading#fourier-wigner-transform | PASS | heading |
| heading#gram-matrices-and-distance-estimates | PASS | heading |
| heading#counting-hrt-exceptional-sets | PASS | heading |
| heading#uniform-stability | PASS | heading |
| heading#eigenvalue-and-volume-estimates-for-gaussian-windows | PASS | heading |
| heading#a-linear-independence-criterion-based-on-the-effective-exceptional-set | PASS | heading |
| heading#quantitative-stability-and-volume-estimates-for-general-windows | PASS | heading |

Counts: 126 items: 122 PASS, 4 FAIL (2 minor, 2 nit).

Missing items (no item has a SOURCE covering these lines; each needs a new item):

| missing | severity | content |
|---|---|---|
| M1 sec4#defs | minor | L812-L819 operative G_f(Z) and E_eps(f,V); used by all Section 4 roots |
| M2 sec4#sigma | minor | L999-L1002 definition of sigma_f(m,delta) (R8, D-8) |
| M3 sec3#hs-gram | nit | L389-L393 A as HS Gram matrix; read by cor:quant#hs |
| M4 sec4#augmented | nit | L822 augmented-system remark; unused |
| M5 sec1#thickening | nit | L137 E subset E_eps and thickening remarks; unused |
| M6 sec1#proof-idea | nit | L186 proof sketch for Thm B; unused |
| M7 sec1#gauss-span | nit | L234 Gaussian-shift-span claims (D-24); shared with global-review-2 |
| M8 sec1.3#notation | nit | L249 op/HS/trace notation, L284 STFT def, L307-L310 S X def |

## 5. Corrections for each FAIL

### N1 (minor) sec2.1#weyl: missing reconstruction edge to the definition of pi

The identities at L262-L282 are computations from the definition of pi at L72-L75 (the node
already says so and carries SOURCE_GAP). The pi anchor sec1#tfshift has no consumer, while the
other definition anchor sec2.3#gram-eig is consumed. Replace the DEPS line and add the EDGE:

```
DEPS: sec1#tfshift
EDGE: sec1#tfshift | source/arxiv_version.tex#sec2.1-weyl@L262-L268 | computed from pi (L72-L75)
```

### N2 (minor) thm:count#source: dependency on unique exponential-sum coefficients

The extreme-frequency argument printed at L581 ("the product has only the frequency 0") needs
uniqueness of coefficients of an exponential polynomial with distinct frequencies, which is
prop:indep#expsum. Today this is only stated in the NOTE of ext:reciprocal-exppoly because an
external carries no DEPS. Record it on the consumer (closure unchanged: expsum is reachable):

```
DEPS add: prop:indep#expsum
EDGE: prop:indep#expsum | source/arxiv_version.tex#thm:count-proof@L581-L581 | unique coefficients
```

### N3 (minor) thm:hrt-volume: EDGE locators point at another proof

The consumer's proof is L1039-L1041 ("applies verbatim"), but all three EDGEs cite
cor:gauss-measure-proof (L955, L957). Replace the three EDGE lines:

```
EDGE: lem:kyfan | source/arxiv_version.tex#thm:hrt-volume-proof@L1039-L1041 | Lemma 2.2 as at L955
EDGE: sec4#packing | source/arxiv_version.tex#thm:hrt-volume-proof@L1039-L1041 | as at L957
EDGE: sec4#ballvol | source/arxiv_version.tex#thm:hrt-volume-proof@L1039-L1041 | bound at L1040
```

### N4 (minor) sec5.2#Vm-dim: missing SOURCE_GAP marker, NOTE misreads L961

L961 only defines V_m = span{h_0, ..., h_{m-1}}; it never asserts dim V_m = m. For the Hermite
definition the dimension follows from the orthonormality of the h_k (ext:hermite-onb); for the
frozen definition span{x^k g_1 : k < m} (D-25) the identity of the two spans is "read, not
formalized" and the dimension count is never argued. Replace the NOTE:

```
NOTE: SOURCE_GAP: dim V_m = m is never printed; L961 only defines V_m; span identity read (D-25)
```

### N5 (nit) eq:fwp: unargued trace-class formula

```
NOTE (append): SOURCE_GAP: S X = tr(X pi(.)) and its HS extension (L315-L319) are unargued.
```

### N6 (nit) prop:hrt-equiv#riesz: NOTE wording

```
NOTE: Not in the source (PR-11). Lemma 4.5 is used only by the #blocks source routes (S-2).
```

### C1 (minor) sec1#eff-exceptional-set: reason points at an uncovered span

Keep the exclusion, and add the operative-definition item M1 below. Corrected REASON:

```
REASON: introductory; operative definition L812-L819 is covered by new item sec4#defs
```

### C2 (minor) rem:tensor-counting: no scope row covers Remark 3.10

S-1 names Remarks 3.2 and 3.4, S-2 names Remarks 3.4 and 4.11; none names Remark 3.10.

```
REASON: Remark 3.10, not frozen, unused; no scope row S-1..S-4 names it (open, as Q-3)
```

### C3 (nit) cite:HRT96

```
REASON: used by Prop 5.5 (fact at L876); uses at L93, L99, L101, L713, L715 are unused
```

### C4 (nit) eq:linearboundEg

```
SOURCE: source/arxiv_version.tex#eq:linearboundEg@L104-L113
```

### M1 (minor) new item: operative Section 4 definitions

```
ITEM: sec4#defs
KIND: definition
SOURCE: source/arxiv_version.tex#sec4-defs@L812-L819
DISPOSITION: NODE prop:localization, prop:hrt-equiv, thm:hrt-volume, cor:measure
REASON: norm(f) = 1, Gram matrix G_f(Z), E_eps(f,V); in every Section 4 statement
COVERAGE_STATUS: PROPOSED
EXTRACTOR: global-review-1
REVIEWER: -
```

### M2 (minor) new item: sigma_f(m,delta)

```
ITEM: sec4#sigma
KIND: definition
SOURCE: source/arxiv_version.tex#sec4-sigma@L999-L1002
DISPOSITION: NODE prop:hrt-equiv, thm:hrt-volume
REASON: sigma_f(m,delta), inf of lambda_{m+1} over delta-separated Z (R8, D-8)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: global-review-1
REVIEWER: -
```

### M3-M8 (nit) new items

```
ITEM: sec3#hs-gram
KIND: claim
SOURCE: source/arxiv_version.tex#sec3-hs-gram@L389-L393
DISPOSITION: NODE thm:gram-projections, cor:quant#hs
REASON: A is the HS Gram matrix of the P_{z_j}; entry identity used by cor:quant#hs
COVERAGE_STATUS: PROPOSED
EXTRACTOR: global-review-1
REVIEWER: -

ITEM: sec4#augmented
KIND: claim
SOURCE: source/arxiv_version.tex#sec4-augmented@L822-L822
DISPOSITION: EXCLUDED
REASON: motivating remark on augmented systems; used by no in-scope proof
COVERAGE_STATUS: PROPOSED
EXTRACTOR: global-review-1
REVIEWER: -

ITEM: sec1#thickening
KIND: claim
SOURCE: source/arxiv_version.tex#sec1-thickening@L137-L137
DISPOSITION: EXCLUDED
REASON: introductory remarks (E subset E_eps, thickening); used by no in-scope proof
COVERAGE_STATUS: PROPOSED
EXTRACTOR: global-review-1
REVIEWER: -

ITEM: sec1#proof-idea
KIND: claim
SOURCE: source/arxiv_version.tex#sec1-proof-idea@L186-L186
DISPOSITION: EXCLUDED
REASON: introductory proof sketch of Theorem B; the proof itself is covered by cor:measure
COVERAGE_STATUS: PROPOSED
EXTRACTOR: global-review-1
REVIEWER: -

ITEM: sec1#gauss-span
KIND: claim
SOURCE: source/arxiv_version.tex#sec1-gauss-span@L234-L234
DISPOSITION: NODE prop:gauss-nondeg, sec5.2#gauss-shift-order
REASON: Gaussian-shift spans (D-24, R27); order eps Hausdorff distance and eps^{2d} volume
COVERAGE_STATUS: PROPOSED
EXTRACTOR: global-review-1
REVIEWER: -

ITEM: sec1.3#notation
KIND: definition
SOURCE: source/arxiv_version.tex#notation@L249-L310
DISPOSITION: NODE eq:modulus, eq:fwp, thm:gram-projections#hs
REASON: operator, HS and trace notation (L249), STFT V_g f (L284), Fourier-Wigner S X (L307-L310)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: global-review-1
REVIEWER: -
```

(The M7 disposition names nodes outside my closure; global-review-2 should confirm it.)

## 6. Out-of-closure nodes and unresolved questions

Unreachable nodes: none. All 131 nodes are reachable from the 34 ROOTS. The 39 nodes outside my
closure are all in global-review-2's closure (Section 5): ext:hrt96, sec5.2#rho-expansion,
sec5.2#M-ident, eq:first-order, ext:exppoly-indep, prop:gauss-nondeg#source,
prop:gauss-nondeg#coeff-bound, prop:gauss-nondeg#coeff, prop:gauss-nondeg, ext:lojasiewicz,
sec1#H1-weak, sec5.2#gauss-H1, sec5#Eeps-limit, eq:stft-shift, thm:global#h-analytic,
ext:riemann-lebesgue, sec5.1#loj-components, sec5.1#chain-diam, thm:global, thm:global#source,
thm:global#pr23, thm:global#l2ball, thm:global#loj, prop:gauss-hausdorff,
prop:gauss-hausdorff#source, prop:gauss-hausdorff#pr23, prop:gauss-hausdorff#analytic,
prop:gauss-hausdorff#loj, prop:gauss-hausdorff#sharp-source, prop:gauss-hausdorff#witness-dim,
prop:gauss-hausdorff#sharp-witness, prop:gauss-hausdorff#sharp, prop:ellipsoid#source,
prop:ellipsoid#KM-volume, prop:ellipsoid#fourier, prop:ellipsoid, cor:total-volume,
sec5.2#gauss-shift-order, sec5.2#hermite-M0.
Out-of-closure in-scope paragraphs: none found beyond the coverage items listed in section 4.

Unresolved questions (non-blocking unless noted):

- Q1 Definition anchors with no consumer: sec1#tfshift, sec2.3#gram-eig-unique, sec4#Rf.
  Formula-level steps (sec4.1#gauss-moments, cor:gauss-measure.sharp#taylor, lem:chi.1's
  pi(0) = id) arguably read sec1#tfshift. N1 gives it one consumer; decide whether others need
  edges.
- Q2 Uncited standard facts used in printed proofs without external nodes: identity theorem
  for real-analytic functions (L581), Tonelli (L613), Vandermonde (L382), Hoelder (L924),
  density of finite-rank operators (L315), continuity of the determinant (L688). By contrast
  strong continuity, eigenvalue continuity and Poincare separation are externals. Decide one
  policy.
- Q3 Cited results modeled as KIND claim/display, not external: lem:chi.1, lem:chi.3,
  lem:chi.4#cited, eq:hermite-coef, eq:fock-orth. EXTERNAL_POLICY reads "cited results are
  EXTERNAL nodes". Either change their KIND or amend the policy text.
- Q4 prop:localization presupposes R_f(t_eps) < infinity and t_eps in (0,1] (domain of R_f;
  lambda_min <= 1). Neither is a node premise; the D-8 ENNReal reading makes both unnecessary
  for the frozen statement. Confirm this is intended.
- Q5 cor:gauss-measure.sharp carries sec5.2#Vm-dim at owner level although the source route
  rem:sharp gets dim V_m = m from ext:hermite-onb. Optionally move it to the #taylor route. The
  prefix sec5.2# sits on Section 4 content (L961).
- Q6 ext:reciprocal-exppoly is an external whose in-source proof (L581) has a dependency the
  schema cannot record; N2 records it on the consumer instead.
- Q7 sec3#growth (L706-L757) has no scope row (Q-3), and its linear-independence
  characterization (L731-L745) is advertised as a contribution at L160.
- Cosmetic: EDGE rationales in lem:chi.2, cor:ae and cor:rank render "abs V_ff(..)abs" oddly;
  write abs(V_ff(..)).
- Over-approximation (harmless): the owner-level sec3#N1 dependency of prop:counting-covering
  pulls cor:ae into the Lean route PR-12 closure.

Confirmation: I read no implementation Lean (Provider, Infra, vendor), no proof bodies, audits,
approvals, README, project memory or Lean proof-status material; Frozen files were read only up
to the first `:=`. I wrote only this report (plus private scratch files under /tmp/gr1work,
outside the packet and HRTLean). No network, no agents.
