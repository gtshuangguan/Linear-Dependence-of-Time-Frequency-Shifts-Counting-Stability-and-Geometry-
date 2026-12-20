# Proof-source coverage manifest — HRTLean (Sections 1–6 of the pinned source)

CORPUS: source/arxiv_version.tex sha256:365cb4a30e5d1f7148eb60503bce438b2a5b906d9ad3297bbef05c856be2dc18

Every theorem-like source unit, definition, reused display, citation, and
candidate substantive proof paragraph receives exactly one disposition.
Lean proof-route nodes (PROOF_SOURCE external:HRTLean-DEVIATIONS#PR-n) are named by the
item of the source result they prove. Inventory made mechanically from the LaTeX
(theorem-like environments, mainthm, labeled displays, citations, headings) plus the
unlabeled claims carried as graph nodes.

## Inventory

ITEM: conj:hrt
KIND: claim
SOURCE: source/arxiv_version.tex#conj:hrt@L93-L95
DISPOSITION: EXCLUDED
REASON: the HRT conjecture, stated as background; not a result of the paper
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: figures
KIND: claim
SOURCE: source/arxiv_version.tex#fig:concentration@L1190-L1195
DISPOSITION: EXCLUDED
REASON: figure captions (fig:concentration L1190-L1195; fig:fpvv, fig:fpvv-local, fig:oussa-global, fig:oussa-local, fig:cover L1418-L1479) illustrate Theorem 5.1, Props 4.1, 5.3, 5.5 and Section 6 numerics; no in-scope proof uses them
COVERAGE_STATUS: REVIEWED
EXTRACTOR: global-review-2
REVIEWER: confirm-review-3

ITEM: sec1#hausdorff-dist
KIND: definition
SOURCE: source/arxiv_version.tex#sec1-H1@L204-L204
DISPOSITION: NODE thm:global, prop:gauss-hausdorff, prop:gauss-hausdorff#sharp, sec5.2#gauss-shift-order, prop:ellipsoid, sec5#Eeps-limit
REASON: d_H (L204, recalled at L1198; "in Hausdorff distance" in Prop 5.3, L1361), read as Metric.hausdorffEDist (R20, D-18)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: global-review-2
REVIEWER: final-check-4

ITEM: sec1#thmD-sketch
KIND: claim
SOURCE: source/arxiv_version.tex#sec:1.2@L232-L238
DISPOSITION: EXCLUDED
REASON: proof sketch of Theorem D (restated by the Section 5 proofs, which are itemized) and numerical remarks (L234 last sentence, L236-L238) about Section 6; the rest of L234 (the Proposition 5.5 sentence and the order claims) is item sec1#thmD-gauss-order
COVERAGE_STATUS: REVIEWED
EXTRACTOR: global-review-2
REVIEWER: final-check-4

ITEM: sec1#thmD-gauss-order
KIND: claim
SOURCE: source/arxiv_version.tex#sec:1.2@L234-L234
DISPOSITION: NODE prop:gauss-nondeg, sec5.2#gauss-shift-order
REASON: first sentence restates Proposition 5.5 (nondegeneracy for spans of distinct Gaussian shifts); then "the Hausdorff distance ... is of order eps, and the volume ... of order eps^{2d}" for such spans, source of the frozen lower bound c eps (R27, D-24)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: global-review-2
REVIEWER: final-check-4

ITEM: sec1.3#notation
KIND: definition
SOURCE: source/arxiv_version.tex#notation@L249-L249
DISPOSITION: NODE eq:fwp, thm:gram-projections#hs, cor:quant#hs
REASON: operator, HS and trace notation, and the convention that the inner product is linear in the first variable and conjugate-linear in the second (L249; header CONVENTIONS line)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: global-review-1
REVIEWER: final-check-4

ITEM: sec2.1#stft
KIND: definition
SOURCE: source/arxiv_version.tex#sec2.1-stft@L284-L284
DISPOSITION: NODE eq:modulus, lem:chi.1, lem:chi.2, lem:chi.3, lem:chi.4, ext:stft-c0
REASON: definition of the STFT V_g f(w) = <f, pi(w)g>
COVERAGE_STATUS: REVIEWED
EXTRACTOR: confirm-review-3
REVIEWER: final-check-4

ITEM: sec2.2#fw-def
KIND: definition
SOURCE: source/arxiv_version.tex#sec2.2-fourier-wigner@L307-L310
DISPOSITION: NODE eq:fwp, thm:gram-projections#hs
REASON: definition of the Fourier-Wigner transform S X(w) = tr(X pi(w))
COVERAGE_STATUS: REVIEWED
EXTRACTOR: confirm-review-3
REVIEWER: final-check-4

ITEM: sec1#proof-idea
KIND: claim
SOURCE: source/arxiv_version.tex#sec1-proof-idea@L186-L186
DISPOSITION: EXCLUDED
REASON: introductory proof sketch of Theorem B; the proof itself is covered by cor:measure
COVERAGE_STATUS: REVIEWED
EXTRACTOR: global-review-1
REVIEWER: confirm-review-3

ITEM: sec1#thickening
KIND: claim
SOURCE: source/arxiv_version.tex#sec1-thickening@L137-L137
DISPOSITION: EXCLUDED
REASON: introductory remarks (E subset E_eps, thickening); used by no in-scope proof
COVERAGE_STATUS: REVIEWED
EXTRACTOR: global-review-1
REVIEWER: confirm-review-3

ITEM: sec4#augmented
KIND: claim
SOURCE: source/arxiv_version.tex#sec4-augmented@L822-L822
DISPOSITION: EXCLUDED
REASON: motivating remark on augmented systems; used by no in-scope proof
COVERAGE_STATUS: REVIEWED
EXTRACTOR: global-review-1
REVIEWER: confirm-review-3

ITEM: sec3#hs-gram
KIND: claim
SOURCE: source/arxiv_version.tex#sec3-hs-gram@L389-L393
DISPOSITION: NODE thm:gram-projections#hs, cor:quant#hs
REASON: A is the HS Gram matrix of the P_{z_j} (L389-L393); read at L415 by the source route thm:gram-projections#hs and by cor:quant#hs
COVERAGE_STATUS: REVIEWED
EXTRACTOR: global-review-1
REVIEWER: final-check-4

ITEM: sec4#sigma
KIND: definition
SOURCE: source/arxiv_version.tex#sec4-sigma@L999-L1002
DISPOSITION: NODE prop:hrt-equiv, thm:hrt-volume
REASON: sigma_f(m,delta), inf of lambda_{m+1} over delta-separated Z (R8, D-8)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: global-review-1
REVIEWER: confirm-review-3

ITEM: sec4#defs
KIND: definition
SOURCE: source/arxiv_version.tex#sec4-defs@L812-L819
DISPOSITION: NODE prop:localization, prop:hrt-equiv, thm:hrt-volume, cor:measure
REASON: norm(f) = 1, Gram matrix G_f(Z), E_eps(f,V); in every Section 4 statement
COVERAGE_STATUS: REVIEWED
EXTRACTOR: global-review-1
REVIEWER: confirm-review-3

ITEM: sec1#bijection
KIND: claim
SOURCE: source/arxiv_version.tex#sec:1.1@L85-L89
DISPOSITION: EXCLUDED
REASON: introductory remark (#E = #(O_f cap V)); used by no in-scope proof
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-review-A
REVIEWER: global-review-1

ITEM: sec1#gabor-system
KIND: definition
SOURCE: source/arxiv_version.tex#conj:hrt@L94-L97
DISPOSITION: NODE cor:ae, cor:rank
REASON: G(f,Lambda) (L94, extended to R^{2d} at L97), used in both statements
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-review-A
REVIEWER: global-review-1

ITEM: sec1#eff-exceptional-set
KIND: definition
SOURCE: source/arxiv_version.tex#sec1-eff-exceptional-set@L129-L135
DISPOSITION: EXCLUDED
REASON: introductory; operative definition L812-L819 is covered by item sec4#defs
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-review-A
REVIEWER: confirm-review-3

ITEM: sec1#exceptional-set
KIND: definition
SOURCE: source/arxiv_version.tex#sec1-exceptional-set@L81-L84
DISPOSITION: NODE thm:count, cor:rank, sec3#N1
REASON: E(f,V), used in the statements of Section 3 (restated at L624)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-review-A
REVIEWER: global-review-1

ITEM: sec1#tfshift
KIND: definition
SOURCE: source/arxiv_version.tex#sec1-tfshift@L72-L75
DISPOSITION: NODE sec1#tfshift
REASON: definition of pi(z); its frozen characterization is the sixth Phase 1 anchor (S-1)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-review-A
REVIEWER: global-review-1

ITEM: lem:chi
KIND: lemma
SOURCE: source/arxiv_version.tex#lem:chi@L292-L303
DISPOSITION: NODE lem:chi.1, lem:chi.2, lem:chi.3, lem:chi.4, lem:chi.4#cited, lem:chi.4#pr5
REASON: Lemma 2.1 split into its four items, all recorded from [Gr01, Ch.3] and [BAKO20, Ch.1] (L292); the equality case of item 2 is argued at L303
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: final-check-4

ITEM: lem:kyfan
KIND: lemma
SOURCE: source/arxiv_version.tex#lem:kyfan@L325-L330
DISPOSITION: NODE lem:kyfan, sec2.3#gram-eig, ext:kyfan, lem:kyfan#fan, lem:kyfan#ttstar, lem:kyfan#pr9
REASON: Lemma 2.2 with the Gram-eigenvalue convention it uses and the cited Ky Fan principle
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: prop:indep
KIND: proposition
SOURCE: source/arxiv_version.tex#prop:indep@L349-L351
DISPOSITION: NODE prop:indep, prop:indep#trace, prop:indep#expsum
REASON: statement and its two substantive proof steps
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: rem:mishra
KIND: claim
SOURCE: source/arxiv_version.tex#rem:mishra@L385-L387
DISPOSITION: EXCLUDED
REASON: remark, not frozen (scope rulings S-1 to S-4) and used by no in-scope proof
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: thm:gram-projections
KIND: theorem
SOURCE: source/arxiv_version.tex#thm:gram-projections@L395-L405
DISPOSITION: NODE thm:gram-projections, thm:gram-projections#cAc, thm:gram-projections#hs, thm:gram-projections#moyal, thm:gram-projections#intphi, thm:gram-projections#dual, thm:gram-projections#psinorm, eq:fwp, ext:moyal, thm:gram-projections#phi-smooth, thm:gram-projections#dual-ibp, thm:gram-projections#dual-pr14, thm:gram-projections#phi-expansion, thm:gram-projections#nu, thm:gram-projections#Fbound
REASON: Theorem 3.3 with its proof steps, the source route (Hilbert-Schmidt) and the Lean route PR-14 (Moyal), both modeled as alternatives of #cAc
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: rem:riesz
KIND: claim
SOURCE: source/arxiv_version.tex#rem:riesz@L502-L512
DISPOSITION: EXCLUDED
REASON: remark, not frozen (scope rulings S-1 to S-4) and used by no in-scope proof
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: thm:count
KIND: theorem
SOURCE: source/arxiv_version.tex#thm:count@L514-L523
DISPOSITION: NODE thm:count, thm:count#le-msq, thm:count#translate, thm:count#pq, thm:count#analytic, ext:reciprocal-exppoly, thm:count#source, thm:count#pr3-4
REASON: Theorem 3.5 (= Theorem A) with its proof steps and the cited reciprocal-exponential-polynomial result
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: sec3#standing
KIND: claim
SOURCE: source/arxiv_version.tex#sec:counting@L346-L346
DISPOSITION: NODE thm:count
REASON: Section 3 standing assumption V = span G(f,Lambda); ruling R5 (D-5)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-review-A
REVIEWER: global-review-1

ITEM: cor:ae
KIND: corollary
SOURCE: source/arxiv_version.tex#cor:ae@L595-L601
DISPOSITION: NODE cor:ae, ext:strong-continuity
REASON: Corollary 3.6 and the strong continuity of pi(z) it uses
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: sec3#after-cor-ae
KIND: claim
SOURCE: source/arxiv_version.tex#sec3-after-cor-ae@L619-L619
DISPOSITION: EXCLUDED
REASON: refinement of Corollary 3.6's proof; not frozen; used by no in-scope proof
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-review-A
REVIEWER: global-review-1

ITEM: cor:subspace
KIND: corollary
SOURCE: source/arxiv_version.tex#cor:subspace@L623-L625
DISPOSITION: NODE thm:count
REASON: Corollary 3.7 is an alias of the general-V Theorem 3.5 (ruling R5, D-5)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: cor:rank
KIND: corollary
SOURCE: source/arxiv_version.tex#cor:rank@L633-L635
DISPOSITION: NODE cor:rank
REASON: Corollary 3.8
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: prop:superadd
KIND: proposition
SOURCE: source/arxiv_version.tex#prop:superadd@L654-L660
DISPOSITION: NODE prop:superadd, prop:superadd#decay, sec3#N1, prop:superadd#source, prop:superadd#pr7
REASON: Proposition 3.9 with its decay step, its printed and Lean (PR-7) routes, and the counting function N_{d,f} defined before it (L641-L644, facts at L649)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: sec3#counting-fn
KIND: definition
SOURCE: source/arxiv_version.tex#sec3-counting-fn@L641-L644
DISPOSITION: NODE sec3#N1, prop:superadd
REASON: definition of N_{d,f}(m), supremum in ENat (R6, D-6)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-review-A
REVIEWER: global-review-1

ITEM: rem:tensor-counting
KIND: claim
SOURCE: source/arxiv_version.tex#rem:tensor-counting@L759-L800
DISPOSITION: EXCLUDED
REASON: Remark 3.10, not frozen, unused by any in-scope proof; no scope row S-1..S-4 names it (open question for the author, as for sec3#growth)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: confirm-review-3

ITEM: sec3#growth
KIND: claim
SOURCE: source/arxiv_version.tex#sec3-growth@L706-L757
DISPOSITION: EXCLUDED
REASON: m <= N <= m^2-1, N_{1,f}(2) = 2, counterexample bounds, Fekete limit and the LI characterization; not frozen; used by no in-scope proof; no explicit scope row (Q-3)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-review-A
REVIEWER: global-review-1

ITEM: prop:localization
KIND: proposition
SOURCE: source/arxiv_version.tex#prop:localization@L831-L842
DISPOSITION: NODE prop:localization, prop:localization#proj, sec4#Rf, prop:localization#ginv, prop:localization#rayleigh
REASON: Proposition 4.1 with its projection step and the decay radius R_f defined before it (l.825-829)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: prop:gauss-eig
KIND: proposition
SOURCE: source/arxiv_version.tex#prop:gauss-eig@L884-L894
DISPOSITION: NODE prop:gauss-eig.lower, prop:gauss-eig.order, prop:gauss-eig#hermite, prop:gauss-eig#moments, prop:gauss-eig.order#hermite, prop:gauss-eig.order#moments, sec4.1#gauss-moments, ext:poincare-separation, eq:hermite-coef, eq:fock-orth, eq:Rk, sec4.1#theta-bound, ext:hermite-onb, sec4.1#courant-fischer
REASON: Proposition 4.2 split by ruling R14 (D-13); Hermite routes; Lean routes PR-15, PR-16
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: cor:gauss-measure
KIND: theorem
SOURCE: source/arxiv_version.tex#cor:gauss-measure@L944-L950
DISPOSITION: NODE cor:gauss-measure.bound, cor:gauss-measure.sharp
REASON: Theorem 4.3 (= Theorem C) split into the bound and the sharpness claim for d = 1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: rem:sharp
KIND: claim
SOURCE: source/arxiv_version.tex#rem:sharp@L960-L970
DISPOSITION: NODE rem:sharp, rem:sharp#Rm, cor:gauss-measure.sharp#taylor, sec5.2#Vm-dim, sec5.2#gauss-shift-order
REASON: Remark 4.4 is the source proof of the sharpness claim (route rem:sharp); Lean route PR-17; dim V_m = m (l.961); L969 (Gaussian-shift spans, order eps^{2d}) is sec5.2#gauss-shift-order
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: lem:blocks
KIND: lemma
SOURCE: source/arxiv_version.tex#lem:blocks@L975-L981
DISPOSITION: NODE lem:blocks, ext:eig-continuity
REASON: Lemma 4.5 (not frozen, S-2) and the eigenvalue continuity it uses
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: prop:hrt-equiv
KIND: proposition
SOURCE: source/arxiv_version.tex#prop:hrt-equiv@L1004-L1011
DISPOSITION: NODE prop:hrt-equiv, prop:hrt-equiv#blocks, prop:hrt-equiv#riesz, sec4#packing
REASON: Proposition 4.6 with the source route through Lemma 4.5 and Lean route PR-11
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: thm:hrt-volume
KIND: theorem
SOURCE: source/arxiv_version.tex#thm:hrt-volume@L1028-L1037
DISPOSITION: NODE thm:hrt-volume, sec4#ballvol
REASON: Theorem 4.7 and the ball-volume step
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: prop:counting-covering
KIND: proposition
SOURCE: source/arxiv_version.tex#prop:counting-covering@L1047-L1049
DISPOSITION: NODE prop:counting-covering, prop:counting-covering#blocks, prop:counting-covering#riesz
REASON: Proposition 4.8 with the source route and Lean route PR-12
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: cor:quant
KIND: corollary
SOURCE: source/arxiv_version.tex#cor:quant@L1110-L1116
DISPOSITION: NODE cor:quant.dist-sum, cor:quant.in-particular, cor:quant#hs
REASON: Corollary 4.9 frozen as two anchors (INDEPENDENT_BY_AUTHOR, S-2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: cor:measure
KIND: theorem
SOURCE: source/arxiv_version.tex#cor:measure@L1134-L1139
DISPOSITION: NODE cor:measure, cor:measure#beta
REASON: Theorem 4.10 (= Theorem B at kappa = 1/2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: rem:covering
KIND: claim
SOURCE: source/arxiv_version.tex#rem:covering@L1167-L1173
DISPOSITION: EXCLUDED
REASON: remark, not frozen (scope rulings S-1 to S-4) and used by no in-scope proof
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: thm:global
KIND: theorem
SOURCE: source/arxiv_version.tex#thm:global@L1200-L1205
DISPOSITION: NODE thm:global, thm:global#source, thm:global#loj, thm:global#l2ball, thm:global#pr23, thm:global#h-analytic, sec5.1#loj-components, sec5.1#chain-diam, ext:lojasiewicz, ext:moyal, ext:riemann-lebesgue
REASON: Theorem 5.1; printed route thm:global#source (Moyal at L1215, Riemann-Lebesgue at L1232); relative anchor #loj (R24) with Lean route PR-20; unconditional route PR-23
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-2

ITEM: sec5#Eeps-limit
KIND: claim
SOURCE: source/arxiv_version.tex#sec:locgeo@L1184-L1198
DISPOSITION: NODE sec5#Eeps-limit
REASON: proof paragraph reused by other proofs or carrying a SOURCE_GAP
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-review-C
REVIEWER: global-review-2

ITEM: sec5.1#loj-components
KIND: claim
SOURCE: source/arxiv_version.tex#thm:global-proof@L1234-L1235
DISPOSITION: NODE sec5.1#loj-components
REASON: proof paragraph reused by other proofs or carrying a SOURCE_GAP
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-review-C
REVIEWER: global-review-2

ITEM: sec5.1#chain-diam
KIND: claim
SOURCE: source/arxiv_version.tex#thm:global-proof@L1253-L1258
DISPOSITION: NODE sec5.1#chain-diam
REASON: proof paragraph reused by other proofs or carrying a SOURCE_GAP
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-review-C
REVIEWER: global-review-2

ITEM: prop:gauss-hausdorff
KIND: proposition
SOURCE: source/arxiv_version.tex#prop:gauss-hausdorff@L1296-L1302
DISPOSITION: NODE prop:gauss-hausdorff, prop:gauss-hausdorff#source, prop:gauss-hausdorff#loj, prop:gauss-hausdorff#analytic, prop:gauss-hausdorff#pr23, prop:gauss-hausdorff#sharp, prop:gauss-hausdorff#sharp-source, prop:gauss-hausdorff#sharp-witness, prop:gauss-hausdorff#witness-dim
REASON: Proposition 5.2: rate (printed route, #loj with PR-21, PR-23) and sharpness (printed route and PR-22)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-2

ITEM: prop:ellipsoid
KIND: proposition
SOURCE: source/arxiv_version.tex#prop:ellipsoid@L1356-L1362
DISPOSITION: NODE prop:ellipsoid, prop:ellipsoid#source, prop:ellipsoid#fourier, prop:ellipsoid#KM-volume
REASON: Proposition 5.3; printed route (eq:first-order, M = M_{z_0} bridge, abs(K_M) formula asserted at L1373) and Lean route PR-19. The L204 H^1 definition enters the printed route (sec5.2#rho-expansion via sec1#H1-weak), not PR-19.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-2

ITEM: sec5.2#rho-expansion
KIND: claim
SOURCE: source/arxiv_version.tex#subsec:schwartz-local@L1313-L1341
DISPOSITION: NODE sec5.2#rho-expansion
REASON: proof paragraph reused by other proofs or carrying a SOURCE_GAP
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-review-C
REVIEWER: global-review-2

ITEM: sec5.2#M-ident
KIND: claim
SOURCE: source/arxiv_version.tex#subsec:schwartz-local@L1348-L1354
DISPOSITION: NODE sec5.2#M-ident
REASON: proof paragraph reused by other proofs or carrying a SOURCE_GAP
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-review-C
REVIEWER: global-review-2

ITEM: prop:ellipsoid#KM-volume
KIND: claim
SOURCE: source/arxiv_version.tex#prop:ellipsoid-proof@L1373-L1373
DISPOSITION: NODE prop:ellipsoid#KM-volume
REASON: proof paragraph reused by other proofs or carrying a SOURCE_GAP
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-review-C
REVIEWER: global-review-2

ITEM: cor:total-volume
KIND: corollary
SOURCE: source/arxiv_version.tex#cor:total-volume@L1379-L1384
DISPOSITION: NODE cor:total-volume
REASON: Corollary 5.4
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-2

ITEM: prop:gauss-nondeg
KIND: proposition
SOURCE: source/arxiv_version.tex#prop:gauss-nondeg@L1392-L1394
DISPOSITION: NODE prop:gauss-nondeg, prop:gauss-nondeg#source, prop:gauss-nondeg#coeff, ext:hrt96, ext:exppoly-indep, prop:gauss-nondeg#coeff-bound
REASON: Proposition 5.5 with the source route and Lean route PR-18
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-2

ITEM: ex:fpvv
KIND: claim
SOURCE: source/arxiv_version.tex#ex:fpvv@L1432-L1445
DISPOSITION: EXCLUDED
REASON: Section 6 is outside the graph scope (Sections 2-5, header) and L1410 says the example claims are numerical observations; no in-scope proof uses them
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-2

ITEM: ex:oussa
KIND: claim
SOURCE: source/arxiv_version.tex#ex:oussa@L1462-L1469
DISPOSITION: EXCLUDED
REASON: Section 6 is outside the graph scope (Sections 2-5, header) and L1410 says the example claims are numerical observations; no in-scope proof uses them
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-2

ITEM: thm:A
KIND: theorem
SOURCE: source/arxiv_version.tex#thm:A@L150-L154
DISPOSITION: NODE thm:count
REASON: Theorem A is Theorem 3.5 (alias, ruling R5)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: thm:B
KIND: theorem
SOURCE: source/arxiv_version.tex#thm:B@L179-L184
DISPOSITION: NODE cor:measure
REASON: Theorem B is Theorem 4.10 at kappa = 1/2 (alias, S-2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: thm:C
KIND: theorem
SOURCE: source/arxiv_version.tex#thm:C@L190-L196
DISPOSITION: NODE cor:gauss-measure.bound
REASON: Theorem C (L190-L196) is Theorem 4.3 without L949; sharpness is prose at L198 only
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: thm:D
KIND: theorem
SOURCE: source/arxiv_version.tex#thm:D@L206-L230
DISPOSITION: NODE thm:global, prop:gauss-hausdorff, prop:gauss-hausdorff#sharp, prop:ellipsoid, cor:total-volume
REASON: Theorem D is an alias (S-4): (1) Theorem 5.1 at kappa = 1/2 and Proposition 5.2, (2) Proposition 5.3, (3) Corollary 5.4
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: sec2.1#weyl
KIND: display
SOURCE: source/arxiv_version.tex#sec2.1-weyl@L262-L282
DISPOSITION: NODE sec2.1#weyl
REASON: composition law of time-frequency shifts, used by many proofs
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: sec2.3#gram-eig
KIND: definition
SOURCE: source/arxiv_version.tex#sec2.3-gram@L322-L323
DISPOSITION: NODE sec2.3#gram-eig, sec2.3#gram-eig-unique
REASON: Gram-matrix eigenvalue convention (R7, D-7): characterization and uniqueness anchors
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: sec1#H1-weak
KIND: claim
SOURCE: source/arxiv_version.tex#sec1-H1@L204-L204
DISPOSITION: NODE sec1#H1-weak
REASON: the H^1 definition used by Proposition 5.3 (ruling R19)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: sec4.1#gauss-norm
KIND: claim
SOURCE: source/arxiv_version.tex#sec:gauss@L874-L876
DISPOSITION: NODE sec4.1#gauss-norm
REASON: normalization ||g_d|| = 1 of the Gaussian window
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: sec4.1#theta-bound
KIND: claim
SOURCE: source/arxiv_version.tex#sec:gauss@L878-L882
DISPOSITION: NODE sec4.1#theta-bound
REASON: Theta_0 = 1 and the delta bound asserted at L882 without proof, used at L926; the Laguerre identity is unused (D-12)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: sec4.1#hermite-onb
KIND: claim
SOURCE: source/arxiv_version.tex#sec:gauss@L894-L899
DISPOSITION: NODE ext:hermite-onb
REASON: Hermite functions form an orthonormal basis and h_0 = g_d, asserted without citation, used by source routes
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: sec5.2#gauss-shift-order
KIND: claim
SOURCE: source/arxiv_version.tex#sec5.2-gauss-shift@L1404-L1404
DISPOSITION: NODE sec5.2#gauss-shift-order
REASON: Gaussian-shift spans: d_H of order eps and volume asymptotics (l.969, l.1404)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-2

ITEM: sec5.2#gauss-H1
KIND: claim
SOURCE: source/arxiv_version.tex#sec5.2-gauss-shift@L1404-L1404
DISPOSITION: NODE sec5.2#gauss-H1
REASON: proof paragraph reused by other proofs or carrying a SOURCE_GAP; implicit (never stated)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-review-C
REVIEWER: global-review-2

ITEM: sec5.2#hermite-M0
KIND: claim
SOURCE: source/arxiv_version.tex#sec5.2-hermite-M0@L1404-L1404
DISPOSITION: NODE sec5.2#hermite-M0
REASON: M_0 = 0 for V_m (l.1404); the disk claim is not frozen (S-4)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-2

ITEM: sec5.2#disk
KIND: claim
SOURCE: source/arxiv_version.tex#sec5.2-disk@L1404-L1404
DISPOSITION: EXCLUDED
REASON: E_eps(g_1,V_m) is a disk of radius of order eps^{1/m}: not frozen (S-4)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-2

ITEM: sec4#closed
KIND: claim
SOURCE: source/arxiv_version.tex#sec4-closed@L820-L820
DISPOSITION: EXCLUDED
REASON: closedness only makes abs(E_eps) defined (L247); no in-scope proof uses it (Lean volume is an outer measure; Section 5 proves compactness itself at L1183-L1187); not frozen (S-2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: sec4#after-prop48
KIND: claim
SOURCE: source/arxiv_version.tex#sec4-after-prop48@L1105-L1105
DISPOSITION: EXCLUDED
REASON: consequences of Proposition 4.8 (covering iff N(m) = m; m^2 - 1 balls); not frozen; used by no in-scope proof
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: sec4#gauss-rate
KIND: claim
SOURCE: source/arxiv_version.tex#sec4-after-thm47@L1042-L1042
DISPOSITION: EXCLUDED
REASON: g_d satisfies (eq:sigma-rate) with q = m, so Theorem 4.7 reduces to Theorem 4.3; not frozen; used by no in-scope proof
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: sec4#after-prop46
KIND: claim
SOURCE: source/arxiv_version.tex#sec4-after-prop46@L1026-L1026
DISPOSITION: EXCLUDED
REASON: restatement of Proposition 4.6 with a remark on the radius; used by no in-scope proof
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: sec4#sharper-inclusion
KIND: claim
SOURCE: source/arxiv_version.tex#sec4-after-localization@L860-L864
DISPOSITION: EXCLUDED
REASON: sharper inclusion read off from the proof of Proposition 4.1; not frozen; used by no in-scope proof
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: eq:linearboundEg
KIND: display
SOURCE: source/arxiv_version.tex#eq:linearboundEg@L104-L113
DISPOSITION: EXCLUDED
REASON: background or exposition in the introduction; no in-scope proof uses it
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: confirm-review-3

ITEM: eq:modulus
KIND: display
SOURCE: source/arxiv_version.tex#eq:modulus@L288-L291
DISPOSITION: NODE eq:modulus
REASON: covariance of |V_f f| used by Corollaries 3.6, 3.8 and Proposition 4.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: final-check-4

ITEM: equi:chi
KIND: display
SOURCE: source/arxiv_version.tex#equi:chi@L285-L287
DISPOSITION: NODE prop:indep#trace, thm:count#pq, eq:modulus
REASON: labeled display missed by the mechanical inventory: V_ff(w) = <f, pi(w)f> and <pi(w)f,f> = conj V_ff(w), consumed at L364, L548-L549, L290
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-review-A
REVIEWER: global-review-1

ITEM: eq:fwp
KIND: display
SOURCE: source/arxiv_version.tex#eq:fwp@L316-L319
DISPOSITION: NODE eq:fwp
REASON: Fourier-Wigner identity; source route of Theorem 3.3
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: final-check-4

ITEM: eq:radius
KIND: display
SOURCE: source/arxiv_version.tex#eq:radius@L397-L397
DISPOSITION: NODE thm:gram-projections
REASON: hypothesis display of Theorem 3.3
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: eq:beta
KIND: display
SOURCE: source/arxiv_version.tex#eq:beta@L409-L409
DISPOSITION: NODE thm:gram-projections, cor:measure#beta
REASON: explicit beta of Theorem 3.3 (ruling R10) and its delta-power lower bound
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: eq:cAc
KIND: display
SOURCE: source/arxiv_version.tex#eq:cAc@L416-L416
DISPOSITION: NODE thm:gram-projections#cAc
REASON: step
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: confirm-review-3

ITEM: eq:cube
KIND: display
SOURCE: source/arxiv_version.tex#eq:cube@L424-L424
DISPOSITION: NODE thm:gram-projections, thm:gram-projections#nu
REASON: derived in the theorem's proof (L423-L426) from (eq:cAc), (eq:radius) and Q in B(0,r)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: eq:intphi
KIND: display
SOURCE: source/arxiv_version.tex#eq:intphi@L434-L434
DISPOSITION: NODE thm:gram-projections#intphi
REASON: step
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: eq:dual
KIND: display
SOURCE: source/arxiv_version.tex#eq:dual@L460-L460
DISPOSITION: NODE thm:gram-projections#dual
REASON: step
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: eq:psinorm
KIND: display
SOURCE: source/arxiv_version.tex#eq:psinorm@L490-L490
DISPOSITION: NODE thm:gram-projections#psinorm
REASON: step
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: eq:trRRs1
KIND: display
SOURCE: source/arxiv_version.tex#eq:trRRs1@L546-L546
DISPOSITION: NODE thm:count#pq
REASON: inside step #pq
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: eq:trRRs2
KIND: display
SOURCE: source/arxiv_version.tex#eq:trRRs2@L553-L553
DISPOSITION: NODE thm:count#pq
REASON: inside step #pq
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: eq:pq
KIND: display
SOURCE: source/arxiv_version.tex#eq:pq@L560-L560
DISPOSITION: NODE thm:count#pq
REASON: step
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: eq:recip
KIND: display
SOURCE: source/arxiv_version.tex#eq:recip@L578-L578
DISPOSITION: NODE thm:count#analytic
REASON: step
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: eq:abs
KIND: display
SOURCE: source/arxiv_version.tex#eq:abs@L586-L586
DISPOSITION: NODE thm:count
REASON: closing display of the proof of Theorem 3.5
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: eq:localization-eps
KIND: display
SOURCE: source/arxiv_version.tex#eq:localization-eps@L833-L833
DISPOSITION: NODE prop:localization
REASON: conclusion display
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: eq:localization-exact
KIND: display
SOURCE: source/arxiv_version.tex#eq:localization-exact@L838-L838
DISPOSITION: NODE prop:localization
REASON: conclusion display
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: eq:gauss-k
KIND: display
SOURCE: source/arxiv_version.tex#eq:gauss-k@L886-L886
DISPOSITION: NODE prop:gauss-eig.lower
REASON: first conclusion of Proposition 4.2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: eq:gauss-order
KIND: display
SOURCE: source/arxiv_version.tex#eq:gauss-order@L890-L890
DISPOSITION: NODE prop:gauss-eig.order
REASON: second conclusion of Proposition 4.2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: eq:hermite-coef
KIND: display
SOURCE: source/arxiv_version.tex#eq:hermite-coef@L900-L900
DISPOSITION: NODE eq:hermite-coef
REASON: Hermite coefficients (cited [Fo89])
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: eq:fock-orth
KIND: display
SOURCE: source/arxiv_version.tex#eq:fock-orth@L904-L904
DISPOSITION: NODE eq:fock-orth
REASON: Fock orthogonality (cited [Fo89])
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: eq:recover-for
KIND: display
SOURCE: source/arxiv_version.tex#eq:recover-for@L916-L916
DISPOSITION: NODE prop:gauss-eig#hermite
REASON: inside the source Hermite route
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: eq:Rk
KIND: display
SOURCE: source/arxiv_version.tex#eq:Rk@L933-L933
DISPOSITION: NODE eq:Rk
REASON: display
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: eq:sigma-rate
KIND: display
SOURCE: source/arxiv_version.tex#eq:sigma-rate@L1030-L1030
DISPOSITION: NODE thm:hrt-volume
REASON: hypothesis display (rate assumption) of Theorem 4.7
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: eq:dist-sum
KIND: display
SOURCE: source/arxiv_version.tex#eq:dist-sum@L1112-L1112
DISPOSITION: NODE cor:quant.dist-sum
REASON: conclusion display
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: eq:stft-shift
KIND: display
SOURCE: source/arxiv_version.tex#eq:stft-shift@L1224-L1224
DISPOSITION: NODE eq:stft-shift
REASON: reused display (L1229, L1238; PR-20 (3)); derived from the L364 computation (L1222)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-2

ITEM: eq:residual-dist
KIND: display
SOURCE: source/arxiv_version.tex#eq:residual-dist@L1310-L1310
DISPOSITION: NODE eq:first-order
REASON: expansion leading to (eq:first-order); not frozen (S-4)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-2

ITEM: eq:first-order
KIND: display
SOURCE: source/arxiv_version.tex#eq:first-order@L1345-L1345
DISPOSITION: NODE eq:first-order
REASON: display
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-2

ITEM: eq:sandwich
KIND: display
SOURCE: source/arxiv_version.tex#eq:sandwich@L1366-L1366
DISPOSITION: NODE prop:ellipsoid#source
REASON: inside the source route of Proposition 5.3
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-2

ITEM: cite:HRT96
KIND: citation
SOURCE: external:HRT96#cited
DISPOSITION: NODE ext:hrt96
REASON: linear independence of Gaussian Gabor systems, used by Proposition 5.5 (fact at L876, used without citation at L1397); the uses at L91, L93, L99, L101 (introduction) and L713, L715 (other [HRT96] results in the unused growth discussion) are used by no in-scope proof
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: final-check-4

ITEM: cite:Li99
KIND: citation
SOURCE: external:Li99#cited
DISPOSITION: EXCLUDED
REASON: cited only in the remarks, motivation or Section 6 (lines 99, 101, 1410); no in-scope proof uses it
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: cite:Ba08
KIND: citation
SOURCE: external:Ba08#cited
DISPOSITION: EXCLUDED
REASON: cited only in the introduction (lines 99); no in-scope proof uses it
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: cite:BS13
KIND: citation
SOURCE: external:BS13#cited
DISPOSITION: EXCLUDED
REASON: cited only in the introduction (lines 99); no in-scope proof uses it
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: cite:DZ12
KIND: citation
SOURCE: external:DZ12#cited
DISPOSITION: EXCLUDED
REASON: cited only in the introduction (lines 99); no in-scope proof uses it
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: cite:Liu19
KIND: citation
SOURCE: external:Liu19#cited
DISPOSITION: EXCLUDED
REASON: cited only in the introduction (lines 99); no in-scope proof uses it
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: cite:Ou26d
KIND: citation
SOURCE: external:Ou26d#cited
DISPOSITION: EXCLUDED
REASON: cited only in the introduction (lines 99); no in-scope proof uses it
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: cite:He06
KIND: citation
SOURCE: external:He06#cited
DISPOSITION: EXCLUDED
REASON: cited only in the introduction (lines 99); no in-scope proof uses it
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: cite:HS15
KIND: citation
SOURCE: external:HS15#cited
DISPOSITION: EXCLUDED
REASON: cited only in the introduction (lines 99); no in-scope proof uses it
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: cite:FPVV26
KIND: citation
SOURCE: external:FPVV26#cited
DISPOSITION: EXCLUDED
REASON: cited only in the remarks, motivation or Section 6 (lines 99, 117, 234, 236, 619, 1177, 1408, 1421, 1433, 1498, 1512); no in-scope proof uses it
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: cite:Ou26a
KIND: citation
SOURCE: external:Ou26a#cited
DISPOSITION: EXCLUDED
REASON: cited only in the remarks, motivation or Section 6 (lines 99, 117, 234, 236, 619, 715, 1177, 1408, 1463, 1498, 1512); no in-scope proof uses it
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: cite:WDDSY26
KIND: citation
SOURCE: external:WDDSY26#cited
DISPOSITION: EXCLUDED
REASON: cited only in the remarks, motivation or Section 6 (lines 99, 117, 715); no in-scope proof uses it
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: cite:JM26
KIND: citation
SOURCE: external:JM26#cited
DISPOSITION: EXCLUDED
REASON: cited only in the introduction (lines 99); no in-scope proof uses it
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: cite:Ou26b
KIND: citation
SOURCE: external:Ou26b#cited
DISPOSITION: EXCLUDED
REASON: cited only in the introduction (lines 99); no in-scope proof uses it
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: cite:BS16
KIND: citation
SOURCE: external:BS16#cited
DISPOSITION: EXCLUDED
REASON: cited only in the introduction (lines 101); no in-scope proof uses it
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: cite:DemZub13
KIND: citation
SOURCE: external:DemZub13#cited
DISPOSITION: EXCLUDED
REASON: cited only in the introduction (lines 101); no in-scope proof uses it
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: cite:EnvV25
KIND: citation
SOURCE: external:EnvV25#cited
DISPOSITION: EXCLUDED
REASON: cited only in the introduction (lines 101); no in-scope proof uses it
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: cite:Kre17
KIND: citation
SOURCE: external:Kre17#cited
DISPOSITION: EXCLUDED
REASON: cited only in the introduction (lines 101); no in-scope proof uses it
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: cite:LiPuRo17
KIND: citation
SOURCE: external:LiPuRo17#cited
DISPOSITION: EXCLUDED
REASON: cited only in the introduction (lines 101); no in-scope proof uses it
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: cite:Ou23
KIND: citation
SOURCE: external:Ou23#cited
DISPOSITION: EXCLUDED
REASON: cited only in the introduction (lines 101); no in-scope proof uses it
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: cite:Ou26c
KIND: citation
SOURCE: external:Ou26c#cited
DISPOSITION: EXCLUDED
REASON: cited only in the introduction (lines 101); no in-scope proof uses it
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: cite:Ok19
KIND: citation
SOURCE: external:Ok19#cited
DISPOSITION: EXCLUDED
REASON: cited only in the introduction (lines 120); no in-scope proof uses it
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: cite:GO26
KIND: citation
SOURCE: external:GO26#cited
DISPOSITION: EXCLUDED
REASON: cited only in the remarks, motivation or Section 6 (lines 120, 122, 822); no in-scope proof uses it
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: cite:Mishra2025LinearIO
KIND: citation
SOURCE: external:Mishra2025LinearIO#cited
DISPOSITION: EXCLUDED
REASON: cited only in the remarks, motivation or Section 6 (lines 158, 386); no in-scope proof uses it
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: cite:DePalma2017TheWE
KIND: citation
SOURCE: external:DePalma2017TheWE#cited
DISPOSITION: EXCLUDED
REASON: cited only in the introduction (lines 198); no in-scope proof uses it
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: cite:Abreu2026TheII
KIND: citation
SOURCE: external:Abreu2026TheII#cited
DISPOSITION: EXCLUDED
REASON: cited only in the introduction (lines 198); no in-scope proof uses it
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: cite:Gr01
KIND: citation
SOURCE: external:Gr01#cited
DISPOSITION: NODE lem:chi.1, lem:chi.2, lem:chi.3, lem:chi.4, ext:moyal, eq:hermite-coef, eq:fock-orth, ext:stft-c0
REASON: Lemma 2.1 (L292), Moyal's identity (L311, L1215), Hermite/Bargmann facts (L899); strong continuity (L604) is uncited
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: confirm-review-3

ITEM: cite:BAKO20
KIND: citation
SOURCE: external:BAKO20#cited
DISPOSITION: NODE lem:chi.1, lem:chi.2, lem:chi.3, lem:chi.4, ext:stft-c0
REASON: co-cited with [Gr01, Ch.3] for all of Lemma 2.1 (L292)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: confirm-review-3

ITEM: cite:Fan49
KIND: citation
SOURCE: external:Fan49#cited
DISPOSITION: NODE ext:kyfan
REASON: Ky Fan maximum principle in the proof of Lemma 2.2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: cite:BDGY20
KIND: citation
SOURCE: external:BDGY20#cited
DISPOSITION: EXCLUDED
REASON: cited only in the remarks, motivation or Section 6 (lines 511, 1512); no in-scope proof uses it
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: cite:LL21
KIND: citation
SOURCE: external:LL21#cited
DISPOSITION: EXCLUDED
REASON: cited only in the remarks, motivation or Section 6 (lines 511, 1512); no in-scope proof uses it
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: cite:KN20
KIND: citation
SOURCE: external:KN20#cited
DISPOSITION: EXCLUDED
REASON: cited only in the remarks, motivation or Section 6 (lines 511, 1512); no in-scope proof uses it
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: cite:FornasieroTerzo2025
KIND: citation
SOURCE: external:FornasieroTerzo2025#cited
DISPOSITION: NODE ext:reciprocal-exppoly
REASON: used in the proof of Theorem 3.5 (l.581)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: cite:Gr15
KIND: citation
SOURCE: external:Gr15#cited
DISPOSITION: EXCLUDED
REASON: cited only in the remarks, motivation or Section 6 (lines 876); no in-scope proof uses it
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: cite:Fo89
KIND: citation
SOURCE: external:Fo89#cited
DISPOSITION: NODE eq:hermite-coef, eq:fock-orth
REASON: Bargmann-Fock facts in Section 4.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: cite:Ver18
KIND: citation
SOURCE: external:Ver18#cited
DISPOSITION: EXCLUDED
REASON: cited only in the remarks, motivation or Section 6 (lines 1168); no in-scope proof uses it
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: cite:Loj63
KIND: citation
SOURCE: external:Loj63#cited
DISPOSITION: NODE ext:lojasiewicz
REASON: Lojasiewicz gradient inequality (l.1234)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-2

ITEM: cite:Loj84
KIND: citation
SOURCE: external:Loj84#cited
DISPOSITION: NODE ext:lojasiewicz
REASON: Lojasiewicz gradient inequality (l.1234)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-2

ITEM: cite:Kur98
KIND: citation
SOURCE: external:Kur98#cited
DISPOSITION: NODE ext:lojasiewicz
REASON: Lojasiewicz gradient inequality (l.1234)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-2

ITEM: heading#introduction
KIND: heading
SOURCE: source/arxiv_version.tex#heading-introduction@L68-L68
DISPOSITION: EXCLUDED
REASON: section heading; its results are inventoried separately
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: heading#background-and-motivations
KIND: heading
SOURCE: source/arxiv_version.tex#heading-background-and-motivations@L69-L69
DISPOSITION: EXCLUDED
REASON: section heading; its results are inventoried separately
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: heading#contributions-and-outline
KIND: heading
SOURCE: source/arxiv_version.tex#heading-contributions-and-outline@L144-L144
DISPOSITION: EXCLUDED
REASON: section heading; its results are inventoried separately
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: heading#notation
KIND: heading
SOURCE: source/arxiv_version.tex#heading-notation@L242-L242
DISPOSITION: EXCLUDED
REASON: section heading; its results are inventoried separately
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: sec1.3#fourier
KIND: definition
SOURCE: source/arxiv_version.tex#heading-notation@L253-L256
DISPOSITION: NODE thm:gram-projections#dual
REASON: Fourier convention, used for hat psi_i (L456-L457)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-review-A
REVIEWER: global-review-1

ITEM: sec1.3#Pz
KIND: definition
SOURCE: source/arxiv_version.tex#heading-notation@L251-L251
DISPOSITION: NODE prop:indep
REASON: P_z = projection onto pi(z)f, used in the statement of Proposition 3.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-review-A
REVIEWER: global-review-1

ITEM: sec1.3#separation
KIND: definition
SOURCE: source/arxiv_version.tex#heading-notation@L244-L247
DISPOSITION: NODE thm:gram-projections
REASON: delta-separation and closed balls (R9, D-9), used in the statement of Theorem 3.3
COVERAGE_STATUS: REVIEWED
EXTRACTOR: slice-review-A
REVIEWER: global-review-1

ITEM: heading#preliminaries
KIND: heading
SOURCE: source/arxiv_version.tex#heading-preliminaries@L258-L258
DISPOSITION: EXCLUDED
REASON: section heading; its results are inventoried separately
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: heading#time-frequency-shifts-and-weyl-shifts
KIND: heading
SOURCE: source/arxiv_version.tex#heading-time-frequency-shifts-and-weyl-shifts@L260-L260
DISPOSITION: EXCLUDED
REASON: section heading; its results are inventoried separately
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: heading#fourier-wigner-transform
KIND: heading
SOURCE: source/arxiv_version.tex#heading-fourier-wigner-transform@L306-L306
DISPOSITION: EXCLUDED
REASON: section heading; its results are inventoried separately
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: heading#gram-matrices-and-distance-estimates
KIND: heading
SOURCE: source/arxiv_version.tex#heading-gram-matrices-and-distance-estimates@L322-L322
DISPOSITION: EXCLUDED
REASON: section heading; its results are inventoried separately
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: heading#counting-hrt-exceptional-sets
KIND: heading
SOURCE: source/arxiv_version.tex#heading-counting-hrt-exceptional-sets@L345-L345
DISPOSITION: EXCLUDED
REASON: section heading; its results are inventoried separately
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: heading#uniform-stability
KIND: heading
SOURCE: source/arxiv_version.tex#heading-uniform-stability@L811-L811
DISPOSITION: EXCLUDED
REASON: section heading; its results are inventoried separately
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: heading#eigenvalue-and-volume-estimates-for-gaussian-windows
KIND: heading
SOURCE: source/arxiv_version.tex#heading-eigenvalue-and-volume-estimates-for-gaussian-windows@L871-L871
DISPOSITION: EXCLUDED
REASON: section heading; its results are inventoried separately
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: heading#a-linear-independence-criterion-based-on-the-effective-exceptional-set
KIND: heading
SOURCE: source/arxiv_version.tex#heading-a-linear-independence-criterion-based-on-the-effective-exceptional-set@L972-L972
DISPOSITION: EXCLUDED
REASON: section heading; its results are inventoried separately
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: heading#quantitative-stability-and-volume-estimates-for-general-windows
KIND: heading
SOURCE: source/arxiv_version.tex#heading-quantitative-stability-and-volume-estimates-for-general-windows@L1107-L1107
DISPOSITION: EXCLUDED
REASON: section heading; its results are inventoried separately
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-1

ITEM: heading#local-geometry-of-effective-exceptional-sets
KIND: heading
SOURCE: source/arxiv_version.tex#heading-local-geometry-of-effective-exceptional-sets@L1176-L1176
DISPOSITION: EXCLUDED
REASON: section heading; L1177 is an overview paragraph used by no proof; L1179-L1183 is item sec5#standing and the standing facts L1184-L1198 are item sec5#Eeps-limit
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: final-check-4

ITEM: sec5#standing
KIND: definition
SOURCE: source/arxiv_version.tex#sec:locgeo@L1179-L1183
DISPOSITION: NODE thm:global, prop:gauss-hausdorff, prop:ellipsoid, cor:total-volume, eq:first-order, sec5#Eeps-limit
REASON: Section 5 standing hypotheses d >= 1, norm(f) = 1, m >= 2, dim V = m and the definitions of E and E_eps; each Section 5 statement carries those it relies on (D-26): not norm(f) = 1 in Prop 5.2, not m >= 2 in Prop 5.5 (R17, D-16) or in the steps eq:first-order and sec5#Eeps-limit; E finite by Corollary 3.7 (L1183) is the thm:count edge of cor:total-volume at L1387
COVERAGE_STATUS: REVIEWED
EXTRACTOR: confirm-review-3
REVIEWER: final-check-4

ITEM: heading#hausdorff-convergence
KIND: heading
SOURCE: source/arxiv_version.tex#heading-hausdorff-convergence@L1197-L1197
DISPOSITION: EXCLUDED
REASON: subsection heading; the claim d_H(E,E_eps) -> 0 (L1198) is item sec5#Eeps-limit
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-2

ITEM: heading#local-shape-at-a-nondegenerate-point
KIND: heading
SOURCE: source/arxiv_version.tex#heading-local-shape-at-a-nondegenerate-point@L1308-L1308
DISPOSITION: EXCLUDED
REASON: subsection heading; L1313-L1341 is item sec5.2#rho-expansion, L1348-L1354 is item sec5.2#M-ident, displays are itemized
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-2

ITEM: heading#numerical-experiments
KIND: heading
SOURCE: source/arxiv_version.tex#heading-numerical-experiments@L1407-L1407
DISPOSITION: EXCLUDED
REASON: section heading; Section 6 is outside the graph scope (Sections 2-5). The prose at L1408-L1410 and L1471 (numerical observations; the rigorous L1410 claims rest on [Li99] and the cited relations of [FPVV26, Ou26a]) is used by no in-scope proof; the examples are items ex:fpvv and ex:oussa
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: confirm-review-3

ITEM: heading#comparison-with-proposition-prop-localization
KIND: heading
SOURCE: source/arxiv_version.tex#heading-comparison-with-proposition-prop-localization@L1481-L1481
DISPOSITION: EXCLUDED
REASON: subsection heading; numerical comparison, and the tail bound for abs(V_f f) at L1486-L1490 serves only the computations; no in-scope proof uses them
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-2

ITEM: heading#details-of-the-computations
KIND: heading
SOURCE: source/arxiv_version.tex#heading-details-of-the-computations@L1497-L1497
DISPOSITION: EXCLUDED
REASON: subsection heading; L1498-L1506 describe the numerical method only and are used by no in-scope proof
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: confirm-review-3

ITEM: heading#ai-disclosure
KIND: heading
SOURCE: source/arxiv_version.tex#heading-ai-disclosure@L1508-L1508
DISPOSITION: EXCLUDED
REASON: section heading; its results are inventoried separately
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-2

ITEM: heading#acknowledgement
KIND: heading
SOURCE: source/arxiv_version.tex#heading-acknowledgement@L1515-L1515
DISPOSITION: EXCLUDED
REASON: section heading; its results are inventoried separately
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: global-review-2
