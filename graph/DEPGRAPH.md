# Proof dependency database — HRTLean Phases 1–4 (Sections 2–5)

GRAPH_VERSION: 4
ROOTS: prop:indep, thm:count, cor:ae, cor:rank, prop:superadd, lem:kyfan, thm:gram-projections, prop:localization, prop:hrt-equiv, thm:hrt-volume, prop:counting-covering, cor:quant.dist-sum, cor:quant.in-particular, cor:measure, prop:gauss-eig.lower, prop:gauss-eig.order, cor:gauss-measure.bound, cor:gauss-measure.sharp, prop:gauss-nondeg, sec4.1#gauss-norm, thm:global, thm:global#loj, prop:gauss-hausdorff, prop:gauss-hausdorff#loj, prop:gauss-hausdorff#sharp, prop:ellipsoid, cor:total-volume, sec5.2#gauss-shift-order, sec5.2#hermite-M0, sec1#H1-weak, sec5.2#Vm-dim
CORPUS: source/arxiv_version.tex sha256:365cb4a30e5d1f7148eb60503bce438b2a5b906d9ad3297bbef05c856be2dc18
CONVENTIONS: inner product linear in the first slot (source L249; Lean `inner` is conjugate-linear in the first slot); Euclidean norm on R^{2d} (R1); d >= 1 (R2); # = encard (R3); dim = finrank (R4); N_{d,f} in ENat (R6); Gram eigenvalues 0-indexed, nonincreasing (R7); R_f in ENNReal, sigma_f in EReal (R8); closed balls, delta-separated means dist >= delta (R9); explicit beta (R10)
STANDING_ASSUMPTIONS: -
EXTERNAL_POLICY: cited results are EXTERNAL nodes; each must be proved in Lean (no axioms) before any dependent node is credited
FROZEN_ANCHORS: prop:indep, thm:count, cor:ae, cor:rank, prop:superadd, lem:kyfan, thm:gram-projections, prop:localization, prop:hrt-equiv, thm:hrt-volume, prop:counting-covering, cor:quant.dist-sum, cor:quant.in-particular, cor:measure, sec2.3#gram-eig, sec4#Rf, prop:gauss-eig.lower, prop:gauss-eig.order, cor:gauss-measure.bound, cor:gauss-measure.sharp, prop:gauss-nondeg, sec4.1#gauss-norm, thm:global, thm:global#loj, prop:gauss-hausdorff, prop:gauss-hausdorff#loj, prop:gauss-hausdorff#sharp, prop:ellipsoid, cor:total-volume, sec5.2#gauss-shift-order, sec5.2#hermite-M0, sec1#H1-weak, sec5.2#Vm-dim
FROZEN_MANIFEST: manifest/frozen-anchors.json | sha256:48bdbefe17d3e93807c57fd3a85ad9a8ee2d211ebed2d8dcb7ac9ba60d52735f
WRITER: orchestrator-session-01R5qLAp
GLOBAL_REVIEWER: -
GLOBAL_REVIEW_REF: -

The dependency direction is `NODE -> prerequisite`. `DEPS` is conjunctive.
Lean fields are planning metadata only.

## Nodes

NODE: sec2.1#weyl
KIND: display
TITLE: Composition law of time-frequency shifts
STATEMENT_SOURCE: source/arxiv_version.tex#sec2.1-weyl@L262-L282
PROOF_SOURCE: source/arxiv_version.tex#sec2.1-weyl@L262-L282
CONTRACT_ID: src.sec2.1#weyl
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: z, w in R^{2d}
SOURCE_CONCLUSION: pi(w)pi(z) = e^{2 pi i (a.b' - a'.b)} pi(z)pi(w); rho(z)rho(w) = e^{-pi i omega(z,w)} rho(z+w)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PARTIAL
LEAN_REF: HRT.tfShift_comm, HRT.tfShift_tfShift
LEAN_NOTE: commutation law and the pi composition law pi(w)pi(z) = e^{-2 pi i <b_z, a_w>} pi(w+z) proved (Infra/TFShift, Infra/StftDecay); the rho(z) relation is not formalized
NOTE: Displayed identities stated without proof ("satisfies the relation"); a direct computation from the definition of pi.

NODE: eq:modulus
KIND: display
TITLE: |<pi(z)f, pi(w)f>| = |V_f f(w - z)|
STATEMENT_SOURCE: source/arxiv_version.tex#eq:modulus@L288-L291
PROOF_SOURCE: source/arxiv_version.tex#eq:modulus@L288-L291
CONTRACT_ID: src.eq:modulus
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: f in L^2
SOURCE_QUANTIFIERS: for all z, w
SOURCE_CONCLUSION: |<pi(z)f,pi(w)f>| = |V_ff(w-z)|
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec2.1#weyl
ROUTES: -
ROUTE_FOR: -
EDGE: sec2.1#weyl | source/arxiv_version.tex#eq:modulus@L288-L291 | composition law moves pi(z) across the inner product up to a unimodular phase
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRT.norm_inner_tfShift_tfShift_eq
LEAN_NOTE: stated as |<pi(z1)f, pi(z2)f>| = |<f, pi(z2 - z1)f>| = |V_ff(z2 - z1)| (Lean inner product convention; same modulus), from the composition law HRT.inner_tfShift_tfShift_eq_shift at w = 0
NOTE: -

NODE: ext:strong-continuity
KIND: external
TITLE: Strong continuity of z -> pi(z)f in L^2
STATEMENT_SOURCE: external:Gr01#ch3
PROOF_SOURCE: external:Gr01#ch3
CONTRACT_ID: src.ext:strong-continuity
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: f in L^2
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: z -> pi(z)f is continuous R^{2d} -> L^2
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRT.continuous_tfShift_apply
LEAN_NOTE: proved in Infra/TFShift via Mathlib's continuous DomAddAct action on Lp (translation) and dominated convergence (modulation); no axioms
NOTE: Used at cor:ae (L604) and implicitly for continuity in lem:chi(4). Standard; must be proved in Lean (Mathlib gap).

NODE: lem:chi.1
KIND: claim
TITLE: V_f f(0) = 1
STATEMENT_SOURCE: source/arxiv_version.tex#lem:chi@L294-L302
PROOF_SOURCE: external:Gr01#ch3
CONTRACT_ID: src.lem:chi.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: ||f|| = 1
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: V_ff(0) = 1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRT.stft_self_zero
LEAN_NOTE: general form V_f f(0) = ||f||^2; equals 1 under ||f|| = 1
NOTE: Cited to [Gr01, Ch.3]; immediate from pi(0) = id and ||f|| = 1.

NODE: lem:chi.4
KIND: claim
TITLE: V_g f in C_0(R^{2d})
STATEMENT_SOURCE: source/arxiv_version.tex#lem:chi@L294-L302
PROOF_SOURCE: external:Gr01#ch3
CONTRACT_ID: src.lem:chi.4
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: f, g in L^2
SOURCE_QUANTIFIERS: for all f, g
SOURCE_CONCLUSION: V_gf continuous and vanishing at infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:strong-continuity
ROUTES: -
ROUTE_FOR: -
EDGE: ext:strong-continuity | source/arxiv_version.tex#lem:chi@L300-L300 | continuity part
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRT.continuous_stft, HRT.tendsto_stft_cocompact
LEAN_NOTE: route PR-5 (docs/DEVIATIONS.md): vanishing at infinity by a half-period trick, w = (2||z||^2)^{-1} J z gives sigma(z,w) = 1/2, so 2|V_gf(z)| <= ||g - pi(w)g|| ||f|| + ||g|| ||f - pi(w)f|| -> 0 by strong continuity; no density argument
NOTE: Cited to [Gr01, Ch.3]/[BAKO20, Ch.1]. Lean route PR-5 (half-period trick); no density argument needed.

NODE: lem:chi.2
KIND: claim
TITLE: |V_f f(w)| <= 1 with equality iff w = 0
STATEMENT_SOURCE: source/arxiv_version.tex#lem:chi@L294-L303
PROOF_SOURCE: source/arxiv_version.tex#lem:chi-proof@L303-L303
CONTRACT_ID: src.lem:chi.2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: ||f|| = 1
SOURCE_QUANTIFIERS: for all w
SOURCE_CONCLUSION: |V_ff(w)| <= 1, and |V_ff(w)| = 1 iff w = 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec2.1#weyl, lem:chi.4
ROUTES: -
ROUTE_FOR: -
EDGE: sec2.1#weyl | source/arxiv_version.tex#lem:chi-proof@L303-L303 | pi(nw) is a unimodular multiple of pi(w)^n
EDGE: lem:chi.4 | source/arxiv_version.tex#lem:chi-proof@L303-L303 | abs V_ff(nw)abs  = 1 for all n contradicts vanishing at infinity
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRT.norm_inner_tfShift_le, HRT.eq_zero_of_norm_inner_tfShift_eq, HRT.stft_self_zero
LEAN_NOTE: stated for S(w) = <f, pi(w)f> = conj V_ff(w) (same modulus) without normalizing f: |S(w)| <= ||f||^2, equality forces w = 0 for f != 0; the converse is stft_self_zero. Same idea as the source: pi(w)f = r f gives |S(nw)| = ||f||^2 for all n, contradicting lem:chi.4
NOTE: -

NODE: prop:indep#trace
KIND: step
TITLE: tr(P_z pi(w)) = e^{2 pi i omega(z,w)} conj V_ff(w)
STATEMENT_SOURCE: source/arxiv_version.tex#prop:indep-proof@L362-L365
PROOF_SOURCE: source/arxiv_version.tex#prop:indep-proof@L362-L365
CONTRACT_ID: src.prop:indep#trace
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: ||f|| = 1
SOURCE_QUANTIFIERS: for all z, w
SOURCE_CONCLUSION: tr(P_z pi(w)) = e^{2 pi i omega(z,w)} conj(V_ff(w))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec2.1#weyl
ROUTES: -
ROUTE_FOR: -
EDGE: sec2.1#weyl | source/arxiv_version.tex#prop:indep-proof@L364-L364 | pi(z)^* pi(w) pi(z) = e^{2 pi i omega(z,w)} pi(w)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRT.Provider.sum_mul_inner_apply_eq_zero, HRT.inner_tfShift_tfShift_tfShift
LEAN_NOTE: route PR-2 (docs/DEVIATIONS.md): LinearMap.trace on span{v_i, pi(w) v_i}; Lean has no trace on L^2, the per-z trace formula exists only as the inner-product identity
NOTE: Lean route: LinearMap.trace on the finite-dimensional span of the pi(z_i)f and pi(w)pi(z_i)f (PR-2); same value on these rank-one operators. thm:count#pq reuses this node and must use the same route or a new one.

NODE: prop:indep#expsum
KIND: step
TITLE: Exponential sums with distinct frequencies vanishing near 0 have zero coefficients
STATEMENT_SOURCE: source/arxiv_version.tex#prop:indep-proof@L370-L382
PROOF_SOURCE: source/arxiv_version.tex#prop:indep-proof@L370-L382
CONTRACT_ID: src.prop:indep#expsum
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: alpha_i distinct reals
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: sum c_i e^{2 pi i t alpha_i} = 0 for small t implies c = 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: REPLACED_BY_ROUTE
LEAN_REF: HRT.Provider.coeffs_eq_zero_of_sum_sympChar
LEAN_NOTE: the Lean lemma is the multi-dimensional statement (sigma(z_i, w), z injective), not this node's one-dimensional conclusion; credited to prop:indep through route PR-1 only
NOTE: Source route: derivatives at 0 and an invertible Vandermonde matrix. Lean route PR-1 (docs/DEVIATIONS.md): identity theorem for real-analytic functions on the connected phase space, then Dedekind independence of the distinct characters w -> e^{2 pi i sigma(z_i,w)}.

NODE: prop:indep
KIND: proposition
TITLE: Rank-one projections onto distinct shifts are linearly independent
STATEMENT_SOURCE: source/arxiv_version.tex#prop:indep@L349-L351
PROOF_SOURCE: source/arxiv_version.tex#prop:indep-proof@L353-L383
CONTRACT_ID: paper.prop:indep
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: ||f|| = 1; z_1..z_N distinct
SOURCE_QUANTIFIERS: f, N, z
SOURCE_CONCLUSION: P_{z_1}, ..., P_{z_N} linearly independent
CONSTANT_SCOPE: none
FROZEN_FILE: HRTLean/Frozen/Prop31.lean
FROZEN_DECL: HRT.projTF_linearIndependent
FROZEN_ANCHOR_ID: projTF_linearIndependent_v1
FROZEN_ABI_SHA256: 57e7d18da023b849c4bd7e7f1f267ae09e916d0ca5383bc6d80233a4017bd480
DEPS: prop:indep#trace, prop:indep#expsum, lem:chi.1, lem:chi.4
ROUTES: -
ROUTE_FOR: -
EDGE: prop:indep#trace | source/arxiv_version.tex#prop:indep-proof@L364-L368 | apply the trace functional against pi(w)
EDGE: prop:indep#expsum | source/arxiv_version.tex#prop:indep-proof@L370-L382 | conclude c = 0
EDGE: lem:chi.1 | source/arxiv_version.tex#prop:indep-proof@L370-L370 | V_ff(0) = 1
EDGE: lem:chi.4 | source/arxiv_version.tex#prop:indep-proof@L370-L370 | V_ff continuous, so nonzero near 0
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED
LEAN_REF: HRT.projTF_linearIndependent
LEAN_NOTE: sealed 2026-12-19 (by exact HRT.Provider.projTF_linearIndependent hd f hf z hz); independent seal audit PASS, docs/audits/2026-12-19-prop31-seal-audit.md
NOTE: -

NODE: thm:count#le-msq
KIND: step
TITLE: #E(f,V) <= m^2 via End(V)
STATEMENT_SOURCE: source/arxiv_version.tex#thm:count-proof@L527-L527
PROOF_SOURCE: source/arxiv_version.tex#thm:count-proof@L527-L527
CONTRACT_ID: src.thm:count#le-msq
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: ||f|| = 1; dim V = m
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: #E(f,V) <= m^2
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:indep
ROUTES: -
ROUTE_FOR: -
EDGE: prop:indep | source/arxiv_version.tex#thm:count-proof@L527-L527 | P_z for z in E are independent elements of End(V), dim m^2
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRT.Provider.projTF_linearIndependent_subtype, HRT.Provider.exceptionalSet_encard_le
LEAN_NOTE: inline steps hli and hcard_le of HRT.Provider.exceptionalSet_encard_le: the restrictions x -> <pi(z)f, x> pi(z)f in End(V) are independent (from the sealed frozen export HRT.projTF_linearIndependent), so E is finite with #E <= m^2
NOTE: -

NODE: thm:count#translate
KIND: step
TITLE: E(f, pi(z)V) = z + E(f,V)
STATEMENT_SOURCE: source/arxiv_version.tex#thm:count-proof@L529-L533
PROOF_SOURCE: source/arxiv_version.tex#thm:count-proof@L529-L533
CONTRACT_ID: src.thm:count#translate
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: for all z
SOURCE_CONCLUSION: E(f,pi(z)V) = z + E(f,V)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec2.1#weyl
ROUTES: -
ROUTE_FOR: -
EDGE: sec2.1#weyl | source/arxiv_version.tex#thm:count-proof@L530-L530 | pi(z)pi(w) is a unimodular multiple of pi(z+w)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: REPLACED_BY_ROUTE
LEAN_REF: -
LEAN_NOTE: not used by thm:count: route PR-3 works with arbitrary distinct z0, z1 in E; prop:superadd uses only the inclusion z + E(f,V2) contained in E(f, V1 + pi(z)V2), proved inline in HRT.Provider.exists_glue
NOTE: -

NODE: thm:count#pq
KIND: step
TITLE: V_ff(w+z') = p(w)V_ff(w) and V_ff(w-z') = q(w)V_ff(w)
STATEMENT_SOURCE: source/arxiv_version.tex#thm:count-proof@L537-L572
PROOF_SOURCE: source/arxiv_version.tex#thm:count-proof@L537-L572
CONTRACT_ID: src.thm:count#pq
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: #E = m^2; 0 in E; z' in E \ {0}
SOURCE_QUANTIFIERS: for all w
SOURCE_CONCLUSION: relations (eq:pq) with exponential polynomials p, q
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:count#le-msq, prop:indep, prop:indep#trace, sec2.1#weyl
ROUTES: -
ROUTE_FOR: -
EDGE: thm:count#le-msq | source/arxiv_version.tex#thm:count-proof@L535-L535 | P_z, z in E, is a basis of End(V)
EDGE: prop:indep | source/arxiv_version.tex#thm:count-proof@L535-L535 | independence gives the basis
EDGE: prop:indep#trace | source/arxiv_version.tex#thm:count-proof@L552-L552 | trace formula
EDGE: sec2.1#weyl | source/arxiv_version.tex#thm:count-proof@L548-L549 | traces of R pi(w) and R^* pi(w)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRT.Provider.sum_mul_inner_apply_eq, HRT.inner_tfShift_tfShift_eq_shift, HRT.Provider.false_of_card_eq_finrank
LEAN_NOTE: route PR-3: inline step hrel of HRT.Provider.false_of_card_eq_finrank; S(w + (z1 - z0)) = p(w) S(w) for S(w) = <f, pi(w)f>, both relations from the same rank-one expansion with independent coefficients (R^* not used), trace step on a finite span as in PR-2
NOTE: -

NODE: thm:count#analytic
KIND: step
TITLE: p(w)q(w+z') = 1 for all w
STATEMENT_SOURCE: source/arxiv_version.tex#thm:count-proof@L573-L581
PROOF_SOURCE: source/arxiv_version.tex#thm:count-proof@L573-L581
CONTRACT_ID: src.thm:count#analytic
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: relations (eq:pq)
SOURCE_QUANTIFIERS: for all w
SOURCE_CONCLUSION: p(w) q(w+z') = 1 on R^{2d}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:count#pq, lem:chi.1, lem:chi.4
ROUTES: -
ROUTE_FOR: -
EDGE: thm:count#pq | source/arxiv_version.tex#thm:count-proof@L575-L575 | combine the two relations
EDGE: lem:chi.1 | source/arxiv_version.tex#thm:count-proof@L577-L577 | V_ff(0) = 1
EDGE: lem:chi.4 | source/arxiv_version.tex#thm:count-proof@L577-L577 | continuity: nonzero near 0, then real-analytic continuation
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRT.eq_zero_of_evalExp_eventually_zero, HRT.exists_evalExp_add
LEAN_NOTE: q'p = 1 in the group algebra AddMonoidAlgebra C (Phase d ->L[R] R), from q'(w)p(w) = 1 near 0 by the identity theorem and Dedekind independence of characters (as PR-1)
NOTE: -

NODE: ext:reciprocal-exppoly
KIND: external
TITLE: Reciprocal exponential polynomials are monomials
STATEMENT_SOURCE: external:FornasieroTerzo2025#p302
PROOF_SOURCE: source/arxiv_version.tex#thm:count-proof@L581-L581
CONTRACT_ID: src.ext:reciprocal-exppoly
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: p, q finite exponential polynomials with real frequencies; p q = 1
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: p and q each have a single term
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRT.exists_single_of_mul_eq_one
LEAN_NOTE: route PR-4: proved in Lean, not assumed; units of the group algebra of a torsion-free abelian group (a Q-vector space) are single terms, via Mathlib TwoUniqueSums; replaces the source extreme-frequency argument
NOTE: The source gives a self-contained extreme-frequency argument at L581; it will be proved in Lean, not assumed.

NODE: thm:count
KIND: theorem
TITLE: Theorem A: #E(f,V) <= m^2 - 1
STATEMENT_SOURCE: source/arxiv_version.tex#thm:count@L514-L523
PROOF_SOURCE: source/arxiv_version.tex#thm:count-proof@L525-L590
CONTRACT_ID: paper.thm:count
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d >= 1; f != 0; dim V = m >= 2
SOURCE_QUANTIFIERS: d, f, V, m
SOURCE_CONCLUSION: #E(f,V) <= m^2 - 1 (in particular finite)
CONSTANT_SCOPE: none
FROZEN_FILE: HRTLean/Frozen/Thm35.lean
FROZEN_DECL: HRT.exceptionalSet_encard_le
FROZEN_ANCHOR_ID: exceptionalSet_encard_le_v1
FROZEN_ABI_SHA256: 0fbed7987b1292f8531279fc12ad76f9fe95fab2f11a1c232dfd2e3bc0278508
DEPS: thm:count#le-msq, thm:count#translate, thm:count#pq, thm:count#analytic, ext:reciprocal-exppoly, lem:chi.2, lem:chi.4
ROUTES: -
ROUTE_FOR: -
EDGE: thm:count#le-msq | source/arxiv_version.tex#thm:count-proof@L527-L527 | first bound
EDGE: thm:count#translate | source/arxiv_version.tex#thm:count-proof@L529-L535 | reduce to 0 in E
EDGE: thm:count#pq | source/arxiv_version.tex#thm:count-proof@L560-L572 | relations
EDGE: thm:count#analytic | source/arxiv_version.tex#thm:count-proof@L578-L581 | p q(.+z') = 1 everywhere
EDGE: ext:reciprocal-exppoly | source/arxiv_version.tex#thm:count-proof@L581-L585 | p is a single exponential
EDGE: lem:chi.2 | source/arxiv_version.tex#thm:count-proof@L589-L589 | abs V_ff(kz')abs  = 1 forces contradiction
EDGE: lem:chi.4 | source/arxiv_version.tex#thm:count-proof@L589-L589 | vanishing at infinity
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED
LEAN_REF: HRT.exceptionalSet_encard_le
LEAN_NOTE: sealed 2026-12-19 (by exact HRT.Provider.exceptionalSet_encard_le hd f hf V hm hV); independent seal audit PASS, docs/audits/2026-12-19-thm35-seal-audit.md
NOTE: -

NODE: cor:ae
KIND: corollary
TITLE: D_N(f) is closed and null
STATEMENT_SOURCE: source/arxiv_version.tex#cor:ae@L595-L601
PROOF_SOURCE: source/arxiv_version.tex#cor:ae-proof@L603-L617
CONTRACT_ID: paper.cor:ae
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d >= 1; f != 0; N >= 1
SOURCE_QUANTIFIERS: d, f, N
SOURCE_CONCLUSION: D_N(f) closed, Lebesgue-null; a.e. N-tuple independent
CONSTANT_SCOPE: none
FROZEN_FILE: HRTLean/Frozen/Cor36.lean
FROZEN_DECL: HRT.dependentTuples_isClosed_measure_zero
FROZEN_ANCHOR_ID: dependentTuples_isClosed_measure_zero_v1
FROZEN_ABI_SHA256: cd319e2460ef96d7b238cce53c54c0fcee7498ff55446228692765f3de6961f3
DEPS: ext:strong-continuity, lem:chi.2, eq:modulus, thm:count
ROUTES: -
ROUTE_FOR: -
EDGE: ext:strong-continuity | source/arxiv_version.tex#cor:ae-proof@L604-L604 | Gram determinant continuous (Lean: openness of independent tuples, route PR-8)
EDGE: lem:chi.2 | source/arxiv_version.tex#cor:ae-proof@L610-L610 | N = 2 case: D_2 is the diagonal (Lean: covered by the general step, route PR-8)
EDGE: eq:modulus | source/arxiv_version.tex#cor:ae-proof@L610-L610 | abs <pi(z_1)f,pi(z_2)f>abs  = abs V_ff(z_2-z_1)abs (Lean: N = 2 covered by the general step, route PR-8)
EDGE: thm:count | source/arxiv_version.tex#cor:ae-proof@L612-L612 | fibres are finite; Tonelli
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED
LEAN_REF: HRT.dependentTuples_isClosed_measure_zero
LEAN_NOTE: sealed 2026-12-19 (by exact HRT.Provider.dependentTuples_isClosed_measure_zero hd f hf hN); route PR-8: closed because independent tuples form an open set (no Gram determinant); null by induction from N = 0 splitting off the first point, slices finite by HRT.Provider.finite_exceptionalSet (Theorem 3.5, or at most one point in dimension 1), Tonelli via Measure.prod_apply_symm; independent seal audit PASS, docs/audits/2026-12-19-cor36-phase1-seal-audit.md
NOTE: -

NODE: cor:rank
KIND: corollary
TITLE: dim span G(f,Lambda) >= ceil(sqrt(N+1))
STATEMENT_SOURCE: source/arxiv_version.tex#cor:rank@L633-L635
PROOF_SOURCE: source/arxiv_version.tex#cor:rank-proof@L637-L639
CONTRACT_ID: paper.cor:rank
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d >= 1; f != 0; #Lambda = N >= 2
SOURCE_QUANTIFIERS: d, f, Lambda
SOURCE_CONCLUSION: dim span G(f,Lambda) >= ceil(sqrt(N+1))
CONSTANT_SCOPE: none
FROZEN_FILE: HRTLean/Frozen/Cor38.lean
FROZEN_DECL: HRT.ceil_sqrt_le_finrank_gaborSpan
FROZEN_ANCHOR_ID: ceil_sqrt_le_finrank_gaborSpan_v1
FROZEN_ABI_SHA256: a80fd03c06d245a4d24b1f456a1f126c9344b854a87da4e34fdda429fccd9a72
DEPS: lem:chi.2, eq:modulus, thm:count
ROUTES: -
ROUTE_FOR: -
EDGE: lem:chi.2 | source/arxiv_version.tex#cor:rank-proof@L638-L638 | distinct shifts not proportional, so m >= 2
EDGE: eq:modulus | source/arxiv_version.tex#cor:rank-proof@L638-L638 | proportional shifts have abs V_ffabs  = 1
EDGE: thm:count | source/arxiv_version.tex#cor:rank-proof@L638-L638 | N <= m^2 - 1
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED
LEAN_REF: HRT.ceil_sqrt_le_finrank_gaborSpan
LEAN_NOTE: sealed 2026-12-19 (by exact HRT.Provider.ceil_sqrt_le_finrank_gaborSpan hd f hf Λ hΛ); m >= 2 from HRT.two_le_finrank_of_mem (Cauchy-Schwarz equality, eq:modulus, Lemma 2.1(2) equality case), N <= m^2 - 1 from the sealed frozen export HRT.exceptionalSet_encard_le; independent seal audit PASS, docs/audits/2026-12-19-cor38-prop39-seal-audit.md
NOTE: -

NODE: sec3#N1
KIND: claim
TITLE: N_{d,f}(1) = 1 and N_{d,f}(m) >= m
STATEMENT_SOURCE: source/arxiv_version.tex#sec3-counting-fn@L649-L649
PROOF_SOURCE: source/arxiv_version.tex#sec3-counting-fn@L649-L649
CONTRACT_ID: src.sec3#N1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: f != 0
SOURCE_QUANTIFIERS: m >= 1
SOURCE_CONCLUSION: N(1) = 1; N(m) >= m
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: cor:ae, lem:chi.2, eq:modulus
ROUTES: -
ROUTE_FOR: -
EDGE: cor:ae | source/arxiv_version.tex#sec3-counting-fn@L649-L649 | an independent m-point configuration exists
EDGE: lem:chi.2 | source/arxiv_version.tex#sec3-counting-fn@L649-L649 | N = 2 case of cor:ae
EDGE: eq:modulus | source/arxiv_version.tex#sec3-counting-fn@L649-L649 | N = 2 case of cor:ae
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRT.countingFn_one, HRT.natCast_le_countingFn
LEAN_NOTE: N(1) = 1 from HRT.exceptionalSet_subsingleton and Lambda = {0}; N(m) >= m by induction from the sealed second assertion of prop:superadd, not from cor:ae (Infra/CountingFn); prop:superadd itself uses only N(1) >= 1 (route PR-7), so there is no cycle
NOTE: -

NODE: prop:superadd#decay
KIND: step
TITLE: |<u, pi(z)v>| -> 0 as |z| -> infinity
STATEMENT_SOURCE: source/arxiv_version.tex#prop:superadd-proof@L680-L683
PROOF_SOURCE: source/arxiv_version.tex#prop:superadd-proof@L680-L683
CONTRACT_ID: src.prop:superadd#decay
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: u, v in L^2
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: <u, pi(z)v> -> 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:chi.4
ROUTES: -
ROUTE_FOR: -
EDGE: lem:chi.4 | source/arxiv_version.tex#prop:superadd-proof@L681-L681 | V_v u in C_0
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRT.tendsto_stft_cocompact, HRT.eventually_inf_map_tfShift_eq_bot
LEAN_NOTE: route PR-6 (docs/DEVIATIONS.md): the entries <u_j, pi(z)v_k> -> 0 (tendsto_stft_cocompact) bound |<x,x>| <= ||x||^2 sum_{j,k} |<u_j, pi(z)v_k>| for x in V1 meet pi(z)V2, so V1 meet pi(z)V2 = 0 for |z| large; no Gram-matrix limit
NOTE: -

NODE: prop:superadd
KIND: proposition
TITLE: Superadditivity of N_{d,f}
STATEMENT_SOURCE: source/arxiv_version.tex#prop:superadd@L654-L660
PROOF_SOURCE: source/arxiv_version.tex#prop:superadd-proof@L662-L704
CONTRACT_ID: paper.prop:superadd
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d >= 1; f != 0; m, n >= 1
SOURCE_QUANTIFIERS: d, f, m, n
SOURCE_CONCLUSION: N(m+n) >= N(m) + N(n); N(m+1) >= N(m) + 1
CONSTANT_SCOPE: none
FROZEN_FILE: HRTLean/Frozen/Prop39.lean
FROZEN_DECL: HRT.countingFn_superadditive
FROZEN_ANCHOR_ID: countingFn_superadditive_v1
FROZEN_ABI_SHA256: 7d251fe0b8440c755732fb8f67890fb1d241ff175f7e154491cbec3bbdbb0b84
DEPS: thm:count, thm:count#translate, prop:superadd#decay, sec3#N1
ROUTES: -
ROUTE_FOR: -
EDGE: thm:count | source/arxiv_version.tex#prop:superadd-proof@L663-L663 | N(m), N(n) finite, so attained (Lean: E(f,V) finite, route PR-7)
EDGE: thm:count#translate | source/arxiv_version.tex#prop:superadd-proof@L692-L692 | E(f, pi(z)V_2) = z + E(f,V_2)
EDGE: prop:superadd#decay | source/arxiv_version.tex#prop:superadd-proof@L681-L688 | dim V = m + n for abs zabs  large
EDGE: sec3#N1 | source/arxiv_version.tex#prop:superadd-proof@L703-L703 | N(1) = 1 (Lean: only N(1) >= 1, route PR-7)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED
LEAN_REF: HRT.countingFn_superadditive
LEAN_NOTE: sealed 2026-12-19 (by exact HRT.Provider.countingFn_superadditive hd f hf); routes PR-6, PR-7: each admissible pair glued far apart (HRT.Provider.exists_glue), dimensions m >= 1 realized by gluing copies of {0}; independent seal audit PASS, docs/audits/2026-12-19-cor38-prop39-seal-audit.md
NOTE: -

NODE: ext:moyal
KIND: external
TITLE: Moyal's identity for the short-time Fourier transform
STATEMENT_SOURCE: external:Gr01#thm3.2.1
PROOF_SOURCE: external:Gr01#thm3.2.1
CONTRACT_ID: src.ext:moyal
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: f1, f2, g1, g2 in L^2(R^d)
SOURCE_QUANTIFIERS: for all f1, f2, g1, g2
SOURCE_CONCLUSION: int V_{g1}f1(w) conj V_{g2}f2(w) dw = <f1,f2> conj <g1,g2>
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRT.Moyal.integral_conj_V_mul_V, HRT.Moyal.integrable_norm_V_sq
LEAN_NOTE: proved in Infra/Moyal (Mathlib convention: int conj(V_{g2}f2) V_{g1}f1 = <f2,f1> <g1,g2>) from Mathlib's L2 Plancherel (Lp.fourierTransformₗᵢ): the L2 transform agrees a.e. with the Fourier integral on L1 ∩ L2 (fourier_toLp_ae, via tempered distributions), V_g f(x,.) is the Fourier transform of t -> conj(g(t-x)) f(t), Parseval for a.e. x, Tonelli/Fubini on R^d x R^d; standard axioms
NOTE: Cited at L311-L313 as [Gr01, Theorem 3.2.1]. Proved in Lean (EXTERNAL_POLICY satisfied, Infra/Moyal); Mathlib has no STFT, so the proof goes through Plancherel on L^2(R^d).

NODE: eq:fwp
KIND: display
TITLE: Fourier-Wigner Plancherel identity int |S X|^2 = ||X||_HS^2
STATEMENT_SOURCE: source/arxiv_version.tex#eq:fwp@L316-L319
PROOF_SOURCE: source/arxiv_version.tex#sec2.2-fourier-wigner@L307-L319
CONTRACT_ID: src.eq:fwp
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X Hilbert-Schmidt on L^2(R^d)
SOURCE_QUANTIFIERS: for all X
SOURCE_CONCLUSION: int |S X(w)|^2 dw = ||X||_HS^2, S X(w) = tr(X pi(w)) for trace-class X
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:moyal
ROUTES: -
ROUTE_FOR: -
EDGE: ext:moyal | source/arxiv_version.tex#sec2.2-fourier-wigner@L311-L315 | Moyal on rank-one X_i, extended by sesquilinearity and density
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: REPLACED_BY_ROUTE
LEAN_REF: -
LEAN_NOTE: no Lean declaration; feeds only the source route thm:gram-projections#hs, which the Lean proof replaces (thm:gram-projections#moyal, PR-14)
NOTE: In the source only finite-rank X = sum_j c_j P_{z_j} is consumed (by the source route thm:gram-projections#hs). The Lean proof takes route thm:gram-projections#moyal (PR-14), so this identity is not formalized.

NODE: lem:chi.3
KIND: claim
TITLE: |V_f f(-w)| = |V_f f(w)|
STATEMENT_SOURCE: source/arxiv_version.tex#lem:chi@L294-L302
PROOF_SOURCE: external:Gr01#ch3
CONTRACT_ID: src.lem:chi.3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: ||f|| = 1
SOURCE_QUANTIFIERS: for all w
SOURCE_CONCLUSION: |V_ff(-w)| = |V_ff(w)|
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec2.1#weyl
ROUTES: -
ROUTE_FOR: -
EDGE: sec2.1#weyl | source/arxiv_version.tex#lem:chi@L299-L299 | pi(-w) is a unimodular multiple of pi(w)^*
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: REPLACED_BY_ROUTE
LEAN_REF: -
LEAN_NOTE: no Lean declaration; not needed in Lean (route PR-10): abs(<pi(z_k)f, pi(z)f>) = abs(V_ff(z - z_k)) directly from the eq:modulus lemma HRT.norm_inner_tfShift_tfShift_eq and norm_inner_symm
NOTE: Deferred from Phase 1 (scope note S-1); consumed only in Section 4 (prop:localization, L845).

NODE: sec2.3#gram-eig
KIND: claim
TITLE: Gram matrix is Hermitian PSD with nonincreasing eigenvalues lambda_1 >= ... >= lambda_N >= 0
STATEMENT_SOURCE: source/arxiv_version.tex#sec2.3-gram@L322-L323
PROOF_SOURCE: source/arxiv_version.tex#sec2.3-gram@L322-L323
CONTRACT_ID: paper.def.gramEigenvalues.characterization
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: v_1..v_N in a complex Hilbert space H
SOURCE_QUANTIFIERS: for all N, v
SOURCE_CONCLUSION: G = (<v_j, v_i>) Hermitian PSD; eigenvalues listed nonincreasing and nonnegative
CONSTANT_SCOPE: none
FROZEN_FILE: HRTLean/Frozen/GramEigSpec.lean
FROZEN_DECL: HRT.gramEig_spec
FROZEN_ANCHOR_ID: gramEig_spec_v1
FROZEN_ABI_SHA256: c411e3d965402c7ba6beb76ea21f3b608987cc335f43d26628f043a985f15352
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED
LEAN_REF: HRT.gramEig_spec, HRT.gramEig_unique
LEAN_NOTE: sealed 2026-12-19 at the Phase 2 freeze (by exact HRT.Provider.gramEig_spec v); 0-indexed (R7); the companion anchor gramEig_unique_v1 (sealed) pins the list as the unique antitone root list of the characteristic polynomial
NOTE: Definition-level characterization of lambda_i(G) (rulings R7, D-7).

NODE: ext:kyfan
KIND: external
TITLE: Ky Fan maximum principle
STATEMENT_SOURCE: external:Fan49#thm1
PROOF_SOURCE: external:Fan49#thm1
CONTRACT_ID: src.ext:kyfan
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: S Hermitian PSD on a finite-dimensional space; P orthogonal projection of rank <= m
SOURCE_QUANTIFIERS: for all S, P
SOURCE_CONCLUSION: tr(P S P) <= lambda_1(S) + ... + lambda_m(S)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRT.Provider.sum_norm_starProjection_sq_le, HRT.Provider.sum_norm_inner_sq_div_le
LEAN_NOTE: proved for the case used (route PR-9): for an orthogonal family with norms^2 lambda_k and a finite-dimensional V, sum_k norm(P_V g_k)^2 <= t dim V + sum_k max(lambda_k - t, 0) for t >= 0 (Bessel weights in [0,1], threshold bound); no axioms
NOTE: Cited at L337 as [Fan49]. Must be proved in Lean (EXTERNAL_POLICY); Mathlib has no Ky Fan principle.

NODE: lem:kyfan
KIND: lemma
TITLE: Lemma 2.2: lambda_{m+1}(G) <= sum_{i>m} lambda_i(G) <= sum_j dist(v_j,V)^2
STATEMENT_SOURCE: source/arxiv_version.tex#lem:kyfan@L325-L330
PROOF_SOURCE: source/arxiv_version.tex#lem:kyfan-proof@L332-L342
CONTRACT_ID: paper.lem:kyfan
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: v_1..v_N in H; 0 <= m <= N-1; dim V <= m
SOURCE_QUANTIFIERS: H, N, v, m, V
SOURCE_CONCLUSION: lambda_{m+1}(G) <= sum_{i=m+1}^N lambda_i(G) <= sum_j dist(v_j,V)^2
CONSTANT_SCOPE: none
FROZEN_FILE: HRTLean/Frozen/Lemma22.lean
FROZEN_DECL: HRT.gramEig_le_sum_infDist_sq
FROZEN_ANCHOR_ID: gramEig_le_sum_infDist_sq_v1
FROZEN_ABI_SHA256: 78af0ca8534357681058704b03214640a9c12f880a9af1d91838eda91e12f8a7
DEPS: sec2.3#gram-eig, ext:kyfan
ROUTES: -
ROUTE_FOR: -
EDGE: sec2.3#gram-eig | source/arxiv_version.tex#sec2.3-gram@L323-L323 | eigenvalues of G nonincreasing and nonnegative
EDGE: ext:kyfan | source/arxiv_version.tex#lem:kyfan-proof@L337-L341 | tr(P_V T T^* P_V) <= sum_{i<=m} lambda_i(G) since rank P_V <= m
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED
LEAN_REF: HRT.gramEig_le_sum_infDist_sq
LEAN_NOTE: sealed 2026-12-19 (by exact HRT.Provider.gramEig_le_sum_infDist_sq v m hm V hV); route PR-9 (docs/DEVIATIONS.md): orthogonal family g_k = sum_j (u_k)_j v_j along the Gram eigenvectors, Ky Fan proved inline (ext:kyfan); independent seal audit PASS, docs/audits/2026-12-19-lemma22-seal-audit.md
NOTE: -

NODE: thm:gram-projections#cAc
KIND: step
TITLE: <Ac,c> = int |V_ff(w)|^2 |sum_j c_j e^{2 pi i omega(z_j,w)}|^2 dw
STATEMENT_SOURCE: source/arxiv_version.tex#thm:gram-projections-proof@L415-L418
PROOF_SOURCE: source/arxiv_version.tex#thm:gram-projections-proof@L415-L418
CONTRACT_ID: src.thm:gram-projections#cAc
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: ||f|| = 1
SOURCE_QUANTIFIERS: for all z_1..z_N, c in C^N
SOURCE_CONCLUSION: <Ac,c> = int |V_ff(w)|^2 |sum_j c_j e^{2 pi i omega(z_j,w)}|^2 dw
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: thm:gram-projections#hs, thm:gram-projections#moyal
ROUTE_FOR: -
EDGE: thm:gram-projections#hs | source/arxiv_version.tex#thm:gram-projections-proof@L415-L417 | source route: <Ac,c> = HS-norm(T)^2 and the Fourier-Wigner Plancherel identity
EDGE: thm:gram-projections#moyal | external:HRTLean-DEVIATIONS#PR-14 | Lean route: expand the quadratic form and integrate int abs(V_ff)^2 e^{2 pi i omega(z,.)} = abs(V_ff(z))^2
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRT.Moyal.sum_conj_mul_norm_stft_sq
LEAN_NOTE: stated as sum_{i,j} conj(c_i) c_j abs(V_ff(z_j - z_i))^2 = int_{R^d x R^d} abs(V_ff)^2 abs(sum_j c_j e^{2 pi i omega(z_j,.)})^2; the entries a_ij = abs(V_ff(z_j - z_i))^2 by eq:modulus (HRT.norm_inner_tfShift_tfShift_eq); route thm:gram-projections#moyal; does not use norm(f) = 1
NOTE: Equivalent pointwise form: int |V_ff(w)|^2 e^{2 pi i omega(z,w)} dw = |V_ff(z)|^2 (up to the sign convention of omega), which is Moyal with f1 = g1 = f, f2 = g2 = pi(z)f.

NODE: thm:gram-projections#hs
KIND: route
TITLE: Theorem 3.3 (eq:cAc), source route through the Hilbert-Schmidt Plancherel identity
STATEMENT_SOURCE: source/arxiv_version.tex#thm:gram-projections-proof@L415-L418
PROOF_SOURCE: source/arxiv_version.tex#thm:gram-projections-proof@L415-L418
CONTRACT_ID: src.thm:gram-projections#hs
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: ||f|| = 1
SOURCE_QUANTIFIERS: for all z_1..z_N, c in C^N
SOURCE_CONCLUSION: <Ac,c> = int |V_ff(w)|^2 |sum_j c_j e^{2 pi i omega(z_j,w)}|^2 dw
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:indep#trace, eq:fwp
ROUTES: -
ROUTE_FOR: thm:gram-projections#cAc
EDGE: prop:indep#trace | source/arxiv_version.tex#thm:gram-projections-proof@L415-L415 | S P_z(w) = e^{2 pi i omega(z,w)} conj V_ff(w)
EDGE: eq:fwp | source/arxiv_version.tex#thm:gram-projections-proof@L415-L417 | <Ac,c> = HS-norm(sum_j c_j P_{z_j})^2 = int abs(S T)^2
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: not used for Theorem 3.3 in Lean (the Lean proof takes thm:gram-projections#moyal)
NOTE: The printed argument for (eq:cAc).

NODE: thm:gram-projections#moyal
KIND: route
TITLE: Theorem 3.3 (eq:cAc), Lean route PR-14: Moyal's identity gives int |V_ff(w)|^2 e^{2 pi i omega(z,w)} dw = |V_ff(z)|^2
STATEMENT_SOURCE: source/arxiv_version.tex#thm:gram-projections-proof@L415-L418
PROOF_SOURCE: external:HRTLean-DEVIATIONS#PR-14
CONTRACT_ID: src.thm:gram-projections#moyal
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: f in L^2(R^d)
SOURCE_QUANTIFIERS: for all z_1..z_N, c in C^N
SOURCE_CONCLUSION: <Ac,c> = int |V_ff(w)|^2 |sum_j c_j e^{2 pi i omega(z_j,w)}|^2 dw
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:moyal, sec2.1#weyl, eq:modulus
ROUTES: -
ROUTE_FOR: thm:gram-projections#cAc
EDGE: ext:moyal | external:HRTLean-DEVIATIONS#PR-14 | Moyal with windows f and pi(z)f gives int conj(V_{pi(z)f} pi(z)f) V_ff = abs(V_ff(z))^2
EDGE: sec2.1#weyl | external:HRTLean-DEVIATIONS#PR-14 | covariance V_{pi(z)f} pi(z)f (w) = e^{2 pi i omega(w,z)} V_ff(w) from the commutation law
EDGE: eq:modulus | external:HRTLean-DEVIATIONS#PR-14 | a_ij = abs(<pi(z_i)f, pi(z_j)f>)^2 = abs(V_ff(z_j - z_i))^2
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRT.Moyal.integral_norm_V_sq_mul_ech, HRT.Moyal.sum_conj_mul_norm_stft_sq
LEAN_NOTE: integral_norm_V_sq_mul_ech is the pointwise identity; the quadratic form is expanded with e(omega(z_j - z_i, w)) = conj e(omega(z_i, w)) e(omega(z_j, w)) and integrated term by term (abs(V_ff)^2 integrable by ext:moyal)
NOTE: Not in the source; added for the Lean proof (ledger row PR-14). No Hilbert-Schmidt operators are used.


NODE: thm:gram-projections#intphi
KIND: step
TITLE: Cutoff phi = prod cos^N on Q: C^{N-1}, derivatives vanish on dQ, int phi >= (2s/(N+1))^{2d}
STATEMENT_SOURCE: source/arxiv_version.tex#thm:gram-projections-proof@L429-L447
PROOF_SOURCE: source/arxiv_version.tex#thm:gram-projections-proof@L429-L447
CONTRACT_ID: src.thm:gram-projections#intphi
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: N >= 2; s > 0
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: phi in C^{N-1}(R^{2d}), supp phi in Q, d^alpha phi = 0 on dQ for |alpha| <= N-1, int phi >= (2s/(N+1))^{2d}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRT.ExpSum.integral_cos_pow_ge, HRT.ExpSum.Lam_zero_one
LEAN_NOTE: only int_Q phi >= (2s/(N+1))^n is proved (via cos(pi t/(2s)) >= 1 - |t|/s, as in the source); smoothness of phi and vanishing derivatives on dQ are not needed by route PR-14 (the duality is proved from the cosine expansion of phi)
NOTE: Concavity bound cos(pi t/(2s)) >= 1 - |t|/s on [-s,s] (L439).

NODE: thm:gram-projections#dual
KIND: step
TITLE: |c_i| int phi <= ||F||_{L^2(Q)} ||psi_i||_{L^2}
STATEMENT_SOURCE: source/arxiv_version.tex#eq:dual@L460-L462
PROOF_SOURCE: source/arxiv_version.tex#thm:gram-projections-proof@L451-L462
CONTRACT_ID: src.thm:gram-projections#dual
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: nu_1..nu_N distinct; phi as in #intphi
SOURCE_QUANTIFIERS: for all i
SOURCE_CONCLUSION: hat psi_i(nu_k) = delta_ik int phi, hence |c_i| int phi = |int_Q F conj psi_i| <= ||F||_{L^2(Q)} ||psi_i||_2
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:gram-projections#intphi
ROUTES: -
ROUTE_FOR: -
EDGE: thm:gram-projections#intphi | source/arxiv_version.tex#thm:gram-projections-proof@L455-L455 | derivatives of phi up to order N-1 vanish on dQ, so no boundary terms
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRT.ExpSum.integral_Fsum_mul_psibar, HRT.ExpSum.lam1_succ, HRT.ExpSum.alternating_sum_choose_pow
LEAN_NOTE: route PR-14: conj psi_i on Q is defined by its expansion psibar = e_{-nu_i} sum_q A_q m_i(Xi_q) e_{-Xi_q}; int_Q F psibar_i = c_i int_Q phi reduces to the one-variable identity lam_eta(k+1) = eta lam_eta(k) (fundamental theorem of calculus on [-s,s], boundary terms vanish by finite differences) instead of integration by parts in 2d variables; Cauchy-Schwarz is in HRT.ExpSum.expSum_lower_bound
NOTE: -

NODE: thm:gram-projections#psinorm
KIND: step
TITLE: ||psi_i||_2^2 <= (2s)^{2d} (1 + dN/(2 r delta))^{2(N-1)}
STATEMENT_SOURCE: source/arxiv_version.tex#eq:psinorm@L490-L492
PROOF_SOURCE: source/arxiv_version.tex#thm:gram-projections-proof@L464-L492
CONTRACT_ID: src.thm:gram-projections#psinorm
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z delta-separated; s = r/sqrt(2d)
SOURCE_QUANTIFIERS: for all i
SOURCE_CONCLUSION: |psi_i| <= (1 + dN/(2 r delta))^{N-1} on Q and ||psi_i||_2^2 <= (2s)^{2d} (1 + dN/(2 r delta))^{2(N-1)}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRT.ExpSum.norm_psibar_le
LEAN_NOTE: pointwise bound abs(psibar_i) <= (1 + sqrt(n) N/(4 s delta))^{N-1} on Q, which is (1 + dN/(2 r delta))^{N-1} for n = 2d, s = r/sqrt(2d); the L^2 bound is taken inside HRT.ExpSum.expSum_lower_bound
NOTE: Uses the cosine expansion of phi with nonnegative weights a_q summing to 1 and |xi_q| <= dN/(2r) (L466-L482).

NODE: thm:gram-projections
KIND: theorem
TITLE: Theorem 3.3: A = (|<pi(z_i)f, pi(z_j)f>|^2) >= beta I_N with explicit beta
STATEMENT_SOURCE: source/arxiv_version.tex#thm:gram-projections@L395-L405
PROOF_SOURCE: source/arxiv_version.tex#thm:gram-projections-proof@L414-L499
CONTRACT_ID: paper.thm:gram-projections
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: ||f|| = 1; 0 < kappa < 1; r > 0 with |V_ff(w)| >= kappa for |w| <= r; N >= 2; delta > 0; Z delta-separated
SOURCE_QUANTIFIERS: f, kappa, r, N, delta, Z
SOURCE_CONCLUSION: beta > 0 and A - beta I_N is PSD, beta as in (eq:beta)
CONSTANT_SCOPE: none
FROZEN_FILE: HRTLean/Frozen/Thm33.lean
FROZEN_DECL: HRT.posSemidef_projGram_sub_gramBeta
FROZEN_ANCHOR_ID: posSemidef_projGram_sub_gramBeta_v1
FROZEN_ABI_SHA256: d5dc13873cdd3b470d88d8eeed98c6050a63f971ffa841ded2c193945dfd4a97
DEPS: thm:gram-projections#cAc, thm:gram-projections#intphi, thm:gram-projections#dual, thm:gram-projections#psinorm
ROUTES: -
ROUTE_FOR: -
EDGE: thm:gram-projections#cAc | source/arxiv_version.tex#eq:cube@L424-L426 | restrict to Q in B(0,r) and use abs(V_ff) >= kappa: <Ac,c> >= kappa^2 norm(F; L^2(Q))^2
EDGE: thm:gram-projections#intphi | source/arxiv_version.tex#thm:gram-projections-proof@L496-L496 | lower bound int phi >= (2s/(N+1))^{2d}
EDGE: thm:gram-projections#dual | source/arxiv_version.tex#thm:gram-projections-proof@L494-L496 | pick i with abs(c_i)^2 >= norm(c)^2/N
EDGE: thm:gram-projections#psinorm | source/arxiv_version.tex#thm:gram-projections-proof@L496-L498 | upper bound on norm(psi_i; L^2)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED
LEAN_REF: HRT.posSemidef_projGram_sub_gramBeta
LEAN_NOTE: sealed 2026-12-19 (by exact HRT.Provider.posSemidef_projGram_sub_gramBeta hd f hf hκ0 hκ1 hr hfr hN hδ Z hZ); route PR-14 for thm:gram-projections#cAc and the test functions; Q is the preimage of [-s,s]^{d+d} under the measure-preserving isometry R^d x R^d = R^{d+d} (HRT.Moyal.phaseEuclid) with nu_j = J z_j; beta matched by HRT.gramBeta_eq; the hypotheses norm(f) = 1 and kappa < 1 are not used by the proof
NOTE: beta fixed explicitly by (eq:beta) (ruling R10, D-10).

NODE: sec4#Rf
KIND: claim
TITLE: Decay radius R_f(t) is finite: {|V_ff| >= t} nonempty and compact
STATEMENT_SOURCE: source/arxiv_version.tex#sec4-decay-radius@L825-L829
PROOF_SOURCE: source/arxiv_version.tex#sec4-decay-radius@L829-L829
CONTRACT_ID: paper.def.R_f.finite
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: ||f|| = 1; 0 < t <= 1
SOURCE_QUANTIFIERS: for all t
SOURCE_CONCLUSION: {w : |V_ff(w)| >= t} nonempty and compact, R_f(t) < infinity
CONSTANT_SCOPE: none
FROZEN_FILE: HRTLean/Frozen/DecayRadiusLtTop.lean
FROZEN_DECL: HRT.decayRadius_lt_top
FROZEN_ANCHOR_ID: decayRadius_lt_top_v1
FROZEN_ABI_SHA256: 745514db37866bfe6e0a57c2ab166d8c6da4312236858550139537bdc0ecac92
DEPS: lem:chi.1, lem:chi.4
ROUTES: -
ROUTE_FOR: -
EDGE: lem:chi.1 | source/arxiv_version.tex#sec4-decay-radius@L829-L829 | V_ff(0) = 1 gives nonemptiness
EDGE: lem:chi.4 | source/arxiv_version.tex#sec4-decay-radius@L829-L829 | C_0 gives compactness of the superlevel set
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED
LEAN_REF: HRT.decayRadius_lt_top
LEAN_NOTE: sealed 2026-12-19 at the Phase 2 freeze (by exact HRT.Provider.decayRadius_lt_top f hf ht0 ht1); R_f in ENNReal (R8)
NOTE: -

NODE: prop:localization#proj
KIND: step
TITLE: ||P_V pi(z)f||^2 <= ||b||^2 / lambda_min(G), b_k = <pi(z)f, pi(z_k)f>
STATEMENT_SOURCE: source/arxiv_version.tex#prop:localization-proof@L845-L851
PROOF_SOURCE: source/arxiv_version.tex#prop:localization-proof@L845-L851
CONTRACT_ID: src.prop:localization#proj
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: pi(z_1)f..pi(z_m)f linearly independent; V their span
SOURCE_QUANTIFIERS: for all z
SOURCE_CONCLUSION: 1 - dist(pi(z)f,V)^2 = ||P_V pi(z)f||^2 = <G^{-1}b,b> <= ||b||^2/lambda_min(G)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec2.3#gram-eig
ROUTES: -
ROUTE_FOR: -
EDGE: sec2.3#gram-eig | source/arxiv_version.tex#prop:localization-proof@L850-L850 | lambda_min(G) is the last eigenvalue of the PSD Gram matrix
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRT.Provider.gramEig_last_mul_sub_infDist_sq_le, HRT.Provider.gramEig_last_mul_le
LEAN_NOTE: route PR-10: stated as lambda_min (norm(x)^2 - dist(x,V)^2) <= sum_k abs(<w_k, x>)^2, which avoids inverting G
NOTE: -

NODE: prop:localization
KIND: proposition
TITLE: Proposition 4.1: E_eps(f,V) lies in m balls around Lambda of radius R_f(sqrt((1-eps^2) lambda_min/m))
STATEMENT_SOURCE: source/arxiv_version.tex#prop:localization@L831-L842
PROOF_SOURCE: source/arxiv_version.tex#prop:localization-proof@L844-L858
CONTRACT_ID: paper.prop:localization
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: ||f|| = 1; G(f,Lambda) linearly independent, #Lambda = m; V = span; 0 <= eps < 1
SOURCE_QUANTIFIERS: Lambda, eps, z_0
SOURCE_CONCLUSION: (eq:localization-eps) and (eq:localization-exact)
CONSTANT_SCOPE: none
FROZEN_FILE: HRTLean/Frozen/Prop41.lean
FROZEN_DECL: HRT.effExceptionalSet_subset_iUnion_closedEBall
FROZEN_ANCHOR_ID: effExceptionalSet_subset_iUnion_closedEBall_v1
FROZEN_ABI_SHA256: f559f3a1a0b492d17078a39044c7209bb141119dfcd55c440e5f6b1ac999a9eb
DEPS: prop:localization#proj, eq:modulus, lem:chi.3, sec4#Rf
ROUTES: -
ROUTE_FOR: -
EDGE: prop:localization#proj | source/arxiv_version.tex#prop:localization-proof@L847-L851 | P_V pi(z)f bounded by the inner products b
EDGE: eq:modulus | source/arxiv_version.tex#prop:localization-proof@L845-L845 | abs(b_k) = abs(V_ff(z - z_k))
EDGE: lem:chi.3 | source/arxiv_version.tex#prop:localization-proof@L845-L845 | orientation of z - z_k
EDGE: sec4#Rf | source/arxiv_version.tex#prop:localization-proof@L857-L857 | definition and finiteness of R_f
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED
LEAN_REF: HRT.effExceptionalSet_subset_iUnion_closedEBall
LEAN_NOTE: sealed 2026-12-19 (by exact HRT.Provider.effExceptionalSet_subset_iUnion_closedEBall hd f hf hm z hz); route PR-10: lambda_min (1 - dist^2) <= sum abs(b_k)^2 by Cauchy-Schwarz and the Rayleigh bound, no G^{-1}; uses only the definition of R_f (le_iSup2), not sec4#Rf finiteness; independence and d >= 1 unused; independent seal audit PASS (docs/audits/2026-12-19-prop41-thm47-seal-audit.md); the EDGE list records the source proof, the Lean route is narrower
NOTE: -

NODE: ext:eig-continuity
KIND: external
TITLE: Eigenvalues of Hermitian matrices depend continuously on the entries
STATEMENT_SOURCE: external:Weyl#eigenvalue-perturbation
PROOF_SOURCE: external:Weyl#eigenvalue-perturbation
CONTRACT_ID: src.ext:eig-continuity
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A_k -> A Hermitian n x n
SOURCE_QUANTIFIERS: for all j
SOURCE_CONCLUSION: lambda_j(A_k) -> lambda_j(A)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: REPLACED_BY_ROUTE
LEAN_REF: -
LEAN_NOTE: no Lean declaration; used only by lem:blocks, which the Lean routes PR-11 and PR-12 avoid
NOTE: Used without citation at L996 ('eigenvalues depend continuously on the matrix entries'); Weyl's inequality |lambda_j(A) - lambda_j(B)| <= ||A - B||. Not needed in Lean: its only consumer lem:blocks is avoided by routes PR-11 and PR-12.

NODE: lem:blocks
KIND: lemma
TITLE: Lemma 4.5: Gram matrices of delta-separated configurations converge to block-diagonal limits
STATEMENT_SOURCE: source/arxiv_version.tex#lem:blocks@L975-L981
PROOF_SOURCE: source/arxiv_version.tex#lem:blocks-proof@L983-L997
CONTRACT_ID: src.lem:blocks
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n >= 1; delta > 0; Z^{(k)} delta-separated, #Z^{(k)} = n
SOURCE_QUANTIFIERS: sequences Z^{(k)}
SOURCE_CONCLUSION: after a subsequence, D_k^* G_f(Z^{(k)}) D_k -> diag(G_f(U_1),...,G_f(U_h)) with U_l delta-separated; lambda_j converges
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec2.1#weyl, ext:strong-continuity, eq:modulus, lem:chi.4, ext:eig-continuity
ROUTES: -
ROUTE_FOR: -
EDGE: sec2.1#weyl | source/arxiv_version.tex#lem:blocks-proof@L992-L992 | pi(z_{i_l})^* pi(z_i) is a unimodular multiple of pi(u_i)
EDGE: ext:strong-continuity | source/arxiv_version.tex#lem:blocks-proof@L992-L992 | in-class Gram entries converge
EDGE: eq:modulus | source/arxiv_version.tex#lem:blocks-proof@L994-L994 | cross-class modulus abs(V_ff(z_j - z_i))
EDGE: lem:chi.4 | source/arxiv_version.tex#lem:blocks-proof@L994-L994 | cross-class entries tend to 0
EDGE: ext:eig-continuity | source/arxiv_version.tex#lem:blocks-proof@L996-L996 | eigenvalue convergence
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: REPLACED_BY_ROUTE
LEAN_REF: -
LEAN_NOTE: no Lean declaration; feeds only the source routes prop:hrt-equiv#blocks and prop:counting-covering#blocks, which the Lean proofs replace (PR-11, PR-12)
NOTE: Not frozen (ruling R12). Not formalized: routes PR-11 and PR-12 prove Props 4.6 and 4.8 without it (ledger S-2).

NODE: sec4#packing
KIND: step
TITLE: Maximal delta-separated subsets: at most k points cover by k closed delta-balls
STATEMENT_SOURCE: source/arxiv_version.tex#prop:hrt-equiv-proof@L1021-L1021
PROOF_SOURCE: source/arxiv_version.tex#prop:hrt-equiv-proof@L1021-L1021
CONTRACT_ID: src.sec4#packing
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: S in R^{2d}; S contains no k+1 delta-separated points
SOURCE_QUANTIFIERS: for all S, k, delta
SOURCE_CONCLUSION: S is covered by at most k closed balls of radius delta centered in S
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRT.exists_finset_cover_of_separated_card_le, HRT.exists_injective_fin_of_le_card
LEAN_NOTE: Infra/Packing.lean: a separated finite subset of maximal size (Nat.findGreatest) gives the cover by closed delta-balls; general pseudometric space, needs delta >= 0
NOTE: Same step at L957 (cor:gauss-measure-proof) and L1161 (cor:measure-proof). delta-separated means pairwise dist >= delta (R9).

NODE: sec4#ballvol
KIND: step
TITLE: |union of k balls of radius delta| <= k omega_{2d} delta^{2d}
STATEMENT_SOURCE: source/arxiv_version.tex#cor:measure-proof@L1161-L1164
PROOF_SOURCE: source/arxiv_version.tex#cor:measure-proof@L1161-L1164
CONTRACT_ID: src.sec4#ballvol
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: k balls in R^{2d} of radius delta
SOURCE_QUANTIFIERS: for all k, delta
SOURCE_CONCLUSION: Lebesgue measure of the union <= k omega_{2d} delta^{2d}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRT.volume_biUnion_closedBall_le, HRT.finrank_phase
LEAN_NOTE: Infra/Packing.lean: abs(union of closed r-balls over s) <= card s * r^{2d} * abs(B(0,1)) from Measure.addHaar_closedBall; omega_{2d} kept as the Lebesgue measure of the unit ball
NOTE: Euclidean ball volume on the phase space (Euclidean norm, ruling R1).

NODE: prop:hrt-equiv
KIND: proposition
TITLE: Proposition 4.6: (m+1)-independence <=> sigma_f(m,delta) > 0 <=> uniform m-ball covering of E_eps
STATEMENT_SOURCE: source/arxiv_version.tex#prop:hrt-equiv@L1004-L1011
PROOF_SOURCE: source/arxiv_version.tex#prop:hrt-equiv-proof@L1014-L1024
CONTRACT_ID: paper.prop:hrt-equiv
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: ||f|| = 1; m >= 1
SOURCE_QUANTIFIERS: f, m
SOURCE_CONCLUSION: TFAE of (1), (2), (3)
CONSTANT_SCOPE: none
FROZEN_FILE: HRTLean/Frozen/Prop46.lean
FROZEN_DECL: HRT.tfae_linearIndependent_sigmaSep_cover
FROZEN_ANCHOR_ID: tfae_linearIndependent_sigmaSep_cover_v1
FROZEN_ABI_SHA256: 29d94e3ddbd0a9654f8c8dc5929a76a407aa294ae93029d4e2945ed543cfed4b
DEPS: lem:kyfan, sec4#packing
ROUTES: prop:hrt-equiv#blocks, prop:hrt-equiv#riesz
ROUTE_FOR: -
EDGE: prop:hrt-equiv#blocks | source/arxiv_version.tex#prop:hrt-equiv-proof@L1015-L1015 | (1)=>(2), source route: limit block matrix has a singular block
EDGE: prop:hrt-equiv#riesz | external:HRTLean-DEVIATIONS#PR-11 | (1)=>(2), Lean route: uniform Riesz bound on separated configurations
EDGE: lem:kyfan | source/arxiv_version.tex#prop:hrt-equiv-proof@L1017-L1020 | (2)=>(3): sigma <= lambda_{m+1} <= sum dist^2
EDGE: sec4#packing | source/arxiv_version.tex#prop:hrt-equiv-proof@L1021-L1021 | (2)=>(3): maximal separated subset gives the cover
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED
LEAN_REF: HRT.tfae_linearIndependent_sigmaSep_cover
LEAN_NOTE: sealed 2026-12-19 (by exact HRT.Provider.tfae_linearIndependent_sigmaSep_cover hd f hf hm); route PR-11 for (1)=>(2): uniform Riesz bound on delta-separated configurations (HRT.Provider.exists_riesz, strong induction: compactness after translation for bounded configurations, a gap split plus decay of V_ff for unbounded ones) and HRT.Provider.le_gramEig_last_of_riesz; lem:blocks and ext:eig-continuity are not used; (2)=>(3) and (3)=>(1) follow the source; norm f = 1 unused; independent seal audit PASS (docs/audits/2026-12-19-prop46-seal-audit.md)
NOTE: -

NODE: prop:hrt-equiv#blocks
KIND: route
TITLE: Proposition 4.6 (1)=>(2), source route through the compactness Lemma 4.5
STATEMENT_SOURCE: source/arxiv_version.tex#prop:hrt-equiv@L1004-L1011
PROOF_SOURCE: source/arxiv_version.tex#prop:hrt-equiv-proof@L1015-L1015
CONTRACT_ID: src.prop:hrt-equiv#blocks
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: ||f|| = 1; m >= 1; any m+1 distinct time-frequency shifts of f are linearly independent
SOURCE_QUANTIFIERS: for all delta > 0
SOURCE_CONCLUSION: sigma_f(m,delta) > 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:blocks
ROUTES: -
ROUTE_FOR: prop:hrt-equiv
EDGE: lem:blocks | source/arxiv_version.tex#prop:hrt-equiv-proof@L1015-L1015 | limit block matrix has a singular block, contradicting (1)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: not used for Proposition 4.6 in Lean (the Lean proof takes prop:hrt-equiv#riesz)
NOTE: The printed argument for (1)=>(2).

NODE: prop:hrt-equiv#riesz
KIND: route
TITLE: Proposition 4.6 (1)=>(2), Lean route PR-11: uniform Riesz bound on delta-separated configurations
STATEMENT_SOURCE: source/arxiv_version.tex#prop:hrt-equiv@L1004-L1011
PROOF_SOURCE: external:HRTLean-DEVIATIONS#PR-11
CONTRACT_ID: src.prop:hrt-equiv#riesz
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d >= 1; any m+1 distinct time-frequency shifts of f are linearly independent
SOURCE_QUANTIFIERS: for all delta > 0
SOURCE_CONCLUSION: some eta > 0 has eta sum abs(c_i)^2 <= norm(sum c_i pi(z_i)f)^2 for all delta-separated z_1..z_{m+1} and all c; hence sigma_f(m,delta) >= eta > 0
CONSTANT_SCOPE: eta depends on f, m, delta
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:chi.4, sec2.1#weyl, ext:strong-continuity, eq:modulus
ROUTES: -
ROUTE_FOR: prop:hrt-equiv
EDGE: lem:chi.4 | external:HRTLean-DEVIATIONS#PR-11 | decay of V_ff makes cross terms between far groups small
EDGE: sec2.1#weyl | external:HRTLean-DEVIATIONS#PR-11 | translating a configuration multiplies coefficients by unimodular phases
EDGE: ext:strong-continuity | external:HRTLean-DEVIATIONS#PR-11 | continuity of the synthesis norm for compactness on bounded configurations
EDGE: eq:modulus | external:HRTLean-DEVIATIONS#PR-11 | abs(<pi(z_i)f, pi(z_j)f>) = abs(V_ff(z_j - z_i))
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRT.Provider.exists_riesz, HRT.Provider.le_gramEig_last_of_riesz
LEAN_NOTE: strong induction on the index set; compactness after translation for bounded configurations, a gap split for unbounded ones (HRT.Provider.exists_riesz_bounded, exists_gap, riesz_of_split); independent seal audit PASS (docs/audits/2026-12-19-prop46-seal-audit.md)
NOTE: Not in the source; added for the Lean proof (ledger row PR-11). It does not prove Lemma 4.5, which Proposition 4.8 still uses.

NODE: thm:hrt-volume
KIND: theorem
TITLE: Theorem 4.7: sigma_f(m,delta) >= c delta^{2q} gives m-ball covers of radius (eps/eps_0)^{1/q} and |E_eps| <= C eps^{2d/q}
STATEMENT_SOURCE: source/arxiv_version.tex#thm:hrt-volume@L1028-L1037
PROOF_SOURCE: source/arxiv_version.tex#thm:hrt-volume-proof@L1039-L1041
CONTRACT_ID: paper.thm:hrt-volume
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m >= 1; c, q > 0; sigma_f(m,delta) >= c delta^{2q} on (0,1]; dim V <= m
SOURCE_QUANTIFIERS: m, c, q, f, V, eps
SOURCE_CONCLUSION: covering by <= m balls of radius (eps/eps_0)^{1/q}; |E_eps(f,V)| <= C eps^{2d/q}
CONSTANT_SCOPE: none
FROZEN_FILE: HRTLean/Frozen/Thm47.lean
FROZEN_DECL: HRT.effExceptionalSet_cover_volume_of_sigmaSep
FROZEN_ANCHOR_ID: effExceptionalSet_cover_volume_of_sigmaSep_v1
FROZEN_ABI_SHA256: 5df23209e3f70ee12871f5c15d85afc031d1482fb5466b0b53c8a819a00f74d7
DEPS: lem:kyfan, sec4#packing, sec4#ballvol
ROUTES: -
ROUTE_FOR: -
EDGE: lem:kyfan | source/arxiv_version.tex#cor:gauss-measure-proof@L955-L955 | lambda_{m+1} <= sum dist^2 <= (m+1) eps^2
EDGE: sec4#packing | source/arxiv_version.tex#cor:gauss-measure-proof@L957-L957 | maximal separated subset has <= m points
EDGE: sec4#ballvol | source/arxiv_version.tex#cor:gauss-measure-proof@L957-L957 | volume of m balls
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED
LEAN_REF: HRT.effExceptionalSet_cover_volume_of_sigmaSep
LEAN_NOTE: sealed 2026-12-19 (by exact HRT.Provider.effExceptionalSet_cover_volume_of_sigmaSep m hm c hc); source route with eps_0 = (c/(2(m+1)))^{1/2}, C = m abs(B(0,1)) eps_0^{-2d/q}; separation step HRT.Provider.card_le_of_sigmaSep consumes the sealed Lemma 2.2 export; norm f = 1 and d >= 1 unused; independent seal audit PASS (docs/audits/2026-12-19-prop41-thm47-seal-audit.md)
NOTE: Proof is 'verbatim' that of cor:gauss-measure (L952-L958) with eps_0 = (c/(2(m+1)))^{1/2}; constants quantified as in ruling R11.

NODE: prop:counting-covering
KIND: proposition
TITLE: Proposition 4.8: N_{d,f}(m) is the least K with uniform K-ball covers of E_eps
STATEMENT_SOURCE: source/arxiv_version.tex#prop:counting-covering@L1047-L1049
PROOF_SOURCE: source/arxiv_version.tex#prop:counting-covering-proof@L1051-L1103
CONTRACT_ID: paper.prop:counting-covering
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: ||f|| = 1; m >= 1
SOURCE_QUANTIFIERS: f, m
SOURCE_CONCLUSION: N_{d,f}(m) = min{K >= 1 : for all delta exists eps, all V with dim <= m, E_eps covered by K delta-balls}
CONSTANT_SCOPE: none
FROZEN_FILE: HRTLean/Frozen/Prop48.lean
FROZEN_DECL: HRT.countingFn_eq_least_cover
FROZEN_ANCHOR_ID: countingFn_eq_least_cover_v1
FROZEN_ABI_SHA256: 90248d767b05a86031cf28c2857b76e3dddb0558938d3bcf421a8afebeb37e84
DEPS: prop:superadd, sec3#N1, thm:count, sec4#packing
ROUTES: prop:counting-covering#blocks, prop:counting-covering#riesz
ROUTE_FOR: -
EDGE: prop:counting-covering#blocks | source/arxiv_version.tex#prop:counting-covering-proof@L1059-L1087 | covering part, source route: lambda_{m+1} -> 0 and block-diagonal limit of rank <= m
EDGE: prop:counting-covering#riesz | external:HRTLean-DEVIATIONS#PR-12 | covering part, Lean route: spanning subsets with a uniform Riesz bound
EDGE: prop:superadd | source/arxiv_version.tex#prop:counting-covering-proof@L1089-L1094 | superadditivity of N_{d,f}
EDGE: sec3#N1 | source/arxiv_version.tex#prop:counting-covering-proof@L1089-L1089 | monotonicity of N_{d,f}, from superadditivity and N(1) >= 1
EDGE: thm:count | source/arxiv_version.tex#prop:counting-covering-proof@L1098-L1100 | N_{d,f}(m) finite, so attained by some V
EDGE: sec4#packing | source/arxiv_version.tex#prop:counting-covering-proof@L1052-L1055 | non-coverable E_eps contains K+1 delta-separated points
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED
LEAN_REF: HRT.countingFn_eq_least_cover
LEAN_NOTE: sealed 2026-12-19 (by exact HRT.Provider.countingFn_eq_least_cover hd f hf hm); route PR-12 for the covering part (prop:counting-covering#riesz); finiteness of N_{d,f}(m) from thm:count (HRT.Provider.countingFn_ne_top), monotonicity from prop:superadd (HRT.Provider.countingFn_mono); minimality uses lt_iSup on the definition of N_{d,f}, so attainment is not needed
NOTE: -

NODE: prop:counting-covering#blocks
KIND: route
TITLE: Proposition 4.8 covering part, source route through Lemma 2.2 and the compactness Lemma 4.5
STATEMENT_SOURCE: source/arxiv_version.tex#prop:counting-covering@L1047-L1049
PROOF_SOURCE: source/arxiv_version.tex#prop:counting-covering-proof@L1052-L1096
CONTRACT_ID: src.prop:counting-covering#blocks
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: ||f|| = 1; m >= 1; K = N_{d,f}(m)
SOURCE_QUANTIFIERS: for all delta > 0, exists eps > 0, for all V with dim V <= m
SOURCE_CONCLUSION: E_eps(f,V) is covered by K balls of radius delta
CONSTANT_SCOPE: eps depends on f, m, delta
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:kyfan, lem:blocks
ROUTES: -
ROUTE_FOR: prop:counting-covering
EDGE: lem:kyfan | source/arxiv_version.tex#prop:counting-covering-proof@L1059-L1063 | lambda_{m+1} <= (K+1) eps_k^2 -> 0
EDGE: lem:blocks | source/arxiv_version.tex#prop:counting-covering-proof@L1067-L1075 | block-diagonal limit with rank <= m
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: not used for Proposition 4.8 in Lean (the Lean proof takes prop:counting-covering#riesz)
NOTE: The printed argument for the covering part.

NODE: prop:counting-covering#riesz
KIND: route
TITLE: Proposition 4.8 covering part, Lean route PR-12: spanning subsets of separated configurations with a uniform Riesz bound
STATEMENT_SOURCE: source/arxiv_version.tex#prop:counting-covering@L1047-L1049
PROOF_SOURCE: external:HRTLean-DEVIATIONS#PR-12
CONTRACT_ID: src.prop:counting-covering#riesz
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d >= 1; f != 0
SOURCE_QUANTIFIERS: for all delta > 0, n; exists eta > 0; for all delta-separated z_1..z_n
SOURCE_CONCLUSION: some nonempty S subset of {1..n} has eta sum_S abs(c_i)^2 <= norm(sum_S c_i pi(z_i)f)^2 for all c and n <= N_{d,f}(#S)
CONSTANT_SCOPE: eta depends on f, n, delta
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:chi.4, sec2.1#weyl, ext:strong-continuity, eq:modulus
ROUTES: -
ROUTE_FOR: prop:counting-covering
EDGE: lem:chi.4 | external:HRTLean-DEVIATIONS#PR-12 | decay of V_ff makes cross terms between far groups small
EDGE: sec2.1#weyl | external:HRTLean-DEVIATIONS#PR-12 | translating a configuration multiplies coefficients by unimodular phases
EDGE: ext:strong-continuity | external:HRTLean-DEVIATIONS#PR-12 | Riesz bounds persist near a configuration
EDGE: eq:modulus | external:HRTLean-DEVIATIONS#PR-12 | abs(<pi(z_i)f, pi(z_j)f>) = abs(V_ff(z_j - z_i))
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRT.Provider.exists_spanning_riesz
LEAN_NOTE: strong induction on the index set (as PR-11); bounded configurations by compactness with a finite subcover (HRT.Provider.exists_spanning_riesz_bounded, exists_spanning_subset, eventually_riesz); far groups by riesz_of_split and superadditivity of N_{d,f}
NOTE: Not in the source; added for the Lean proof (ledger row PR-12). Superadditivity (prop:superadd) enters through the owner's DEPS.

NODE: cor:quant#hs
KIND: step
TITLE: dist_HS(P_z, End(V))^2 <= 2 dist(pi(z)f, V)^2 and <P_{z_j}, P_{z_i}>_HS = a_ij
STATEMENT_SOURCE: source/arxiv_version.tex#cor:quant-proof@L1119-L1123
PROOF_SOURCE: source/arxiv_version.tex#cor:quant-proof@L1119-L1123
CONTRACT_ID: src.cor:quant#hs
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: ||f|| = 1; V a subspace with dim <= m
SOURCE_QUANTIFIERS: for all z
SOURCE_CONCLUSION: ||P_z - P_V P_z P_V||_HS^2 = 1 - ||P_V pi(z)f||^4 <= 2 dist(pi(z)f,V)^2; dim End(V) <= m^2
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRT.Provider.infDist_rankOneCoord_sq_le
LEAN_NOTE: route PR-13: rank-one operators as matrices in an orthonormal basis of W = V + span(pi(z_j)f) (rankOneCoord, inner_rankOneCoord gives the HS inner product |<x,y>|^2); End(V) = span of b_s (x) b_t* over an orthonormal basis of V, dim <= (dim V)^2
NOTE: The HS model of the source is replaced in Lean by coordinates in a finite-dimensional space (PR-13).

NODE: cor:quant.dist-sum
KIND: corollary
TITLE: Corollary 4.9 (4.3): sum_i dist(pi(z_i)f,V)^2 >= (N - m^2) beta / 2
STATEMENT_SOURCE: source/arxiv_version.tex#cor:quant@L1110-L1114
PROOF_SOURCE: source/arxiv_version.tex#cor:quant-proof@L1118-L1127
CONTRACT_ID: paper.cor:quant.dist-sum
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: f, kappa, r as in Thm 3.3; N >= 2; delta > 0; Z delta-separated; dim V <= m; m^2 < N
SOURCE_QUANTIFIERS: f, kappa, r, N, delta, Z, V, m
SOURCE_CONCLUSION: sum_i dist(pi(z_i)f,V)^2 >= (N - m^2) beta(d,N,r,kappa,delta)/2
CONSTANT_SCOPE: none
FROZEN_FILE: HRTLean/Frozen/Cor49Ineq.lean
FROZEN_DECL: HRT.sum_infDist_sq_ge_gramBeta
FROZEN_ANCHOR_ID: sum_infDist_sq_ge_gramBeta_v1
FROZEN_ABI_SHA256: 857e969f41a9e6567e1cdd48e3e09e667bd9af60bdffa41073badc85f6ab1c8c
DEPS: thm:gram-projections, lem:kyfan, cor:quant#hs
ROUTES: -
ROUTE_FOR: -
EDGE: thm:gram-projections | source/arxiv_version.tex#cor:quant-proof@L1119-L1119 | A >= beta I_N, so lambda_i(A) >= beta
EDGE: lem:kyfan | source/arxiv_version.tex#cor:quant-proof@L1124-L1125 | Ky Fan in the HS space with subspace End(V) of dim <= m^2
EDGE: cor:quant#hs | source/arxiv_version.tex#cor:quant-proof@L1121-L1123 | per-shift HS distance bound
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED
LEAN_REF: HRT.sum_infDist_sq_ge_gramBeta
LEAN_NOTE: sealed 2026-12-19 (by exact HRT.Provider.sum_infDist_sq_ge_gramBeta hd f hf hκ0 hκ1 hr hfr hN hδ Z hZ V hV hmN); HRT.Provider.sum_infDist_sq_ge_of_posSemidef applied to the frozen thm:gram-projections; route PR-13 for cor:quant#hs
NOTE: -

NODE: cor:quant.in-particular
KIND: corollary
TITLE: Corollary 4.9 (second part): delta-separated subsets of E_eps have at most m^2 points
STATEMENT_SOURCE: source/arxiv_version.tex#cor:quant@L1115-L1115
PROOF_SOURCE: source/arxiv_version.tex#cor:quant-proof@L1129-L1129
CONTRACT_ID: paper.cor:quant.in-particular
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: f, kappa, r as in Thm 3.3; m >= 1; delta > 0; N = m^2 + 1
SOURCE_QUANTIFIERS: m, kappa, r, delta; then f, V, S
SOURCE_CONCLUSION: exists eps = eps(d,N,r,kappa,delta) > 0: every delta-separated subset of E_eps(f,V) has <= m^2 points
CONSTANT_SCOPE: none
FROZEN_FILE: HRTLean/Frozen/Cor49Card.lean
FROZEN_DECL: HRT.card_le_of_separated_subset_effExceptionalSet
FROZEN_ANCHOR_ID: card_le_of_separated_subset_effExceptionalSet_v1
FROZEN_ABI_SHA256: c392462aab97daf7fac1280bded439cea5f15e307e07f1390fbe2477df204e8a
DEPS: cor:quant.dist-sum, thm:gram-projections
ROUTES: -
ROUTE_FOR: -
EDGE: cor:quant.dist-sum | source/arxiv_version.tex#cor:quant-proof@L1129-L1129 | dist-sum with N = m^2 + 1 contradicts N eps^2 = beta/4
EDGE: thm:gram-projections | source/arxiv_version.tex#cor:quant-proof@L1129-L1129 | beta > 0, so eps = sqrt(beta/(4N)) > 0
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED
LEAN_REF: HRT.card_le_of_separated_subset_effExceptionalSet
LEAN_NOTE: sealed 2026-12-19 (by exact HRT.Provider.card_le_of_separated_subset_effExceptionalSet hd hm hκ0 hκ1 hr hδ); source route, eps = sqrt(beta/(4N)); beta > 0 by HRT.gramBeta_pos; uses the frozen cor:quant.dist-sum at N = m^2 + 1
NOTE: Split from cor:quant by ruling R12 (INDEPENDENT_BY_AUTHOR); eps uniform in f and V.

NODE: cor:measure#beta
KIND: step
TITLE: beta(delta) >= beta(1) delta^{2 m^2} for 0 < delta <= 1 (N = m^2 + 1)
STATEMENT_SOURCE: source/arxiv_version.tex#cor:measure-proof@L1142-L1145
PROOF_SOURCE: source/arxiv_version.tex#cor:measure-proof@L1142-L1145
CONTRACT_ID: src.cor:measure#beta
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: N = m^2 + 1; r, kappa > 0
SOURCE_QUANTIFIERS: for all delta in (0,1]
SOURCE_CONCLUSION: beta(d,N,r,kappa,delta) >= beta(d,N,r,kappa,1) delta^{2 m^2}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRT.gramBeta_one_mul_pow_le
LEAN_NOTE: stated for every N >= 1 as beta(1) delta^{2(N-1)} <= beta(delta) on 0 < delta <= 1, via (1 + a/delta) delta <= 1 + a with a = dN/(2r); N = m^2 + 1 in the provider
NOTE: -

NODE: cor:measure
KIND: theorem
TITLE: Theorem 4.10 (Theorem B): E_eps(f,V) covered by m^2 balls of radius (eps/eps_0)^{1/m^2}; |E_eps| <= C eps^{2d/m^2}
STATEMENT_SOURCE: source/arxiv_version.tex#cor:measure@L1134-L1139
PROOF_SOURCE: source/arxiv_version.tex#cor:measure-proof@L1141-L1164
CONTRACT_ID: paper.cor:measure
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: kappa, r as in (eq:radius); dim V <= m; m >= 2
SOURCE_QUANTIFIERS: d, m, r, kappa; then f, V, eps
SOURCE_CONCLUSION: covering by <= m^2 balls of radius (eps/eps_0)^{1/m^2}; |E_eps(f,V)| <= C eps^{2d/m^2}
CONSTANT_SCOPE: none
FROZEN_FILE: HRTLean/Frozen/Thm410.lean
FROZEN_DECL: HRT.effExceptionalSet_cover_volume
FROZEN_ANCHOR_ID: effExceptionalSet_cover_volume_v1
FROZEN_ABI_SHA256: d8553681227ad5cb17025e01a656bd95a0433a3a3fa11960861321f27cc4a9b1
DEPS: cor:quant.dist-sum, cor:measure#beta, sec4#packing, sec4#ballvol
ROUTES: -
ROUTE_FOR: -
EDGE: cor:quant.dist-sum | source/arxiv_version.tex#cor:measure-proof@L1155-L1157 | sum dist^2 >= beta(delta)/2
EDGE: cor:measure#beta | source/arxiv_version.tex#cor:measure-proof@L1146-L1148 | beta(delta) >= 4 N eps^2 for delta = (eps/eps_0)^{1/m^2}
EDGE: sec4#packing | source/arxiv_version.tex#cor:measure-proof@L1161-L1161 | maximal separated subset has <= m^2 points
EDGE: sec4#ballvol | source/arxiv_version.tex#cor:measure-proof@L1161-L1164 | volume of m^2 balls
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED
LEAN_REF: HRT.effExceptionalSet_cover_volume
LEAN_NOTE: sealed 2026-12-19 (by exact HRT.Provider.effExceptionalSet_cover_volume hd hm hr hκ0 hκ1); source route with N = m^2 + 1, b = beta(1), eps_0 = (b/(4N))^{1/2}, delta = (eps/eps_0)^{1/m^2}, C = m^2 abs(B(0,1)) eps_0^{-2d/m^2}; separation step HRT.Provider.card_le_of_gramBeta consumes the sealed frozen cor:quant.dist-sum
NOTE: Theorem B (L179-L184) is this statement at kappa = 1/2 (ruling R12); not a separate anchor.

NODE: sec4.1#gauss-norm
KIND: claim
TITLE: The Gaussian window g_d(x) = 2^{d/4} e^{-pi|x|^2} has norm 1
STATEMENT_SOURCE: source/arxiv_version.tex#sec:gauss@L874-L876
PROOF_SOURCE: source/arxiv_version.tex#sec:gauss@L874-L876
CONTRACT_ID: paper.def.gaussWin.norm
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d >= 0
SOURCE_QUANTIFIERS: for all d
SOURCE_CONCLUSION: ||g_d||_{L^2} = 1
CONSTANT_SCOPE: none
FROZEN_FILE: HRTLean/Frozen/NormGaussWin.lean
FROZEN_DECL: HRT.norm_gaussWin
FROZEN_ANCHOR_ID: norm_gaussWin_v1
FROZEN_ABI_SHA256: 5636dc8e6a43a38b402633b98c0c3a22fa9b3029a89e9502625b2f7ed23241c0
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED
LEAN_REF: HRT.norm_gaussWin
LEAN_NOTE: sealed at freeze 2026-12-19 (by exact HRT.Provider.norm_gaussWin d); Gaussian integral via GaussianFourier.integral_rexp_neg_mul_sq_norm
NOTE: Definitions gaussWin and thetaGauss are frozen definition anchors (ruling R13).

NODE: eq:hermite-coef
KIND: display
TITLE: Hermite coefficients of rho(z)g_d: <rho(z)g_d, h_alpha> = e^{-|zeta|^2/2} zeta^alpha / sqrt(alpha!)
STATEMENT_SOURCE: source/arxiv_version.tex#eq:hermite-coef@L900-L902
PROOF_SOURCE: external:Fo89#ch1
CONTRACT_ID: src.eq:hermite-coef
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z = (a,b), zeta = sqrt(pi)(a + ib)
SOURCE_QUANTIFIERS: for all z, alpha
SOURCE_CONCLUSION: <rho(z)g_d, h_alpha> = e^{-|zeta|^2/2} zeta^alpha/sqrt(alpha!)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: REPLACED_BY_ROUTE
LEAN_REF: -
LEAN_NOTE: not used in Lean: routes PR-15, PR-16, PR-17 avoid Hermite functions
NOTE: Cited as standard ([Fo89, Ch. 1], [Gr01, Ch. 3]). Not a proof obligation unless a printed route is chosen.

NODE: eq:fock-orth
KIND: display
TITLE: Orthogonality of monomials in the Fock space L^2(C^d, mu_d)
STATEMENT_SOURCE: source/arxiv_version.tex#eq:fock-orth@L904-L906
PROOF_SOURCE: external:Fo89#ch1
CONTRACT_ID: src.eq:fock-orth
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d mu_d = pi^{-d} e^{-|eta|^2} d eta
SOURCE_QUANTIFIERS: for all alpha, alpha'
SOURCE_CONCLUSION: int eta^alpha conj(eta^{alpha'}) d mu_d = alpha! delta
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: REPLACED_BY_ROUTE
LEAN_REF: -
LEAN_NOTE: not used in Lean (route PR-15)
NOTE: Cited as standard ([Fo89, Ch. 1], [Gr01, Ch. 3]).

NODE: eq:Rk
KIND: display
TITLE: R_n(s) = 1 - e^{-s} sum_{l<n} s^l/l! <= s^n/n!
STATEMENT_SOURCE: source/arxiv_version.tex#eq:Rk@L932-L935
PROOF_SOURCE: source/arxiv_version.tex#eq:Rk@L932-L935
CONTRACT_ID: src.eq:Rk
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n >= 1, s >= 0
SOURCE_QUANTIFIERS: for all n, s
SOURCE_CONCLUSION: R_n(s) = (1/(n-1)!) int_0^s e^{-tau} tau^{n-1} d tau <= s^n/n!
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: REPLACED_BY_ROUTE
LEAN_REF: -
LEAN_NOTE: not used in Lean (routes PR-16, PR-17)
NOTE: -

NODE: ext:poincare-separation
KIND: external
TITLE: Poincare separation theorem (Cauchy interlacing for compressions)
STATEMENT_SOURCE: external:standard#poincare-separation
PROOF_SOURCE: external:standard#poincare-separation
CONTRACT_ID: src.ext:poincare-separation
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: G Hermitian N x N; G' a k x k principal submatrix
SOURCE_QUANTIFIERS: for all G, k
SOURCE_CONCLUSION: lambda_k(G) >= lambda_min(G')
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRT.le_gramEig_of_riesz_on
LEAN_NOTE: proved for the form used: a Riesz bound on coefficient vectors supported on k + 1 indices bounds lambda_{k+1}(G) below; no axioms
NOTE: Named without citation at L926. Must be proved in Lean (EXTERNAL_POLICY).

NODE: sec4.1#gauss-moments
KIND: step
TITLE: Explicit Gaussian Gram formula and moment expansion of norm(sum_j c_j pi(z_j)g_d)^2
STATEMENT_SOURCE: external:HRTLean-DEVIATIONS#PR-15
PROOF_SOURCE: external:HRTLean-DEVIATIONS#PR-15
CONTRACT_ID: src.sec4.1#gauss-moments
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z_1..z_N in R^{2d}; c in C^N
SOURCE_QUANTIFIERS: for all N, Z, c
SOURCE_CONCLUSION: <pi(w)g_d, pi(z)g_d> = conj u(z) u(w) e^{-pi abs(z)^2/2 - pi abs(w)^2/2} e^{pi <Z,W>}; norm(F)^2 = sum_l pi^l/l! sum_kappa abs(moment_kappa)^2
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRT.Gauss.inner_tfShift_gaussWin, HRT.Gauss.norm_sq_sum_eq, HRT.Gauss.hasSum_mom
LEAN_NOTE: Gaussian integral (GaussianFourier) and the exponential series over index tuples kappa : Fin l -> Fin d
NOTE: Not in the source; shared by routes PR-15, PR-16 and PR-18.

NODE: prop:gauss-eig#hermite
KIND: route
TITLE: Proposition 4.2 (eq:gauss-k), source route: Hermite dual vectors u_i, Fock norm and Holder
STATEMENT_SOURCE: source/arxiv_version.tex#prop:gauss-eig@L884-L888
PROOF_SOURCE: source/arxiv_version.tex#prop:gauss-eig-proof@L910-L926
CONTRACT_ID: src.prop:gauss-eig#hermite
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z delta-separated, N >= 1
SOURCE_QUANTIFIERS: for all N, delta, Z
SOURCE_CONCLUSION: |c_i|^2 <= Theta_{N-1}(delta) <Gc, c>
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:hermite-coef, eq:fock-orth, sec2.1#weyl
ROUTES: -
ROUTE_FOR: prop:gauss-eig.lower
EDGE: eq:hermite-coef | source/arxiv_version.tex#prop:gauss-eig-proof@L915-L918 | <rho(z_j - z_i)g_d, u_i> = delta_ij
EDGE: eq:fock-orth | source/arxiv_version.tex#prop:gauss-eig-proof@L920-L924 | norm(u_i)^2 = int abs(p_i)^2 d mu_d <= Theta_{N-1}(delta)
EDGE: sec2.1#weyl | source/arxiv_version.tex#prop:gauss-eig-proof@L917-L917 | pi(z_i)^* pi(z_j) is a unimodular multiple of rho(z_j - z_i)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: not used in Lean (the Lean proof takes prop:gauss-eig#moments)
NOTE: The printed argument.

NODE: prop:gauss-eig#moments
KIND: route
TITLE: Proposition 4.2 (eq:gauss-k), Lean route PR-15: explicit Gaussian Gram formula, moment expansion, Cauchy-Schwarz
STATEMENT_SOURCE: source/arxiv_version.tex#prop:gauss-eig@L884-L888
PROOF_SOURCE: external:HRTLean-DEVIATIONS#PR-15
CONTRACT_ID: src.prop:gauss-eig#moments
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z delta-separated, N >= 1
SOURCE_QUANTIFIERS: for all N, delta, Z, c
SOURCE_CONCLUSION: |c_i|^2 <= Theta_{N-1}(delta) ||sum_j c_j pi(z_j)g_d||^2
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec4.1#gauss-moments, sec2.1#weyl
ROUTES: -
ROUTE_FOR: prop:gauss-eig.lower
EDGE: sec4.1#gauss-moments | external:HRTLean-DEVIATIONS#PR-15 | norm(F)^2 as a weighted sum of squared moments
EDGE: sec2.1#weyl | external:HRTLean-DEVIATIONS#PR-15 | translate z_i to 0; unimodular phases
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRT.Gauss.norm_sq_coeff_le, HRT.Gauss.inner_tfShift_gaussWin, HRT.Gauss.norm_sq_le_theta
LEAN_NOTE: Gaussian integral for <pi(w)g_d, pi(z)g_d>; exp series over index tuples gives the moments; p_i expanded over subsets; Cauchy-Schwarz
NOTE: Not in the source; added for the Lean proof (ledger row PR-15).

NODE: prop:gauss-eig.lower
KIND: proposition
TITLE: Proposition 4.2 (eq:gauss-k): lambda_k(G_{g_d}(Z)) >= 1/(k Theta_{k-1}(delta)); c(k) delta^{2k-2} for delta <= 1
STATEMENT_SOURCE: source/arxiv_version.tex#prop:gauss-eig@L884-L889
PROOF_SOURCE: source/arxiv_version.tex#prop:gauss-eig-proof@L910-L926
CONTRACT_ID: paper.prop:gauss-eig.lower
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: N >= 1; delta > 0; Z delta-separated
SOURCE_QUANTIFIERS: for all N, delta, Z, 1 <= k <= N
SOURCE_CONCLUSION: lambda_k >= (k Theta_{k-1}(delta))^{-1}; lambda_k >= c(k) delta^{2k-2} for delta <= 1
CONSTANT_SCOPE: none
FROZEN_FILE: HRTLean/Frozen/Prop42Lower.lean
FROZEN_DECL: HRT.inv_le_gramEig_gaussWin
FROZEN_ANCHOR_ID: inv_le_gramEig_gaussWin_v1
FROZEN_ABI_SHA256: 909faafe1d047e4266c4f36c455beffee64d91d4ccbeb855c8b6a480c8a7428f
DEPS: sec2.3#gram-eig, ext:poincare-separation
ROUTES: prop:gauss-eig#hermite, prop:gauss-eig#moments
ROUTE_FOR: -
EDGE: prop:gauss-eig#hermite | source/arxiv_version.tex#prop:gauss-eig-proof@L910-L926 | coefficient bound, source route
EDGE: prop:gauss-eig#moments | external:HRTLean-DEVIATIONS#PR-15 | coefficient bound, Lean route
EDGE: sec2.3#gram-eig | source/arxiv_version.tex#prop:gauss-eig-proof@L926-L926 | eigenvalues of G nonincreasing
EDGE: ext:poincare-separation | source/arxiv_version.tex#prop:gauss-eig-proof@L926-L926 | k x k principal submatrices and the Poincare separation theorem
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED
LEAN_REF: HRT.inv_le_gramEig_gaussWin
LEAN_NOTE: sealed 2026-12-19 (by exact HRT.Provider.inv_le_gramEig_gaussWin hd hδ Z hZ k); route PR-15 (prop:gauss-eig#moments) for the coefficient bound, HRT.le_gramEig_of_riesz_on (ext:poincare-separation) for k < N; delta <= 1 bound from HRT.Gauss.thetaGauss_le
NOTE: Split from (eq:gauss-order) by ruling R14 (INDEPENDENT_BY_AUTHOR).

NODE: prop:gauss-eig.order#hermite
KIND: route
TITLE: Proposition 4.2 (eq:gauss-order), source route: Hermite span V_{k-1}, (eq:Rk) and Lemma 2.2
STATEMENT_SOURCE: source/arxiv_version.tex#prop:gauss-eig@L888-L892
PROOF_SOURCE: source/arxiv_version.tex#prop:gauss-eig-proof@L928-L938
CONTRACT_ID: src.prop:gauss-eig.order#hermite
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 2 <= k <= N; 0 < delta <= 1
SOURCE_QUANTIFIERS: for all N, k, delta
SOURCE_CONCLUSION: lambda_k(G(Z)) <= pi^{k-1}/(k-1)! (sum_j j^{2k-2}) delta^{2k-2}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:hermite-coef, eq:Rk, lem:kyfan
ROUTES: -
ROUTE_FOR: prop:gauss-eig.order
EDGE: eq:hermite-coef | source/arxiv_version.tex#prop:gauss-eig-proof@L928-L931 | dist(pi(t e_1,0)g_d, V_{k-1})^2 = R_{k-1}(pi t^2)
EDGE: eq:Rk | source/arxiv_version.tex#prop:gauss-eig-proof@L932-L935 | R_n(s) <= s^n/n!
EDGE: lem:kyfan | source/arxiv_version.tex#prop:gauss-eig-proof@L936-L938 | Lemma 2.2 with m = k - 1
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: not used in Lean (the Lean proof takes prop:gauss-eig.order#moments)
NOTE: The printed argument.

NODE: prop:gauss-eig.order#moments
KIND: route
TITLE: Proposition 4.2 (eq:gauss-order), Lean route PR-16: moment-kernel constraint and Courant-Fischer upper half
STATEMENT_SOURCE: source/arxiv_version.tex#prop:gauss-eig@L888-L892
PROOF_SOURCE: external:HRTLean-DEVIATIONS#PR-16
CONTRACT_ID: src.prop:gauss-eig.order#moments
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 2 <= k <= N; 0 < delta <= 1
SOURCE_QUANTIFIERS: for all N, k, delta (C chosen before d)
SOURCE_CONCLUSION: lambda_k(G(Z)) <= N e^{pi N^2} delta^{2k-2} for z_j = (j delta e_1, 0)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec4.1#gauss-moments
ROUTES: -
ROUTE_FOR: prop:gauss-eig.order
EDGE: sec4.1#gauss-moments | external:HRTLean-DEVIATIONS#PR-16 | moment expansion of norm(sum c_j pi(z_j)g_d)^2
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRT.Gauss.gramEig_lineConf_le, HRT.gramEig_le_of_bound_on
LEAN_NOTE: Courant-Fischer upper half proved in Lean; the k - 1 constraints kill the moments of order < k - 1
NOTE: Not in the source; added for the Lean proof (ledger row PR-16).

NODE: prop:gauss-eig.order
KIND: proposition
TITLE: Proposition 4.2 (eq:gauss-order): inf_Z lambda_k(G_{g_d}(Z)) <= C delta^{2k-2}
STATEMENT_SOURCE: source/arxiv_version.tex#prop:gauss-eig@L888-L892
PROOF_SOURCE: source/arxiv_version.tex#prop:gauss-eig-proof@L928-L938
CONTRACT_ID: paper.prop:gauss-eig.order
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 2 <= k <= N
SOURCE_QUANTIFIERS: for all N, k; exists C(N,k); for all d, 0 < delta <= 1; exists Z
SOURCE_CONCLUSION: some delta-separated Z of N points has lambda_k(G_{g_d}(Z)) <= C delta^{2k-2}
CONSTANT_SCOPE: C depends on N and k only
FROZEN_FILE: HRTLean/Frozen/Prop42Order.lean
FROZEN_DECL: HRT.exists_gramEig_gaussWin_le
FROZEN_ANCHOR_ID: exists_gramEig_gaussWin_le_v1
FROZEN_ABI_SHA256: fc6c68f8fc2379937f2a892ce1b6def78ddc78d5c49688b3f66231aba61085cd
DEPS: sec2.3#gram-eig
ROUTES: prop:gauss-eig.order#hermite, prop:gauss-eig.order#moments
ROUTE_FOR: -
EDGE: prop:gauss-eig.order#hermite | source/arxiv_version.tex#prop:gauss-eig-proof@L928-L938 | upper bound, source route
EDGE: prop:gauss-eig.order#moments | external:HRTLean-DEVIATIONS#PR-16 | upper bound, Lean route
EDGE: sec2.3#gram-eig | source/arxiv_version.tex#prop:gauss-eig-proof@L938-L938 | eigenvalue indexing
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED
LEAN_REF: HRT.exists_gramEig_gaussWin_le
LEAN_NOTE: sealed 2026-12-19 (by exact HRT.Provider.exists_gramEig_gaussWin_le hk hkN); route PR-16 (prop:gauss-eig.order#moments), C = N e^{pi N^2}, configuration HRT.Gauss.lineConf
NOTE: Existential form of (eq:gauss-order) (ruling R14).

NODE: cor:gauss-measure.bound
KIND: theorem
TITLE: Theorem 4.3 (Theorem C): E_eps(g_d,V) covered by m balls of radius (eps/eps_0)^{1/m}; |E_eps| <= C eps^{2d/m}
STATEMENT_SOURCE: source/arxiv_version.tex#cor:gauss-measure@L944-L949
PROOF_SOURCE: source/arxiv_version.tex#cor:gauss-measure-proof@L952-L958
CONTRACT_ID: paper.cor:gauss-measure.bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m >= 2; dim V <= m
SOURCE_QUANTIFIERS: for all m; exists eps_0(m); for all d; exists C(d,m); for all V, eps
SOURCE_CONCLUSION: covering by <= m balls of radius (eps/eps_0)^{1/m}; |E_eps(g_d,V)| <= C eps^{2d/m}
CONSTANT_SCOPE: eps_0 depends on m only; C depends on d and m
FROZEN_FILE: HRTLean/Frozen/Thm43.lean
FROZEN_DECL: HRT.effExceptionalSet_gaussWin_cover_volume
FROZEN_ANCHOR_ID: effExceptionalSet_gaussWin_cover_volume_v1
FROZEN_ABI_SHA256: 2c11f78a31e2ddc5b50f39ae8b7c728fe3c43182777675dc078b8f492e7282a9
DEPS: prop:gauss-eig.lower, lem:kyfan, sec4#packing, sec4#ballvol
ROUTES: -
ROUTE_FOR: -
EDGE: prop:gauss-eig.lower | source/arxiv_version.tex#cor:gauss-measure-proof@L953-L955 | lambda_{m+1} >= delta^{2m}/((m+1) Theta_m(1))
EDGE: lem:kyfan | source/arxiv_version.tex#cor:gauss-measure-proof@L955-L955 | lambda_{m+1} <= sum_j dist(pi(z_j)g_d, V)^2
EDGE: sec4#packing | source/arxiv_version.tex#cor:gauss-measure-proof@L957-L957 | maximal separated subset has <= m points
EDGE: sec4#ballvol | source/arxiv_version.tex#cor:gauss-measure-proof@L957-L957 | volume of m balls
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED
LEAN_REF: HRT.effExceptionalSet_gaussWin_cover_volume
LEAN_NOTE: sealed 2026-12-19 (by exact HRT.Provider.effExceptionalSet_gaussWin_cover_volume hm); source route with eps_0 = (2(m+1)^2 Theta_m(1))^{-1/2}, delta = (eps/eps_0)^{1/m}; consumes the sealed frozen prop:gauss-eig.lower and lem:kyfan (HRT.Provider.card_le_of_gauss)
NOTE: Theorem C (L190-L196). Split from the sharpness claim by ruling R15.

NODE: rem:sharp
KIND: route
TITLE: Theorem 4.3 sharpness, source route (Remark 4.4): exact dist(pi(z)g_1, V_m)^2 = R_m(pi|z|^2)
STATEMENT_SOURCE: source/arxiv_version.tex#rem:sharp@L960-L969
PROOF_SOURCE: source/arxiv_version.tex#rem:sharp@L960-L969
CONTRACT_ID: src.rem:sharp
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d = 1; V_m = span{h_0..h_{m-1}}
SOURCE_QUANTIFIERS: for all m
SOURCE_CONCLUSION: |E_eps(g_1,V_m)| = t_eps ~ (m!)^{1/m} eps^{2/m}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:hermite-coef, eq:Rk
ROUTES: -
ROUTE_FOR: cor:gauss-measure.sharp
EDGE: eq:hermite-coef | source/arxiv_version.tex#rem:sharp@L961-L964 | dist^2 = R_m(pi abs(z)^2)
EDGE: eq:Rk | source/arxiv_version.tex#rem:sharp@L964-L964 | R_m increasing, R_m(s)/s^m -> 1/m!
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: not used in Lean (the Lean proof takes cor:gauss-measure.sharp#taylor)
NOTE: The printed argument.

NODE: cor:gauss-measure.sharp#taylor
KIND: route
TITLE: Theorem 4.3 sharpness, Lean route PR-17: Taylor polynomial of e^{2 pi (a+ib) t} times g_1 in V_m
STATEMENT_SOURCE: source/arxiv_version.tex#rem:sharp@L960-L969
PROOF_SOURCE: external:HRTLean-DEVIATIONS#PR-17
CONTRACT_ID: src.cor:gauss-measure.sharp#taylor
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d = 1; V_m = span{t^l g_1 : l < m}
SOURCE_QUANTIFIERS: for all m, |z| <= 1
SOURCE_CONCLUSION: dist(pi(z)g_1, V_m)^2 <= K (2 pi |z|)^{2m}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: cor:gauss-measure.sharp
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRT.Gauss.norm_sub_vz_sq_le, HRT.Gauss.finrank_polyV
LEAN_NOTE: explicit integrable dominating function for the Taylor remainder; dim V_m = m from finiteness of polynomial zero sets
NOTE: Not in the source; added for the Lean proof (ledger row PR-17).

NODE: cor:gauss-measure.sharp
KIND: claim
TITLE: Theorem 4.3, d = 1: some m-dimensional V has |E_eps(g_1,V)| >= c eps^{2/m}
STATEMENT_SOURCE: source/arxiv_version.tex#cor:gauss-measure@L950-L950
PROOF_SOURCE: source/arxiv_version.tex#rem:sharp@L960-L969
CONTRACT_ID: paper.cor:gauss-measure.sharp
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d = 1; m >= 2
SOURCE_QUANTIFIERS: for all m; exists V, c, eps_1; for all 0 < eps <= eps_1
SOURCE_CONCLUSION: dim V = m and |E_eps(g_1,V)| >= c eps^{2/m}
CONSTANT_SCOPE: none
FROZEN_FILE: HRTLean/Frozen/Thm43Sharp.lean
FROZEN_DECL: HRT.exists_le_volume_effExceptionalSet_gaussWin
FROZEN_ANCHOR_ID: exists_le_volume_effExceptionalSet_gaussWin_v1
FROZEN_ABI_SHA256: a12f06f477050afa46c866bb96ae4d11254fc4f47cec39984c3f6645c3d93b63
DEPS: -
ROUTES: rem:sharp, cor:gauss-measure.sharp#taylor
ROUTE_FOR: -
EDGE: rem:sharp | source/arxiv_version.tex#rem:sharp@L960-L969 | lower bound, source route
EDGE: cor:gauss-measure.sharp#taylor | external:HRTLean-DEVIATIONS#PR-17 | lower bound, Lean route
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED
LEAN_REF: HRT.exists_le_volume_effExceptionalSet_gaussWin
LEAN_NOTE: sealed 2026-12-19 (by exact HRT.Provider.exists_le_volume_effExceptionalSet_gaussWin hm); route PR-17 (cor:gauss-measure.sharp#taylor), V = HRT.Gauss.polyV m
NOTE: Sharpness of the exponent 2/m (ruling R15); the asymptotics t_eps of Remark 4.4 are not frozen.

NODE: ext:hrt96
KIND: external
TITLE: Finite Gabor systems of the Gaussian are linearly independent
STATEMENT_SOURCE: external:HRT96#gauss
PROOF_SOURCE: external:HRT96#gauss
CONTRACT_ID: src.ext:hrt96
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: lambda_1..lambda_m distinct in R^{2d}
SOURCE_QUANTIFIERS: for all m, lambda
SOURCE_CONCLUSION: pi(lambda_j)g_d linearly independent
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRT.Gauss.norm_sq_coeff_le_gen
LEAN_NOTE: |c_i|^2 <= 4^{N-1} N! prod_j max(1, dist(z_j,z_i)^{-2}) ||sum_j c_j pi(z_j)g_d||^2 (route PR-18); no axioms
NOTE: Cited at L876 and L1397 as [HRT96]. Must be proved in Lean (EXTERNAL_POLICY; ruling R18).

NODE: eq:first-order
KIND: display
TITLE: dist(pi(z_0+z)f, V) = ||(I - P_V) L_z g|| + o(|z|)
STATEMENT_SOURCE: source/arxiv_version.tex#eq:first-order@L1344-L1347
PROOF_SOURCE: source/arxiv_version.tex#subsec:schwartz-local@L1308-L1347
CONTRACT_ID: src.eq:first-order
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: f in H^1, |x| f in L^2; z_0 in E(f,V)
SOURCE_QUANTIFIERS: for all z -> 0
SOURCE_CONCLUSION: first-order expansion of the distance
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: REPLACED_BY_ROUTE
LEAN_REF: -
LEAN_NOTE: not used in Lean: routes PR-18 and PR-19 prove differentiability of z -> pi(z_0+z)f directly; not frozen as a statement (S-4)
NOTE: -

NODE: ext:exppoly-indep
KIND: external
TITLE: The functions x^gamma e^{w.x} (gamma in N_0^d, w in C^d) are linearly independent on R^d
STATEMENT_SOURCE: external:standard#exppoly-indep
PROOF_SOURCE: external:standard#exppoly-indep
CONTRACT_ID: src.ext:exppoly-indep
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: distinct pairs (gamma, w)
SOURCE_QUANTIFIERS: for all finite families
SOURCE_CONCLUSION: linear independence
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: REPLACED_BY_ROUTE
LEAN_REF: -
LEAN_NOTE: not used in Lean (route PR-18)
NOTE: Stated without citation at L1399.

NODE: prop:gauss-nondeg#source
KIND: route
TITLE: Proposition 5.5, source route: [HRT96], (eq:first-order) and independence of x^gamma e^{w.x}
STATEMENT_SOURCE: source/arxiv_version.tex#prop:gauss-nondeg@L1392-L1394
PROOF_SOURCE: source/arxiv_version.tex#prop:gauss-nondeg-proof@L1396-L1402
CONTRACT_ID: src.prop:gauss-nondeg#source
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: lambda_j distinct; V = span pi(lambda_j)g_d
SOURCE_QUANTIFIERS: for all Lambda
SOURCE_CONCLUSION: E(g_d,V) = Lambda; M_lambda positive definite
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:hrt96, eq:first-order, ext:exppoly-indep
ROUTES: -
ROUTE_FOR: prop:gauss-nondeg
EDGE: ext:hrt96 | source/arxiv_version.tex#prop:gauss-nondeg-proof@L1397-L1397 | E(g_d,V) = Lambda by linear independence
EDGE: eq:first-order | source/arxiv_version.tex#prop:gauss-nondeg-proof@L1397-L1397 | <M z, z>^{1/2} = lim t^{-1} dist(pi(lambda_i + t z)g_d, V)
EDGE: ext:exppoly-indep | source/arxiv_version.tex#prop:gauss-nondeg-proof@L1398-L1401 | 2 pi (a+ib).x = sum c_j e^{...} forces z = 0
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: not used in Lean (the Lean proof takes prop:gauss-nondeg#coeff)
NOTE: The printed argument.

NODE: prop:gauss-nondeg#coeff
KIND: route
TITLE: Proposition 5.5, Lean route PR-18: coefficient bound, explicit L^2 derivative, o(s) contradiction
STATEMENT_SOURCE: source/arxiv_version.tex#prop:gauss-nondeg@L1392-L1394
PROOF_SOURCE: external:HRTLean-DEVIATIONS#PR-18
CONTRACT_ID: src.prop:gauss-nondeg#coeff
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Lambda finite; V = gaborSpan g_d Lambda
SOURCE_QUANTIFIERS: for all Lambda, w in Lambda
SOURCE_CONCLUSION: E(g_d,V) = Lambda; z -> pi(w+z)g_d differentiable at 0; M_w positive definite
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:hrt96, sec4.1#gauss-moments, sec2.1#weyl
ROUTES: -
ROUTE_FOR: prop:gauss-nondeg
EDGE: ext:hrt96 | external:HRTLean-DEVIATIONS#PR-18 | coefficient bound with unequal distances
EDGE: sec4.1#gauss-moments | external:HRTLean-DEVIATIONS#PR-18 | moment expansion behind the coefficient bound
EDGE: sec2.1#weyl | external:HRTLean-DEVIATIONS#PR-18 | pi(w+z) = phase pi(w) pi(z) for the derivative at w
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRT.Gauss.exceptionalSet_gaborSpan_gauss, HRT.Gauss.differentiableAt_tfShift_add, HRT.Gauss.posDef_nondegMatrix_gauss
LEAN_NOTE: derivative at 0 is 2 pi ((a+ib).x) g_d with ||pi(h)g_d - g_d - D_0 h||^2 <= K |h|^4 for |h| <= 1
NOTE: Not in the source; added for the Lean proof (ledger row PR-18).

NODE: prop:gauss-nondeg
KIND: proposition
TITLE: Proposition 5.5: for V spanned by distinct Gaussian shifts, E(g_d,V) = Lambda and every M_lambda is positive definite
STATEMENT_SOURCE: source/arxiv_version.tex#prop:gauss-nondeg@L1392-L1394
PROOF_SOURCE: source/arxiv_version.tex#prop:gauss-nondeg-proof@L1396-L1402
CONTRACT_ID: paper.prop:gauss-nondeg
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d >= 1; Lambda finite (distinct points); V = span{pi(lambda)g_d : lambda in Lambda}
SOURCE_QUANTIFIERS: for all d, Lambda
SOURCE_CONCLUSION: E(g_d,V) = Lambda; for lambda in Lambda, z -> pi(lambda+z)g_d differentiable at 0 and M_lambda positive definite
CONSTANT_SCOPE: none
FROZEN_FILE: HRTLean/Frozen/Prop55.lean
FROZEN_DECL: HRT.exceptionalSet_gaborSpan_gaussWin
FROZEN_ANCHOR_ID: exceptionalSet_gaborSpan_gaussWin_v1
FROZEN_ABI_SHA256: d0f78742122469ea2f54e651e7368179b7fdea73ef4d5a94fbd19cc24f46fea8
DEPS: -
ROUTES: prop:gauss-nondeg#source, prop:gauss-nondeg#coeff
ROUTE_FOR: -
EDGE: prop:gauss-nondeg#source | source/arxiv_version.tex#prop:gauss-nondeg-proof@L1396-L1402 | source route
EDGE: prop:gauss-nondeg#coeff | external:HRTLean-DEVIATIONS#PR-18 | Lean route
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED
LEAN_REF: HRT.exceptionalSet_gaborSpan_gaussWin
LEAN_NOTE: sealed 2026-12-19 (by exact HRT.Provider.exceptionalSet_gaborSpan_gaussWin hd Λ); route PR-18 (prop:gauss-nondeg#coeff)
NOTE: Stated for every finite Lambda, any m (ruling R17); M_lambda is the frozen definition nondegMatrix (ruling R16).

NODE: ext:lojasiewicz
KIND: external
TITLE: Lojasiewicz gradient inequality for real-analytic functions
STATEMENT_SOURCE: external:Loj63#gradient-inequality
PROOF_SOURCE: external:Loj63#gradient-inequality
CONTRACT_ID: src.ext:lojasiewicz
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: phi real analytic near x_0; phi(x_0) = 0
SOURCE_QUANTIFIERS: for all n, phi, x_0
SOURCE_CONCLUSION: exists c > 0, theta in (0,1): abs(grad phi(x)) >= c abs(phi(x))^theta near x_0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRT.Loj.lojasiewiczGradientInequality
LEAN_NOTE: the frozen proposition LojasiewiczGradientInequality (definition anchor LojasiewiczGradientInequality_v1, R24, D-22) is proved in HRTLean/Infra/LojasiewiczProof.lean from Real.exists_lojasiewicz_gradient_of_analyticAt in vendor/PaperLib (google-deepmind/formal-papers 6fbdced1 on TauCeti v4.37.0), route PR-23; standard axioms only
NOTE: Cited at L1234 as [Loj63, Loj84, Kur98]. By EXTERNAL_POLICY no dependent source node is credited until it is proved in Lean; it is proved in Lean by route PR-23 (2026-12-20). External nodes cannot list ROUTES, so the PR-23 route nodes are thm:global#pr23 and prop:gauss-hausdorff#pr23.

NODE: sec1#H1-weak
KIND: claim
TITLE: H^1 (Sobolev H^{1,2}) iff every distributional first derivative is an L^2 function
STATEMENT_SOURCE: source/arxiv_version.tex#sec1-H1@L204-L204
PROOF_SOURCE: source/arxiv_version.tex#sec1-H1@L204-L204
CONTRACT_ID: paper.def.H1.weak-derivatives
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: f in L^2(R^d)
SOURCE_QUANTIFIERS: for all f
SOURCE_CONCLUSION: memH1 f iff each line derivative of f (tempered distribution) is an L^2 class
CONSTANT_SCOPE: none
FROZEN_FILE: HRTLean/Frozen/MemH1IffLineDeriv.lean
FROZEN_DECL: HRT.memH1_iff_lineDeriv
FROZEN_ANCHOR_ID: memH1_iff_lineDeriv_v1
FROZEN_ABI_SHA256: 881b3ba9df619999010f4f574315a0a101cc5f461349309fd725f8352b5b38cd
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED
LEAN_REF: HRT.memH1_iff_lineDeriv
LEAN_NOTE: sealed a029dc0 (by exact HRT.Provider.memH1_iff_lineDeriv f); Fourier characterization in Infra/SobolevFourier (HRT.memLp_norm_mul_fourier)
NOTE: Companion of the frozen definition memH1 (ruling R19, D-17): the paper's weak-derivative H^1.

NODE: sec5.2#Vm-dim
KIND: claim
TITLE: dim V_m = m for V_m = span{x^k g_1 : k < m}
STATEMENT_SOURCE: source/arxiv_version.tex#rem:sharp@L961-L961
PROOF_SOURCE: source/arxiv_version.tex#rem:sharp@L961-L961
CONTRACT_ID: paper.def.V_m.finrank
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m in N
SOURCE_QUANTIFIERS: for all m
SOURCE_CONCLUSION: finrank V_m = m
CONSTANT_SCOPE: none
FROZEN_FILE: HRTLean/Frozen/FinrankHermiteSpan.lean
FROZEN_DECL: HRT.finrank_hermiteSpan
FROZEN_ANCHOR_ID: finrank_hermiteSpan_v1
FROZEN_ABI_SHA256: ff2fe8e4fa8ac22b81990cd8e454bfa74b61b7b526a077e6ae41ebb848e7b596
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED
LEAN_REF: HRT.finrank_hermiteSpan
LEAN_NOTE: sealed at the Phase 4 freeze (6657a91)
NOTE: Companion of the frozen definition hermiteSpan (ruling R28, D-25).

NODE: thm:global
KIND: theorem
TITLE: Theorem 5.1 (Theorem D (1)): d_H(E, E_eps) <= C eps^{1/m^2} for 0 < eps < eps_0(f,V)
STATEMENT_SOURCE: source/arxiv_version.tex#thm:global@L1200-L1205
PROOF_SOURCE: source/arxiv_version.tex#thm:global-proof@L1207-L1292
CONTRACT_ID: paper.thm:global
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d >= 1; ||f|| = 1; m >= 2; dim V = m; E(f,V) nonempty; kappa <= abs(V_f f) on B(0,r) (eq:radius)
SOURCE_QUANTIFIERS: for all d, m, r, kappa; exists C(d,m,r,kappa); for all f, V; exists eps_0(f,V); for all 0 < eps < eps_0
SOURCE_CONCLUSION: d_H(E(f,V), E_eps(f,V)) <= C eps^{1/m^2}
CONSTANT_SCOPE: C depends on d, m, r, kappa; eps_0 on f and V
FROZEN_FILE: HRTLean/Frozen/Thm51.lean
FROZEN_DECL: HRT.hausdorffEDist_effExceptionalSet_le
FROZEN_ANCHOR_ID: hausdorffEDist_effExceptionalSet_le_v1
FROZEN_ABI_SHA256: b38e7e1da8b32ddc7a5dc0c45d8445cd467836956bd7429814cd1abdce0afc45
DEPS: ext:lojasiewicz, thm:gram-projections, lem:kyfan, cor:measure, sec4#packing
ROUTES: thm:global#pr23
ROUTE_FOR: -
EDGE: thm:global#pr23 | external:HRTLean-DEVIATIONS#PR-23 | Lean route
EDGE: ext:lojasiewicz | source/arxiv_version.tex#thm:global-proof@L1234-L1235 | nabla h nonzero near the zero set of the analytic h
EDGE: thm:gram-projections | source/arxiv_version.tex#thm:global-proof@L1238-L1240 | Riesz lower bound for the shifted V_{u_z}u_z on Q
EDGE: lem:kyfan | source/arxiv_version.tex#thm:global-proof@L1243-L1248 | lambda_N(A) <= sum_j h(z_j)
EDGE: cor:measure | source/arxiv_version.tex#thm:global-proof@L1237-L1237 | eps_1 = eps_0(d,m,r,kappa) of Theorem 4.10
EDGE: sec4#packing | source/arxiv_version.tex#thm:global-proof@L1253-L1258 | m^2 delta-balls cover, components have diameter at most 2 m^2 delta
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED
LEAN_REF: HRT.hausdorffEDist_effExceptionalSet_le
LEAN_NOTE: sealed 2026-12-20 (by exact HRT.Provider.hausdorffEDist_effExceptionalSet_le hd hm hr hk0 hk1); route PR-23 (thm:global#pr23); independent seal audit PASS
NOTE: Frozen as printed. Was DRAFT_SORRY by ruling R24 until route PR-23 (D-22). Theorem D (1) is this node at kappa = 1/2 (S-4).

NODE: thm:global#pr23
KIND: route
TITLE: Theorem 5.1, Lean route PR-23: thm:global#loj applied to the Lean proof of the Lojasiewicz gradient inequality
STATEMENT_SOURCE: source/arxiv_version.tex#thm:global@L1200-L1205
PROOF_SOURCE: external:HRTLean-DEVIATIONS#PR-23
CONTRACT_ID: src.thm:global#pr23
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d >= 1; m >= 2; 0 < r; 0 < kappa < 1; ||f|| = 1; kappa <= abs(V_f f) on B_r; dim V = m; E nonempty
SOURCE_QUANTIFIERS: for all d, m, r, kappa; exists C; for all f, V; exists eps_0; for all 0 < eps < eps_0
SOURCE_CONCLUSION: d_H(E(f,V), E_eps(f,V)) <= C eps^{1/m^2}
CONSTANT_SCOPE: C depends on d, m, r, kappa
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:global#loj, ext:lojasiewicz
ROUTES: -
ROUTE_FOR: thm:global
EDGE: thm:global#loj | external:HRTLean-DEVIATIONS#PR-23 | the sealed relative theorem with hypothesis hL
EDGE: ext:lojasiewicz | external:HRTLean-DEVIATIONS#PR-23 | discharges hL
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRT.Provider.hausdorffEDist_effExceptionalSet_le, HRT.Loj.lojasiewiczGradientInequality
LEAN_NOTE: provider body is _root_.HRT.hausdorffEDist_effExceptionalSet_le_of_lojasiewicz HRT.Loj.lojasiewiczGradientInequality hd hm hr hk0 hk1
NOTE: Not in the source; added for the Lean proof (ledger row PR-23).

NODE: thm:global#l2ball
KIND: route
TITLE: Theorem 5.1 assuming Lojasiewicz, Lean route PR-20: squared distance in L^2(B_r), Riesz bound, packing, gap argument
STATEMENT_SOURCE: source/arxiv_version.tex#thm:global@L1200-L1205
PROOF_SOURCE: external:HRTLean-DEVIATIONS#PR-20
CONTRACT_ID: src.thm:global#l2ball
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: hL; d >= 1; ||f|| = 1; dim V = m; kappa <= abs(V_f f) on the closed ball B_r
SOURCE_QUANTIFIERS: for all f, V, eps
SOURCE_CONCLUSION: d_H(E, E_eps) <= C eps^{1/m^2}, C = 2 m^2 eps_1^{-1/m^2}
CONSTANT_SCOPE: C depends on d, m, r, kappa
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:lojasiewicz, thm:gram-projections, lem:kyfan, sec4#packing, cor:measure#beta
ROUTES: -
ROUTE_FOR: thm:global#loj
EDGE: ext:lojasiewicz | external:HRTLean-DEVIATIONS#PR-20 | Lojasiewicz transported to Phase d gives nabla h nonzero near zeros
EDGE: thm:gram-projections | external:HRTLean-DEVIATIONS#PR-20 | cube bound gives a Riesz bound in L^2(B_r)
EDGE: lem:kyfan | external:HRTLean-DEVIATIONS#PR-20 | Lemma 2.2: N - m^2 times beta bounded by sum_j h(z_j)
EDGE: sec4#packing | external:HRTLean-DEVIATIONS#PR-20 | finite zero set and the 2 n rho cover-diameter lemma
EDGE: cor:measure#beta | external:HRTLean-DEVIATIONS#PR-20 | beta(delta) >= beta(1) delta^{2 m^2}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRT.Provider.T51Loj.analyticOnNhd_hfun, HRT.Provider.T51Loj.infDist_Gz_sq_le, HRT.Provider.T51Loj.riesz_Gz, HRT.Provider.T51Loj.finite_hfun_zero, HRT.Loj.eventually_fderiv_ne_zero_of_lojasiewicz, HRT.Loj.dist_le_of_isPreconnected_of_cover
LEAN_NOTE: h <= 4 vol(B_r) dist^2; analyticity via HRT.ExpInt.analyticOnNhd_integral_mul_exp; kappa < 1 unused
NOTE: Not in the source; added for the Lean proof (ledger row PR-20).

NODE: thm:global#loj
KIND: claim
TITLE: Theorem 5.1 assuming the Lojasiewicz gradient inequality (hypothesis hL)
STATEMENT_SOURCE: source/arxiv_version.tex#thm:global@L1200-L1205
PROOF_SOURCE: source/arxiv_version.tex#thm:global-proof@L1207-L1292
CONTRACT_ID: paper.thm:global.of-lojasiewicz
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: LojasiewiczGradientInequality; d >= 1; m >= 2; 0 < r; 0 < kappa < 1; ||f|| = 1; kappa <= abs(V_f f) on B_r; dim V = m; E nonempty
SOURCE_QUANTIFIERS: for all d, m, r, kappa; exists C; for all f, V; exists eps_0; for all 0 < eps < eps_0
SOURCE_CONCLUSION: d_H(E(f,V), E_eps(f,V)) <= C eps^{1/m^2}
CONSTANT_SCOPE: C depends on d, m, r, kappa
FROZEN_FILE: HRTLean/Frozen/Thm51Loj.lean
FROZEN_DECL: HRT.hausdorffEDist_effExceptionalSet_le_of_lojasiewicz
FROZEN_ANCHOR_ID: hausdorffEDist_effExceptionalSet_le_of_lojasiewicz_v1
FROZEN_ABI_SHA256: bdbbc47d66666bc108e3b84dbcd0c16945d8e7e4c7a0aebe93469fd83e985325
DEPS: -
ROUTES: thm:global#l2ball
ROUTE_FOR: -
EDGE: thm:global#l2ball | external:HRTLean-DEVIATIONS#PR-20 | Lean route
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED_RELATIVE
LEAN_REF: HRT.hausdorffEDist_effExceptionalSet_le_of_lojasiewicz
LEAN_NOTE: sealed 839206e (by exact HRT.Provider.hausdorffEDist_effExceptionalSet_le_of_lojasiewicz hL hd hm hr hk0 hk1); proved relative to ext:lojasiewicz (R24); independent seal audit PASS
NOTE: Not a proof of thm:global: it carries the external input as a hypothesis (D-22).

NODE: prop:gauss-hausdorff
KIND: proposition
TITLE: Proposition 5.2, rate: d_H(E(g_d,V), E_eps(g_d,V)) <= C eps^{1/m}
STATEMENT_SOURCE: source/arxiv_version.tex#prop:gauss-hausdorff@L1296-L1300
PROOF_SOURCE: source/arxiv_version.tex#prop:gauss-hausdorff-proof@L1304-L1306
CONTRACT_ID: paper.prop:gauss-hausdorff.rate
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d >= 1; m >= 2; dim V = m; E(g_d,V) nonempty
SOURCE_QUANTIFIERS: for all d, m; exists C(d,m); for all V; exists eps_0(V); for all 0 < eps < eps_0
SOURCE_CONCLUSION: d_H(E(g_d,V), E_eps(g_d,V)) <= C eps^{1/m}
CONSTANT_SCOPE: C depends on d and m; eps_0 on V
FROZEN_FILE: HRTLean/Frozen/Prop52Rate.lean
FROZEN_DECL: HRT.hausdorffEDist_effExceptionalSet_gaussWin_le
FROZEN_ANCHOR_ID: hausdorffEDist_effExceptionalSet_gaussWin_le_v1
FROZEN_ABI_SHA256: 6615e441faf1ce38393277a20c093a444fc1dcd1e7d0125a16c9bdc17447eb24
DEPS: eq:hermite-coef, ext:lojasiewicz, cor:gauss-measure.bound
ROUTES: prop:gauss-hausdorff#pr23
ROUTE_FOR: -
EDGE: prop:gauss-hausdorff#pr23 | external:HRTLean-DEVIATIONS#PR-23 | Lean route
EDGE: eq:hermite-coef | source/arxiv_version.tex#prop:gauss-hausdorff-proof@L1305-L1305 | dist(pi(z)g_d,V)^2 is real analytic
EDGE: ext:lojasiewicz | source/arxiv_version.tex#prop:gauss-hausdorff-proof@L1305-L1305 | the Lojasiewicz argument of Theorem 5.1
EDGE: cor:gauss-measure.bound | source/arxiv_version.tex#prop:gauss-hausdorff-proof@L1305-L1305 | delta-separated subsets have at most m points
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED
LEAN_REF: HRT.hausdorffEDist_effExceptionalSet_gaussWin_le
LEAN_NOTE: sealed 2026-12-20 (by exact HRT.Provider.hausdorffEDist_effExceptionalSet_gaussWin_le hd hm); route PR-23 (prop:gauss-hausdorff#pr23); independent seal audit PASS
NOTE: Frozen as printed. Was DRAFT_SORRY by ruling R24 until route PR-23 (D-22).

NODE: prop:gauss-hausdorff#pr23
KIND: route
TITLE: Proposition 5.2 rate, Lean route PR-23: prop:gauss-hausdorff#loj applied to the Lean proof of the Lojasiewicz gradient inequality
STATEMENT_SOURCE: source/arxiv_version.tex#prop:gauss-hausdorff@L1296-L1300
PROOF_SOURCE: external:HRTLean-DEVIATIONS#PR-23
CONTRACT_ID: src.prop:gauss-hausdorff#pr23
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d >= 1; m >= 2; dim V = m; E(g_d,V) nonempty
SOURCE_QUANTIFIERS: for all d, m; exists C; for all V; exists eps_0; for all 0 < eps < eps_0
SOURCE_CONCLUSION: d_H(E(g_d,V), E_eps(g_d,V)) <= C eps^{1/m}
CONSTANT_SCOPE: C depends on d and m
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:gauss-hausdorff#loj, ext:lojasiewicz
ROUTES: -
ROUTE_FOR: prop:gauss-hausdorff
EDGE: prop:gauss-hausdorff#loj | external:HRTLean-DEVIATIONS#PR-23 | the sealed relative proposition with hypothesis hL
EDGE: ext:lojasiewicz | external:HRTLean-DEVIATIONS#PR-23 | discharges hL
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRT.Provider.hausdorffEDist_effExceptionalSet_gaussWin_le, HRT.Loj.lojasiewiczGradientInequality
LEAN_NOTE: provider body is _root_.HRT.hausdorffEDist_effExceptionalSet_gaussWin_le_of_lojasiewicz HRT.Loj.lojasiewiczGradientInequality hd hm
NOTE: Not in the source; added for the Lean proof (ledger row PR-23).

NODE: prop:gauss-hausdorff#analytic
KIND: route
TITLE: Proposition 5.2 rate assuming Lojasiewicz, Lean route PR-21: phi = dist^2 analytic via the exponential series, Theorem 4.3 cover
STATEMENT_SOURCE: source/arxiv_version.tex#prop:gauss-hausdorff@L1296-L1300
PROOF_SOURCE: external:HRTLean-DEVIATIONS#PR-21
CONTRACT_ID: src.prop:gauss-hausdorff#analytic
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: hL; d >= 1; m >= 2; dim V = m
SOURCE_QUANTIFIERS: for all V, eps
SOURCE_CONCLUSION: d_H <= C eps^{1/m}, C = 2 m eps_0^{-1/m}
CONSTANT_SCOPE: C depends on d and m
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:lojasiewicz, cor:gauss-measure.bound
ROUTES: -
ROUTE_FOR: prop:gauss-hausdorff#loj
EDGE: ext:lojasiewicz | external:HRTLean-DEVIATIONS#PR-21 | nabla phi nonzero near zeros
EDGE: cor:gauss-measure.bound | external:HRTLean-DEVIATIONS#PR-21 | cover of E_eps by m balls of radius (eps/eps_0)^{1/m}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRT.Provider.RateLoj.analyticOnNhd_phiG, HRT.ExpInt.analyticOnNhd_integral_mul_exp, HRT.ExcDist.eventually_effExceptionalSet_subset
LEAN_NOTE: no Hermite expansion: analyticity from integrals against e^{L(t) z}; sublevel sets compact by STFT decay
NOTE: Not in the source; added for the Lean proof (ledger row PR-21).

NODE: prop:gauss-hausdorff#loj
KIND: claim
TITLE: Proposition 5.2 rate assuming the Lojasiewicz gradient inequality (hypothesis hL)
STATEMENT_SOURCE: source/arxiv_version.tex#prop:gauss-hausdorff@L1296-L1300
PROOF_SOURCE: source/arxiv_version.tex#prop:gauss-hausdorff-proof@L1304-L1306
CONTRACT_ID: paper.prop:gauss-hausdorff.rate.of-lojasiewicz
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: LojasiewiczGradientInequality; d >= 1; m >= 2; dim V = m; E(g_d,V) nonempty
SOURCE_QUANTIFIERS: for all d, m; exists C; for all V; exists eps_0; for all 0 < eps < eps_0
SOURCE_CONCLUSION: d_H(E(g_d,V), E_eps(g_d,V)) <= C eps^{1/m}
CONSTANT_SCOPE: C depends on d and m
FROZEN_FILE: HRTLean/Frozen/Prop52RateLoj.lean
FROZEN_DECL: HRT.hausdorffEDist_effExceptionalSet_gaussWin_le_of_lojasiewicz
FROZEN_ANCHOR_ID: hausdorffEDist_effExceptionalSet_gaussWin_le_of_lojasiewicz_v1
FROZEN_ABI_SHA256: 2c7be5f853d8e35e76929df2cc4a88c09f44a89f9a1e33f1b7aa4b44110c2aaa
DEPS: -
ROUTES: prop:gauss-hausdorff#analytic
ROUTE_FOR: -
EDGE: prop:gauss-hausdorff#analytic | external:HRTLean-DEVIATIONS#PR-21 | Lean route
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED_RELATIVE
LEAN_REF: HRT.hausdorffEDist_effExceptionalSet_gaussWin_le_of_lojasiewicz
LEAN_NOTE: sealed 839206e (by exact HRT.Provider.hausdorffEDist_effExceptionalSet_gaussWin_le_of_lojasiewicz hL hd hm); proved relative to ext:lojasiewicz (R24); independent seal audit PASS
NOTE: Not a proof of prop:gauss-hausdorff: it carries the external input as a hypothesis (D-22).

NODE: prop:gauss-hausdorff#sharp-source
KIND: route
TITLE: Proposition 5.2 sharpness, source route: V_m = span h_{(k,0,...,0)} and Remark 4.4
STATEMENT_SOURCE: source/arxiv_version.tex#prop:gauss-hausdorff@L1296-L1300
PROOF_SOURCE: source/arxiv_version.tex#prop:gauss-hausdorff-proof@L1305-L1305
CONTRACT_ID: src.prop:gauss-hausdorff#sharp-source
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: V_m = span{h_{(k,0,...,0)} : k < m}
SOURCE_QUANTIFIERS: for all d, m
SOURCE_CONCLUSION: E(g_d,V_m) = {0}; E_eps(g_d,V_m) has points at distance of order eps^{1/m} from 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:hermite-coef, eq:Rk
ROUTES: -
ROUTE_FOR: prop:gauss-hausdorff#sharp
EDGE: eq:hermite-coef | source/arxiv_version.tex#prop:gauss-hausdorff-proof@L1305-L1305 | dist(pi(z)g_d,V_m)^2 = R_m(abs(zeta_1)^2)
EDGE: eq:Rk | source/arxiv_version.tex#prop:gauss-hausdorff-proof@L1305-L1305 | R_m(s) of order s^m (Remark 4.4)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: not used in Lean (the Lean proof takes prop:gauss-hausdorff#sharp-witness)
NOTE: The printed argument.

NODE: prop:gauss-hausdorff#sharp-witness
KIND: route
TITLE: Proposition 5.2 sharpness, Lean route PR-22: witness V_m = span{x_1^k g_d : k < m}, Taylor bound along (t e_1, 0)
STATEMENT_SOURCE: source/arxiv_version.tex#prop:gauss-hausdorff@L1296-L1300
PROOF_SOURCE: external:HRTLean-DEVIATIONS#PR-22
CONTRACT_ID: src.prop:gauss-hausdorff#sharp-witness
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: V_m = span{x_1^k g_d : k < m}
SOURCE_QUANTIFIERS: for all d, m
SOURCE_CONCLUSION: dist(pi(t e_1,0)g_d, V_m)^2 <= K t^{2m} and E(g_d,V_m) nonempty
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: prop:gauss-hausdorff#sharp
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRT.Shape.Sharp.sharp
LEAN_NOTE: the Taylor estimate of PR-17 in the first coordinate; constant c smaller than the printed pi^{-1/2}(m!)^{1/2m}; the statement is existential
NOTE: Not in the source; added for the Lean proof (ledger row PR-22).

NODE: prop:gauss-hausdorff#sharp
KIND: claim
TITLE: Proposition 5.2, the exponent 1/m is sharp: some m-dimensional V has d_H >= c eps^{1/m}
STATEMENT_SOURCE: source/arxiv_version.tex#prop:gauss-hausdorff@L1301-L1301
PROOF_SOURCE: source/arxiv_version.tex#prop:gauss-hausdorff-proof@L1305-L1305
CONTRACT_ID: paper.prop:gauss-hausdorff.sharp
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d >= 1; m >= 2
SOURCE_QUANTIFIERS: for all d, m; exists V, c, eps_1; for all 0 < eps < eps_1
SOURCE_CONCLUSION: dim V = m, E(g_d,V) nonempty and d_H(E(g_d,V), E_eps(g_d,V)) >= c eps^{1/m}
CONSTANT_SCOPE: none
FROZEN_FILE: HRTLean/Frozen/Prop52Sharp.lean
FROZEN_DECL: HRT.exists_le_hausdorffEDist_effExceptionalSet_gaussWin
FROZEN_ANCHOR_ID: exists_le_hausdorffEDist_effExceptionalSet_gaussWin_v1
FROZEN_ABI_SHA256: a470b9bb43446b0e1405ff5245d929e0c0697693cc61360407c1c798613eaa20
DEPS: -
ROUTES: prop:gauss-hausdorff#sharp-source, prop:gauss-hausdorff#sharp-witness
ROUTE_FOR: -
EDGE: prop:gauss-hausdorff#sharp-source | source/arxiv_version.tex#prop:gauss-hausdorff-proof@L1305-L1305 | source route
EDGE: prop:gauss-hausdorff#sharp-witness | external:HRTLean-DEVIATIONS#PR-22 | Lean route
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED
LEAN_REF: HRT.exists_le_hausdorffEDist_effExceptionalSet_gaussWin
LEAN_NOTE: sealed 839206e (by exact HRT.Provider.exists_le_hausdorffEDist_effExceptionalSet_gaussWin hd hm); route PR-22; independent seal audit PASS
NOTE: Sharpness in every dimension (ruling R26, D-23).

NODE: prop:ellipsoid#source
KIND: route
TITLE: Proposition 5.3, source route: (eq:first-order), the sandwich (eq:sandwich) and the smallest eigenvalue of M
STATEMENT_SOURCE: source/arxiv_version.tex#prop:ellipsoid@L1356-L1362
PROOF_SOURCE: source/arxiv_version.tex#prop:ellipsoid-proof@L1364-L1374
CONTRACT_ID: src.prop:ellipsoid#source
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: f in H^1, abs(x) f in L^2; z_0 in E; M positive definite
SOURCE_QUANTIFIERS: for all eta in (0,1/2)
SOURCE_CONCLUSION: (1+eta)^{-1} K_M within S_eps within (1-eta)^{-1} K_M; abs(K_M) = omega_{2d} det(M)^{-1/2}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:first-order
ROUTES: -
ROUTE_FOR: prop:ellipsoid
EDGE: eq:first-order | source/arxiv_version.tex#prop:ellipsoid-proof@L1365-L1368 | two-sided comparison with the square root of z^t M z
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: not used in Lean (the Lean proof takes prop:ellipsoid#fourier)
NOTE: The printed argument.

NODE: prop:ellipsoid#fourier
KIND: route
TITLE: Proposition 5.3, Lean route PR-19: derivative of z -> pi(z)f through the Fourier transform; sandwich through S = M^{1/2}
STATEMENT_SOURCE: source/arxiv_version.tex#prop:ellipsoid@L1356-L1362
PROOF_SOURCE: external:HRTLean-DEVIATIONS#PR-19
CONTRACT_ID: src.prop:ellipsoid#fourier
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: memH1 f; abs(x) f in L^2; z_0 in E; nondegMatrix positive definite
SOURCE_QUANTIFIERS: for all eta in (0,1/2)
SOURCE_CONCLUSION: z -> pi(z_0+z)f differentiable at 0; S_eps squeezed between dilates of K_M; abs(K_M) = omega_{2d} det(M)^{-1/2}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec1#H1-weak, sec2.1#weyl
ROUTES: -
ROUTE_FOR: prop:ellipsoid
EDGE: sec1#H1-weak | external:HRTLean-DEVIATIONS#PR-19 | abs(xi) times the Fourier transform of f is in L^2
EDGE: sec2.1#weyl | external:HRTLean-DEVIATIONS#PR-19 | pi(z_0+z) = phase pi(z_0) pi(z) for the derivative at z_0
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRT.Shape.differentiableAt_tfShift_add_of_memSobolev, HRT.Shape.hasFDerivAt_tfShift, HRT.Shape.exists_ball_sandwich, HRT.Shape.eventually_sandwich, HRT.Shape.prop53_of_differentiableAt
LEAN_NOTE: M_{z_0} is defined through the derivative (D-15); volume of K_M by Haar change of variables
NOTE: Not in the source; added for the Lean proof (ledger row PR-19).

NODE: prop:ellipsoid
KIND: proposition
TITLE: Proposition 5.3 (Theorem D (2)): rescaled E_eps near z_0 converges to K_M; abs(E_eps cap (z_0+U)) ~ omega_{2d} det(M)^{-1/2} eps^{2d}
STATEMENT_SOURCE: source/arxiv_version.tex#prop:ellipsoid@L1356-L1362
PROOF_SOURCE: source/arxiv_version.tex#prop:ellipsoid-proof@L1364-L1374
CONTRACT_ID: paper.prop:ellipsoid
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d >= 1; ||f|| = 1; f in H^1; abs(x) f in L^2; dim V = m >= 2; z_0 in E(f,V); M_{z_0} positive definite
SOURCE_QUANTIFIERS: for all f, V, z_0; exists rho > 0; for all neighbourhoods U of 0 inside B(0,rho)
SOURCE_CONCLUSION: eps^{-1}((E_eps cap (z_0+U)) - z_0) -> K_M in d_H; abs(E_eps cap (z_0+U)) ~ omega_{2d} det(M)^{-1/2} eps^{2d}
CONSTANT_SCOPE: none
FROZEN_FILE: HRTLean/Frozen/Prop53.lean
FROZEN_DECL: HRT.tendsto_hausdorffEDist_ellipsoid
FROZEN_ANCHOR_ID: tendsto_hausdorffEDist_ellipsoid_v1
FROZEN_ABI_SHA256: e00f1f2c7e55d817d1c4e5974cc4ece8f6e42d22df0ced9b7e88d98b9e02fc91
DEPS: -
ROUTES: prop:ellipsoid#source, prop:ellipsoid#fourier
ROUTE_FOR: -
EDGE: prop:ellipsoid#source | source/arxiv_version.tex#prop:ellipsoid-proof@L1364-L1374 | source route
EDGE: prop:ellipsoid#fourier | external:HRTLean-DEVIATIONS#PR-19 | Lean route
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED
LEAN_REF: HRT.tendsto_hausdorffEDist_ellipsoid
LEAN_NOTE: sealed 839206e (by exact HRT.Provider.tendsto_hausdorffEDist_ellipsoid hd f hf hH1 hx hm V hV z0 hz0 hM); route PR-19; independent seal audit PASS
NOTE: "Every sufficiently small neighbourhood" read as exists rho (ruling R21, D-19).

NODE: cor:total-volume
KIND: corollary
TITLE: Corollary 5.4 (Theorem D (3)): abs(E_eps) ~ omega_{2d} eps^{2d} sum over E of det(M_{z_0})^{-1/2}
STATEMENT_SOURCE: source/arxiv_version.tex#cor:total-volume@L1379-L1384
PROOF_SOURCE: source/arxiv_version.tex#cor:total-volume-proof@L1386-L1388
CONTRACT_ID: paper.cor:total-volume
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d >= 1; ||f|| = 1; f in H^1; abs(x) f in L^2; dim V = m >= 2; E nonempty; every M_{z_0} positive definite
SOURCE_QUANTIFIERS: for all f, V
SOURCE_CONCLUSION: abs(E_eps(f,V)) ~ omega_{2d} eps^{2d} sum_{z_0 in E} det(M_{z_0})^{-1/2} as eps -> 0
CONSTANT_SCOPE: none
FROZEN_FILE: HRTLean/Frozen/Cor54.lean
FROZEN_DECL: HRT.volume_effExceptionalSet_isEquivalent
FROZEN_ANCHOR_ID: volume_effExceptionalSet_isEquivalent_v1
FROZEN_ABI_SHA256: 50352d4b0575b6b30512451392fa9941c9cabb3307dd02fef0296f58d384f0d7
DEPS: prop:ellipsoid, thm:count
ROUTES: -
ROUTE_FOR: -
EDGE: prop:ellipsoid | source/arxiv_version.tex#cor:total-volume-proof@L1387-L1387 | volume asymptotics near each z_0
EDGE: thm:count | source/arxiv_version.tex#cor:total-volume-proof@L1387-L1387 | E is finite, so disjoint neighbourhoods exist
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED
LEAN_REF: HRT.volume_effExceptionalSet_isEquivalent
LEAN_NOTE: sealed 839206e (by exact HRT.Provider.volume_effExceptionalSet_isEquivalent hd f hf hH1 hx hm V hV hE hM); source route through HRT.Shape.cor54_of_differentiableAt; independent seal audit PASS
NOTE: Asymptotic equivalence along eps -> 0+ (ruling R22, D-20).

NODE: sec5.2#gauss-shift-order
KIND: claim
TITLE: Gaussian-shift spans: d_H(E, E_eps) of exact order eps and the volume asymptotics of Corollary 5.4
STATEMENT_SOURCE: source/arxiv_version.tex#sec5.2-gauss-shift@L1404-L1404
PROOF_SOURCE: source/arxiv_version.tex#sec5.2-gauss-shift@L1404-L1404
CONTRACT_ID: paper.sec5.2#gauss-shift-order
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d >= 1; Lambda finite with at least 2 points; V = span{pi(lambda) g_d}
SOURCE_QUANTIFIERS: for all d, Lambda; exists c, C, eps_0
SOURCE_CONCLUSION: c eps <= d_H(E, E_eps) <= C eps for small eps; abs(E_eps) ~ omega_{2d} eps^{2d} sum_lambda det(M_lambda)^{-1/2}
CONSTANT_SCOPE: c, C, eps_0 depend on Lambda
FROZEN_FILE: HRTLean/Frozen/GaborSpanGaussOrder.lean
FROZEN_DECL: HRT.hausdorffEDist_volume_effExceptionalSet_gaborSpan_gaussWin
FROZEN_ANCHOR_ID: hausdorffEDist_volume_effExceptionalSet_gaborSpan_gaussWin_v1
FROZEN_ABI_SHA256: df513fe1921c01e0120a320117ce8e962469459b10198b0b3026f50b60611727
DEPS: prop:gauss-nondeg, prop:ellipsoid, cor:total-volume
ROUTES: -
ROUTE_FOR: -
EDGE: prop:gauss-nondeg | source/arxiv_version.tex#sec5.2-gauss-shift@L1404-L1404 | E = Lambda and every M_lambda positive definite
EDGE: prop:ellipsoid | source/arxiv_version.tex#sec5.2-gauss-shift@L1404-L1404 | local ellipsoid shape gives d_H of order eps
EDGE: cor:total-volume | source/arxiv_version.tex#sec5.2-gauss-shift@L1404-L1404 | total volume asymptotics
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED
LEAN_REF: HRT.hausdorffEDist_volume_effExceptionalSet_gaborSpan_gaussWin
LEAN_NOTE: sealed 839206e (by exact HRT.Provider.hausdorffEDist_volume_effExceptionalSet_gaborSpan_gaussWin hd Lam hLam); HRT.Shape.gaussShiftOrder; independent seal audit PASS
NOTE: Also stated at L234 and L969 (ruling R27, D-24).

NODE: sec5.2#hermite-M0
KIND: claim
TITLE: M_0 = 0 for V_m (d = 1, m >= 2): positive definiteness can fail
STATEMENT_SOURCE: source/arxiv_version.tex#sec5.2-hermite-M0@L1404-L1404
PROOF_SOURCE: source/arxiv_version.tex#sec5.2-hermite-M0@L1404-L1404
CONTRACT_ID: paper.sec5.2#hermite-M0
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d = 1; m >= 2; V_m = span{x^k g_1 : k < m}
SOURCE_QUANTIFIERS: for all m
SOURCE_CONCLUSION: z -> pi(z)g_1 differentiable at 0 and nondegMatrix g_1 V_m 0 = 0
CONSTANT_SCOPE: none
FROZEN_FILE: HRTLean/Frozen/HermiteM0.lean
FROZEN_DECL: HRT.nondegMatrix_hermiteSpan_eq_zero
FROZEN_ANCHOR_ID: nondegMatrix_hermiteSpan_eq_zero_v1
FROZEN_ABI_SHA256: 5518fa5f552eb402065e83b9c8361b22b2deba00c185acf41c695b4b0d846ee8
DEPS: sec5.2#Vm-dim
ROUTES: -
ROUTE_FOR: -
EDGE: sec5.2#Vm-dim | source/arxiv_version.tex#sec5.2-hermite-M0@L1404-L1404 | V_m is the m-dimensional Hermite span
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED
LEAN_REF: HRT.nondegMatrix_hermiteSpan_eq_zero
LEAN_NOTE: sealed a029dc0 (by exact HRT.Provider.nondegMatrix_hermiteSpan_eq_zero hm); x g_1 and g_1 lie in V_m; independent seal audit PASS
NOTE: Docstrings cite l.1405; the remark is the end of L1404 (D-25). The disk claim is not frozen (S-4).

## Append-only structural amendments

<!-- BEGIN PROOF DEPGRAPH GENERATED -->
Regenerated by `proof_depgraph.py`; do not hand-edit.

### Dashboard

* Total nodes: **94**
* Frozen anchors: **33**
* Versioned statement contracts: **94**
* Total edges: **171**
* Root-closure nodes: **94**
* Dependency leaves in root closure: **29**
* Assumption boundary leaves: **0**
* External boundary leaves: **9**
* Alternative routes: **22**
* Topology review queue: **94**
* Explicit source gaps: **0**

### Roots

* `prop:indep` [PROPOSED; frozen] — contract `paper.prop:indep@1`
* `thm:count` [PROPOSED; frozen] — contract `paper.thm:count@1`
* `cor:ae` [PROPOSED; frozen] — contract `paper.cor:ae@1`
* `cor:rank` [PROPOSED; frozen] — contract `paper.cor:rank@1`
* `prop:superadd` [PROPOSED; frozen] — contract `paper.prop:superadd@1`
* `lem:kyfan` [PROPOSED; frozen] — contract `paper.lem:kyfan@1`
* `thm:gram-projections` [PROPOSED; frozen] — contract `paper.thm:gram-projections@1`
* `prop:localization` [PROPOSED; frozen] — contract `paper.prop:localization@1`
* `prop:hrt-equiv` [PROPOSED; frozen] — contract `paper.prop:hrt-equiv@1`
* `thm:hrt-volume` [PROPOSED; frozen] — contract `paper.thm:hrt-volume@1`
* `prop:counting-covering` [PROPOSED; frozen] — contract `paper.prop:counting-covering@1`
* `cor:quant.dist-sum` [PROPOSED; frozen] — contract `paper.cor:quant.dist-sum@1`
* `cor:quant.in-particular` [PROPOSED; frozen] — contract `paper.cor:quant.in-particular@1`
* `cor:measure` [PROPOSED; frozen] — contract `paper.cor:measure@1`
* `prop:gauss-eig.lower` [PROPOSED; frozen] — contract `paper.prop:gauss-eig.lower@1`
* `prop:gauss-eig.order` [PROPOSED; frozen] — contract `paper.prop:gauss-eig.order@1`
* `cor:gauss-measure.bound` [PROPOSED; frozen] — contract `paper.cor:gauss-measure.bound@1`
* `cor:gauss-measure.sharp` [PROPOSED; frozen] — contract `paper.cor:gauss-measure.sharp@1`
* `prop:gauss-nondeg` [PROPOSED; frozen] — contract `paper.prop:gauss-nondeg@1`
* `sec4.1#gauss-norm` [PROPOSED; frozen] — contract `paper.def.gaussWin.norm@1`
* `thm:global` [PROPOSED; frozen] — contract `paper.thm:global@1`
* `thm:global#loj` [PROPOSED; frozen] — contract `paper.thm:global.of-lojasiewicz@1`
* `prop:gauss-hausdorff` [PROPOSED; frozen] — contract `paper.prop:gauss-hausdorff.rate@1`
* `prop:gauss-hausdorff#loj` [PROPOSED; frozen] — contract `paper.prop:gauss-hausdorff.rate.of-lojasiewicz@1`
* `prop:gauss-hausdorff#sharp` [PROPOSED; frozen] — contract `paper.prop:gauss-hausdorff.sharp@1`
* `prop:ellipsoid` [PROPOSED; frozen] — contract `paper.prop:ellipsoid@1`
* `cor:total-volume` [PROPOSED; frozen] — contract `paper.cor:total-volume@1`
* `sec5.2#gauss-shift-order` [PROPOSED; frozen] — contract `paper.sec5.2#gauss-shift-order@1`
* `sec5.2#hermite-M0` [PROPOSED; frozen] — contract `paper.sec5.2#hermite-M0@1`
* `sec1#H1-weak` [PROPOSED; frozen] — contract `paper.def.H1.weak-derivatives@1`
* `sec5.2#Vm-dim` [PROPOSED; frozen] — contract `paper.def.V_m.finrank@1`

### Topology review queue

* `cor:ae` [PROPOSED] — D_N(f) is closed and null
* `cor:gauss-measure.bound` [PROPOSED] — Theorem 4.3 (Theorem C): E_eps(g_d,V) covered by m balls of radius (eps/eps_0)^{1/m}; |E_eps| <= C eps^{2d/m}
* `cor:gauss-measure.sharp` [PROPOSED] — Theorem 4.3, d = 1: some m-dimensional V has |E_eps(g_1,V)| >= c eps^{2/m}
* `cor:gauss-measure.sharp#taylor` [PROPOSED] — Theorem 4.3 sharpness, Lean route PR-17: Taylor polynomial of e^{2 pi (a+ib) t} times g_1 in V_m
* `cor:measure` [PROPOSED] — Theorem 4.10 (Theorem B): E_eps(f,V) covered by m^2 balls of radius (eps/eps_0)^{1/m^2}; |E_eps| <= C eps^{2d/m^2}
* `cor:measure#beta` [PROPOSED] — beta(delta) >= beta(1) delta^{2 m^2} for 0 < delta <= 1 (N = m^2 + 1)
* `cor:quant#hs` [PROPOSED] — dist_HS(P_z, End(V))^2 <= 2 dist(pi(z)f, V)^2 and <P_{z_j}, P_{z_i}>_HS = a_ij
* `cor:quant.dist-sum` [PROPOSED] — Corollary 4.9 (4.3): sum_i dist(pi(z_i)f,V)^2 >= (N - m^2) beta / 2
* `cor:quant.in-particular` [PROPOSED] — Corollary 4.9 (second part): delta-separated subsets of E_eps have at most m^2 points
* `cor:rank` [PROPOSED] — dim span G(f,Lambda) >= ceil(sqrt(N+1))
* `cor:total-volume` [PROPOSED] — Corollary 5.4 (Theorem D (3)): abs(E_eps) ~ omega_{2d} eps^{2d} sum over E of det(M_{z_0})^{-1/2}
* `eq:Rk` [PROPOSED] — R_n(s) = 1 - e^{-s} sum_{l<n} s^l/l! <= s^n/n!
* `eq:first-order` [PROPOSED] — dist(pi(z_0+z)f, V) = ||(I - P_V) L_z g|| + o(|z|)
* `eq:fock-orth` [PROPOSED] — Orthogonality of monomials in the Fock space L^2(C^d, mu_d)
* `eq:fwp` [PROPOSED] — Fourier-Wigner Plancherel identity int |S X|^2 = ||X||_HS^2
* `eq:hermite-coef` [PROPOSED] — Hermite coefficients of rho(z)g_d: <rho(z)g_d, h_alpha> = e^{-|zeta|^2/2} zeta^alpha / sqrt(alpha!)
* `eq:modulus` [PROPOSED] — |<pi(z)f, pi(w)f>| = |V_f f(w - z)|
* `ext:eig-continuity` [PROPOSED] — Eigenvalues of Hermitian matrices depend continuously on the entries
* `ext:exppoly-indep` [PROPOSED] — The functions x^gamma e^{w.x} (gamma in N_0^d, w in C^d) are linearly independent on R^d
* `ext:hrt96` [PROPOSED] — Finite Gabor systems of the Gaussian are linearly independent
* `ext:kyfan` [PROPOSED] — Ky Fan maximum principle
* `ext:lojasiewicz` [PROPOSED] — Lojasiewicz gradient inequality for real-analytic functions
* `ext:moyal` [PROPOSED] — Moyal's identity for the short-time Fourier transform
* `ext:poincare-separation` [PROPOSED] — Poincare separation theorem (Cauchy interlacing for compressions)
* `ext:reciprocal-exppoly` [PROPOSED] — Reciprocal exponential polynomials are monomials
* `ext:strong-continuity` [PROPOSED] — Strong continuity of z -> pi(z)f in L^2
* `lem:blocks` [PROPOSED] — Lemma 4.5: Gram matrices of delta-separated configurations converge to block-diagonal limits
* `lem:chi.1` [PROPOSED] — V_f f(0) = 1
* `lem:chi.2` [PROPOSED] — |V_f f(w)| <= 1 with equality iff w = 0
* `lem:chi.3` [PROPOSED] — |V_f f(-w)| = |V_f f(w)|
* `lem:chi.4` [PROPOSED] — V_g f in C_0(R^{2d})
* `lem:kyfan` [PROPOSED] — Lemma 2.2: lambda_{m+1}(G) <= sum_{i>m} lambda_i(G) <= sum_j dist(v_j,V)^2
* `prop:counting-covering` [PROPOSED] — Proposition 4.8: N_{d,f}(m) is the least K with uniform K-ball covers of E_eps
* `prop:counting-covering#blocks` [PROPOSED] — Proposition 4.8 covering part, source route through Lemma 2.2 and the compactness Lemma 4.5
* `prop:counting-covering#riesz` [PROPOSED] — Proposition 4.8 covering part, Lean route PR-12: spanning subsets of separated configurations with a uniform Riesz bound
* `prop:ellipsoid` [PROPOSED] — Proposition 5.3 (Theorem D (2)): rescaled E_eps near z_0 converges to K_M; abs(E_eps cap (z_0+U)) ~ omega_{2d} det(M)^{-1/2} eps^{2d}
* `prop:ellipsoid#fourier` [PROPOSED] — Proposition 5.3, Lean route PR-19: derivative of z -> pi(z)f through the Fourier transform; sandwich through S = M^{1/2}
* `prop:ellipsoid#source` [PROPOSED] — Proposition 5.3, source route: (eq:first-order), the sandwich (eq:sandwich) and the smallest eigenvalue of M
* `prop:gauss-eig#hermite` [PROPOSED] — Proposition 4.2 (eq:gauss-k), source route: Hermite dual vectors u_i, Fock norm and Holder
* `prop:gauss-eig#moments` [PROPOSED] — Proposition 4.2 (eq:gauss-k), Lean route PR-15: explicit Gaussian Gram formula, moment expansion, Cauchy-Schwarz
* `prop:gauss-eig.lower` [PROPOSED] — Proposition 4.2 (eq:gauss-k): lambda_k(G_{g_d}(Z)) >= 1/(k Theta_{k-1}(delta)); c(k) delta^{2k-2} for delta <= 1
* `prop:gauss-eig.order` [PROPOSED] — Proposition 4.2 (eq:gauss-order): inf_Z lambda_k(G_{g_d}(Z)) <= C delta^{2k-2}
* `prop:gauss-eig.order#hermite` [PROPOSED] — Proposition 4.2 (eq:gauss-order), source route: Hermite span V_{k-1}, (eq:Rk) and Lemma 2.2
* `prop:gauss-eig.order#moments` [PROPOSED] — Proposition 4.2 (eq:gauss-order), Lean route PR-16: moment-kernel constraint and Courant-Fischer upper half
* `prop:gauss-hausdorff` [PROPOSED] — Proposition 5.2, rate: d_H(E(g_d,V), E_eps(g_d,V)) <= C eps^{1/m}
* `prop:gauss-hausdorff#analytic` [PROPOSED] — Proposition 5.2 rate assuming Lojasiewicz, Lean route PR-21: phi = dist^2 analytic via the exponential series, Theorem 4.3 cover
* `prop:gauss-hausdorff#loj` [PROPOSED] — Proposition 5.2 rate assuming the Lojasiewicz gradient inequality (hypothesis hL)
* `prop:gauss-hausdorff#pr23` [PROPOSED] — Proposition 5.2 rate, Lean route PR-23: prop:gauss-hausdorff#loj applied to the Lean proof of the Lojasiewicz gradient inequality
* `prop:gauss-hausdorff#sharp` [PROPOSED] — Proposition 5.2, the exponent 1/m is sharp: some m-dimensional V has d_H >= c eps^{1/m}
* `prop:gauss-hausdorff#sharp-source` [PROPOSED] — Proposition 5.2 sharpness, source route: V_m = span h_{(k,0,...,0)} and Remark 4.4
* `prop:gauss-hausdorff#sharp-witness` [PROPOSED] — Proposition 5.2 sharpness, Lean route PR-22: witness V_m = span{x_1^k g_d : k < m}, Taylor bound along (t e_1, 0)
* `prop:gauss-nondeg` [PROPOSED] — Proposition 5.5: for V spanned by distinct Gaussian shifts, E(g_d,V) = Lambda and every M_lambda is positive definite
* `prop:gauss-nondeg#coeff` [PROPOSED] — Proposition 5.5, Lean route PR-18: coefficient bound, explicit L^2 derivative, o(s) contradiction
* `prop:gauss-nondeg#source` [PROPOSED] — Proposition 5.5, source route: [HRT96], (eq:first-order) and independence of x^gamma e^{w.x}
* `prop:hrt-equiv` [PROPOSED] — Proposition 4.6: (m+1)-independence <=> sigma_f(m,delta) > 0 <=> uniform m-ball covering of E_eps
* `prop:hrt-equiv#blocks` [PROPOSED] — Proposition 4.6 (1)=>(2), source route through the compactness Lemma 4.5
* `prop:hrt-equiv#riesz` [PROPOSED] — Proposition 4.6 (1)=>(2), Lean route PR-11: uniform Riesz bound on delta-separated configurations
* `prop:indep` [PROPOSED] — Rank-one projections onto distinct shifts are linearly independent
* `prop:indep#expsum` [PROPOSED] — Exponential sums with distinct frequencies vanishing near 0 have zero coefficients
* `prop:indep#trace` [PROPOSED] — tr(P_z pi(w)) = e^{2 pi i omega(z,w)} conj V_ff(w)
* `prop:localization` [PROPOSED] — Proposition 4.1: E_eps(f,V) lies in m balls around Lambda of radius R_f(sqrt((1-eps^2) lambda_min/m))
* `prop:localization#proj` [PROPOSED] — ||P_V pi(z)f||^2 <= ||b||^2 / lambda_min(G), b_k = <pi(z)f, pi(z_k)f>
* `prop:superadd` [PROPOSED] — Superadditivity of N_{d,f}
* `prop:superadd#decay` [PROPOSED] — |<u, pi(z)v>| -> 0 as |z| -> infinity
* `rem:sharp` [PROPOSED] — Theorem 4.3 sharpness, source route (Remark 4.4): exact dist(pi(z)g_1, V_m)^2 = R_m(pi|z|^2)
* `sec1#H1-weak` [PROPOSED] — H^1 (Sobolev H^{1,2}) iff every distributional first derivative is an L^2 function
* `sec2.1#weyl` [PROPOSED] — Composition law of time-frequency shifts
* `sec2.3#gram-eig` [PROPOSED] — Gram matrix is Hermitian PSD with nonincreasing eigenvalues lambda_1 >= ... >= lambda_N >= 0
* `sec3#N1` [PROPOSED] — N_{d,f}(1) = 1 and N_{d,f}(m) >= m
* `sec4#Rf` [PROPOSED] — Decay radius R_f(t) is finite: {|V_ff| >= t} nonempty and compact
* `sec4#ballvol` [PROPOSED] — |union of k balls of radius delta| <= k omega_{2d} delta^{2d}
* `sec4#packing` [PROPOSED] — Maximal delta-separated subsets: at most k points cover by k closed delta-balls
* `sec4.1#gauss-moments` [PROPOSED] — Explicit Gaussian Gram formula and moment expansion of norm(sum_j c_j pi(z_j)g_d)^2
* `sec4.1#gauss-norm` [PROPOSED] — The Gaussian window g_d(x) = 2^{d/4} e^{-pi|x|^2} has norm 1
* `sec5.2#Vm-dim` [PROPOSED] — dim V_m = m for V_m = span{x^k g_1 : k < m}
* `sec5.2#gauss-shift-order` [PROPOSED] — Gaussian-shift spans: d_H(E, E_eps) of exact order eps and the volume asymptotics of Corollary 5.4
* `sec5.2#hermite-M0` [PROPOSED] — M_0 = 0 for V_m (d = 1, m >= 2): positive definiteness can fail
* `thm:count` [PROPOSED] — Theorem A: #E(f,V) <= m^2 - 1
* `thm:count#analytic` [PROPOSED] — p(w)q(w+z') = 1 for all w
* `thm:count#le-msq` [PROPOSED] — #E(f,V) <= m^2 via End(V)
* `thm:count#pq` [PROPOSED] — V_ff(w+z') = p(w)V_ff(w) and V_ff(w-z') = q(w)V_ff(w)
* `thm:count#translate` [PROPOSED] — E(f, pi(z)V) = z + E(f,V)
* `thm:global` [PROPOSED] — Theorem 5.1 (Theorem D (1)): d_H(E, E_eps) <= C eps^{1/m^2} for 0 < eps < eps_0(f,V)
* `thm:global#l2ball` [PROPOSED] — Theorem 5.1 assuming Lojasiewicz, Lean route PR-20: squared distance in L^2(B_r), Riesz bound, packing, gap argument
* `thm:global#loj` [PROPOSED] — Theorem 5.1 assuming the Lojasiewicz gradient inequality (hypothesis hL)
* `thm:global#pr23` [PROPOSED] — Theorem 5.1, Lean route PR-23: thm:global#loj applied to the Lean proof of the Lojasiewicz gradient inequality
* `thm:gram-projections` [PROPOSED] — Theorem 3.3: A = (|<pi(z_i)f, pi(z_j)f>|^2) >= beta I_N with explicit beta
* `thm:gram-projections#cAc` [PROPOSED] — <Ac,c> = int |V_ff(w)|^2 |sum_j c_j e^{2 pi i omega(z_j,w)}|^2 dw
* `thm:gram-projections#dual` [PROPOSED] — |c_i| int phi <= ||F||_{L^2(Q)} ||psi_i||_{L^2}
* `thm:gram-projections#hs` [PROPOSED] — Theorem 3.3 (eq:cAc), source route through the Hilbert-Schmidt Plancherel identity
* `thm:gram-projections#intphi` [PROPOSED] — Cutoff phi = prod cos^N on Q: C^{N-1}, derivatives vanish on dQ, int phi >= (2s/(N+1))^{2d}
* `thm:gram-projections#moyal` [PROPOSED] — Theorem 3.3 (eq:cAc), Lean route PR-14: Moyal's identity gives int |V_ff(w)|^2 e^{2 pi i omega(z,w)} dw = |V_ff(z)|^2
* `thm:gram-projections#psinorm` [PROPOSED] — ||psi_i||_2^2 <= (2s)^{2d} (1 + dN/(2 r delta))^{2(N-1)}
* `thm:hrt-volume` [PROPOSED] — Theorem 4.7: sigma_f(m,delta) >= c delta^{2q} gives m-ball covers of radius (eps/eps_0)^{1/q} and |E_eps| <= C eps^{2d/q}

### Dependency leaves in root closure

* `cor:gauss-measure.sharp#taylor` [PROPOSED] — Theorem 4.3 sharpness, Lean route PR-17: Taylor polynomial of e^{2 pi (a+ib) t} times g_1 in V_m
* `cor:measure#beta` [PROPOSED] — beta(delta) >= beta(1) delta^{2 m^2} for 0 < delta <= 1 (N = m^2 + 1)
* `cor:quant#hs` [PROPOSED] — dist_HS(P_z, End(V))^2 <= 2 dist(pi(z)f, V)^2 and <P_{z_j}, P_{z_i}>_HS = a_ij
* `eq:Rk` [PROPOSED] — R_n(s) = 1 - e^{-s} sum_{l<n} s^l/l! <= s^n/n!
* `eq:first-order` [PROPOSED] — dist(pi(z_0+z)f, V) = ||(I - P_V) L_z g|| + o(|z|)
* `eq:fock-orth` [PROPOSED] — Orthogonality of monomials in the Fock space L^2(C^d, mu_d)
* `eq:hermite-coef` [PROPOSED] — Hermite coefficients of rho(z)g_d: <rho(z)g_d, h_alpha> = e^{-|zeta|^2/2} zeta^alpha / sqrt(alpha!)
* `ext:eig-continuity` [PROPOSED] — Eigenvalues of Hermitian matrices depend continuously on the entries
* `ext:exppoly-indep` [PROPOSED] — The functions x^gamma e^{w.x} (gamma in N_0^d, w in C^d) are linearly independent on R^d
* `ext:hrt96` [PROPOSED] — Finite Gabor systems of the Gaussian are linearly independent
* `ext:kyfan` [PROPOSED] — Ky Fan maximum principle
* `ext:lojasiewicz` [PROPOSED] — Lojasiewicz gradient inequality for real-analytic functions
* `ext:moyal` [PROPOSED] — Moyal's identity for the short-time Fourier transform
* `ext:poincare-separation` [PROPOSED] — Poincare separation theorem (Cauchy interlacing for compressions)
* `ext:reciprocal-exppoly` [PROPOSED] — Reciprocal exponential polynomials are monomials
* `ext:strong-continuity` [PROPOSED] — Strong continuity of z -> pi(z)f in L^2
* `lem:chi.1` [PROPOSED] — V_f f(0) = 1
* `prop:gauss-hausdorff#sharp-witness` [PROPOSED] — Proposition 5.2 sharpness, Lean route PR-22: witness V_m = span{x_1^k g_d : k < m}, Taylor bound along (t e_1, 0)
* `prop:indep#expsum` [PROPOSED] — Exponential sums with distinct frequencies vanishing near 0 have zero coefficients
* `sec1#H1-weak` [PROPOSED] — H^1 (Sobolev H^{1,2}) iff every distributional first derivative is an L^2 function
* `sec2.1#weyl` [PROPOSED] — Composition law of time-frequency shifts
* `sec2.3#gram-eig` [PROPOSED] — Gram matrix is Hermitian PSD with nonincreasing eigenvalues lambda_1 >= ... >= lambda_N >= 0
* `sec4#ballvol` [PROPOSED] — |union of k balls of radius delta| <= k omega_{2d} delta^{2d}
* `sec4#packing` [PROPOSED] — Maximal delta-separated subsets: at most k points cover by k closed delta-balls
* `sec4.1#gauss-moments` [PROPOSED] — Explicit Gaussian Gram formula and moment expansion of norm(sum_j c_j pi(z_j)g_d)^2
* `sec4.1#gauss-norm` [PROPOSED] — The Gaussian window g_d(x) = 2^{d/4} e^{-pi|x|^2} has norm 1
* `sec5.2#Vm-dim` [PROPOSED] — dim V_m = m for V_m = span{x^k g_1 : k < m}
* `thm:gram-projections#intphi` [PROPOSED] — Cutoff phi = prod cos^N on Q: C^{N-1}, derivatives vanish on dQ, int phi >= (2s/(N+1))^{2d}
* `thm:gram-projections#psinorm` [PROPOSED] — ||psi_i||_2^2 <= (2s)^{2d} (1 + dN/(2 r delta))^{2(N-1)}

### Assumption boundary leaves

* _(none)_

### External boundary leaves

* `ext:eig-continuity` [PROPOSED] — Eigenvalues of Hermitian matrices depend continuously on the entries
* `ext:exppoly-indep` [PROPOSED] — The functions x^gamma e^{w.x} (gamma in N_0^d, w in C^d) are linearly independent on R^d
* `ext:hrt96` [PROPOSED] — Finite Gabor systems of the Gaussian are linearly independent
* `ext:kyfan` [PROPOSED] — Ky Fan maximum principle
* `ext:lojasiewicz` [PROPOSED] — Lojasiewicz gradient inequality for real-analytic functions
* `ext:moyal` [PROPOSED] — Moyal's identity for the short-time Fourier transform
* `ext:poincare-separation` [PROPOSED] — Poincare separation theorem (Cauchy interlacing for compressions)
* `ext:reciprocal-exppoly` [PROPOSED] — Reciprocal exponential polynomials are monomials
* `ext:strong-continuity` [PROPOSED] — Strong continuity of z -> pi(z)f in L^2

### Uncovered graph nodes

* `cor:ae` [PROPOSED] — D_N(f) is closed and null
* `cor:gauss-measure.bound` [PROPOSED] — Theorem 4.3 (Theorem C): E_eps(g_d,V) covered by m balls of radius (eps/eps_0)^{1/m}; |E_eps| <= C eps^{2d/m}
* `cor:gauss-measure.sharp` [PROPOSED] — Theorem 4.3, d = 1: some m-dimensional V has |E_eps(g_1,V)| >= c eps^{2/m}
* `cor:gauss-measure.sharp#taylor` [PROPOSED] — Theorem 4.3 sharpness, Lean route PR-17: Taylor polynomial of e^{2 pi (a+ib) t} times g_1 in V_m
* `cor:measure` [PROPOSED] — Theorem 4.10 (Theorem B): E_eps(f,V) covered by m^2 balls of radius (eps/eps_0)^{1/m^2}; |E_eps| <= C eps^{2d/m^2}
* `cor:measure#beta` [PROPOSED] — beta(delta) >= beta(1) delta^{2 m^2} for 0 < delta <= 1 (N = m^2 + 1)
* `cor:quant#hs` [PROPOSED] — dist_HS(P_z, End(V))^2 <= 2 dist(pi(z)f, V)^2 and <P_{z_j}, P_{z_i}>_HS = a_ij
* `cor:quant.dist-sum` [PROPOSED] — Corollary 4.9 (4.3): sum_i dist(pi(z_i)f,V)^2 >= (N - m^2) beta / 2
* `cor:quant.in-particular` [PROPOSED] — Corollary 4.9 (second part): delta-separated subsets of E_eps have at most m^2 points
* `cor:rank` [PROPOSED] — dim span G(f,Lambda) >= ceil(sqrt(N+1))
* `cor:total-volume` [PROPOSED] — Corollary 5.4 (Theorem D (3)): abs(E_eps) ~ omega_{2d} eps^{2d} sum over E of det(M_{z_0})^{-1/2}
* `eq:Rk` [PROPOSED] — R_n(s) = 1 - e^{-s} sum_{l<n} s^l/l! <= s^n/n!
* `eq:first-order` [PROPOSED] — dist(pi(z_0+z)f, V) = ||(I - P_V) L_z g|| + o(|z|)
* `eq:fock-orth` [PROPOSED] — Orthogonality of monomials in the Fock space L^2(C^d, mu_d)
* `eq:fwp` [PROPOSED] — Fourier-Wigner Plancherel identity int |S X|^2 = ||X||_HS^2
* `eq:hermite-coef` [PROPOSED] — Hermite coefficients of rho(z)g_d: <rho(z)g_d, h_alpha> = e^{-|zeta|^2/2} zeta^alpha / sqrt(alpha!)
* `eq:modulus` [PROPOSED] — |<pi(z)f, pi(w)f>| = |V_f f(w - z)|
* `ext:eig-continuity` [PROPOSED] — Eigenvalues of Hermitian matrices depend continuously on the entries
* `ext:exppoly-indep` [PROPOSED] — The functions x^gamma e^{w.x} (gamma in N_0^d, w in C^d) are linearly independent on R^d
* `ext:hrt96` [PROPOSED] — Finite Gabor systems of the Gaussian are linearly independent
* `ext:kyfan` [PROPOSED] — Ky Fan maximum principle
* `ext:lojasiewicz` [PROPOSED] — Lojasiewicz gradient inequality for real-analytic functions
* `ext:moyal` [PROPOSED] — Moyal's identity for the short-time Fourier transform
* `ext:poincare-separation` [PROPOSED] — Poincare separation theorem (Cauchy interlacing for compressions)
* `ext:reciprocal-exppoly` [PROPOSED] — Reciprocal exponential polynomials are monomials
* `ext:strong-continuity` [PROPOSED] — Strong continuity of z -> pi(z)f in L^2
* `lem:blocks` [PROPOSED] — Lemma 4.5: Gram matrices of delta-separated configurations converge to block-diagonal limits
* `lem:chi.1` [PROPOSED] — V_f f(0) = 1
* `lem:chi.2` [PROPOSED] — |V_f f(w)| <= 1 with equality iff w = 0
* `lem:chi.3` [PROPOSED] — |V_f f(-w)| = |V_f f(w)|
* `lem:chi.4` [PROPOSED] — V_g f in C_0(R^{2d})
* `lem:kyfan` [PROPOSED] — Lemma 2.2: lambda_{m+1}(G) <= sum_{i>m} lambda_i(G) <= sum_j dist(v_j,V)^2
* `prop:counting-covering` [PROPOSED] — Proposition 4.8: N_{d,f}(m) is the least K with uniform K-ball covers of E_eps
* `prop:counting-covering#blocks` [PROPOSED] — Proposition 4.8 covering part, source route through Lemma 2.2 and the compactness Lemma 4.5
* `prop:counting-covering#riesz` [PROPOSED] — Proposition 4.8 covering part, Lean route PR-12: spanning subsets of separated configurations with a uniform Riesz bound
* `prop:ellipsoid` [PROPOSED] — Proposition 5.3 (Theorem D (2)): rescaled E_eps near z_0 converges to K_M; abs(E_eps cap (z_0+U)) ~ omega_{2d} det(M)^{-1/2} eps^{2d}
* `prop:ellipsoid#fourier` [PROPOSED] — Proposition 5.3, Lean route PR-19: derivative of z -> pi(z)f through the Fourier transform; sandwich through S = M^{1/2}
* `prop:ellipsoid#source` [PROPOSED] — Proposition 5.3, source route: (eq:first-order), the sandwich (eq:sandwich) and the smallest eigenvalue of M
* `prop:gauss-eig#hermite` [PROPOSED] — Proposition 4.2 (eq:gauss-k), source route: Hermite dual vectors u_i, Fock norm and Holder
* `prop:gauss-eig#moments` [PROPOSED] — Proposition 4.2 (eq:gauss-k), Lean route PR-15: explicit Gaussian Gram formula, moment expansion, Cauchy-Schwarz
* `prop:gauss-eig.lower` [PROPOSED] — Proposition 4.2 (eq:gauss-k): lambda_k(G_{g_d}(Z)) >= 1/(k Theta_{k-1}(delta)); c(k) delta^{2k-2} for delta <= 1
* `prop:gauss-eig.order` [PROPOSED] — Proposition 4.2 (eq:gauss-order): inf_Z lambda_k(G_{g_d}(Z)) <= C delta^{2k-2}
* `prop:gauss-eig.order#hermite` [PROPOSED] — Proposition 4.2 (eq:gauss-order), source route: Hermite span V_{k-1}, (eq:Rk) and Lemma 2.2
* `prop:gauss-eig.order#moments` [PROPOSED] — Proposition 4.2 (eq:gauss-order), Lean route PR-16: moment-kernel constraint and Courant-Fischer upper half
* `prop:gauss-hausdorff` [PROPOSED] — Proposition 5.2, rate: d_H(E(g_d,V), E_eps(g_d,V)) <= C eps^{1/m}
* `prop:gauss-hausdorff#analytic` [PROPOSED] — Proposition 5.2 rate assuming Lojasiewicz, Lean route PR-21: phi = dist^2 analytic via the exponential series, Theorem 4.3 cover
* `prop:gauss-hausdorff#loj` [PROPOSED] — Proposition 5.2 rate assuming the Lojasiewicz gradient inequality (hypothesis hL)
* `prop:gauss-hausdorff#pr23` [PROPOSED] — Proposition 5.2 rate, Lean route PR-23: prop:gauss-hausdorff#loj applied to the Lean proof of the Lojasiewicz gradient inequality
* `prop:gauss-hausdorff#sharp` [PROPOSED] — Proposition 5.2, the exponent 1/m is sharp: some m-dimensional V has d_H >= c eps^{1/m}
* `prop:gauss-hausdorff#sharp-source` [PROPOSED] — Proposition 5.2 sharpness, source route: V_m = span h_{(k,0,...,0)} and Remark 4.4
* `prop:gauss-hausdorff#sharp-witness` [PROPOSED] — Proposition 5.2 sharpness, Lean route PR-22: witness V_m = span{x_1^k g_d : k < m}, Taylor bound along (t e_1, 0)
* `prop:gauss-nondeg` [PROPOSED] — Proposition 5.5: for V spanned by distinct Gaussian shifts, E(g_d,V) = Lambda and every M_lambda is positive definite
* `prop:gauss-nondeg#coeff` [PROPOSED] — Proposition 5.5, Lean route PR-18: coefficient bound, explicit L^2 derivative, o(s) contradiction
* `prop:gauss-nondeg#source` [PROPOSED] — Proposition 5.5, source route: [HRT96], (eq:first-order) and independence of x^gamma e^{w.x}
* `prop:hrt-equiv` [PROPOSED] — Proposition 4.6: (m+1)-independence <=> sigma_f(m,delta) > 0 <=> uniform m-ball covering of E_eps
* `prop:hrt-equiv#blocks` [PROPOSED] — Proposition 4.6 (1)=>(2), source route through the compactness Lemma 4.5
* `prop:hrt-equiv#riesz` [PROPOSED] — Proposition 4.6 (1)=>(2), Lean route PR-11: uniform Riesz bound on delta-separated configurations
* `prop:indep` [PROPOSED] — Rank-one projections onto distinct shifts are linearly independent
* `prop:indep#expsum` [PROPOSED] — Exponential sums with distinct frequencies vanishing near 0 have zero coefficients
* `prop:indep#trace` [PROPOSED] — tr(P_z pi(w)) = e^{2 pi i omega(z,w)} conj V_ff(w)
* `prop:localization` [PROPOSED] — Proposition 4.1: E_eps(f,V) lies in m balls around Lambda of radius R_f(sqrt((1-eps^2) lambda_min/m))
* `prop:localization#proj` [PROPOSED] — ||P_V pi(z)f||^2 <= ||b||^2 / lambda_min(G), b_k = <pi(z)f, pi(z_k)f>
* `prop:superadd` [PROPOSED] — Superadditivity of N_{d,f}
* `prop:superadd#decay` [PROPOSED] — |<u, pi(z)v>| -> 0 as |z| -> infinity
* `rem:sharp` [PROPOSED] — Theorem 4.3 sharpness, source route (Remark 4.4): exact dist(pi(z)g_1, V_m)^2 = R_m(pi|z|^2)
* `sec1#H1-weak` [PROPOSED] — H^1 (Sobolev H^{1,2}) iff every distributional first derivative is an L^2 function
* `sec2.1#weyl` [PROPOSED] — Composition law of time-frequency shifts
* `sec2.3#gram-eig` [PROPOSED] — Gram matrix is Hermitian PSD with nonincreasing eigenvalues lambda_1 >= ... >= lambda_N >= 0
* `sec3#N1` [PROPOSED] — N_{d,f}(1) = 1 and N_{d,f}(m) >= m
* `sec4#Rf` [PROPOSED] — Decay radius R_f(t) is finite: {|V_ff| >= t} nonempty and compact
* `sec4#ballvol` [PROPOSED] — |union of k balls of radius delta| <= k omega_{2d} delta^{2d}
* `sec4#packing` [PROPOSED] — Maximal delta-separated subsets: at most k points cover by k closed delta-balls
* `sec4.1#gauss-moments` [PROPOSED] — Explicit Gaussian Gram formula and moment expansion of norm(sum_j c_j pi(z_j)g_d)^2
* `sec4.1#gauss-norm` [PROPOSED] — The Gaussian window g_d(x) = 2^{d/4} e^{-pi|x|^2} has norm 1
* `sec5.2#Vm-dim` [PROPOSED] — dim V_m = m for V_m = span{x^k g_1 : k < m}
* `sec5.2#gauss-shift-order` [PROPOSED] — Gaussian-shift spans: d_H(E, E_eps) of exact order eps and the volume asymptotics of Corollary 5.4
* `sec5.2#hermite-M0` [PROPOSED] — M_0 = 0 for V_m (d = 1, m >= 2): positive definiteness can fail
* `thm:count` [PROPOSED] — Theorem A: #E(f,V) <= m^2 - 1
* `thm:count#analytic` [PROPOSED] — p(w)q(w+z') = 1 for all w
* `thm:count#le-msq` [PROPOSED] — #E(f,V) <= m^2 via End(V)
* `thm:count#pq` [PROPOSED] — V_ff(w+z') = p(w)V_ff(w) and V_ff(w-z') = q(w)V_ff(w)
* `thm:count#translate` [PROPOSED] — E(f, pi(z)V) = z + E(f,V)
* `thm:global` [PROPOSED] — Theorem 5.1 (Theorem D (1)): d_H(E, E_eps) <= C eps^{1/m^2} for 0 < eps < eps_0(f,V)
* `thm:global#l2ball` [PROPOSED] — Theorem 5.1 assuming Lojasiewicz, Lean route PR-20: squared distance in L^2(B_r), Riesz bound, packing, gap argument
* `thm:global#loj` [PROPOSED] — Theorem 5.1 assuming the Lojasiewicz gradient inequality (hypothesis hL)
* `thm:global#pr23` [PROPOSED] — Theorem 5.1, Lean route PR-23: thm:global#loj applied to the Lean proof of the Lojasiewicz gradient inequality
* `thm:gram-projections` [PROPOSED] — Theorem 3.3: A = (|<pi(z_i)f, pi(z_j)f>|^2) >= beta I_N with explicit beta
* `thm:gram-projections#cAc` [PROPOSED] — <Ac,c> = int |V_ff(w)|^2 |sum_j c_j e^{2 pi i omega(z_j,w)}|^2 dw
* `thm:gram-projections#dual` [PROPOSED] — |c_i| int phi <= ||F||_{L^2(Q)} ||psi_i||_{L^2}
* `thm:gram-projections#hs` [PROPOSED] — Theorem 3.3 (eq:cAc), source route through the Hilbert-Schmidt Plancherel identity
* `thm:gram-projections#intphi` [PROPOSED] — Cutoff phi = prod cos^N on Q: C^{N-1}, derivatives vanish on dQ, int phi >= (2s/(N+1))^{2d}
* `thm:gram-projections#moyal` [PROPOSED] — Theorem 3.3 (eq:cAc), Lean route PR-14: Moyal's identity gives int |V_ff(w)|^2 e^{2 pi i omega(z,w)} dw = |V_ff(z)|^2
* `thm:gram-projections#psinorm` [PROPOSED] — ||psi_i||_2^2 <= (2s)^{2d} (1 + dN/(2 r delta))^{2(N-1)}
* `thm:hrt-volume` [PROPOSED] — Theorem 4.7: sigma_f(m,delta) >= c delta^{2q} gives m-ball covers of radius (eps/eps_0)^{1/q} and |E_eps| <= C eps^{2d/q}

### Nodes outside every root closure

* _(none)_

### Explicit source gaps

* _(none)_
<!-- END PROOF DEPGRAPH GENERATED -->
