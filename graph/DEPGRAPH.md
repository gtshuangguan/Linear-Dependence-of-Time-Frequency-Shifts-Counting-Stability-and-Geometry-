# Proof dependency database — HRTLean Phase 1 (Sections 2–3)

GRAPH_VERSION: 4
ROOTS: prop:indep, thm:count, cor:ae, cor:rank, prop:superadd
CORPUS: source/arxiv_version.tex sha256:365cb4a30e5d1f7148eb60503bce438b2a5b906d9ad3297bbef05c856be2dc18
CONVENTIONS: inner product linear in the first slot (source L249; Lean `inner` is conjugate-linear in the first slot); Euclidean norm on R^{2d} (R1); d >= 1 (R2); # = encard (R3); dim = finrank (R4); N_{d,f} in ENat (R6)
STANDING_ASSUMPTIONS: -
EXTERNAL_POLICY: cited results are EXTERNAL nodes; each must be proved in Lean (no axioms) before any dependent node is credited
FROZEN_ANCHORS: prop:indep, thm:count, cor:ae, cor:rank, prop:superadd
FROZEN_MANIFEST: manifest/frozen-anchors.json | sha256:5d693bf092d78535793b107fb9302723dd33bfd685a278a3c9f890dcb4170466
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

## Append-only structural amendments

<!-- BEGIN PROOF DEPGRAPH GENERATED -->
Regenerated by `proof_depgraph.py`; do not hand-edit.

### Dashboard

* Total nodes: **20**
* Frozen anchors: **5**
* Versioned statement contracts: **20**
* Total edges: **40**
* Root-closure nodes: **20**
* Dependency leaves in root closure: **5**
* Assumption boundary leaves: **0**
* External boundary leaves: **2**
* Alternative routes: **0**
* Topology review queue: **20**
* Explicit source gaps: **0**

### Roots

* `prop:indep` [PROPOSED; frozen] — contract `paper.prop:indep@1`
* `thm:count` [PROPOSED; frozen] — contract `paper.thm:count@1`
* `cor:ae` [PROPOSED; frozen] — contract `paper.cor:ae@1`
* `cor:rank` [PROPOSED; frozen] — contract `paper.cor:rank@1`
* `prop:superadd` [PROPOSED; frozen] — contract `paper.prop:superadd@1`

### Topology review queue

* `cor:ae` [PROPOSED] — D_N(f) is closed and null
* `cor:rank` [PROPOSED] — dim span G(f,Lambda) >= ceil(sqrt(N+1))
* `eq:modulus` [PROPOSED] — |<pi(z)f, pi(w)f>| = |V_f f(w - z)|
* `ext:reciprocal-exppoly` [PROPOSED] — Reciprocal exponential polynomials are monomials
* `ext:strong-continuity` [PROPOSED] — Strong continuity of z -> pi(z)f in L^2
* `lem:chi.1` [PROPOSED] — V_f f(0) = 1
* `lem:chi.2` [PROPOSED] — |V_f f(w)| <= 1 with equality iff w = 0
* `lem:chi.4` [PROPOSED] — V_g f in C_0(R^{2d})
* `prop:indep` [PROPOSED] — Rank-one projections onto distinct shifts are linearly independent
* `prop:indep#expsum` [PROPOSED] — Exponential sums with distinct frequencies vanishing near 0 have zero coefficients
* `prop:indep#trace` [PROPOSED] — tr(P_z pi(w)) = e^{2 pi i omega(z,w)} conj V_ff(w)
* `prop:superadd` [PROPOSED] — Superadditivity of N_{d,f}
* `prop:superadd#decay` [PROPOSED] — |<u, pi(z)v>| -> 0 as |z| -> infinity
* `sec2.1#weyl` [PROPOSED] — Composition law of time-frequency shifts
* `sec3#N1` [PROPOSED] — N_{d,f}(1) = 1 and N_{d,f}(m) >= m
* `thm:count` [PROPOSED] — Theorem A: #E(f,V) <= m^2 - 1
* `thm:count#analytic` [PROPOSED] — p(w)q(w+z') = 1 for all w
* `thm:count#le-msq` [PROPOSED] — #E(f,V) <= m^2 via End(V)
* `thm:count#pq` [PROPOSED] — V_ff(w+z') = p(w)V_ff(w) and V_ff(w-z') = q(w)V_ff(w)
* `thm:count#translate` [PROPOSED] — E(f, pi(z)V) = z + E(f,V)

### Dependency leaves in root closure

* `ext:reciprocal-exppoly` [PROPOSED] — Reciprocal exponential polynomials are monomials
* `ext:strong-continuity` [PROPOSED] — Strong continuity of z -> pi(z)f in L^2
* `lem:chi.1` [PROPOSED] — V_f f(0) = 1
* `prop:indep#expsum` [PROPOSED] — Exponential sums with distinct frequencies vanishing near 0 have zero coefficients
* `sec2.1#weyl` [PROPOSED] — Composition law of time-frequency shifts

### Assumption boundary leaves

* _(none)_

### External boundary leaves

* `ext:reciprocal-exppoly` [PROPOSED] — Reciprocal exponential polynomials are monomials
* `ext:strong-continuity` [PROPOSED] — Strong continuity of z -> pi(z)f in L^2

### Uncovered graph nodes

* `cor:ae` [PROPOSED] — D_N(f) is closed and null
* `cor:rank` [PROPOSED] — dim span G(f,Lambda) >= ceil(sqrt(N+1))
* `eq:modulus` [PROPOSED] — |<pi(z)f, pi(w)f>| = |V_f f(w - z)|
* `ext:reciprocal-exppoly` [PROPOSED] — Reciprocal exponential polynomials are monomials
* `ext:strong-continuity` [PROPOSED] — Strong continuity of z -> pi(z)f in L^2
* `lem:chi.1` [PROPOSED] — V_f f(0) = 1
* `lem:chi.2` [PROPOSED] — |V_f f(w)| <= 1 with equality iff w = 0
* `lem:chi.4` [PROPOSED] — V_g f in C_0(R^{2d})
* `prop:indep` [PROPOSED] — Rank-one projections onto distinct shifts are linearly independent
* `prop:indep#expsum` [PROPOSED] — Exponential sums with distinct frequencies vanishing near 0 have zero coefficients
* `prop:indep#trace` [PROPOSED] — tr(P_z pi(w)) = e^{2 pi i omega(z,w)} conj V_ff(w)
* `prop:superadd` [PROPOSED] — Superadditivity of N_{d,f}
* `prop:superadd#decay` [PROPOSED] — |<u, pi(z)v>| -> 0 as |z| -> infinity
* `sec2.1#weyl` [PROPOSED] — Composition law of time-frequency shifts
* `sec3#N1` [PROPOSED] — N_{d,f}(1) = 1 and N_{d,f}(m) >= m
* `thm:count` [PROPOSED] — Theorem A: #E(f,V) <= m^2 - 1
* `thm:count#analytic` [PROPOSED] — p(w)q(w+z') = 1 for all w
* `thm:count#le-msq` [PROPOSED] — #E(f,V) <= m^2 via End(V)
* `thm:count#pq` [PROPOSED] — V_ff(w+z') = p(w)V_ff(w) and V_ff(w-z') = q(w)V_ff(w)
* `thm:count#translate` [PROPOSED] — E(f, pi(z)V) = z + E(f,V)

### Nodes outside every root closure

* _(none)_

### Explicit source gaps

* _(none)_
<!-- END PROOF DEPGRAPH GENERATED -->
