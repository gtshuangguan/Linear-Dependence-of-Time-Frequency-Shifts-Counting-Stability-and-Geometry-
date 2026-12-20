# Proof dependency database — HRTLean Phases 1–4 (Sections 2–5)

GRAPH_VERSION: 4
ROOTS: prop:indep, thm:count, cor:ae, cor:rank, prop:superadd, lem:kyfan, thm:gram-projections, prop:localization, prop:hrt-equiv, thm:hrt-volume, prop:counting-covering, cor:quant.dist-sum, cor:quant.in-particular, cor:measure, prop:gauss-eig.lower, prop:gauss-eig.order, cor:gauss-measure.bound, cor:gauss-measure.sharp, prop:gauss-nondeg, sec4.1#gauss-norm, thm:global, thm:global#loj, prop:gauss-hausdorff, prop:gauss-hausdorff#loj, prop:gauss-hausdorff#sharp, prop:ellipsoid, cor:total-volume, sec5.2#gauss-shift-order, sec5.2#hermite-M0, sec1#H1-weak, sec5.2#Vm-dim, sec4#Rf, sec1#tfshift, sec2.3#gram-eig-unique
CORPUS: source/arxiv_version.tex sha256:365cb4a30e5d1f7148eb60503bce438b2a5b906d9ad3297bbef05c856be2dc18
CONVENTIONS: inner product linear in the first slot (source L249; Lean `inner` is conjugate-linear in the first slot); Euclidean norm on R^{2d} (R1); d >= 1 (R2); # = encard (R3); dim = finrank (R4); N_{d,f} in ENat (R6); Gram eigenvalues 0-indexed, nonincreasing (R7); R_f in ENNReal, sigma_f in EReal (R8); closed balls, delta-separated means dist >= delta (R9); explicit beta (R10)
STANDING_ASSUMPTIONS: -
EXTERNAL_POLICY: cited results are EXTERNAL nodes; each must be proved in Lean (no axioms) before any dependent node is credited; uncited standard facts that carry an obligation of their own (strong continuity, eigenvalue continuity, Poincare separation, the Hermite basis, Riemann-Lebesgue) are external nodes too, while textbook facts used in one line (identity theorem, Tonelli, Vandermonde, Hoelder, continuity of the determinant, density of finite-rank operators) are not separate nodes; uncited standard facts asserted without argument inside one step (entire extension L1232, H^1 differentiability L1318, change of variables L1373) are not nodes and are marked SOURCE_GAP on that step; a cited result whose proof is printed in the source is a claim carrying that proof (lem:chi.2), the one exception being ext:reciprocal-exppoly, whose printed argument (L581) depends on prop:indep#expsum, recorded on its consumers
FROZEN_ANCHORS: prop:indep, thm:count, cor:ae, cor:rank, prop:superadd, lem:kyfan, thm:gram-projections, prop:localization, prop:hrt-equiv, thm:hrt-volume, prop:counting-covering, cor:quant.dist-sum, cor:quant.in-particular, cor:measure, sec2.3#gram-eig, sec4#Rf, prop:gauss-eig.lower, prop:gauss-eig.order, cor:gauss-measure.bound, cor:gauss-measure.sharp, prop:gauss-nondeg, sec4.1#gauss-norm, thm:global, thm:global#loj, prop:gauss-hausdorff, prop:gauss-hausdorff#loj, prop:gauss-hausdorff#sharp, prop:ellipsoid, cor:total-volume, sec5.2#gauss-shift-order, sec5.2#hermite-M0, sec1#H1-weak, sec5.2#Vm-dim, sec1#tfshift, sec2.3#gram-eig-unique
FROZEN_MANIFEST: manifest/frozen-anchors.json | sha256:48bdbefe17d3e93807c57fd3a85ad9a8ee2d211ebed2d8dcb7ac9ba60d52735f
WRITER: orchestrator-session-01R5qLAp
GLOBAL_REVIEWER: -
GLOBAL_REVIEW_REF: -

The dependency direction is `NODE -> prerequisite`. `DEPS` is conjunctive.
Lean fields are planning metadata only.

## Nodes

NODE: sec1#tfshift
KIND: claim
TITLE: Time-frequency shift: pi(a,b)f(t) = e^{2 pi i b.t} f(t-a)
STATEMENT_SOURCE: source/arxiv_version.tex#sec1-tfshift@L72-L75
PROOF_SOURCE: source/arxiv_version.tex#sec1-tfshift@L72-L75
CONTRACT_ID: paper.def.pi.characterization
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: f in L^2(R^d); z = (a,b) in R^d x R^d
SOURCE_QUANTIFIERS: for all z, f
SOURCE_CONCLUSION: pi(z)f(t) = e^{2 pi i b.t} f(t-a) (for a.e. t, as an L^2 class)
CONSTANT_SCOPE: none
FROZEN_FILE: HRTLean/Frozen/TfShiftApplyAe.lean
FROZEN_DECL: HRT.tfShift_apply_ae
FROZEN_ANCHOR_ID: tfShift_apply_ae_v1
FROZEN_ABI_SHA256: f0ed954b6a8c282079e877967ac890fb9d9424cb57b0c91c6e6d19f0b962a1ac
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-review-A
REVIEWER: -
LEAN_STATUS: PROVED
LEAN_REF: HRT.tfShift_apply_ae
LEAN_NOTE: sealed 2026-12-19 at Phase 1 (by exact HRT.Provider.tfShift_apply_ae z f); node added by the 2026-12-20 topology review
NOTE: Definition-level characterization of pi(z), the sixth Phase 1 anchor (S-1).

NODE: sec2.1#weyl
KIND: display
TITLE: Composition law of time-frequency shifts
STATEMENT_SOURCE: source/arxiv_version.tex#sec2.1-weyl@L262-L282
PROOF_SOURCE: source/arxiv_version.tex#sec2.1-weyl@L262-L282
CONTRACT_ID: src.sec2.1#weyl
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: z, w in R^{2d}
SOURCE_CONCLUSION: rho(a,b) = e^{-pi i a.b} pi(a,b) and rho unitary; rho(z)rho(w) = e^{-pi i omega(z,w)} rho(z+w); rho(z)^* rho(w) = e^{pi i omega(z,w)} rho(w-z)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec1#tfshift
ROUTES: -
ROUTE_FOR: -
EDGE: sec1#tfshift | source/arxiv_version.tex#sec2.1-weyl@L262-L268 | computed from the definition of pi (L72-L75)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PARTIAL
LEAN_REF: HRT.tfShift_comm, HRT.tfShift_tfShift
LEAN_NOTE: commutation law and the pi composition law pi(w)pi(z) = e^{-2 pi i <b_z, a_w>} pi(w+z) proved (Infra/TFShift, Infra/StftDecay); the rho(z) relation is not formalized
NOTE: Displayed identities stated without proof ("satisfies the relation"); a direct computation from the definition of pi. SOURCE_GAP: the identities are asserted without proof (L266-L282, "satisfies the relation").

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
EDGE: sec2.1#weyl | source/arxiv_version.tex#eq:modulus@L288-L291 | reconstruction: composition law and (equi:chi)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRT.norm_inner_tfShift_tfShift_eq
LEAN_NOTE: stated as |<pi(z1)f, pi(z2)f>| = |<f, pi(z2 - z1)f>| = |V_ff(z2 - z1)| (Lean inner product convention; same modulus), from the composition law HRT.inner_tfShift_tfShift_eq_shift at w = 0
NOTE: SOURCE_GAP: asserted without proof ("One can readily verify", L288). The edge to sec2.1#weyl is a reconstruction of the omitted verification, not a printed use.

NODE: ext:strong-continuity
KIND: external
TITLE: Strong continuity of z -> pi(z)f in L^2
STATEMENT_SOURCE: external:standard#strong-continuity
PROOF_SOURCE: external:standard#strong-continuity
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
NOTE: Used without citation at L604 (cor:ae), L992 (lem:blocks) and L1330 (sec5.2#rho-expansion); input of the Lean routes lem:chi.4#pr5 (PR-5), prop:hrt-equiv#riesz (PR-11) and prop:counting-covering#riesz (PR-12). Must be proved in Lean (EXTERNAL_POLICY).

NODE: lem:chi.1
KIND: external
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
SOURCE_HYPOTHESES: norm(f) = 1; g in L^2
SOURCE_QUANTIFIERS: for all g
SOURCE_CONCLUSION: V_gf continuous and vanishing at infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: lem:chi.4#cited, lem:chi.4#pr5
ROUTE_FOR: -
EDGE: lem:chi.4#cited | external:Gr01#ch3 | printed proof is the citation (L292)
EDGE: lem:chi.4#pr5 | external:HRTLean-DEVIATIONS#PR-5 | Lean route (half-period trick)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRT.continuous_stft, HRT.tendsto_stft_cocompact
LEAN_NOTE: route PR-5 (docs/DEVIATIONS.md): vanishing at infinity by a half-period trick, w = (2||z||^2)^{-1} J z gives sigma(z,w) = 1/2, so 2|V_gf(z)| <= ||g - pi(w)g|| ||f|| + ||g|| ||f - pi(w)f|| -> 0 by strong continuity; no density argument
NOTE: Cited to [Gr01, Ch.3]/[BAKO20, Ch.1]. Lean route PR-5 (half-period trick); no density argument needed.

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
LEAN_NOTE: not used in Lean (consumed only by the source route lem:chi.4#cited)
NOTE: Cited at L292 ([Gr01, Ch. 3], [BAKO20, Ch. 1]); only consumer lem:chi.4#cited.

NODE: lem:chi.4#cited
KIND: route
TITLE: Lemma 2.1(4) by citation of [Gr01, Ch.3] and [BAKO20, Ch.1]
STATEMENT_SOURCE: source/arxiv_version.tex#lem:chi@L294-L302
PROOF_SOURCE: external:Gr01#ch3
CONTRACT_ID: src.lem:chi.4#cited
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: norm(f) = 1; g in L^2
SOURCE_QUANTIFIERS: for all g
SOURCE_CONCLUSION: V_g f in C_0(R^{2d})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:stft-c0
ROUTES: -
ROUTE_FOR: lem:chi.4
EDGE: ext:stft-c0 | source/arxiv_version.tex#lem:chi@L292-L300 | Lemma 2.1(4) recorded in [Gr01, Ch. 3] and [BAKO20, Ch. 1]
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-review-A
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: not used in Lean (the Lean proof takes lem:chi.4#pr5)
NOTE: The printed route (L292). Credited only if the cited proof is formalized (EXTERNAL_POLICY).

NODE: lem:chi.4#pr5
KIND: route
TITLE: Lemma 2.1(4), Lean route PR-5: half-period trick and strong continuity
STATEMENT_SOURCE: source/arxiv_version.tex#lem:chi@L294-L302
PROOF_SOURCE: external:HRTLean-DEVIATIONS#PR-5
CONTRACT_ID: src.lem:chi.4#pr5
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: f, g in L^2
SOURCE_QUANTIFIERS: for all f, g
SOURCE_CONCLUSION: V_g f in C_0(R^{2d})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:strong-continuity, sec2.1#weyl
ROUTES: -
ROUTE_FOR: lem:chi.4
EDGE: ext:strong-continuity | external:HRTLean-DEVIATIONS#PR-5 | norm(g - pi(w)g) -> 0; continuity of z -> V_g f(z)
EDGE: sec2.1#weyl | external:HRTLean-DEVIATIONS#PR-5 | sigma(z,w) = 1/2 gives V_g f(z) = -V_{pi(w)g} pi(w) f(z)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-review-A
REVIEWER: -
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: -
LEAN_NOTE: route PR-5 of lem:chi.4, which the sealed provider follows; individual Lean lemmas not mapped by the 2026-12-20 topology review
NOTE: Not in the source; added for the Lean proof (ledger row PR-5). Proves the norm-free form.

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
EDGE: lem:chi.4 | source/arxiv_version.tex#lem:chi-proof@L303-L303 | abs(V_ff(nw)) = 1 for all n contradicts vanishing at infinity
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
TITLE: Exponential sums with distinct symplectic frequencies vanishing near 0 have zero coefficients
STATEMENT_SOURCE: source/arxiv_version.tex#prop:indep-proof@L371-L382
PROOF_SOURCE: source/arxiv_version.tex#prop:indep-proof@L371-L382
CONTRACT_ID: src.prop:indep#expsum
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z_1..z_N distinct in R^{2d}; sum_i c_i e^{2 pi i omega(z_i,w)} = 0 for all w in a neighbourhood of 0
SOURCE_QUANTIFIERS: for all N, z, c
SOURCE_CONCLUSION: c_1 = ... = c_N = 0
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
LEAN_REF: HRT.Provider.coeffs_eq_zero_of_sum_sympChar
LEAN_NOTE: route PR-1: HRT.Provider.coeffs_eq_zero_of_sum_sympChar is this statement (z injective, vanishing near 0), by the identity theorem on the connected phase space and Dedekind independence
NOTE: Source route: generic direction p off the hyperplanes omega(z_j - z_k, .) = 0 (nondegeneracy of omega, L371-L374), restriction to w = tp, N-1 derivatives at 0 and an invertible Vandermonde matrix (L378-L382). Lean route PR-1: identity theorem on the connected phase space, then Dedekind independence. Neither route has graph prerequisites. Also reused by thm:count#pr3-4 (PR-4) and implicit in L581 ("the product has only the frequency 0").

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
SOURCE_CONCLUSION: for z in E(f,V), P_z maps into V and vanishes on V^perp, so it restricts to an element of End(V) (dim m^2); the restrictions are linearly independent; hence #E(f,V) <= m^2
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
LEAN_STATUS: PARTIAL
LEAN_REF: -
LEAN_NOTE: only the inclusion z + E(f,V2) contained in E(f, V1 + pi(z)V2), used by route prop:superadd#pr7, is proved (inline in HRT.Provider.exists_glue); not used by thm:count (route PR-3 works with arbitrary distinct z0, z1 in E)
NOTE: -

NODE: thm:count#pq
KIND: step
TITLE: V_ff(w+z') = p(w)V_ff(w) and V_ff(w-z') = q(w)V_ff(w)
STATEMENT_SOURCE: source/arxiv_version.tex#thm:count-proof@L537-L572
PROOF_SOURCE: source/arxiv_version.tex#thm:count-proof@L535-L572
CONTRACT_ID: src.thm:count#pq
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: norm(f) = 1; dim V = m; #E = m^2; 0 in E; z' in E \ {0}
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
EDGE: prop:indep#trace | source/arxiv_version.tex#thm:count-proof@L552-L552 | trace formula
EDGE: sec2.1#weyl | source/arxiv_version.tex#thm:count-proof@L548-L549 | traces of R pi(w) and R^* pi(w)
EDGE: thm:count#le-msq | source/arxiv_version.tex#thm:count-proof@L535-L543 | P_z in End(V), dim m^2; expand R, R^*
EDGE: prop:indep | source/arxiv_version.tex#thm:count-proof@L535-L543 | independence makes {P_z : z in E} a basis
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: REPLACED_BY_ROUTE
LEAN_REF: HRT.Provider.sum_mul_inner_apply_eq, HRT.inner_tfShift_tfShift_eq_shift, HRT.Provider.false_of_card_eq_finrank
LEAN_NOTE: not used as stated: route thm:count#pr3-4 proves the variant S(w + (z1 - z0)) = p(w) S(w) inline; recorded: route PR-3: inline step hrel of HRT.Provider.false_of_card_eq_finrank; S(w + (z1 - z0)) = p(w) S(w) for S(w) = <f, pi(w)f>, both relations from the same rank-one expansion with independent coefficients (R^* not used), trace step on a finite span as in PR-2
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
LEAN_STATUS: REPLACED_BY_ROUTE
LEAN_REF: HRT.eq_zero_of_evalExp_eventually_zero, HRT.exists_evalExp_add
LEAN_NOTE: not used as stated: route thm:count#pr3-4 proves the variant q'p = 1 in the group algebra inline; recorded: q'p = 1 in the group algebra AddMonoidAlgebra C (Phase d ->L[R] R), from q'(w)p(w) = 1 near 0 by the identity theorem and Dedekind independence of characters (as PR-1)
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
NOTE: The source gives a self-contained extreme-frequency argument at L581; it will be proved in Lean, not assumed. The in-source argument (L581) also assumes unique exponential-polynomial coefficients (prop:indep#expsum in 2d form); external nodes carry no DEPS, so this is recorded here.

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
DEPS: -
ROUTES: thm:count#source, thm:count#pr3-4
ROUTE_FOR: -
EDGE: thm:count#source | source/arxiv_version.tex#thm:count-proof@L525-L590 | printed argument
EDGE: thm:count#pr3-4 | external:HRTLean-DEVIATIONS#PR-3 | Lean route (PR-3 with PR-4)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED
LEAN_REF: HRT.exceptionalSet_encard_le
LEAN_NOTE: sealed 2026-12-19 (by exact HRT.Provider.exceptionalSet_encard_le hd f hf V hm hV); independent seal audit PASS, docs/audits/2026-12-19-thm35-seal-audit.md
NOTE: -

NODE: thm:count#source
KIND: route
TITLE: Theorem 3.5, printed proof
STATEMENT_SOURCE: source/arxiv_version.tex#thm:count@L514-L523
PROOF_SOURCE: source/arxiv_version.tex#thm:count-proof@L525-L590
CONTRACT_ID: src.thm:count#source
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d >= 1; f != 0; dim V = m >= 2
SOURCE_QUANTIFIERS: d, f, V, m
SOURCE_CONCLUSION: #E(f,V) <= m^2 - 1 (in particular finite)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:count#le-msq, thm:count#translate, thm:count#pq, thm:count#analytic, ext:reciprocal-exppoly, lem:chi.1, lem:chi.2, lem:chi.4, prop:indep#expsum
ROUTES: -
ROUTE_FOR: thm:count
EDGE: thm:count#le-msq | source/arxiv_version.tex#thm:count-proof@L527-L527 | first bound #E <= m^2
EDGE: thm:count#translate | source/arxiv_version.tex#thm:count-proof@L529-L535 | reduce to 0 in E
EDGE: thm:count#pq | source/arxiv_version.tex#thm:count-proof@L585-L587 | (eq:pq) with p = c e^{2 pi i alpha.w} gives (eq:abs)
EDGE: thm:count#analytic | source/arxiv_version.tex#thm:count-proof@L578-L581 | p(w)q(w+z') = 1 everywhere
EDGE: ext:reciprocal-exppoly | source/arxiv_version.tex#thm:count-proof@L581-L585 | p is a single exponential
EDGE: lem:chi.1 | source/arxiv_version.tex#thm:count-proof@L589-L589 | abs(V_ff(kz')) = abs(c)^k abs(V_ff(0)) = abs(c)^k
EDGE: lem:chi.2 | source/arxiv_version.tex#thm:count-proof@L589-L589 | abs(V_ff) <= 1 forces abs(c) = 1
EDGE: lem:chi.4 | source/arxiv_version.tex#thm:count-proof@L589-L589 | abs(V_ff(kz')) = 1 for all k contradicts C_0
EDGE: prop:indep#expsum | source/arxiv_version.tex#thm:count-proof@L581-L581 | the product has only the frequency 0: unique coefficients of exponential sums
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-review-A
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: not used in Lean (the Lean proof takes thm:count#pr3-4)
NOTE: The printed argument.

NODE: thm:count#pr3-4
KIND: route
TITLE: Theorem 3.5, Lean route PR-3/PR-4: no translation; group-algebra reciprocity; k = +-1
STATEMENT_SOURCE: source/arxiv_version.tex#thm:count@L514-L523
PROOF_SOURCE: external:HRTLean-DEVIATIONS#PR-3
CONTRACT_ID: src.thm:count#pr3-4
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d >= 1; f != 0; dim V = m >= 2
SOURCE_QUANTIFIERS: d, f, V, m
SOURCE_CONCLUSION: #E(f,V) <= m^2 - 1 (in particular finite)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:count#le-msq, prop:indep, prop:indep#trace, sec2.1#weyl, prop:indep#expsum, ext:reciprocal-exppoly, lem:chi.1, lem:chi.2, lem:chi.4
ROUTES: -
ROUTE_FOR: thm:count
EDGE: thm:count#le-msq | external:HRTLean-DEVIATIONS#PR-3 | {P_z : z in E} spans End(V) when #E = m^2
EDGE: prop:indep | external:HRTLean-DEVIATIONS#PR-3 | independence of the P_z (basis)
EDGE: prop:indep#trace | external:HRTLean-DEVIATIONS#PR-3 | pairing with pi(w): trace on a finite span (PR-2)
EDGE: sec2.1#weyl | external:HRTLean-DEVIATIONS#PR-3 | phases of pi(w)pi(z1) and of the rank-one map at z0, z1
EDGE: prop:indep#expsum | external:HRTLean-DEVIATIONS#PR-4 | identity theorem + Dedekind: function identity to group algebra
EDGE: ext:reciprocal-exppoly | external:HRTLean-DEVIATIONS#PR-4 | p is a single term (TwoUniqueSums form)
EDGE: lem:chi.1 | external:HRTLean-DEVIATIONS#PR-4 | abs(S(0)) = 1
EDGE: lem:chi.4 | external:HRTLean-DEVIATIONS#PR-4 | continuity: S nonzero near 0
EDGE: lem:chi.2 | external:HRTLean-DEVIATIONS#PR-4 | abs(S) <= 1 and abs(S(delta)) = 1 force delta = 0
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-review-A
REVIEWER: -
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: -
LEAN_NOTE: route PR-3 of thm:count, which the sealed provider follows; individual Lean lemmas not mapped by the 2026-12-20 topology review
NOTE: Not in the source; added for the Lean proof (ledger rows PR-3 and PR-4).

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
EDGE: eq:modulus | source/arxiv_version.tex#cor:ae-proof@L610-L610 | abs(<pi(z_1)f,pi(z_2)f>) = abs(V_ff(z_2-z_1)) (Lean: N = 2 covered by the general step, route PR-8)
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
EDGE: eq:modulus | source/arxiv_version.tex#cor:rank-proof@L638-L638 | proportional shifts have abs(V_ff) = 1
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
NOTE: L649's third clause, N(m) <= m^2 - 1 for m >= 2, is not part of this node; its consumers cite thm:count directly.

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
DEPS: -
ROUTES: prop:superadd#source, prop:superadd#pr7
ROUTE_FOR: -
EDGE: prop:superadd#source | source/arxiv_version.tex#prop:superadd-proof@L662-L704 | printed argument
EDGE: prop:superadd#pr7 | external:HRTLean-DEVIATIONS#PR-7 | Lean route (PR-7 with PR-6)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED
LEAN_REF: HRT.countingFn_superadditive
LEAN_NOTE: sealed 2026-12-19 (by exact HRT.Provider.countingFn_superadditive hd f hf); routes PR-6, PR-7: each admissible pair glued far apart (HRT.Provider.exists_glue), dimensions m >= 1 realized by gluing copies of {0}; independent seal audit PASS, docs/audits/2026-12-19-cor38-prop39-seal-audit.md
NOTE: -

NODE: prop:superadd#source
KIND: route
TITLE: Proposition 3.9, printed proof
STATEMENT_SOURCE: source/arxiv_version.tex#prop:superadd@L654-L660
PROOF_SOURCE: source/arxiv_version.tex#prop:superadd-proof@L662-L704
CONTRACT_ID: src.prop:superadd#source
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d >= 1; f != 0; m, n >= 1
SOURCE_QUANTIFIERS: d, f, m, n
SOURCE_CONCLUSION: N(m+n) >= N(m) + N(n); N(m+1) >= N(m) + 1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:count, thm:count#translate, prop:superadd#decay, sec3#N1, sec2.1#weyl
ROUTES: -
ROUTE_FOR: prop:superadd
EDGE: thm:count | source/arxiv_version.tex#prop:superadd-proof@L663-L663 | N(m), N(n) finite, so attained
EDGE: thm:count#translate | source/arxiv_version.tex#prop:superadd-proof@L692-L692 | E(f, pi(z)V_2) = z + E(f,V_2)
EDGE: prop:superadd#decay | source/arxiv_version.tex#prop:superadd-proof@L681-L688 | dim V = m + n for abs(z) large
EDGE: sec2.1#weyl | source/arxiv_version.tex#prop:superadd-proof@L677-L677 | span G(f, z + Lambda_2) = pi(z) V_2
EDGE: sec3#N1 | source/arxiv_version.tex#prop:superadd-proof@L663-L703 | admissible Lambda exist, N(1) finite; N(1) = 1
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: not used in Lean (the Lean proof takes prop:superadd#pr7)
NOTE: The printed argument (fragment F-9 of slice-review-A).

NODE: prop:superadd#pr7
KIND: route
TITLE: Proposition 3.9, Lean route PR-7 (with PR-6): glue every admissible pair; no Cor 3.6
STATEMENT_SOURCE: source/arxiv_version.tex#prop:superadd@L654-L660
PROOF_SOURCE: external:HRTLean-DEVIATIONS#PR-7
CONTRACT_ID: src.prop:superadd#pr7
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d >= 1; f != 0; m, n >= 1
SOURCE_QUANTIFIERS: d, f, m, n
SOURCE_CONCLUSION: N(m+n) >= N(m) + N(n) in ENat; N(m+1) >= N(m) + 1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:count, thm:count#translate, prop:superadd#decay, sec2.1#weyl, lem:chi.2, eq:modulus
ROUTES: -
ROUTE_FOR: prop:superadd
EDGE: thm:count | external:HRTLean-DEVIATIONS#PR-7 | E(f,V) finite when dim V >= 2
EDGE: lem:chi.2 | external:HRTLean-DEVIATIONS#PR-7 | at most one point when dim V <= 1 (never proportional)
EDGE: eq:modulus | external:HRTLean-DEVIATIONS#PR-7 | at most one point when dim V <= 1 (never proportional)
EDGE: thm:count#translate | external:HRTLean-DEVIATIONS#PR-7 | E(f, pi(z)V_2) contains z + E(f,V_2); only this inclusion, inside V_1 + pi(z)V_2, is used
EDGE: sec2.1#weyl | external:HRTLean-DEVIATIONS#PR-7 | span G(f, z + Lambda_2) = pi(z) V_2; gluing copies of {0}
EDGE: prop:superadd#decay | external:HRTLean-DEVIATIONS#PR-6 | V_1 meets pi(z)V_2 only in 0 for abs(z) large
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-review-A
REVIEWER: -
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: -
LEAN_NOTE: route PR-7 of prop:superadd, which the sealed provider follows; individual Lean lemmas not mapped by the 2026-12-20 topology review
NOTE: Not in the source (ledger rows PR-7, PR-6). "At most one point when dim V <= 1" uses lem:chi.2 and eq:modulus, the source's argument at L610, as in PR-8.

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
NOTE: In the source only finite-rank X = sum_j c_j P_{z_j} is consumed (by the source route thm:gram-projections#hs). The Lean proof takes route thm:gram-projections#moyal (PR-14), so this identity is not formalized. SOURCE_GAP: L319 asserts without argument that the extended S X equals tr(X pi(w)) for trace-class X; the HS extension itself is the one-line density argument at L315.

NODE: lem:chi.3
KIND: external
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
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: REPLACED_BY_ROUTE
LEAN_REF: -
LEAN_NOTE: no Lean declaration; not needed in Lean (route PR-10): abs(<pi(z_k)f, pi(z)f>) = abs(V_ff(z - z_k)) directly from the eq:modulus lemma HRT.norm_inner_tfShift_tfShift_eq and norm_inner_symm
NOTE: Cited ([Gr01, Ch.3], [BAKO20, Ch.1], L292); no printed proof. Only consumer is the source route prop:localization#ginv (L845); the Lean route PR-10 does not use it, so it is not a Lean obligation (S-1 deferral).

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
LEAN_REF: HRT.gramEig_spec
LEAN_NOTE: sealed 2026-12-19 at the Phase 2 freeze (by exact HRT.Provider.gramEig_spec v); 0-indexed (R7); the companion anchor gramEig_unique_v1 (node sec2.3#gram-eig-unique, sealed) pins the list as the unique antitone root list of the characteristic polynomial
NOTE: Definition-level characterization of lambda_i(G) (rulings R7, D-7).

NODE: sec2.3#gram-eig-unique
KIND: claim
TITLE: The nonincreasing eigenvalue list of a Gram matrix is unique
STATEMENT_SOURCE: source/arxiv_version.tex#sec2.3-gram@L322-L323
PROOF_SOURCE: source/arxiv_version.tex#sec2.3-gram@L322-L323
CONTRACT_ID: paper.def.gramEigenvalues.uniqueness
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: v_1..v_N in a complex Hilbert space H
SOURCE_QUANTIFIERS: for all N, v
SOURCE_CONCLUSION: a nonincreasing real N-tuple over which charpoly(G) splits equals (lambda_1(G), ..., lambda_N(G))
CONSTANT_SCOPE: none
FROZEN_FILE: HRTLean/Frozen/GramEigUnique.lean
FROZEN_DECL: HRT.gramEig_unique
FROZEN_ANCHOR_ID: gramEig_unique_v1
FROZEN_ABI_SHA256: 034b5d763e266ac4676a4fd0772095c0bc93aa3a393cc211adb05870b56f159a
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-review-A
REVIEWER: -
LEAN_STATUS: PROVED
LEAN_REF: HRT.gramEig_unique
LEAN_NOTE: sealed 2026-12-19 at the Phase 2 freeze (by exact HRT.Provider.gramEig_unique v μ hμ hchar); node added by the 2026-12-20 topology review
NOTE: Companion of gramEig_spec (R7, D-7); "we arrange its eigenvalues in nonincreasing order".

NODE: ext:kyfan
KIND: external
TITLE: Ky Fan maximum principle
STATEMENT_SOURCE: external:Fan49#cited
PROOF_SOURCE: external:Fan49#cited
CONTRACT_ID: src.ext:kyfan
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: S positive semidefinite of finite rank on a complex Hilbert space H; P orthogonal projection on H of rank <= m
SOURCE_QUANTIFIERS: for all S, P
SOURCE_CONCLUSION: tr(P S P) <= lambda_1(S) + ... + lambda_m(S) (nonzero eigenvalues of S in nonincreasing order, padded with 0)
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
LEAN_NOTE: not used in Lean as stated: route lem:kyfan#pr9 (PR-9) proves the case it needs inline
NOTE: Cited at L337 as [Fan49] (no theorem number). Applied to S = TT^* at L337-L341. Consumed only by lem:kyfan#fan; the Lean route lem:kyfan#pr9 (PR-9) proves its own special case.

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
DEPS: -
ROUTES: lem:kyfan#fan, lem:kyfan#pr9
ROUTE_FOR: -
EDGE: lem:kyfan#fan | source/arxiv_version.tex#lem:kyfan-proof@L332-L342 | printed argument (Ky Fan)
EDGE: lem:kyfan#pr9 | external:HRTLean-DEVIATIONS#PR-9 | Lean route (eigenbasis rotation, inline Ky Fan)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED
LEAN_REF: HRT.gramEig_le_sum_infDist_sq
LEAN_NOTE: sealed 2026-12-19 (by exact HRT.Provider.gramEig_le_sum_infDist_sq v m hm V hV); route PR-9 (docs/DEVIATIONS.md): orthogonal family g_k = sum_j (u_k)_j v_j along the Gram eigenvectors, Ky Fan proved inline (ext:kyfan); independent seal audit PASS, docs/audits/2026-12-19-lemma22-seal-audit.md
NOTE: -

NODE: lem:kyfan#fan
KIND: route
TITLE: Lemma 2.2, printed proof via T, TT^* and Ky Fan's maximum principle
STATEMENT_SOURCE: source/arxiv_version.tex#lem:kyfan@L325-L330
PROOF_SOURCE: source/arxiv_version.tex#lem:kyfan-proof@L332-L342
CONTRACT_ID: src.lem:kyfan#fan
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: v_1..v_N in H; 0 <= m <= N-1; dim V <= m
SOURCE_QUANTIFIERS: H, N, v, m, V
SOURCE_CONCLUSION: lambda_{m+1}(G) <= sum_{i=m+1}^N lambda_i(G) <= sum_j dist(v_j,V)^2
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec2.3#gram-eig, lem:kyfan#ttstar, ext:kyfan
ROUTES: -
ROUTE_FOR: lem:kyfan
EDGE: sec2.3#gram-eig | source/arxiv_version.tex#lem:kyfan@L328-L328 | lambda_i nonincreasing, >= 0: first inequality
EDGE: lem:kyfan#ttstar | source/arxiv_version.tex#lem:kyfan-proof@L333-L335 | spectra of TT^* and G; trace identity
EDGE: ext:kyfan | source/arxiv_version.tex#lem:kyfan-proof@L337-L341 | tr(P_V TT^* P_V) <= sum_{i<=m} lambda_i(G)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-review-A
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: not used in Lean (the Lean proof takes lem:kyfan#pr9)
NOTE: The printed argument.

NODE: lem:kyfan#ttstar
KIND: step
TITLE: T^*T = G; nonzero eigenvalues of TT^* and G coincide; trace identity for dist^2
STATEMENT_SOURCE: source/arxiv_version.tex#lem:kyfan-proof@L333-L335
PROOF_SOURCE: source/arxiv_version.tex#lem:kyfan-proof@L333-L335
CONTRACT_ID: src.lem:kyfan#ttstar
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: v_1..v_N in H; Tc = sum_j c_j v_j; V finite-dimensional
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: T^*T = G; nonzero eigenvalues of TT^* and G agree with multiplicity; sum_j norm((I-P_V)v_j)^2 = tr(TT^*) - tr(P_V TT^* P_V)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-review-A
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: not used in Lean (consumed only by source routes)
NOTE: SOURCE_GAP: the coincidence of the nonzero spectra of TT^* and T^*T is asserted at L333 without proof (H may be infinite-dimensional). The trace identity is displayed at L335.

NODE: lem:kyfan#pr9
KIND: route
TITLE: Lemma 2.2, Lean route PR-9: rotate along an eigenbasis of G; Ky Fan proved inline
STATEMENT_SOURCE: source/arxiv_version.tex#lem:kyfan@L325-L330
PROOF_SOURCE: external:HRTLean-DEVIATIONS#PR-9
CONTRACT_ID: src.lem:kyfan#pr9
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: v_1..v_N in H; 0 <= m <= N-1; dim V <= m
SOURCE_QUANTIFIERS: H, N, v, m, V
SOURCE_CONCLUSION: lambda_{m+1}(G) <= sum_{i=m+1}^N lambda_i(G) <= sum_j dist(v_j,V)^2
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec2.3#gram-eig
ROUTES: -
ROUTE_FOR: lem:kyfan
EDGE: sec2.3#gram-eig | external:HRTLean-DEVIATIONS#PR-9 | eigenbasis u_k of G with norm(g_k)^2 = lambda_k, ordered
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-review-A
REVIEWER: -
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRT.Provider.sum_norm_starProjection_sq_le, HRT.Provider.sum_norm_inner_sq_div_le
LEAN_NOTE: route PR-9 of lem:kyfan; the Ky Fan case it needs is proved inline: proved for the case used (route PR-9): for an orthogonal family with norms^2 lambda_k and a finite-dimensional V, sum_k norm(P_V g_k)^2 <= t dim V + sum_k max(lambda_k - t, 0) for t >= 0 (Bessel weights in [0,1], threshold bound); no axioms
NOTE: Not in the source (ledger row PR-9); no T, TT^* or ext:kyfan.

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
TITLE: int phi >= (2s/(N+1))^{2d}
STATEMENT_SOURCE: source/arxiv_version.tex#eq:intphi@L434-L436
PROOF_SOURCE: source/arxiv_version.tex#thm:gram-projections-proof@L437-L447
CONTRACT_ID: src.thm:gram-projections#intphi
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: N >= 2; s > 0
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: int_{R^{2d}} phi >= (2s/(N+1))^{2d}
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
NOTE: Concavity bound cos(pi t/(2s)) >= 1 - abs(t)/s on [-s,s] (L439). Smoothness split off into thm:gram-projections#phi-smooth.

NODE: thm:gram-projections#phi-smooth
KIND: step
TITLE: Cutoff phi = prod cos^N on Q is C^{N-1}, supported in Q, derivatives <= N-1 vanish on dQ
STATEMENT_SOURCE: source/arxiv_version.tex#thm:gram-projections-proof@L429-L433
PROOF_SOURCE: source/arxiv_version.tex#thm:gram-projections-proof@L429-L433
CONTRACT_ID: src.thm:gram-projections#phi-smooth
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: N >= 2; s > 0; phi as defined at L431
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: phi in C^{N-1}(R^{2d}); supp phi in Q; d^alpha phi = 0 on dQ for abs(alpha) <= N-1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-review-A
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: not used in Lean (consumed only by source routes)
NOTE: SOURCE_GAP: asserted at L433 without proof. Consumed only by the source route thm:gram-projections#dual-ibp; not formalized after PR-14 (S-2).

NODE: thm:gram-projections#dual
KIND: step
TITLE: |c_i| int phi <= ||F||_{L^2(Q)} ||psi_i||_{L^2}
STATEMENT_SOURCE: source/arxiv_version.tex#thm:gram-projections-proof@L455-L462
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
DEPS: -
ROUTES: thm:gram-projections#dual-ibp, thm:gram-projections#dual-pr14
ROUTE_FOR: -
EDGE: thm:gram-projections#dual-ibp | source/arxiv_version.tex#thm:gram-projections-proof@L451-L462 | printed route
EDGE: thm:gram-projections#dual-pr14 | external:HRTLean-DEVIATIONS#PR-14 | Lean route (b)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRT.ExpSum.integral_Fsum_mul_psibar, HRT.ExpSum.lam1_succ, HRT.ExpSum.alternating_sum_choose_pow
LEAN_NOTE: route PR-14: conj psi_i on Q is defined by its expansion psibar = e_{-nu_i} sum_q A_q m_i(Xi_q) e_{-Xi_q}; int_Q F psibar_i = c_i int_Q phi reduces to the one-variable identity lam_eta(k+1) = eta lam_eta(k) (fundamental theorem of calculus on [-s,s], boundary terms vanish by finite differences) instead of integration by parts in 2d variables; Cauchy-Schwarz is in HRT.ExpSum.expSum_lower_bound
NOTE: -

NODE: thm:gram-projections#dual-ibp
KIND: route
TITLE: (eq:dual), printed route: integration by parts against the order-(N-1) operator
STATEMENT_SOURCE: source/arxiv_version.tex#thm:gram-projections-proof@L455-L462
PROOF_SOURCE: source/arxiv_version.tex#thm:gram-projections-proof@L451-L462
CONTRACT_ID: src.thm:gram-projections#dual-ibp
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: nu_1..nu_N distinct; phi as at L431
SOURCE_QUANTIFIERS: for all i
SOURCE_CONCLUSION: hat psi_i(nu_k) = delta_ik int phi; abs(c_i) int phi <= norm(F)_{L^2(Q)} norm(psi_i)_2
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:gram-projections#phi-smooth
ROUTES: -
ROUTE_FOR: thm:gram-projections#dual
EDGE: thm:gram-projections#phi-smooth | source/arxiv_version.tex#thm:gram-projections-proof@L455-L455 | no boundary terms
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-review-A
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: not used in Lean (the Lean proof takes thm:gram-projections#dual-pr14)
NOTE: The printed argument.

NODE: thm:gram-projections#dual-pr14
KIND: route
TITLE: (eq:dual), Lean route PR-14(b): psi_i by its expansion; one-variable FTC identity
STATEMENT_SOURCE: source/arxiv_version.tex#thm:gram-projections-proof@L455-L462
PROOF_SOURCE: external:HRTLean-DEVIATIONS#PR-14
CONTRACT_ID: src.thm:gram-projections#dual-pr14
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: nu_1..nu_N distinct; phi as at L431
SOURCE_QUANTIFIERS: for all i
SOURCE_CONCLUSION: int_Q F conj(psi_i) = c_i int_Q phi; abs(c_i) int phi <= norm(F)_{L^2(Q)} norm(psi_i)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:gram-projections#phi-expansion
ROUTES: -
ROUTE_FOR: thm:gram-projections#dual
EDGE: thm:gram-projections#phi-expansion | external:HRTLean-DEVIATIONS#PR-14 | conj psi_i = e_{-nu_i} sum_q A_q m_i e_{-Xi_q}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-review-A
REVIEWER: -
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: -
LEAN_NOTE: route PR-14 of thm:gram-projections#dual, which the sealed provider follows; individual Lean lemmas not mapped by the 2026-12-20 topology review
NOTE: Not in the source (PR-14(b)); boundary terms vanish because sum_q (-1)^q C(N,q) p(q) = 0 for deg p < N; C^{N-1} smoothness of phi is not used.

NODE: thm:gram-projections#phi-expansion
KIND: step
TITLE: On Q, phi = sum_q a_q e^{2 pi i xi_q.w} with a_q >= 0, sum a_q = 1, abs(xi_q) <= dN/(2r)
STATEMENT_SOURCE: source/arxiv_version.tex#thm:gram-projections-proof@L464-L479
PROOF_SOURCE: source/arxiv_version.tex#thm:gram-projections-proof@L464-L479
CONTRACT_ID: src.thm:gram-projections#phi-expansion
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: N >= 2; s = r/sqrt(2d), r > 0
SOURCE_QUANTIFIERS: for all w in Q
SOURCE_CONCLUSION: phi(w) = sum_q a_q e^{2 pi i xi_q.w}; a_q >= 0; sum_q a_q = 1; abs(xi_q) <= dN/(2r)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-review-A
REVIEWER: -
LEAN_STATUS: NOT_MAPPED
LEAN_REF: -
LEAN_NOTE: used by a Lean route; added by the 2026-12-20 topology review; Lean correspondence not mapped
NOTE: Binomial expansion of cos^N; shared by #psinorm (source) and #dual-pr14 (Lean).

NODE: thm:gram-projections#psinorm
KIND: step
TITLE: ||psi_i||_2^2 <= (2s)^{2d} (1 + dN/(2 r delta))^{2(N-1)}
STATEMENT_SOURCE: source/arxiv_version.tex#eq:psinorm@L490-L492
PROOF_SOURCE: source/arxiv_version.tex#thm:gram-projections-proof@L464-L492
CONTRACT_ID: src.thm:gram-projections#psinorm
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: nu_1..nu_N delta-separated; s = r/sqrt(2d)
SOURCE_QUANTIFIERS: for all i
SOURCE_CONCLUSION: |psi_i| <= (1 + dN/(2 r delta))^{N-1} on Q and ||psi_i||_2^2 <= (2s)^{2d} (1 + dN/(2 r delta))^{2(N-1)}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:gram-projections#phi-expansion, thm:gram-projections#nu
ROUTES: -
ROUTE_FOR: -
EDGE: thm:gram-projections#phi-expansion | source/arxiv_version.tex#thm:gram-projections-proof@L481-L487 | expand psi_i
EDGE: thm:gram-projections#nu | source/arxiv_version.tex#thm:gram-projections-proof@L487-L487 | abs(nu_i - nu_j) >= delta
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRT.ExpSum.norm_psibar_le
LEAN_NOTE: pointwise bound abs(psibar_i) <= (1 + sqrt(n) N/(4 s delta))^{N-1} on Q, which is (1 + dN/(2 r delta))^{N-1} for n = 2d, s = r/sqrt(2d); the L^2 bound is taken inside HRT.ExpSum.expSum_lower_bound
NOTE: Uses the cosine expansion of phi with nonnegative weights a_q summing to 1 and |xi_q| <= dN/(2r) (L466-L482).

NODE: thm:gram-projections#nu
KIND: step
TITLE: nu_j = J z_j: omega(z_j,w) = nu_j.w, abs(nu_i - nu_j) = abs(z_i - z_j); Q in B(0,r)
STATEMENT_SOURCE: source/arxiv_version.tex#thm:gram-projections-proof@L419-L419
PROOF_SOURCE: source/arxiv_version.tex#thm:gram-projections-proof@L419-L419
CONTRACT_ID: src.thm:gram-projections#nu
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z = {z_1..z_N} delta-separated; r > 0; s = r/sqrt(2d)
SOURCE_QUANTIFIERS: for all j
SOURCE_CONCLUSION: unique nu_j with omega(z_j,w) = nu_j.w; z -> nu orthogonal, so the nu_j are delta-separated; Q = [-s,s]^{2d} is contained in B(0,r)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-review-A
REVIEWER: -
LEAN_STATUS: NOT_MAPPED
LEAN_REF: -
LEAN_NOTE: used by a Lean route; added by the 2026-12-20 topology review; Lean correspondence not mapped
NOTE: Lean: PR-14(c) (measure-preserving isometry sending J z_j to nu_j).

NODE: thm:gram-projections#Fbound
KIND: step
TITLE: Exponential sums with delta-separated frequencies: lower bound for norm(F)_{L^2(Q)}
STATEMENT_SOURCE: source/arxiv_version.tex#thm:gram-projections-proof@L494-L497
PROOF_SOURCE: source/arxiv_version.tex#thm:gram-projections-proof@L494-L497
CONTRACT_ID: src.thm:gram-projections#Fbound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: N >= 2; delta > 0; r > 0; s = r/sqrt(2d); nu_1..nu_N delta-separated
SOURCE_QUANTIFIERS: for all c in C^N
SOURCE_CONCLUSION: F = sum_j c_j e^{2 pi i nu_j.w} satisfies norm(F)_{L^2(Q)}^2 >= (1/N)(2s/(N+1)^2)^{2d}(1 + dN/(2 r delta))^{-2(N-1)} norm(c)_2^2
CONSTANT_SCOPE: the factor depends only on d, N, r, delta
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:gram-projections#intphi, thm:gram-projections#dual, thm:gram-projections#psinorm
ROUTES: -
ROUTE_FOR: -
EDGE: thm:gram-projections#dual | source/arxiv_version.tex#thm:gram-projections-proof@L494-L496 | i with abs(c_i)^2 >= norm(c)^2/N
EDGE: thm:gram-projections#intphi | source/arxiv_version.tex#thm:gram-projections-proof@L496-L496 | lower bound on int phi
EDGE: thm:gram-projections#psinorm | source/arxiv_version.tex#thm:gram-projections-proof@L496-L496 | bound on norm(psi_i)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-review-A
REVIEWER: -
LEAN_STATUS: NOT_MAPPED
LEAN_REF: -
LEAN_NOTE: used by a Lean route; added by the 2026-12-20 topology review; Lean correspondence not mapped
NOTE: Independent of f. Consumed by thm:gram-projections (L498), thm:global (L1238-L1240) and thm:global#l2ball (PR-20(4)); "the key step" per L511.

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
CONSTANT_SCOPE: beta = beta(d,N,r,kappa,delta), explicit by (eq:beta) (R10); independent of f, Z
FROZEN_FILE: HRTLean/Frozen/Thm33.lean
FROZEN_DECL: HRT.posSemidef_projGram_sub_gramBeta
FROZEN_ANCHOR_ID: posSemidef_projGram_sub_gramBeta_v1
FROZEN_ABI_SHA256: d5dc13873cdd3b470d88d8eeed98c6050a63f971ffa841ded2c193945dfd4a97
DEPS: thm:gram-projections#cAc, thm:gram-projections#nu, thm:gram-projections#Fbound
ROUTES: -
ROUTE_FOR: -
EDGE: thm:gram-projections#cAc | source/arxiv_version.tex#eq:cube@L424-L426 | restrict to Q in B(0,r) and use abs(V_ff) >= kappa: <Ac,c> >= kappa^2 norm(F; L^2(Q))^2
EDGE: thm:gram-projections#nu | source/arxiv_version.tex#thm:gram-projections-proof@L419-L426 | F with nu_j; Q in B(0,r)
EDGE: thm:gram-projections#Fbound | source/arxiv_version.tex#thm:gram-projections-proof@L494-L498 | with (eq:cube): beta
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
SOURCE_HYPOTHESES: norm(f) = 1 (L812); pi(z_1)f..pi(z_m)f linearly independent; V their span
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
LEAN_STATUS: REPLACED_BY_ROUTE
LEAN_REF: HRT.Provider.gramEig_last_mul_sub_infDist_sq_le, HRT.Provider.gramEig_last_mul_le
LEAN_NOTE: not used in Lean as stated; the Lean form belongs to route prop:localization#rayleigh (PR-10)
NOTE: Source step; consumed by the source route prop:localization#ginv (F2).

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
DEPS: -
ROUTES: prop:localization#ginv, prop:localization#rayleigh
ROUTE_FOR: -
EDGE: prop:localization#ginv | source/arxiv_version.tex#prop:localization-proof@L845-L851 | source route: G^{-1} bound
EDGE: prop:localization#rayleigh | external:HRTLean-DEVIATIONS#PR-10 | Lean route: Rayleigh bound, no G^{-1}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED
LEAN_REF: HRT.effExceptionalSet_subset_iUnion_closedEBall
LEAN_NOTE: sealed 2026-12-19 (by exact HRT.Provider.effExceptionalSet_subset_iUnion_closedEBall hd f hf hm z hz); route PR-10: lambda_min (1 - dist^2) <= sum abs(b_k)^2 by Cauchy-Schwarz and the Rayleigh bound, no G^{-1}; uses only the definition of R_f (le_iSup2), not sec4#Rf finiteness; independence and d >= 1 unused; independent seal audit PASS (docs/audits/2026-12-19-prop41-thm47-seal-audit.md); the EDGE list records the source proof, the Lean route is narrower
NOTE: Owner proof is pigeonhole (L853-L856), def of R_f (L857), eps = 0 (L857).

NODE: prop:localization#ginv
KIND: route
TITLE: Proposition 4.1 key bound, source route: P_V = T G^{-1} T^* and Lemma 2.1(3)
STATEMENT_SOURCE: source/arxiv_version.tex#prop:localization-proof@L845-L851
PROOF_SOURCE: source/arxiv_version.tex#prop:localization-proof@L845-L851
CONTRACT_ID: src.prop:localization#ginv
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: norm(f) = 1; pi(z_1)f..pi(z_m)f linearly independent; V their span
SOURCE_QUANTIFIERS: for all z
SOURCE_CONCLUSION: lambda_min(G) (1 - dist(pi(z)f,V)^2) <= sum_k abs(V_ff(z - z_k))^2
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:localization#proj, eq:modulus, lem:chi.3
ROUTES: -
ROUTE_FOR: prop:localization
EDGE: prop:localization#proj | source/arxiv_version.tex#prop:localization-proof@L847-L850 | 1-dist^2 <= abs(b)^2/lambda_min
EDGE: eq:modulus | source/arxiv_version.tex#prop:localization-proof@L845-L845 | abs(b_k) = abs(V_ff(z_k - z))
EDGE: lem:chi.3 | source/arxiv_version.tex#prop:localization-proof@L845-L845 | abs(V_ff(z_k - z)) = abs(V_ff(z - z_k))
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-review-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: not used in Lean (the Lean proof takes prop:localization#rayleigh)
NOTE: The printed argument (L845-L851), multiplied through by lambda_min(G) > 0.

NODE: prop:localization#rayleigh
KIND: route
TITLE: Proposition 4.1 key bound, Lean route PR-10: Cauchy-Schwarz and Rayleigh bound
STATEMENT_SOURCE: source/arxiv_version.tex#prop:localization@L831-L842
PROOF_SOURCE: external:HRTLean-DEVIATIONS#PR-10
CONTRACT_ID: src.prop:localization#rayleigh
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: norm(f) = 1; z_1..z_m in R^{2d}; V = span{pi(z_k)f}; G = G_f(Lambda)
SOURCE_QUANTIFIERS: for all z
SOURCE_CONCLUSION: lambda_min(G) (1 - dist(pi(z)f,V)^2) <= sum_k abs(V_ff(z - z_k))^2
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec2.3#gram-eig, eq:modulus
ROUTES: -
ROUTE_FOR: prop:localization
EDGE: sec2.3#gram-eig | external:HRTLean-DEVIATIONS#PR-10 | Rayleigh bound lambda_min abs(c)^2 <= norm(sum c_k pi(z_k)f)^2
EDGE: eq:modulus | external:HRTLean-DEVIATIONS#PR-10 | with conjugate symmetry, abs(<pi(z_k)f, pi(z)f>) = abs(V_ff(z - z_k))
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-review-B
REVIEWER: -
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: -
LEAN_NOTE: route PR-10: stated as lambda_min (norm(x)^2 - dist(x,V)^2) <= sum_k abs(<w_k, x>)^2, which avoids inverting G
NOTE: Not in the source (ledger PR-10); linear independence and d >= 1 are not used.

NODE: ext:eig-continuity
KIND: external
TITLE: Eigenvalues of Hermitian matrices depend continuously on the entries
STATEMENT_SOURCE: external:standard#eigenvalue-continuity
PROOF_SOURCE: external:standard#eigenvalue-continuity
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
SOURCE_HYPOTHESES: norm(f) = 1 (L812); n >= 1; delta > 0; Z^{(k)} delta-separated, #Z^{(k)} = n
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
DEPS: lem:chi.4, sec2.1#weyl, ext:strong-continuity, eq:modulus, sec2.3#gram-eig
ROUTES: -
ROUTE_FOR: prop:hrt-equiv
EDGE: lem:chi.4 | external:HRTLean-DEVIATIONS#PR-11 | decay of V_ff makes cross terms between far groups small
EDGE: sec2.1#weyl | external:HRTLean-DEVIATIONS#PR-11 | translating a configuration multiplies coefficients by unimodular phases
EDGE: ext:strong-continuity | external:HRTLean-DEVIATIONS#PR-11 | continuity of the synthesis norm for compactness on bounded configurations
EDGE: eq:modulus | external:HRTLean-DEVIATIONS#PR-11 | abs(<pi(z_i)f, pi(z_j)f>) = abs(V_ff(z_j - z_i))
EDGE: sec2.3#gram-eig | external:HRTLean-DEVIATIONS#PR-11 | Riesz bound gives lambda_{m+1}(G) >= eta via a unit eigenvector
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRT.Provider.exists_riesz, HRT.Provider.le_gramEig_last_of_riesz
LEAN_NOTE: strong induction on the index set; compactness after translation for bounded configurations, a gap split for unbounded ones (HRT.Provider.exists_riesz_bounded, exists_gap, riesz_of_split); independent seal audit PASS (docs/audits/2026-12-19-prop46-seal-audit.md)
NOTE: Not in the source (PR-11). Lemma 4.5 is used only by the #blocks source routes (S-2).

NODE: thm:hrt-volume
KIND: theorem
TITLE: Theorem 4.7: sigma_f(m,delta) >= c delta^{2q} gives m-ball covers of radius (eps/eps_0)^{1/q} and |E_eps| <= C eps^{2d/q}
STATEMENT_SOURCE: source/arxiv_version.tex#thm:hrt-volume@L1028-L1037
PROOF_SOURCE: source/arxiv_version.tex#thm:hrt-volume-proof@L1039-L1041
CONTRACT_ID: paper.thm:hrt-volume
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: norm(f) = 1 (L812); m >= 1; c, q > 0; (eq:sigma-rate) for 0 < delta <= 1
SOURCE_QUANTIFIERS: for all m, c; exists eps_0 > 0; for all d, q; exists C > 0; for all f, V with dim V <= m; for all 0 < eps <= eps_0
SOURCE_CONCLUSION: E_eps(f,V) in <= m balls of radius (eps/eps_0)^{1/q}; abs(E_eps) <= C eps^{2d/q}
CONSTANT_SCOPE: eps_0 depends on m and c only; C depends on d, m, c and q only
FROZEN_FILE: HRTLean/Frozen/Thm47.lean
FROZEN_DECL: HRT.effExceptionalSet_cover_volume_of_sigmaSep
FROZEN_ANCHOR_ID: effExceptionalSet_cover_volume_of_sigmaSep_v1
FROZEN_ABI_SHA256: 5df23209e3f70ee12871f5c15d85afc031d1482fb5466b0b53c8a819a00f74d7
DEPS: lem:kyfan, sec4#packing, sec4#ballvol
ROUTES: -
ROUTE_FOR: -
EDGE: lem:kyfan | source/arxiv_version.tex#thm:hrt-volume-proof@L1039-L1041 | Lemma 2.2 as at L955
EDGE: sec4#packing | source/arxiv_version.tex#thm:hrt-volume-proof@L1039-L1041 | packing as at L957
EDGE: sec4#ballvol | source/arxiv_version.tex#thm:hrt-volume-proof@L1039-L1041 | ball-volume bound at L1040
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
DEPS: thm:count, sec3#N1, sec4#packing
ROUTES: prop:counting-covering#blocks, prop:counting-covering#riesz
ROUTE_FOR: -
EDGE: prop:counting-covering#blocks | source/arxiv_version.tex#prop:counting-covering-proof@L1052-L1096 | source
EDGE: prop:counting-covering#riesz | external:HRTLean-DEVIATIONS#PR-12 | Lean route
EDGE: thm:count | source/arxiv_version.tex#prop:counting-covering-proof@L1098-L1100 | N(m) finite (m>=2), attained
EDGE: sec3#N1 | source/arxiv_version.tex#prop:counting-covering-proof@L1098-L1102 | N(1) = 1, N(m) >= m: K >= 1 finite
EDGE: sec4#packing | source/arxiv_version.tex#prop:counting-covering-proof@L1052-L1055 | no K+1 separated pts: K balls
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
SOURCE_HYPOTHESES: norm(f) = 1; m >= 1; K = N_{d,f}(m) a finite positive integer
SOURCE_QUANTIFIERS: for all delta > 0, exists eps > 0, for all V with dim V <= m
SOURCE_CONCLUSION: every delta-separated subset of E_eps(f,V) has at most K points
CONSTANT_SCOPE: eps depends on f, m, delta
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:kyfan, lem:blocks, prop:superadd
ROUTES: -
ROUTE_FOR: prop:counting-covering
EDGE: lem:kyfan | source/arxiv_version.tex#prop:counting-covering-proof@L1059-L1063 | lambda_{m+1} <= (K+1) eps_k^2
EDGE: lem:blocks | source/arxiv_version.tex#prop:counting-covering-proof@L1067-L1075 | block limit, rank <= m
EDGE: prop:superadd | source/arxiv_version.tex#prop:counting-covering-proof@L1089-L1094 | K+1 <= sum N(r_l) <= N(m)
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
SOURCE_HYPOTHESES: d >= 1; f != 0; m >= 1; K = N_{d,f}(m) a finite positive integer
SOURCE_QUANTIFIERS: for all delta > 0, exists eps > 0, for all V with dim V <= m
SOURCE_CONCLUSION: every delta-separated subset of E_eps(f,V) has at most K points
CONSTANT_SCOPE: eps depends on f, m, delta (through eta(f, K+1, delta))
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:chi.4, sec2.1#weyl, ext:strong-continuity, eq:modulus, prop:superadd
ROUTES: -
ROUTE_FOR: prop:counting-covering
EDGE: lem:chi.4 | external:HRTLean-DEVIATIONS#PR-12 | decay of V_ff makes cross terms between far groups small
EDGE: sec2.1#weyl | external:HRTLean-DEVIATIONS#PR-12 | translating a configuration multiplies coefficients by unimodular phases
EDGE: ext:strong-continuity | external:HRTLean-DEVIATIONS#PR-12 | Riesz bounds persist near a configuration
EDGE: eq:modulus | external:HRTLean-DEVIATIONS#PR-12 | abs(<pi(z_i)f, pi(z_j)f>) = abs(V_ff(z_j - z_i))
EDGE: prop:superadd | external:HRTLean-DEVIATIONS#PR-12 | N(#S1) + N(#S2) <= N(#S1 + #S2), and N(#S) <= N(m)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED_HELPER_BY_ROUTE
LEAN_REF: HRT.Provider.exists_spanning_riesz
LEAN_NOTE: strong induction on the index set (as PR-11); bounded configurations by compactness with a finite subcover (HRT.Provider.exists_spanning_riesz_bounded, exists_spanning_subset, eventually_riesz); far groups by riesz_of_split and superadditivity of N_{d,f}
NOTE: Not in the source (PR-12): Riesz subset lemma, then 2 eps perturbation gives #S <= dim V.

NODE: cor:quant#hs
KIND: step
TITLE: dist_HS(P_z, End(V))^2 <= 2 dist(pi(z)f, V)^2 and <P_{z_j}, P_{z_i}>_HS = a_ij
STATEMENT_SOURCE: source/arxiv_version.tex#cor:quant-proof@L1119-L1123
PROOF_SOURCE: source/arxiv_version.tex#cor:quant-proof@L1119-L1123
CONTRACT_ID: src.cor:quant#hs
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: ||f|| = 1; V a subspace with dim <= m
SOURCE_QUANTIFIERS: for all z
SOURCE_CONCLUSION: dist_HS(P_z,End V)^2 <= 2 dist(pi(z)f,V)^2; dim End V <= m^2; HS Gram = A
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
NOTE: The HS model of the source is replaced in Lean by coordinates in a finite-dimensional space (PR-13). HS Gram = A means <P_zj, P_zi>_HS = a_ij (printed at L391, used at L1123-L1125); PR-13.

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
DEPS: thm:gram-projections, lem:kyfan, cor:quant#hs, sec2.3#gram-eig
ROUTES: -
ROUTE_FOR: -
EDGE: lem:kyfan | source/arxiv_version.tex#cor:quant-proof@L1124-L1125 | Ky Fan in the HS space with subspace End(V) of dim <= m^2
EDGE: cor:quant#hs | source/arxiv_version.tex#cor:quant-proof@L1121-L1123 | per-shift HS distance bound
EDGE: thm:gram-projections | source/arxiv_version.tex#cor:quant-proof@L1119-L1119 | A >= beta I_N
EDGE: sec2.3#gram-eig | source/arxiv_version.tex#cor:quant-proof@L1123-L1125 | A >= beta I_N gives lambda_i(A) >= beta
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
CONSTANT_SCOPE: eps depends on d, N = m^2 + 1, r, kappa and delta only (not on f or V)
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
SOURCE_CONCLUSION: beta(d,N,r,kappa,delta) >= beta(d,N,r,kappa,1) delta^{2 m^2}; with b = beta(d,N,r,kappa,1) the proof sets eps_0 = (b/(4N))^{1/2} (L1146), so beta(delta) >= 4 N eps^2 for delta = (eps/eps_0)^{1/m^2}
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
SOURCE_HYPOTHESES: norm(f) = 1; 0 < kappa < 1, r > 0 with (eq:radius); m >= 2; dim V <= m
SOURCE_QUANTIFIERS: for all d, m, r, kappa; exists eps_0 > 0, C > 0; for all f, V; for all 0 < eps <= eps_0
SOURCE_CONCLUSION: covering by <= m^2 balls of radius (eps/eps_0)^{1/m^2}; |E_eps(f,V)| <= C eps^{2d/m^2}
CONSTANT_SCOPE: eps_0 and C depend on d, m, r and kappa only (not on f or V)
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
STATEMENT_SOURCE: source/arxiv_version.tex#sec:gauss@L872-L876
PROOF_SOURCE: source/arxiv_version.tex#sec:gauss@L876-L876
CONTRACT_ID: paper.def.gaussWin.norm
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d >= 1 (L872)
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
NOTE: Definitions gaussWin and thetaGauss are frozen definition anchors (ruling R13). SOURCE_GAP: L876 asserts the norm ('so that') without proof. Lean anchor: all d (D-12).

NODE: sec4.1#theta-bound
KIND: step
TITLE: Theta_0(delta) = 1 and Theta_k(delta) <= delta^{-2k} Theta_k(1) for 0 < delta <= 1
STATEMENT_SOURCE: source/arxiv_version.tex#sec:gauss@L878-L882
PROOF_SOURCE: source/arxiv_version.tex#sec:gauss@L882-L882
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
LEAN_STATUS: NOT_MAPPED
LEAN_REF: -
LEAN_NOTE: used by a Lean route; added by the 2026-12-20 topology review; Lean correspondence not mapped
NOTE: SOURCE_GAP: asserted ('so that') at L882 without proof. Laguerre identity unused (D-12).

NODE: eq:hermite-coef
KIND: external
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
KIND: external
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
LEAN_NOTE: not used in Lean (consumed only by source routes)
NOTE: Asserted without citation at L894-L899 (the L899 citations cover only (eq:hermite-coef) and (eq:fock-orth)). Used by the Hermite routes of Proposition 4.2 (L920, L928-L930), rem:sharp (L961-L963) and the printed proof of Proposition 5.2 (L1305). Source routes only; PR-15..PR-17, PR-21 and PR-22 avoid Hermite functions (S-3).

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
NOTE: SOURCE_GAP: the integral identity and the bound s^n/n! are asserted without proof (L934).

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

NODE: sec4.1#courant-fischer
KIND: step
TITLE: Courant-Fischer, upper half, for Gram eigenvalues
STATEMENT_SOURCE: external:HRTLean-DEVIATIONS#PR-16
PROOF_SOURCE: external:HRTLean-DEVIATIONS#PR-16
CONTRACT_ID: src.sec4.1#courant-fischer
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: v_1..v_N in a Hilbert space; 1 <= k <= N; W in C^N with codim W <= k-1
SOURCE_QUANTIFIERS: for all N, v, k, W
SOURCE_CONCLUSION: lambda_k(G(v)) <= sup{norm(sum_j c_j v_j)^2 : c in W, abs(c) = 1}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec2.3#gram-eig
ROUTES: -
ROUTE_FOR: -
EDGE: sec2.3#gram-eig | external:HRTLean-DEVIATIONS#PR-16 | eigenbasis of the Gram matrix, nonincreasing eigenvalues
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-review-B
REVIEWER: -
LEAN_STATUS: NOT_MAPPED
LEAN_REF: -
LEAN_NOTE: used by a Lean route; added by the 2026-12-20 topology review; Lean correspondence not mapped
NOTE: Not in the source; added for route PR-16 ('proved in Lean').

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
DEPS: eq:hermite-coef, eq:fock-orth, sec2.1#weyl, ext:hermite-onb
ROUTES: -
ROUTE_FOR: prop:gauss-eig.lower
EDGE: eq:hermite-coef | source/arxiv_version.tex#prop:gauss-eig-proof@L915-L918 | <rho(z_j - z_i)g_d, u_i> = delta_ij
EDGE: eq:fock-orth | source/arxiv_version.tex#prop:gauss-eig-proof@L920-L924 | norm(u_i)^2 = int abs(p_i)^2 d mu_d <= Theta_{N-1}(delta)
EDGE: sec2.1#weyl | source/arxiv_version.tex#prop:gauss-eig-proof@L915-L915 | pi(z_i)^* pi(z_j) = phase rho(z_j - z_i)
EDGE: ext:hermite-onb | source/arxiv_version.tex#prop:gauss-eig-proof@L920-L920 | norm(u_i)^2 = sum alpha! abs(A_ia)^2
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
DEPS: sec2.3#gram-eig, ext:poincare-separation, sec4.1#theta-bound
ROUTES: prop:gauss-eig#hermite, prop:gauss-eig#moments
ROUTE_FOR: -
EDGE: prop:gauss-eig#hermite | source/arxiv_version.tex#prop:gauss-eig-proof@L910-L926 | coefficient bound, source route
EDGE: prop:gauss-eig#moments | external:HRTLean-DEVIATIONS#PR-15 | coefficient bound, Lean route
EDGE: sec2.3#gram-eig | source/arxiv_version.tex#prop:gauss-eig-proof@L926-L926 | eigenvalues of G nonincreasing
EDGE: ext:poincare-separation | source/arxiv_version.tex#prop:gauss-eig-proof@L926-L926 | k x k principal submatrices and the Poincare separation theorem
EDGE: sec4.1#theta-bound | source/arxiv_version.tex#prop:gauss-eig-proof@L926-L926 | gives c(k) delta^{2k-2}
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
STATEMENT_SOURCE: source/arxiv_version.tex#prop:gauss-eig@L889-L893
PROOF_SOURCE: source/arxiv_version.tex#prop:gauss-eig-proof@L928-L938
CONTRACT_ID: src.prop:gauss-eig.order#hermite
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 2 <= k <= N; 0 < delta <= 1; Z = {(j delta e_1, 0) : 0 <= j <= N-1}
SOURCE_QUANTIFIERS: for all N, k, delta
SOURCE_CONCLUSION: lambda_k(G(Z)) <= pi^{k-1}/(k-1)! (sum_j j^{2k-2}) delta^{2k-2}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:hermite-coef, eq:Rk, lem:kyfan, ext:hermite-onb, sec4.1#gauss-norm, sec2.1#weyl
ROUTES: -
ROUTE_FOR: prop:gauss-eig.order
EDGE: eq:hermite-coef | source/arxiv_version.tex#prop:gauss-eig-proof@L928-L931 | dist(pi(t e_1,0)g_d, V_{k-1})^2 = R_{k-1}(pi t^2)
EDGE: lem:kyfan | source/arxiv_version.tex#prop:gauss-eig-proof@L936-L938 | Lemma 2.2 with m = k - 1
EDGE: eq:Rk | source/arxiv_version.tex#prop:gauss-eig-proof@L930-L938 | R_{k-1}(s) <= s^{k-1}/(k-1)!
EDGE: ext:hermite-onb | source/arxiv_version.tex#prop:gauss-eig-proof@L928-L930 | projection onto orthonormal h's
EDGE: sec4.1#gauss-norm | source/arxiv_version.tex#prop:gauss-eig-proof@L930-L930 | norm(pi(t e_1,0)g_d) = 1
EDGE: sec2.1#weyl | source/arxiv_version.tex#prop:gauss-eig-proof@L928-L928 | pi(t e_1,0) = rho(t e_1,0) (L268)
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
STATEMENT_SOURCE: source/arxiv_version.tex#prop:gauss-eig@L889-L893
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
DEPS: sec4.1#gauss-moments, sec4.1#courant-fischer
ROUTES: -
ROUTE_FOR: prop:gauss-eig.order
EDGE: sec4.1#gauss-moments | external:HRTLean-DEVIATIONS#PR-16 | moment expansion of norm(sum c_j pi(z_j)g_d)^2
EDGE: sec4.1#courant-fischer | external:HRTLean-DEVIATIONS#PR-16 | lambda_k <= Rayleigh max on vanishing-moment vectors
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
STATEMENT_SOURCE: source/arxiv_version.tex#prop:gauss-eig@L889-L893
PROOF_SOURCE: source/arxiv_version.tex#prop:gauss-eig-proof@L928-L938
CONTRACT_ID: paper.prop:gauss-eig.order
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 2 <= k <= N
SOURCE_QUANTIFIERS: for all N, k; exists C(N,k) > 0; for all d, 0 < delta <= 1; exists Z
SOURCE_CONCLUSION: some delta-separated Z of N points has lambda_k(G_{g_d}(Z)) <= C delta^{2k-2}
CONSTANT_SCOPE: C depends on N and k only
FROZEN_FILE: HRTLean/Frozen/Prop42Order.lean
FROZEN_DECL: HRT.exists_gramEig_gaussWin_le
FROZEN_ANCHOR_ID: exists_gramEig_gaussWin_le_v1
FROZEN_ABI_SHA256: fc6c68f8fc2379937f2a892ce1b6def78ddc78d5c49688b3f66231aba61085cd
DEPS: -
ROUTES: prop:gauss-eig.order#hermite, prop:gauss-eig.order#moments
ROUTE_FOR: -
EDGE: prop:gauss-eig.order#hermite | source/arxiv_version.tex#prop:gauss-eig-proof@L928-L938 | upper bound, source route
EDGE: prop:gauss-eig.order#moments | external:HRTLean-DEVIATIONS#PR-16 | upper bound, Lean route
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
STATEMENT_SOURCE: source/arxiv_version.tex#cor:gauss-measure@L944-L948
PROOF_SOURCE: source/arxiv_version.tex#cor:gauss-measure-proof@L952-L958
CONTRACT_ID: paper.cor:gauss-measure.bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m >= 2; dim V <= m
SOURCE_QUANTIFIERS: for all m; exists eps_0(m) > 0; for all d >= 1; exists C(d,m) > 0; for all V; for all 0 < eps <= eps_0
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
STATEMENT_SOURCE: source/arxiv_version.tex#rem:sharp@L960-L968
PROOF_SOURCE: source/arxiv_version.tex#rem:sharp@L961-L968
CONTRACT_ID: src.rem:sharp
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d = 1; m >= 1; V_m = span{h_0..h_{m-1}}; 0 < eps < 1
SOURCE_QUANTIFIERS: for all m
SOURCE_CONCLUSION: |E_eps(g_1,V_m)| = t_eps ~ (m!)^{1/m} eps^{2/m}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:hermite-coef, eq:Rk, ext:hermite-onb, sec4.1#gauss-norm, sec2.1#weyl, rem:sharp#Rm
ROUTES: -
ROUTE_FOR: cor:gauss-measure.sharp
EDGE: eq:hermite-coef | source/arxiv_version.tex#rem:sharp@L961-L963 | abs(<pi(z)g_1,h_l>)^2 = e^{-s} s^l/l!, s = piabs(z)^2
EDGE: eq:Rk | source/arxiv_version.tex#rem:sharp@L963-L965 | the L963 expression is R_m(piabs(z)^2) by definition
EDGE: ext:hermite-onb | source/arxiv_version.tex#rem:sharp@L961-L963 | dist^2 = 1 - sum_{l<m} abs(<pi(z)g_1, h_l>)^2
EDGE: sec4.1#gauss-norm | source/arxiv_version.tex#rem:sharp@L963-L963 | norm(pi(z)g_1) = 1
EDGE: sec2.1#weyl | source/arxiv_version.tex#rem:sharp@L961-L961 | (eq:hermite-coef) is for rho(z) = phase pi(z)
EDGE: rem:sharp#Rm | source/arxiv_version.tex#rem:sharp@L965-L967 | E_eps is the disk piabs(z)^2 <= t_eps; asymptotics
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: not used in Lean (the Lean proof takes cor:gauss-measure.sharp#taylor)
NOTE: The printed argument.

NODE: rem:sharp#Rm
KIND: step
TITLE: R_m strictly increasing, R_m(0) = 0, R_m(s)/s^m -> 1/m!; R_m(t_eps) = eps^2 solvable
STATEMENT_SOURCE: source/arxiv_version.tex#rem:sharp@L965-L965
PROOF_SOURCE: source/arxiv_version.tex#rem:sharp@L965-L965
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
EDGE: eq:Rk | source/arxiv_version.tex#rem:sharp@L965-L965 | R_m as in (eq:Rk)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-review-B
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: not used in Lean (consumed only by source routes)
NOTE: SOURCE_GAP: asserted at L965 without proof; existence of t_eps for eps < 1 not argued.

NODE: cor:gauss-measure.sharp#taylor
KIND: route
TITLE: Theorem 4.3 sharpness, Lean route PR-17: Taylor polynomial of e^{2 pi (a+ib) t} times g_1 in V_m
STATEMENT_SOURCE: source/arxiv_version.tex#rem:sharp@L960-L969
PROOF_SOURCE: external:HRTLean-DEVIATIONS#PR-17
CONTRACT_ID: src.cor:gauss-measure.sharp#taylor
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d = 1; m >= 2; V_m = span{t^l g_1 : l < m}
SOURCE_QUANTIFIERS: for all m; exists c > 0, eps_1 > 0; for all 0 < eps <= eps_1
SOURCE_CONCLUSION: abs(E_eps(g_1,V_m)) >= c eps^{2/m} (from dist^2 <= K (2 pi abs(z))^{2m}, abs(z) <= 1)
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
NOTE: Not in the source (PR-17); E_eps contains the disk of radius (eps/sqrt K)^{1/m}/(2 pi).

NODE: cor:gauss-measure.sharp
KIND: claim
TITLE: Theorem 4.3, d = 1: some m-dimensional V has |E_eps(g_1,V)| >= c eps^{2/m}
STATEMENT_SOURCE: source/arxiv_version.tex#cor:gauss-measure@L949-L949
PROOF_SOURCE: source/arxiv_version.tex#rem:sharp@L960-L968
CONTRACT_ID: paper.cor:gauss-measure.sharp
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d = 1; m >= 2
SOURCE_QUANTIFIERS: for all m; exists V, c > 0, eps_1 > 0; for all 0 < eps <= eps_1
SOURCE_CONCLUSION: dim V = m and |E_eps(g_1,V)| >= c eps^{2/m}
CONSTANT_SCOPE: none
FROZEN_FILE: HRTLean/Frozen/Thm43Sharp.lean
FROZEN_DECL: HRT.exists_le_volume_effExceptionalSet_gaussWin
FROZEN_ANCHOR_ID: exists_le_volume_effExceptionalSet_gaussWin_v1
FROZEN_ABI_SHA256: a12f06f477050afa46c866bb96ae4d11254fc4f47cec39984c3f6645c3d93b63
DEPS: sec5.2#Vm-dim
ROUTES: rem:sharp, cor:gauss-measure.sharp#taylor
ROUTE_FOR: -
EDGE: rem:sharp | source/arxiv_version.tex#rem:sharp@L960-L969 | lower bound, source route
EDGE: cor:gauss-measure.sharp#taylor | external:HRTLean-DEVIATIONS#PR-17 | lower bound, Lean route
EDGE: sec5.2#Vm-dim | source/arxiv_version.tex#rem:sharp@L961-L961 | the witness V_m has dimension m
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
LEAN_NOTE: implied by HRT.Gauss.norm_sq_coeff_le_gen (node prop:gauss-nondeg#coeff-bound, route PR-18); no axioms
NOTE: Cited at L876 as [HRT96]; used without citation at L1397. After the 2026-12-20 topology review its only consumer is the source route prop:gauss-nondeg#source; the Lean proof of its statement is the PR-18 coefficient bound (prop:gauss-nondeg#coeff-bound), which implies it (R18). Must be proved in Lean (EXTERNAL_POLICY; ruling R18).

NODE: sec5.2#rho-expansion
KIND: step
TITLE: rho(z)g = g + L_z g + o(abs(z)) in L^2 for g = rho(z_0)f, z_0 in E
STATEMENT_SOURCE: source/arxiv_version.tex#subsec:schwartz-local@L1309-L1341
PROOF_SOURCE: source/arxiv_version.tex#subsec:schwartz-local@L1313-L1341
CONTRACT_ID: src.sec5.2#rho-expansion
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: f in H^1 (weak derivatives, l.204); abs(x) f in L^2; z_0 in E(f,V)
SOURCE_QUANTIFIERS: for all f, V, z_0; as z -> 0
SOURCE_CONCLUSION: g := rho(z_0)f lies in V, g in H^1, abs(x) g in L^2; rho(z)g = g + L_z g + o(abs(z)) in L^2 with L_z g = -a.grad g + 2 pi i (b.x) g
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec1#H1-weak, ext:strong-continuity, sec2.1#weyl
ROUTES: -
ROUTE_FOR: -
EDGE: sec1#H1-weak | source/arxiv_version.tex#subsec:schwartz-local@L1313-L1320 | frozen memH1 f read as the weak gradient H^1 of l.204 that T_a g = g - a.grad g + o(abs(a)) uses
EDGE: ext:strong-continuity | source/arxiv_version.tex#subsec:schwartz-local@L1330-L1330 | modulations strongly continuous
EDGE: sec2.1#weyl | source/arxiv_version.tex#subsec:schwartz-local@L1336-L1337 | rho(z) = e^{-pi i a.b} M_b T_a; also g a unimodular multiple of pi(z_0)f (L1309)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-review-C
REVIEWER: -
LEAN_STATUS: NOT_MAPPED
LEAN_REF: -
LEAN_NOTE: used by a Lean route; added by the 2026-12-20 topology review; Lean correspondence not mapped
NOTE: SOURCE_GAP: L1313 ("the same holds for g") and L1318-L1325 (translations differentiable on H^1, modulations differentiable when abs(x) g in L^2) are asserted without proof or citation. Lean route PR-19 (1) replaces this step.

NODE: sec5.2#M-ident
KIND: step
TITLE: M of l.1348 equals M_{z_0} of Theorem D; z -> pi(z_0+z)f differentiable at 0
STATEMENT_SOURCE: source/arxiv_version.tex#subsec:schwartz-local@L1348-L1354
PROOF_SOURCE: source/arxiv_version.tex#subsec:schwartz-local@L1348-L1354
CONTRACT_ID: src.sec5.2#M-ident
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: as sec5.2#rho-expansion
SOURCE_QUANTIFIERS: for all f, V, z_0
SOURCE_CONCLUSION: (I-P_V) L_z g = sum_i z_i v_i and norm((I-P_V) L_z g)^2 = <Mz,z>; z -> pi(z_0+z)f differentiable at 0; M = M_{z_0} of l.218 (frozen nondegMatrix, D-15)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec5.2#rho-expansion, sec2.1#weyl
ROUTES: -
ROUTE_FOR: -
EDGE: sec5.2#rho-expansion | source/arxiv_version.tex#subsec:schwartz-local@L1348-L1354 | derivative of rho(z)g at 0 is L_z g
EDGE: sec2.1#weyl | source/arxiv_version.tex#subsec:schwartz-local@L1350-L1352 | pi(z_0+z)f = c(z) rho(z) g, abs(c) = 1
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-review-C
REVIEWER: -
LEAN_STATUS: NOT_MAPPED
LEAN_REF: -
LEAN_NOTE: used by a Lean route; added by the 2026-12-20 topology review; Lean correspondence not mapped
NOTE: SOURCE_GAP: smoothness of c and the vanishing of the c-derivative terms after I - P_V are asserted (L1352-L1354); differentiability of z -> pi(z_0+z)f is implicit. Needed by each source route whose frozen statement uses nondegMatrix: prop:ellipsoid#source, prop:gauss-nondeg#source, sec5.2#hermite-M0.

NODE: eq:first-order
KIND: display
TITLE: dist(pi(z_0+z)f, V) = ||(I - P_V) L_z g|| + o(|z|)
STATEMENT_SOURCE: source/arxiv_version.tex#eq:first-order@L1344-L1347
PROOF_SOURCE: source/arxiv_version.tex#subsec:schwartz-local@L1308-L1347
CONTRACT_ID: src.eq:first-order
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: norm(f) = 1; f in H^1; abs(x) f in L^2; dim V = m; z_0 in E(f,V)
SOURCE_QUANTIFIERS: for all f, V, z_0; as z -> 0
SOURCE_CONCLUSION: dist(pi(z_0+z)f, V) = norm((I-P_V) L_z g) + o(abs(z)), g = rho(z_0)f, L_z g = -a.grad g + 2 pi i (b.x) g for z = (a,b)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec5.2#rho-expansion, sec2.1#weyl
ROUTES: -
ROUTE_FOR: -
EDGE: sec5.2#rho-expansion | source/arxiv_version.tex#subsec:schwartz-local@L1339-L1346 | rho(z)g = g + L_z g + o
EDGE: sec2.1#weyl | source/arxiv_version.tex#subsec:schwartz-local@L1309-L1311 | (eq:residual-dist): rho(z)g is a unimodular multiple of pi(z_0+z)f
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
NOTE: Stated without citation at L1401.

NODE: prop:gauss-nondeg#source
KIND: route
TITLE: Proposition 5.5, source route: [HRT96], (eq:first-order) and independence of x^gamma e^{w.x}
STATEMENT_SOURCE: source/arxiv_version.tex#prop:gauss-nondeg@L1392-L1394
PROOF_SOURCE: source/arxiv_version.tex#prop:gauss-nondeg-proof@L1396-L1402
CONTRACT_ID: src.prop:gauss-nondeg#source
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d >= 1; lambda_j distinct; V = span pi(lambda_j) g_d
SOURCE_QUANTIFIERS: for all Lambda
SOURCE_CONCLUSION: E(g_d,V) = Lambda; for each i, z -> pi(lambda_i+z)g_d differentiable at 0 and M_{lambda_i} positive definite
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:hrt96, eq:first-order, ext:exppoly-indep, sec2.1#weyl, sec5.2#M-ident, sec5.2#gauss-H1, sec4.1#gauss-norm
ROUTES: -
ROUTE_FOR: prop:gauss-nondeg
EDGE: eq:first-order | source/arxiv_version.tex#prop:gauss-nondeg-proof@L1397-L1397 | <M z, z>^{1/2} = lim t^{-1} dist(pi(lambda_i + t z)g_d, V)
EDGE: ext:exppoly-indep | source/arxiv_version.tex#prop:gauss-nondeg-proof@L1398-L1401 | 2 pi (a+ib).x = sum c_j e^{...} forces z = 0
EDGE: sec2.1#weyl | source/arxiv_version.tex#prop:gauss-nondeg-proof@L1397-L1397 | dist(pi(lambda_i+z)g_d,V) = dist(pi(z)g_d, rho(lambda_i)^*V), shifts at lambda_j - lambda_i
EDGE: sec5.2#M-ident | source/arxiv_version.tex#prop:gauss-nondeg-proof@L1397-L1401 | <M_0 z,z> = norm((I-P_V) L_z g_d)^2; differentiability; M = frozen nondegMatrix
EDGE: sec4.1#gauss-norm | source/arxiv_version.tex#prop:gauss-nondeg-proof@L1397-L1397 | norm(g_d) = 1, the premise norm(f) = 1 under which (eq:first-order) is applied to g_d
EDGE: sec5.2#gauss-H1 | source/arxiv_version.tex#prop:gauss-nondeg-proof@L1397-L1397 | g_d in H^1 and abs(x) g_d in L^2, the regularity premises of (eq:first-order)
EDGE: ext:hrt96 | source/arxiv_version.tex#prop:gauss-nondeg-proof@L1397-L1397 | E(g_d,V) = Lambda and dim V = #Lambda by linear independence
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: not used in Lean (the Lean proof takes prop:gauss-nondeg#coeff)
NOTE: The printed argument.

NODE: prop:gauss-nondeg#coeff-bound
KIND: step
TITLE: Gaussian coefficient bound with separate distances (Lean route PR-18 (1))
STATEMENT_SOURCE: external:HRTLean-DEVIATIONS#PR-18
PROOF_SOURCE: external:HRTLean-DEVIATIONS#PR-18
CONTRACT_ID: src.prop:gauss-nondeg#coeff-bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z_1..z_N distinct in R^{2d}; c in C^N
SOURCE_QUANTIFIERS: for all N, z, c, i
SOURCE_CONCLUSION: abs(c_i)^2 <= 4^{N-1} N! prod_{j != i} max(1, dist(z_j,z_i)^{-2}) norm(sum_j c_j pi(z_j) g_d)^2; in particular finite Gaussian Gabor systems are independent
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec4.1#gauss-moments, sec2.1#weyl
ROUTES: -
ROUTE_FOR: -
EDGE: sec4.1#gauss-moments | external:HRTLean-DEVIATIONS#PR-18 | moment expansion of PR-15
EDGE: sec2.1#weyl | external:HRTLean-DEVIATIONS#PR-18 | translate z_i to 0 as in PR-15 (cf. prop:gauss-eig#moments)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-review-C
REVIEWER: -
LEAN_STATUS: PROVED_HELPER
LEAN_REF: HRT.Gauss.norm_sq_coeff_le_gen
LEAN_NOTE: route PR-18: |c_i|^2 <= 4^{N-1} N! prod_j max(1, dist(z_j,z_i)^{-2}) ||sum_j c_j pi(z_j)g_d||^2 (route PR-18); no axioms
NOTE: Not in the source; added for the Lean proof (ledger row PR-18). It replaces ext:hrt96 on the Lean route ("instead of citing [HRT96]").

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
DEPS: prop:gauss-nondeg#coeff-bound, sec2.1#weyl
ROUTES: -
ROUTE_FOR: prop:gauss-nondeg
EDGE: prop:gauss-nondeg#coeff-bound | external:HRTLean-DEVIATIONS#PR-18 | (1) pi(z)g_d not in V for z not in Lambda; (3) applied to {lambda + s v} with Lambda: dist >= c s norm(v)
EDGE: sec2.1#weyl | external:HRTLean-DEVIATIONS#PR-18 | (2) pi(lambda+z) = phase pi(lambda) pi(z) for the derivative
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
NOTE: Companion of the frozen definition memH1 (ruling R19, D-17): the paper's weak-derivative H^1. No source proof: L204 is a definition, and PROOF_SOURCE points at it.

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
NOTE: Companion of the frozen definition hermiteSpan (ruling R28, D-25). SOURCE_GAP: dim V_m = m is never stated. L961 defines V_m; Theorem 4.3 (L945) admits dim V <= m, so the sharpness at L949 needs only that, while Prop 5.2 (standing dim V = m, L1179) and the frozen D-14 witness need = m (L1301, L1404); for the printed V_m it follows from orthonormality of the h_k, for hermiteSpan from independence of the x^k g_1 (PR-17).

NODE: sec5.2#gauss-H1
KIND: step
TITLE: g_d in H^1(R^d) and abs(x) g_d in L^2(R^d)
STATEMENT_SOURCE: source/arxiv_version.tex#sec5.2-gauss-shift@L1404-L1404
PROOF_SOURCE: source/arxiv_version.tex#sec5.2-gauss-shift@L1404-L1404
CONTRACT_ID: src.sec5.2#gauss-H1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d >= 1
SOURCE_QUANTIFIERS: for all d
SOURCE_CONCLUSION: memH1 g_d and abs(x) g_d in L^2
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-review-C
REVIEWER: -
LEAN_STATUS: NOT_MAPPED
LEAN_REF: -
LEAN_NOTE: used by a Lean route; added by the 2026-12-20 topology review; Lean correspondence not mapped
NOTE: SOURCE_GAP: never stated. Implicit where (eq:first-order) is applied to g_d (L1397), where Prop 5.3 and Cor 5.4 are applied to Gaussian-shift spans (L1404), and in M_0 = 0 (L1404, d = 1). Hypotheses hH1 and hx of the frozen Prop53/Cor54 must be discharged for gaussWin.

NODE: sec5#Eeps-limit
KIND: claim
TITLE: Standing facts of Section 5: dist formula, E_eps compact and decreasing to E, d_H -> 0
STATEMENT_SOURCE: source/arxiv_version.tex#sec:locgeo@L1184-L1198
PROOF_SOURCE: source/arxiv_version.tex#sec:locgeo@L1184-L1198
CONTRACT_ID: src.sec5#Eeps-limit
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d >= 1; norm(f) = 1; V finite-dimensional, orthonormal basis v_1..v_m
SOURCE_QUANTIFIERS: for all f, V
SOURCE_CONCLUSION: dist(pi(z)f,V)^2 = 1 - sum_j abs(V_f v_j(z))^2; z -> dist(pi(z)f,V) continuous and -> 1 at infinity; E_eps compact for eps < 1, decreasing to E as eps -> 0; if E nonempty then d_H(E,E_eps) -> 0 as eps -> 0; since E is contained in E_eps, d_H(E,E_eps) = sup over z in E_eps of dist(z,E) (L1198)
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
LEAN_STATUS: NOT_MAPPED
LEAN_REF: -
LEAN_NOTE: used by a Lean route; added by the 2026-12-20 topology review; Lean correspondence not mapped
NOTE: SOURCE_GAP: L1198 asserts d_H(E,E_eps) -> 0 from L1187 without argument. Finiteness of E (L1183, Cor 3.7 = thm:count) is deliberately left out: no consumer below needs it. Consumers: thm:global#source (L1273), prop:gauss-hausdorff#source (L1305), cor:total-volume (L1387), sec5.2#gauss-shift-order (L1404), thm:global#l2ball (PR-20 (6)), prop:gauss-hausdorff#analytic (PR-21 (2)).

NODE: eq:stft-shift
KIND: display
TITLE: V_{u_z}u_z(w) = e^{-2 pi i omega(z,w)} V_ff(w) for u_z = pi(z)f
STATEMENT_SOURCE: source/arxiv_version.tex#eq:stft-shift@L1224-L1226
PROOF_SOURCE: source/arxiv_version.tex#thm:global-proof@L1222-L1223
CONTRACT_ID: src.eq:stft-shift
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: f in L^2(R^d)
SOURCE_QUANTIFIERS: for all z, w in R^{2d}
SOURCE_CONCLUSION: V_{pi(z)f} pi(z)f (w) = e^{-2 pi i omega(z,w)} V_ff(w)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec2.1#weyl
ROUTES: -
ROUTE_FOR: -
EDGE: sec2.1#weyl | source/arxiv_version.tex#thm:global-proof@L1222-L1223 | the L364 computation pi(z)^* pi(w) pi(z) = e^{2 pi i omega(z,w)} pi(w) ("computation in the proof of Prop 3.1")
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-review-C
REVIEWER: -
LEAN_STATUS: NOT_MAPPED
LEAN_REF: -
LEAN_NOTE: used by a Lean route; added by the 2026-12-20 topology review; Lean correspondence not mapped
NOTE: Reused at L1229 and L1238; PR-20 (3) uses it as G_z(w) = e^{2 pi i sigma(w,z)} V_ff(w). sec2.1#weyl rather than prop:indep#trace: only the inner-product step of L364 is used, not the trace (whose Lean route PR-2 is a trace on a finite span).

NODE: thm:global#h-analytic
KIND: step
TITLE: h is real analytic, h -> int_Q abs(V_ff)^2 > 0 at infinity, small sublevel sets compact
STATEMENT_SOURCE: source/arxiv_version.tex#thm:global-proof@L1222-L1232
PROOF_SOURCE: source/arxiv_version.tex#thm:global-proof@L1222-L1232
CONTRACT_ID: src.thm:global#h-analytic
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: hypotheses of thm:global; Q, w_1..w_k and h as at L1207-L1213
SOURCE_QUANTIFIERS: for all f, V
SOURCE_CONCLUSION: h real analytic on R^{2d}; h(z) -> int_Q abs(V_ff)^2 > 0 as abs(z) -> inf; {h <= eta} compact for small eta > 0 and decreasing to {h = 0} as eta -> 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:stft-shift, ext:riemann-lebesgue
ROUTES: -
ROUTE_FOR: -
EDGE: eq:stft-shift | source/arxiv_version.tex#thm:global-proof@L1227-L1231 | h rewritten with e^{-2 pi i omega(z,w)}
EDGE: ext:riemann-lebesgue | source/arxiv_version.tex#thm:global-proof@L1232-L1232 | each integral -> 0 at infinity
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-review-C
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: not used in Lean (consumed only by source routes)
NOTE: SOURCE_GAP: L1232 asserts without proof or citation that the Fourier transform of a compactly supported integrable function extends to an entire function. Positivity of int_Q abs(V_ff)^2 is from (eq:radius). Source route only (PR-20 (3), (4) replace it).

NODE: ext:riemann-lebesgue
KIND: external
TITLE: Riemann-Lebesgue lemma
STATEMENT_SOURCE: external:standard#riemann-lebesgue
PROOF_SOURCE: external:standard#riemann-lebesgue
CONTRACT_ID: src.ext:riemann-lebesgue
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: F in L^1(R^n)
SOURCE_QUANTIFIERS: for all n, F
SOURCE_CONCLUSION: the Fourier transform of F tends to 0 at infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-review-C
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: not used in Lean (consumed only by source routes)
NOTE: Named without citation at L1232. Consumed only by the source route of thm:global.

NODE: sec5.1#loj-components
KIND: step
TITLE: Lojasiewicz descent: every component of a small sublevel set meets the zero set
STATEMENT_SOURCE: source/arxiv_version.tex#thm:global-proof@L1234-L1235
PROOF_SOURCE: source/arxiv_version.tex#thm:global-proof@L1234-L1235
CONTRACT_ID: src.sec5.1#loj-components
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: phi: R^{2d} -> [0,inf) C^1 (real analytic in all uses); {phi <= eta} compact for small eta and decreasing to {phi = 0}; near each zero, abs(grad phi) >= c phi^theta with c > 0, theta in (0,1)
SOURCE_QUANTIFIERS: for all phi; exists eta_0(phi) > 0; for all 0 < eta < eta_0
SOURCE_CONCLUSION: grad phi != 0 on {phi <= eta_0} minus {phi = 0}; every connected component of {phi <= eta} meets {phi = 0}
CONSTANT_SCOPE: eta_0 depends on phi
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-review-C
REVIEWER: -
LEAN_STATUS: NOT_MAPPED
LEAN_REF: -
LEAN_NOTE: used by a Lean route; added by the 2026-12-20 topology review; Lean correspondence not mapped
NOTE: Proved for h at L1234-L1235; reused for phi = dist(pi(z)g_d,V)^2 at L1305 ("the Lojasiewicz argument in the proof of Theorem 5.1 applies to this function in place of h"). The gradient inequality is a hypothesis so that the hL-relative routes PR-20 (7), PR-21 (2) share the step; the source routes discharge it with ext:lojasiewicz.

NODE: sec5.1#chain-diam
KIND: step
TITLE: A connected set covered by n closed delta-balls has diameter at most 2 n delta
STATEMENT_SOURCE: source/arxiv_version.tex#thm:global-proof@L1253-L1258
PROOF_SOURCE: source/arxiv_version.tex#thm:global-proof@L1258-L1258
CONTRACT_ID: src.sec5.1#chain-diam
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: S in R^{2d} covered by n closed balls of radius delta
SOURCE_QUANTIFIERS: for all S, n, delta
SOURCE_CONCLUSION: every connected component of S has diameter <= 2 n delta
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-review-C
REVIEWER: -
LEAN_STATUS: NOT_MAPPED
LEAN_REF: -
LEAN_NOTE: used by a Lean route; added by the 2026-12-20 topology review; Lean correspondence not mapped
NOTE: Reused at L1305 ("every component has diameter at most 2 m delta"). PR-20 (5) and PR-21 (3) use the preconnected form. Distinct from sec4#packing (the cover itself).

NODE: thm:global
KIND: theorem
TITLE: Theorem 5.1 (Theorem D (1)): d_H(E, E_eps) <= C eps^{1/m^2} for 0 < eps < eps_0(f,V)
STATEMENT_SOURCE: source/arxiv_version.tex#thm:global@L1200-L1205
PROOF_SOURCE: source/arxiv_version.tex#thm:global-proof@L1207-L1292
CONTRACT_ID: paper.thm:global
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d >= 1; norm(f) = 1; m >= 2; dim V = m; E(f,V) nonempty; 0 < kappa < 1; r > 0; kappa <= abs(V_f f) on B(0,r) (eq:radius)
SOURCE_QUANTIFIERS: for all d, m, r, kappa; exists C(d,m,r,kappa) > 0; for all f, V; exists eps_0(f,V) > 0; for all 0 < eps < eps_0
SOURCE_CONCLUSION: d_H(E(f,V), E_eps(f,V)) <= C eps^{1/m^2}
CONSTANT_SCOPE: C depends on d, m, r, kappa; eps_0 on f and V
FROZEN_FILE: HRTLean/Frozen/Thm51.lean
FROZEN_DECL: HRT.hausdorffEDist_effExceptionalSet_le
FROZEN_ANCHOR_ID: hausdorffEDist_effExceptionalSet_le_v1
FROZEN_ABI_SHA256: b38e7e1da8b32ddc7a5dc0c45d8445cd467836956bd7429814cd1abdce0afc45
DEPS: -
ROUTES: thm:global#source, thm:global#pr23
ROUTE_FOR: -
EDGE: thm:global#source | source/arxiv_version.tex#thm:global-proof@L1207-L1292 | source route
EDGE: thm:global#pr23 | external:HRTLean-DEVIATIONS#PR-23 | Lean route
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED
LEAN_REF: HRT.hausdorffEDist_effExceptionalSet_le
LEAN_NOTE: sealed 2026-12-20 (by exact HRT.Provider.hausdorffEDist_effExceptionalSet_le hd hm hr hk0 hk1); route PR-23 (thm:global#pr23); independent seal audit PASS
NOTE: Frozen as printed. Was DRAFT_SORRY by ruling R24 until route PR-23 (D-22). Theorem D (1) is this node at kappa = 1/2 (S-4).

NODE: thm:global#source
KIND: route
TITLE: Theorem 5.1, source route: analytic h, Lojasiewicz descent, packing in L^2(Q), gap step
STATEMENT_SOURCE: source/arxiv_version.tex#thm:global@L1200-L1205
PROOF_SOURCE: source/arxiv_version.tex#thm:global-proof@L1207-L1292
CONTRACT_ID: src.thm:global#source
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d >= 1; norm(f) = 1; m >= 2; dim V = m; E(f,V) nonempty; 0 < kappa < 1; r > 0; kappa <= abs(V_f f) on B(0,r) (eq:radius)
SOURCE_QUANTIFIERS: for all d, m, r, kappa; exists C(d,m,r,kappa) > 0; for all f, V; exists eps_0(f,V) > 0; for all 0 < eps < eps_0
SOURCE_CONCLUSION: d_H(E,E_eps) <= C eps^{1/m^2} with C = 2 m^2 eps_1^{-1/m^2}
CONSTANT_SCOPE: C depends on d, m, r, kappa; eps_0 on f and V
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:moyal, eq:stft-shift, thm:global#h-analytic, ext:lojasiewicz, sec5.1#loj-components, thm:gram-projections#Fbound, cor:measure#beta, lem:kyfan, sec4#packing, sec5.1#chain-diam, sec5#Eeps-limit, thm:gram-projections#nu
ROUTES: -
ROUTE_FOR: thm:global
EDGE: ext:moyal | source/arxiv_version.tex#thm:global-proof@L1215-L1218 | h <= norm(V_{u_z}u_z - V_v v)^2 = 1 - norm(v)^4
EDGE: eq:stft-shift | source/arxiv_version.tex#thm:global-proof@L1238-L1238 | Gram matrix A of V_{u_{z_j}}u_{z_j} on Q
EDGE: thm:global#h-analytic | source/arxiv_version.tex#thm:global-proof@L1234-L1235 | {h <= eta} compact, -> {h = 0}
EDGE: ext:lojasiewicz | source/arxiv_version.tex#thm:global-proof@L1234-L1234 | gradient inequality at zeros of h
EDGE: sec5.1#loj-components | source/arxiv_version.tex#thm:global-proof@L1260-L1261 | component through z meets {h=0}
EDGE: thm:gram-projections#Fbound | source/arxiv_version.tex#thm:global-proof@L1238-L1240 | with (eq:radius): lambda_N(A) >= beta(delta)
EDGE: cor:measure#beta | source/arxiv_version.tex#thm:global-proof@L1237-L1242 | beta(delta) >= 4 N eps^2 with eps_1 = (beta(1)/(4N))^{1/2} (the value fixed in the proof of Thm 4.10, L1146)
EDGE: lem:kyfan | source/arxiv_version.tex#thm:global-proof@L1243-L1248 | lambda_N(A) <= sum_j h(z_j)
EDGE: sec4#packing | source/arxiv_version.tex#thm:global-proof@L1258-L1258 | m^2 delta-balls cover {h <= 2 eps^2}
EDGE: sec5.1#chain-diam | source/arxiv_version.tex#thm:global-proof@L1253-L1258 | components: diameter <= 2 m^2 delta
EDGE: sec5#Eeps-limit | source/arxiv_version.tex#thm:global-proof@L1273-L1277 | d_H -> 0 gives dist(z,E) < a/3
EDGE: thm:gram-projections#nu | source/arxiv_version.tex#thm:global-proof@L1207-L1240 | Q in B(0,r) for (eq:radius); J z_j delta-separated for the F-bound
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-review-C
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: not used in Lean (the Lean proof takes thm:global#pr23)
NOTE: The printed argument, split out of thm:global so that it is an alternative to PR-23.

NODE: thm:global#pr23
KIND: route
TITLE: Theorem 5.1, Lean route PR-23: thm:global#loj applied to the Lean proof of the Lojasiewicz gradient inequality
STATEMENT_SOURCE: source/arxiv_version.tex#thm:global@L1200-L1205
PROOF_SOURCE: external:HRTLean-DEVIATIONS#PR-23
CONTRACT_ID: src.thm:global#pr23
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d >= 1; m >= 2; 0 < r; 0 < kappa < 1; norm(f) = 1; kappa <= abs(V_f f) on the Euclidean closed ball B(0,r); dim V = m; E nonempty
SOURCE_QUANTIFIERS: for all d, m, r, kappa; exists C(d,m,r,kappa) > 0; for all f, V; exists eps_0(f,V) > 0; for all 0 < eps < eps_0
SOURCE_CONCLUSION: d_H(E(f,V), E_eps(f,V)) <= C eps^{1/m^2}
CONSTANT_SCOPE: C depends on d, m, r, kappa; eps_0 on f and V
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
SOURCE_HYPOTHESES: hL; d >= 1; m >= 2; r > 0; 0 < kappa < 1 (kappa < 1 unused, PR-20); norm(f) = 1; kappa <= abs(V_f f) on the Euclidean closed ball B(0,r); dim V = m; E nonempty
SOURCE_QUANTIFIERS: for all d, m, r, kappa; exists C(d,m,r,kappa) > 0; for all f, V; exists eps_0(f,V) > 0; for all 0 < eps < eps_0
SOURCE_CONCLUSION: d_H(E, E_eps) <= C eps^{1/m^2}, C = 2 m^2 eps_1^{-1/m^2}
CONSTANT_SCOPE: C depends on d, m, r, kappa; eps_0 on f and V
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:stft-shift, thm:gram-projections#Fbound, lem:kyfan, cor:measure#beta, sec4#packing, sec5.1#chain-diam, sec5.1#loj-components, sec5#Eeps-limit, thm:gram-projections#nu
ROUTES: -
ROUTE_FOR: thm:global#loj
EDGE: eq:stft-shift | external:HRTLean-DEVIATIONS#PR-20 | (3) G_z(w) = e^{2 pi i sigma(w,z)} V_ff(w)
EDGE: thm:gram-projections#Fbound | external:HRTLean-DEVIATIONS#PR-20 | (4) cube-Q bound of PR-14, Q in B_r: Riesz bound
EDGE: lem:kyfan | external:HRTLean-DEVIATIONS#PR-20 | (4) beta(delta) <= sum_j h(z_j)
EDGE: cor:measure#beta | external:HRTLean-DEVIATIONS#PR-20 | beta(delta) >= beta(1) delta^{2 m^2}
EDGE: sec4#packing | external:HRTLean-DEVIATIONS#PR-20 | (4) m^2 balls cover; {h = 0} finite; sublevel set compact
EDGE: sec5.1#chain-diam | external:HRTLean-DEVIATIONS#PR-20 | (5) preconnected set in n balls: diameter <= 2 n rho
EDGE: sec5.1#loj-components | external:HRTLean-DEVIATIONS#PR-20 | (7) descent, hL transported to h
EDGE: sec5#Eeps-limit | external:HRTLean-DEVIATIONS#PR-20 | (6) E_eps inside any open neighbourhood of E, "as printed"
EDGE: thm:gram-projections#nu | external:HRTLean-DEVIATIONS#PR-20 | (4) Q in B_r; J z_j delta-separated via the PR-14 (c) isometry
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
SOURCE_HYPOTHESES: LojasiewiczGradientInequality; d >= 1; m >= 2; 0 < r; 0 < kappa < 1; norm(f) = 1; kappa <= abs(V_f f) on the Euclidean closed ball B(0,r); dim V = m; E nonempty
SOURCE_QUANTIFIERS: for all d, m, r, kappa; exists C(d,m,r,kappa) > 0; for all f, V; exists eps_0(f,V) > 0; for all 0 < eps < eps_0
SOURCE_CONCLUSION: d_H(E(f,V), E_eps(f,V)) <= C eps^{1/m^2}
CONSTANT_SCOPE: C depends on d, m, r, kappa; eps_0 on f and V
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
SOURCE_QUANTIFIERS: for all d, m; exists C(d,m) > 0; for all V; exists eps_0(V) > 0; for all 0 < eps < eps_0
SOURCE_CONCLUSION: d_H(E(g_d,V), E_eps(g_d,V)) <= C eps^{1/m}
CONSTANT_SCOPE: C depends on d and m; eps_0 on V
FROZEN_FILE: HRTLean/Frozen/Prop52Rate.lean
FROZEN_DECL: HRT.hausdorffEDist_effExceptionalSet_gaussWin_le
FROZEN_ANCHOR_ID: hausdorffEDist_effExceptionalSet_gaussWin_le_v1
FROZEN_ABI_SHA256: 6615e441faf1ce38393277a20c093a444fc1dcd1e7d0125a16c9bdc17447eb24
DEPS: -
ROUTES: prop:gauss-hausdorff#source, prop:gauss-hausdorff#pr23
ROUTE_FOR: -
EDGE: prop:gauss-hausdorff#source | source/arxiv_version.tex#prop:gauss-hausdorff-proof@L1304-L1306 | source route
EDGE: prop:gauss-hausdorff#pr23 | external:HRTLean-DEVIATIONS#PR-23 | Lean route
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED
LEAN_REF: HRT.hausdorffEDist_effExceptionalSet_gaussWin_le
LEAN_NOTE: sealed 2026-12-20 (by exact HRT.Provider.hausdorffEDist_effExceptionalSet_gaussWin_le hd hm); route PR-23 (prop:gauss-hausdorff#pr23); independent seal audit PASS
NOTE: Frozen as printed. Was DRAFT_SORRY by ruling R24 until route PR-23 (D-22).

NODE: prop:gauss-hausdorff#source
KIND: route
TITLE: Proposition 5.2 rate, source route: Hermite expansion, Lojasiewicz descent, Thm 4.3 cover
STATEMENT_SOURCE: source/arxiv_version.tex#prop:gauss-hausdorff@L1296-L1300
PROOF_SOURCE: source/arxiv_version.tex#prop:gauss-hausdorff-proof@L1305-L1305
CONTRACT_ID: src.prop:gauss-hausdorff#source
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d >= 1; m >= 2; dim V = m; E(g_d,V) nonempty
SOURCE_QUANTIFIERS: for all d, m; exists C(d,m) > 0; for all V; exists eps_0(V) > 0; for all 0 < eps < eps_0
SOURCE_CONCLUSION: d_H(E(g_d,V), E_eps(g_d,V)) <= 2 m delta, delta = (eps/eps_0(m))^{1/m}
CONSTANT_SCOPE: C depends on d and m; eps_0 on V
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:hermite-coef, ext:hermite-onb, sec2.1#weyl, sec4.1#gauss-norm, sec5#Eeps-limit, ext:lojasiewicz, sec5.1#loj-components, cor:gauss-measure.bound, sec5.1#chain-diam
ROUTES: -
ROUTE_FOR: prop:gauss-hausdorff
EDGE: eq:hermite-coef | source/arxiv_version.tex#prop:gauss-hausdorff-proof@L1305-L1305 | <rho(z)g_d,v> entire in zeta
EDGE: ext:hermite-onb | source/arxiv_version.tex#prop:gauss-hausdorff-proof@L1305-L1305 | expansion of v in h_alpha
EDGE: sec2.1#weyl | source/arxiv_version.tex#prop:gauss-hausdorff-proof@L1305-L1305 | rho(z) vs pi(z): unimodular phase
EDGE: sec4.1#gauss-norm | source/arxiv_version.tex#prop:gauss-hausdorff-proof@L1305-L1305 | dist^2 = 1 - sum, norm(g_d)=1
EDGE: sec5#Eeps-limit | source/arxiv_version.tex#prop:gauss-hausdorff-proof@L1305-L1305 | sublevel sets E_eps compact
EDGE: ext:lojasiewicz | source/arxiv_version.tex#prop:gauss-hausdorff-proof@L1305-L1305 | inequality for dist^2
EDGE: sec5.1#loj-components | source/arxiv_version.tex#prop:gauss-hausdorff-proof@L1305-L1305 | components meet E
EDGE: cor:gauss-measure.bound | source/arxiv_version.tex#prop:gauss-hausdorff-proof@L1305-L1305 | E_eps in m balls of radius delta (the source cites the proof's "delta-separated sets have <= m points")
EDGE: sec5.1#chain-diam | source/arxiv_version.tex#prop:gauss-hausdorff-proof@L1305-L1305 | diameter <= 2 m delta
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-review-C
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: not used in Lean (the Lean proof takes prop:gauss-hausdorff#pr23)
NOTE: The printed argument, split out of prop:gauss-hausdorff (alternative to PR-23). SOURCE_GAP: L1305 asserts without argument that the Hermite series of <rho(z)g_d,v> is e^{-abs(zeta)^2/2} times an entire function and that dist(pi(z)g_d,V)^2 is real analytic.

NODE: prop:gauss-hausdorff#pr23
KIND: route
TITLE: Proposition 5.2 rate, Lean route PR-23: prop:gauss-hausdorff#loj applied to the Lean proof of the Lojasiewicz gradient inequality
STATEMENT_SOURCE: source/arxiv_version.tex#prop:gauss-hausdorff@L1296-L1300
PROOF_SOURCE: external:HRTLean-DEVIATIONS#PR-23
CONTRACT_ID: src.prop:gauss-hausdorff#pr23
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d >= 1; m >= 2; dim V = m; E(g_d,V) nonempty
SOURCE_QUANTIFIERS: for all d, m; exists C(d,m) > 0; for all V; exists eps_0(V) > 0; for all 0 < eps < eps_0
SOURCE_CONCLUSION: d_H(E(g_d,V), E_eps(g_d,V)) <= C eps^{1/m}
CONSTANT_SCOPE: C depends on d and m; eps_0 on V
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
SOURCE_HYPOTHESES: hL; d >= 1; m >= 2; dim V = m; E(g_d,V) nonempty
SOURCE_QUANTIFIERS: for all d, m; exists C(d,m) > 0; for all V; exists eps_0(V) > 0; for all 0 < eps < eps_0
SOURCE_CONCLUSION: d_H <= C eps^{1/m}, C = 2 m eps_0(m)^{-1/m} with eps_0(m) the constant of Theorem 4.3 (cor:gauss-measure.bound), not the eps_0(V) bound above
CONSTANT_SCOPE: C depends on d and m; eps_0 on V
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec4.1#gauss-norm, sec5#Eeps-limit, sec5.1#loj-components, cor:gauss-measure.bound, sec5.1#chain-diam
ROUTES: -
ROUTE_FOR: prop:gauss-hausdorff#loj
EDGE: sec4.1#gauss-norm | external:HRTLean-DEVIATIONS#PR-21 | (1) phi = 1 - sum_j abs(<v_j, pi(z)g_d>)^2 needs norm(g_d) = 1
EDGE: sec5#Eeps-limit | external:HRTLean-DEVIATIONS#PR-21 | (2) {phi <= 1/4} compact: dist -> 1 at infinity (STFT decay)
EDGE: sec5.1#loj-components | external:HRTLean-DEVIATIONS#PR-21 | (2) the descent of PR-20 (7), with hL
EDGE: cor:gauss-measure.bound | external:HRTLean-DEVIATIONS#PR-21 | (3) E_eps in m balls of radius (eps/eps_0)^{1/m}
EDGE: sec5.1#chain-diam | external:HRTLean-DEVIATIONS#PR-21 | (3) by PR-20 (5): every point within 2 m rho of E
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
SOURCE_QUANTIFIERS: for all d, m; exists C(d,m) > 0; for all V; exists eps_0(V) > 0; for all 0 < eps < eps_0
SOURCE_CONCLUSION: d_H(E(g_d,V), E_eps(g_d,V)) <= C eps^{1/m}
CONSTANT_SCOPE: C depends on d and m; eps_0 on V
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
STATEMENT_SOURCE: source/arxiv_version.tex#prop:gauss-hausdorff@L1301-L1301
PROOF_SOURCE: source/arxiv_version.tex#prop:gauss-hausdorff-proof@L1305-L1305
CONTRACT_ID: src.prop:gauss-hausdorff#sharp-source
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d >= 1; m >= 2; V_m = span{h_{(k,0,...,0)} : k < m}
SOURCE_QUANTIFIERS: for all d, m; exists c > 0, eps_1 > 0; for all 0 < eps < eps_1
SOURCE_CONCLUSION: dim V_m = m; E(g_d,V_m) = {0}; E_eps(g_d,V_m) has points at distance ~ pi^{-1/2} (m!)^{1/2m} eps^{1/m} from 0; hence d_H(E,E_eps) >= c eps^{1/m}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:hermite-coef, eq:Rk, ext:hermite-onb, sec4.1#gauss-norm, rem:sharp#Rm, sec2.1#weyl
ROUTES: -
ROUTE_FOR: prop:gauss-hausdorff#sharp
EDGE: eq:hermite-coef | source/arxiv_version.tex#prop:gauss-hausdorff-proof@L1305-L1305 | dist(pi(z)g_d,V_m)^2 = R_m(abs(zeta_1)^2)
EDGE: eq:Rk | source/arxiv_version.tex#prop:gauss-hausdorff-proof@L1305-L1305 | R_m(s) of order s^m (Remark 4.4)
EDGE: ext:hermite-onb | source/arxiv_version.tex#prop:gauss-hausdorff-proof@L1305-L1305 | h_{(k,0..0)} orthonormal: dist formula and dim V_m = m (owner asserts finrank V = m)
EDGE: sec4.1#gauss-norm | source/arxiv_version.tex#prop:gauss-hausdorff-proof@L1305-L1305 | dist^2 = 1 - ...
EDGE: rem:sharp#Rm | source/arxiv_version.tex#prop:gauss-hausdorff-proof@L1305-L1305 | By Remark 4.4: R_m(t_eps) = eps^2 with t_eps ~ (m!)^{1/m} eps^{2/m}
EDGE: sec2.1#weyl | source/arxiv_version.tex#prop:gauss-hausdorff-proof@L1305-L1305 | pi(z)g_d is a unimodular multiple of rho(z)g_d, so the Hermite coefficients have the same modulus
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: not used in Lean (the Lean proof takes prop:gauss-hausdorff#sharp-witness)
NOTE: The printed argument.

NODE: prop:gauss-hausdorff#witness-dim
KIND: step
TITLE: dim span{x_1^k g_d : k < m} = m
STATEMENT_SOURCE: external:HRTLean-DEVIATIONS#PR-22
PROOF_SOURCE: external:HRTLean-DEVIATIONS#PR-22
CONTRACT_ID: src.prop:gauss-hausdorff#witness-dim
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d >= 1; m >= 1
SOURCE_QUANTIFIERS: for all d, m
SOURCE_CONCLUSION: finrank span{x_1^k g_d : k < m} = m
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-review-C
REVIEWER: -
LEAN_STATUS: NOT_MAPPED
LEAN_REF: -
LEAN_NOTE: used by a Lean route; added by the 2026-12-20 topology review; Lean correspondence not mapped
NOTE: Obligation of the frozen conclusion finrank V = m and of Theorem A's hypothesis used by PR-22. PR-22 does not say how it is proved; for d = 1 it is sec5.2#Vm-dim (PR-17).

NODE: prop:gauss-hausdorff#sharp-witness
KIND: route
TITLE: Proposition 5.2 sharpness, Lean route PR-22: witness V_m = span{x_1^k g_d : k < m}, Taylor bound along (t e_1, 0)
STATEMENT_SOURCE: source/arxiv_version.tex#prop:gauss-hausdorff@L1301-L1301
PROOF_SOURCE: external:HRTLean-DEVIATIONS#PR-22
CONTRACT_ID: src.prop:gauss-hausdorff#sharp-witness
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d >= 1; m >= 2; V_m = span{x_1^k g_d : k < m}
SOURCE_QUANTIFIERS: for all d, m; exists c > 0, eps_1 > 0, K > 0; for all 0 < eps < eps_1
SOURCE_CONCLUSION: dim V_m = m; 0 in E(g_d,V_m); d_H(E,E_eps) >= c eps^{1/m} for 0 < eps < eps_1, from dist(pi(t e_1,0)g_d, V_m) <= K abs(t)^m for abs(t) <= 1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:count, prop:gauss-hausdorff#witness-dim, sec4.1#gauss-norm
ROUTES: -
ROUTE_FOR: prop:gauss-hausdorff#sharp
EDGE: thm:count | external:HRTLean-DEVIATIONS#PR-22 | "E(g_d,V_m) is finite (Theorem A) and contains 0": dist(z,E) >= rho
EDGE: prop:gauss-hausdorff#witness-dim | external:HRTLean-DEVIATIONS#PR-22 | finrank V_m = m (owner conclusion, Thm A input)
EDGE: sec4.1#gauss-norm | external:HRTLean-DEVIATIONS#PR-22 | g_d is nonzero, the hypothesis f != 0 of Theorem A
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
SOURCE_QUANTIFIERS: for all d, m; exists V, c > 0, eps_1 > 0; for all 0 < eps < eps_1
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
DEPS: eq:first-order, sec5.2#M-ident, prop:ellipsoid#KM-volume
ROUTES: -
ROUTE_FOR: prop:ellipsoid
EDGE: eq:first-order | source/arxiv_version.tex#prop:ellipsoid-proof@L1365-L1368 | two-sided comparison with the square root of z^t M z
EDGE: sec5.2#M-ident | source/arxiv_version.tex#prop:ellipsoid-proof@L1365-L1368 | <Mz,z> = norm((I-P_V) L_z g)^2 and M = M_{z_0} = frozen nondegMatrix (the statement's M)
EDGE: prop:ellipsoid#KM-volume | source/arxiv_version.tex#prop:ellipsoid-proof@L1373-L1373 | abs(K_M) formula
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: not used in Lean (the Lean proof takes prop:ellipsoid#fourier)
NOTE: The printed argument.

NODE: prop:ellipsoid#KM-volume
KIND: step
TITLE: abs(K_M) = omega_{2d} det(M)^{-1/2} for M positive definite
STATEMENT_SOURCE: source/arxiv_version.tex#prop:ellipsoid-proof@L1373-L1373
PROOF_SOURCE: source/arxiv_version.tex#prop:ellipsoid-proof@L1373-L1373
CONTRACT_ID: src.prop:ellipsoid#KM-volume
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: M real symmetric positive definite of size 2d
SOURCE_QUANTIFIERS: for all M
SOURCE_CONCLUSION: volume of {y : y^t M y <= 1} = omega_{2d} det(M)^{-1/2}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-review-C
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: not used in Lean (consumed only by source routes)
NOTE: SOURCE_GAP: asserted without proof at L1373 (PR-19 (2): "the printed (unproved) volume formula for K_M"). Source route only.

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
DEPS: sec2.1#weyl
ROUTES: -
ROUTE_FOR: prop:ellipsoid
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
DEPS: prop:ellipsoid, thm:count, sec5#Eeps-limit
ROUTES: -
ROUTE_FOR: -
EDGE: prop:ellipsoid | source/arxiv_version.tex#cor:total-volume-proof@L1387-L1387 | volume asymptotics near each z_0
EDGE: thm:count | source/arxiv_version.tex#cor:total-volume-proof@L1387-L1387 | E is finite, so disjoint neighbourhoods exist
EDGE: sec5#Eeps-limit | source/arxiv_version.tex#cor:total-volume-proof@L1387-L1387 | d_H(E,E_eps) -> 0, so E_eps lies in the union of the z_0 + U_{z_0} for small eps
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
SOURCE_QUANTIFIERS: for all d, Lambda; exists c > 0, C > 0, eps_0 > 0; for all 0 < eps < eps_0
SOURCE_CONCLUSION: c eps <= d_H(E, E_eps) <= C eps for small eps; abs(E_eps) ~ omega_{2d} eps^{2d} sum_lambda det(M_lambda)^{-1/2}
CONSTANT_SCOPE: c, C, eps_0 depend on Lambda
FROZEN_FILE: HRTLean/Frozen/GaborSpanGaussOrder.lean
FROZEN_DECL: HRT.hausdorffEDist_volume_effExceptionalSet_gaborSpan_gaussWin
FROZEN_ANCHOR_ID: hausdorffEDist_volume_effExceptionalSet_gaborSpan_gaussWin_v1
FROZEN_ABI_SHA256: df513fe1921c01e0120a320117ce8e962469459b10198b0b3026f50b60611727
DEPS: prop:gauss-nondeg, prop:ellipsoid, cor:total-volume, sec4.1#gauss-norm, sec5.2#gauss-H1, sec5#Eeps-limit
ROUTES: -
ROUTE_FOR: -
EDGE: prop:ellipsoid | source/arxiv_version.tex#sec5.2-gauss-shift@L1404-L1404 | local ellipsoid shape gives d_H of order eps
EDGE: cor:total-volume | source/arxiv_version.tex#sec5.2-gauss-shift@L1404-L1404 | total volume asymptotics
EDGE: prop:gauss-nondeg | source/arxiv_version.tex#sec5.2-gauss-shift@L1404-L1404 | E = Lambda, M_lambda positive definite; applied to subsets of Lambda it gives independence, so dim V = #Lambda >= 2
EDGE: sec4.1#gauss-norm | source/arxiv_version.tex#sec5.2-gauss-shift@L1404-L1404 | hypothesis norm(f) = 1 for f = g_d
EDGE: sec5.2#gauss-H1 | source/arxiv_version.tex#sec5.2-gauss-shift@L1404-L1404 | hypotheses f in H^1, abs(x) f in L^2
EDGE: sec5#Eeps-limit | source/arxiv_version.tex#sec5.2-gauss-shift@L1404-L1404 | E_eps inside the local neighbourhoods
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: orchestrator-session-01R5qLAp
REVIEWER: -
LEAN_STATUS: PROVED
LEAN_REF: HRT.hausdorffEDist_volume_effExceptionalSet_gaborSpan_gaussWin
LEAN_NOTE: sealed 839206e (by exact HRT.Provider.hausdorffEDist_volume_effExceptionalSet_gaborSpan_gaussWin hd Lam hLam); HRT.Shape.gaussShiftOrder; independent seal audit PASS
NOTE: Also stated at L234 and L969 (ruling R27, D-24). SOURCE_GAP: L1404 asserts d_H(E,E_eps) = O(eps) as a consequence of Prop 5.3 without argument; the lower bound c eps (R27) is only asserted ("of order eps") at L234.

NODE: sec5.2#hermite-M0
KIND: claim
TITLE: M_0 = 0 for V_m (d = 1, m >= 2): positive definiteness can fail
STATEMENT_SOURCE: source/arxiv_version.tex#sec5.2-hermite-M0@L1404-L1404
PROOF_SOURCE: source/arxiv_version.tex#sec5.2-hermite-M0@L1404-L1404
CONTRACT_ID: paper.sec5.2#hermite-M0
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: d = 1; m >= 2; V_m = span{x^k g_1 : k < m}
SOURCE_QUANTIFIERS: for all m
SOURCE_CONCLUSION: 0 in E(g_1,V_m); z -> pi(0+z)g_1 differentiable at 0; nondegMatrix g_1 V_m 0 = 0
CONSTANT_SCOPE: none
FROZEN_FILE: HRTLean/Frozen/HermiteM0.lean
FROZEN_DECL: HRT.nondegMatrix_hermiteSpan_eq_zero
FROZEN_ANCHOR_ID: nondegMatrix_hermiteSpan_eq_zero_v1
FROZEN_ABI_SHA256: 5518fa5f552eb402065e83b9c8361b22b2deba00c185acf41c695b4b0d846ee8
DEPS: sec5.2#M-ident, sec5.2#gauss-H1
ROUTES: -
ROUTE_FOR: -
EDGE: sec5.2#M-ident | source/arxiv_version.tex#sec5.2-hermite-M0@L1404-L1404 | M_0 is the real Gram matrix of (I-P_V) L_z g_1, and L_z g_1 = 2 pi ((a+ib) x) g_1 lies in V_m; differentiability
EDGE: sec5.2#gauss-H1 | source/arxiv_version.tex#sec5.2-hermite-M0@L1404-L1404 | g_1 in H^1, abs(x) g_1 in L^2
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

* Total nodes: **132**
* Frozen anchors: **35**
* Versioned statement contracts: **132**
* Total edges: **277**
* Root-closure nodes: **132**
* Dependency leaves in root closure: **41**
* Assumption boundary leaves: **0**
* External boundary leaves: **16**
* Alternative routes: **36**
* Topology review queue: **132**
* Explicit source gaps: **18**
* Coverage items: **172**; excluded: **74**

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
* `sec4#Rf` [PROPOSED; frozen] — contract `paper.def.R_f.finite@1`
* `sec1#tfshift` [PROPOSED; frozen] — contract `paper.def.pi.characterization@1`
* `sec2.3#gram-eig-unique` [PROPOSED; frozen] — contract `paper.def.gramEigenvalues.uniqueness@1`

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
* `eq:stft-shift` [PROPOSED] — V_{u_z}u_z(w) = e^{-2 pi i omega(z,w)} V_ff(w) for u_z = pi(z)f
* `ext:eig-continuity` [PROPOSED] — Eigenvalues of Hermitian matrices depend continuously on the entries
* `ext:exppoly-indep` [PROPOSED] — The functions x^gamma e^{w.x} (gamma in N_0^d, w in C^d) are linearly independent on R^d
* `ext:hermite-onb` [PROPOSED] — The Hermite functions h_alpha are an orthonormal basis of L^2(R^d), and h_0 = g_d
* `ext:hrt96` [PROPOSED] — Finite Gabor systems of the Gaussian are linearly independent
* `ext:kyfan` [PROPOSED] — Ky Fan maximum principle
* `ext:lojasiewicz` [PROPOSED] — Lojasiewicz gradient inequality for real-analytic functions
* `ext:moyal` [PROPOSED] — Moyal's identity for the short-time Fourier transform
* `ext:poincare-separation` [PROPOSED] — Poincare separation theorem (Cauchy interlacing for compressions)
* `ext:reciprocal-exppoly` [PROPOSED] — Reciprocal exponential polynomials are monomials
* `ext:riemann-lebesgue` [PROPOSED] — Riemann-Lebesgue lemma
* `ext:stft-c0` [PROPOSED] — V_g f is in C_0(R^{2d}) for f, g in L^2(R^d)
* `ext:strong-continuity` [PROPOSED] — Strong continuity of z -> pi(z)f in L^2
* `lem:blocks` [PROPOSED] — Lemma 4.5: Gram matrices of delta-separated configurations converge to block-diagonal limits
* `lem:chi.1` [PROPOSED] — V_f f(0) = 1
* `lem:chi.2` [PROPOSED] — |V_f f(w)| <= 1 with equality iff w = 0
* `lem:chi.3` [PROPOSED] — |V_f f(-w)| = |V_f f(w)|
* `lem:chi.4` [PROPOSED] — V_g f in C_0(R^{2d})
* `lem:chi.4#cited` [PROPOSED] — Lemma 2.1(4) by citation of [Gr01, Ch.3] and [BAKO20, Ch.1]
* `lem:chi.4#pr5` [PROPOSED] — Lemma 2.1(4), Lean route PR-5: half-period trick and strong continuity
* `lem:kyfan` [PROPOSED] — Lemma 2.2: lambda_{m+1}(G) <= sum_{i>m} lambda_i(G) <= sum_j dist(v_j,V)^2
* `lem:kyfan#fan` [PROPOSED] — Lemma 2.2, printed proof via T, TT^* and Ky Fan's maximum principle
* `lem:kyfan#pr9` [PROPOSED] — Lemma 2.2, Lean route PR-9: rotate along an eigenbasis of G; Ky Fan proved inline
* `lem:kyfan#ttstar` [PROPOSED] — T^*T = G; nonzero eigenvalues of TT^* and G coincide; trace identity for dist^2
* `prop:counting-covering` [PROPOSED] — Proposition 4.8: N_{d,f}(m) is the least K with uniform K-ball covers of E_eps
* `prop:counting-covering#blocks` [PROPOSED] — Proposition 4.8 covering part, source route through Lemma 2.2 and the compactness Lemma 4.5
* `prop:counting-covering#riesz` [PROPOSED] — Proposition 4.8 covering part, Lean route PR-12: spanning subsets of separated configurations with a uniform Riesz bound
* `prop:ellipsoid` [PROPOSED] — Proposition 5.3 (Theorem D (2)): rescaled E_eps near z_0 converges to K_M; abs(E_eps cap (z_0+U)) ~ omega_{2d} det(M)^{-1/2} eps^{2d}
* `prop:ellipsoid#KM-volume` [PROPOSED] — abs(K_M) = omega_{2d} det(M)^{-1/2} for M positive definite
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
* `prop:gauss-hausdorff#source` [PROPOSED] — Proposition 5.2 rate, source route: Hermite expansion, Lojasiewicz descent, Thm 4.3 cover
* `prop:gauss-hausdorff#witness-dim` [PROPOSED] — dim span{x_1^k g_d : k < m} = m
* `prop:gauss-nondeg` [PROPOSED] — Proposition 5.5: for V spanned by distinct Gaussian shifts, E(g_d,V) = Lambda and every M_lambda is positive definite
* `prop:gauss-nondeg#coeff` [PROPOSED] — Proposition 5.5, Lean route PR-18: coefficient bound, explicit L^2 derivative, o(s) contradiction
* `prop:gauss-nondeg#coeff-bound` [PROPOSED] — Gaussian coefficient bound with separate distances (Lean route PR-18 (1))
* `prop:gauss-nondeg#source` [PROPOSED] — Proposition 5.5, source route: [HRT96], (eq:first-order) and independence of x^gamma e^{w.x}
* `prop:hrt-equiv` [PROPOSED] — Proposition 4.6: (m+1)-independence <=> sigma_f(m,delta) > 0 <=> uniform m-ball covering of E_eps
* `prop:hrt-equiv#blocks` [PROPOSED] — Proposition 4.6 (1)=>(2), source route through the compactness Lemma 4.5
* `prop:hrt-equiv#riesz` [PROPOSED] — Proposition 4.6 (1)=>(2), Lean route PR-11: uniform Riesz bound on delta-separated configurations
* `prop:indep` [PROPOSED] — Rank-one projections onto distinct shifts are linearly independent
* `prop:indep#expsum` [PROPOSED] — Exponential sums with distinct symplectic frequencies vanishing near 0 have zero coefficients
* `prop:indep#trace` [PROPOSED] — tr(P_z pi(w)) = e^{2 pi i omega(z,w)} conj V_ff(w)
* `prop:localization` [PROPOSED] — Proposition 4.1: E_eps(f,V) lies in m balls around Lambda of radius R_f(sqrt((1-eps^2) lambda_min/m))
* `prop:localization#ginv` [PROPOSED] — Proposition 4.1 key bound, source route: P_V = T G^{-1} T^* and Lemma 2.1(3)
* `prop:localization#proj` [PROPOSED] — ||P_V pi(z)f||^2 <= ||b||^2 / lambda_min(G), b_k = <pi(z)f, pi(z_k)f>
* `prop:localization#rayleigh` [PROPOSED] — Proposition 4.1 key bound, Lean route PR-10: Cauchy-Schwarz and Rayleigh bound
* `prop:superadd` [PROPOSED] — Superadditivity of N_{d,f}
* `prop:superadd#decay` [PROPOSED] — |<u, pi(z)v>| -> 0 as |z| -> infinity
* `prop:superadd#pr7` [PROPOSED] — Proposition 3.9, Lean route PR-7 (with PR-6): glue every admissible pair; no Cor 3.6
* `prop:superadd#source` [PROPOSED] — Proposition 3.9, printed proof
* `rem:sharp` [PROPOSED] — Theorem 4.3 sharpness, source route (Remark 4.4): exact dist(pi(z)g_1, V_m)^2 = R_m(pi|z|^2)
* `rem:sharp#Rm` [PROPOSED] — R_m strictly increasing, R_m(0) = 0, R_m(s)/s^m -> 1/m!; R_m(t_eps) = eps^2 solvable
* `sec1#H1-weak` [PROPOSED] — H^1 (Sobolev H^{1,2}) iff every distributional first derivative is an L^2 function
* `sec1#tfshift` [PROPOSED] — Time-frequency shift: pi(a,b)f(t) = e^{2 pi i b.t} f(t-a)
* `sec2.1#weyl` [PROPOSED] — Composition law of time-frequency shifts
* `sec2.3#gram-eig` [PROPOSED] — Gram matrix is Hermitian PSD with nonincreasing eigenvalues lambda_1 >= ... >= lambda_N >= 0
* `sec2.3#gram-eig-unique` [PROPOSED] — The nonincreasing eigenvalue list of a Gram matrix is unique
* `sec3#N1` [PROPOSED] — N_{d,f}(1) = 1 and N_{d,f}(m) >= m
* `sec4#Rf` [PROPOSED] — Decay radius R_f(t) is finite: {|V_ff| >= t} nonempty and compact
* `sec4#ballvol` [PROPOSED] — |union of k balls of radius delta| <= k omega_{2d} delta^{2d}
* `sec4#packing` [PROPOSED] — Maximal delta-separated subsets: at most k points cover by k closed delta-balls
* `sec4.1#courant-fischer` [PROPOSED] — Courant-Fischer, upper half, for Gram eigenvalues
* `sec4.1#gauss-moments` [PROPOSED] — Explicit Gaussian Gram formula and moment expansion of norm(sum_j c_j pi(z_j)g_d)^2
* `sec4.1#gauss-norm` [PROPOSED] — The Gaussian window g_d(x) = 2^{d/4} e^{-pi|x|^2} has norm 1
* `sec4.1#theta-bound` [PROPOSED] — Theta_0(delta) = 1 and Theta_k(delta) <= delta^{-2k} Theta_k(1) for 0 < delta <= 1
* `sec5#Eeps-limit` [PROPOSED] — Standing facts of Section 5: dist formula, E_eps compact and decreasing to E, d_H -> 0
* `sec5.1#chain-diam` [PROPOSED] — A connected set covered by n closed delta-balls has diameter at most 2 n delta
* `sec5.1#loj-components` [PROPOSED] — Lojasiewicz descent: every component of a small sublevel set meets the zero set
* `sec5.2#M-ident` [PROPOSED] — M of l.1348 equals M_{z_0} of Theorem D; z -> pi(z_0+z)f differentiable at 0
* `sec5.2#Vm-dim` [PROPOSED] — dim V_m = m for V_m = span{x^k g_1 : k < m}
* `sec5.2#gauss-H1` [PROPOSED] — g_d in H^1(R^d) and abs(x) g_d in L^2(R^d)
* `sec5.2#gauss-shift-order` [PROPOSED] — Gaussian-shift spans: d_H(E, E_eps) of exact order eps and the volume asymptotics of Corollary 5.4
* `sec5.2#hermite-M0` [PROPOSED] — M_0 = 0 for V_m (d = 1, m >= 2): positive definiteness can fail
* `sec5.2#rho-expansion` [PROPOSED] — rho(z)g = g + L_z g + o(abs(z)) in L^2 for g = rho(z_0)f, z_0 in E
* `thm:count` [PROPOSED] — Theorem A: #E(f,V) <= m^2 - 1
* `thm:count#analytic` [PROPOSED] — p(w)q(w+z') = 1 for all w
* `thm:count#le-msq` [PROPOSED] — #E(f,V) <= m^2 via End(V)
* `thm:count#pq` [PROPOSED] — V_ff(w+z') = p(w)V_ff(w) and V_ff(w-z') = q(w)V_ff(w)
* `thm:count#pr3-4` [PROPOSED] — Theorem 3.5, Lean route PR-3/PR-4: no translation; group-algebra reciprocity; k = +-1
* `thm:count#source` [PROPOSED] — Theorem 3.5, printed proof
* `thm:count#translate` [PROPOSED] — E(f, pi(z)V) = z + E(f,V)
* `thm:global` [PROPOSED] — Theorem 5.1 (Theorem D (1)): d_H(E, E_eps) <= C eps^{1/m^2} for 0 < eps < eps_0(f,V)
* `thm:global#h-analytic` [PROPOSED] — h is real analytic, h -> int_Q abs(V_ff)^2 > 0 at infinity, small sublevel sets compact
* `thm:global#l2ball` [PROPOSED] — Theorem 5.1 assuming Lojasiewicz, Lean route PR-20: squared distance in L^2(B_r), Riesz bound, packing, gap argument
* `thm:global#loj` [PROPOSED] — Theorem 5.1 assuming the Lojasiewicz gradient inequality (hypothesis hL)
* `thm:global#pr23` [PROPOSED] — Theorem 5.1, Lean route PR-23: thm:global#loj applied to the Lean proof of the Lojasiewicz gradient inequality
* `thm:global#source` [PROPOSED] — Theorem 5.1, source route: analytic h, Lojasiewicz descent, packing in L^2(Q), gap step
* `thm:gram-projections` [PROPOSED] — Theorem 3.3: A = (|<pi(z_i)f, pi(z_j)f>|^2) >= beta I_N with explicit beta
* `thm:gram-projections#Fbound` [PROPOSED] — Exponential sums with delta-separated frequencies: lower bound for norm(F)_{L^2(Q)}
* `thm:gram-projections#cAc` [PROPOSED] — <Ac,c> = int |V_ff(w)|^2 |sum_j c_j e^{2 pi i omega(z_j,w)}|^2 dw
* `thm:gram-projections#dual` [PROPOSED] — |c_i| int phi <= ||F||_{L^2(Q)} ||psi_i||_{L^2}
* `thm:gram-projections#dual-ibp` [PROPOSED] — (eq:dual), printed route: integration by parts against the order-(N-1) operator
* `thm:gram-projections#dual-pr14` [PROPOSED] — (eq:dual), Lean route PR-14(b): psi_i by its expansion; one-variable FTC identity
* `thm:gram-projections#hs` [PROPOSED] — Theorem 3.3 (eq:cAc), source route through the Hilbert-Schmidt Plancherel identity
* `thm:gram-projections#intphi` [PROPOSED] — int phi >= (2s/(N+1))^{2d}
* `thm:gram-projections#moyal` [PROPOSED] — Theorem 3.3 (eq:cAc), Lean route PR-14: Moyal's identity gives int |V_ff(w)|^2 e^{2 pi i omega(z,w)} dw = |V_ff(z)|^2
* `thm:gram-projections#nu` [PROPOSED] — nu_j = J z_j: omega(z_j,w) = nu_j.w, abs(nu_i - nu_j) = abs(z_i - z_j); Q in B(0,r)
* `thm:gram-projections#phi-expansion` [PROPOSED] — On Q, phi = sum_q a_q e^{2 pi i xi_q.w} with a_q >= 0, sum a_q = 1, abs(xi_q) <= dN/(2r)
* `thm:gram-projections#phi-smooth` [PROPOSED] — Cutoff phi = prod cos^N on Q is C^{N-1}, supported in Q, derivatives <= N-1 vanish on dQ
* `thm:gram-projections#psinorm` [PROPOSED] — ||psi_i||_2^2 <= (2s)^{2d} (1 + dN/(2 r delta))^{2(N-1)}
* `thm:hrt-volume` [PROPOSED] — Theorem 4.7: sigma_f(m,delta) >= c delta^{2q} gives m-ball covers of radius (eps/eps_0)^{1/q} and |E_eps| <= C eps^{2d/q}

### Dependency leaves in root closure

* `cor:gauss-measure.sharp#taylor` [PROPOSED] — Theorem 4.3 sharpness, Lean route PR-17: Taylor polynomial of e^{2 pi (a+ib) t} times g_1 in V_m
* `cor:measure#beta` [PROPOSED] — beta(delta) >= beta(1) delta^{2 m^2} for 0 < delta <= 1 (N = m^2 + 1)
* `cor:quant#hs` [PROPOSED] — dist_HS(P_z, End(V))^2 <= 2 dist(pi(z)f, V)^2 and <P_{z_j}, P_{z_i}>_HS = a_ij
* `eq:Rk` [PROPOSED] — R_n(s) = 1 - e^{-s} sum_{l<n} s^l/l! <= s^n/n!
* `eq:fock-orth` [PROPOSED] — Orthogonality of monomials in the Fock space L^2(C^d, mu_d)
* `eq:hermite-coef` [PROPOSED] — Hermite coefficients of rho(z)g_d: <rho(z)g_d, h_alpha> = e^{-|zeta|^2/2} zeta^alpha / sqrt(alpha!)
* `ext:eig-continuity` [PROPOSED] — Eigenvalues of Hermitian matrices depend continuously on the entries
* `ext:exppoly-indep` [PROPOSED] — The functions x^gamma e^{w.x} (gamma in N_0^d, w in C^d) are linearly independent on R^d
* `ext:hermite-onb` [PROPOSED] — The Hermite functions h_alpha are an orthonormal basis of L^2(R^d), and h_0 = g_d
* `ext:hrt96` [PROPOSED] — Finite Gabor systems of the Gaussian are linearly independent
* `ext:kyfan` [PROPOSED] — Ky Fan maximum principle
* `ext:lojasiewicz` [PROPOSED] — Lojasiewicz gradient inequality for real-analytic functions
* `ext:moyal` [PROPOSED] — Moyal's identity for the short-time Fourier transform
* `ext:poincare-separation` [PROPOSED] — Poincare separation theorem (Cauchy interlacing for compressions)
* `ext:reciprocal-exppoly` [PROPOSED] — Reciprocal exponential polynomials are monomials
* `ext:riemann-lebesgue` [PROPOSED] — Riemann-Lebesgue lemma
* `ext:stft-c0` [PROPOSED] — V_g f is in C_0(R^{2d}) for f, g in L^2(R^d)
* `ext:strong-continuity` [PROPOSED] — Strong continuity of z -> pi(z)f in L^2
* `lem:chi.1` [PROPOSED] — V_f f(0) = 1
* `lem:chi.3` [PROPOSED] — |V_f f(-w)| = |V_f f(w)|
* `lem:kyfan#ttstar` [PROPOSED] — T^*T = G; nonzero eigenvalues of TT^* and G coincide; trace identity for dist^2
* `prop:ellipsoid#KM-volume` [PROPOSED] — abs(K_M) = omega_{2d} det(M)^{-1/2} for M positive definite
* `prop:gauss-hausdorff#witness-dim` [PROPOSED] — dim span{x_1^k g_d : k < m} = m
* `prop:indep#expsum` [PROPOSED] — Exponential sums with distinct symplectic frequencies vanishing near 0 have zero coefficients
* `sec1#H1-weak` [PROPOSED] — H^1 (Sobolev H^{1,2}) iff every distributional first derivative is an L^2 function
* `sec1#tfshift` [PROPOSED] — Time-frequency shift: pi(a,b)f(t) = e^{2 pi i b.t} f(t-a)
* `sec2.3#gram-eig` [PROPOSED] — Gram matrix is Hermitian PSD with nonincreasing eigenvalues lambda_1 >= ... >= lambda_N >= 0
* `sec2.3#gram-eig-unique` [PROPOSED] — The nonincreasing eigenvalue list of a Gram matrix is unique
* `sec4#ballvol` [PROPOSED] — |union of k balls of radius delta| <= k omega_{2d} delta^{2d}
* `sec4#packing` [PROPOSED] — Maximal delta-separated subsets: at most k points cover by k closed delta-balls
* `sec4.1#gauss-moments` [PROPOSED] — Explicit Gaussian Gram formula and moment expansion of norm(sum_j c_j pi(z_j)g_d)^2
* `sec4.1#gauss-norm` [PROPOSED] — The Gaussian window g_d(x) = 2^{d/4} e^{-pi|x|^2} has norm 1
* `sec4.1#theta-bound` [PROPOSED] — Theta_0(delta) = 1 and Theta_k(delta) <= delta^{-2k} Theta_k(1) for 0 < delta <= 1
* `sec5.1#chain-diam` [PROPOSED] — A connected set covered by n closed delta-balls has diameter at most 2 n delta
* `sec5.1#loj-components` [PROPOSED] — Lojasiewicz descent: every component of a small sublevel set meets the zero set
* `sec5.2#Vm-dim` [PROPOSED] — dim V_m = m for V_m = span{x^k g_1 : k < m}
* `sec5.2#gauss-H1` [PROPOSED] — g_d in H^1(R^d) and abs(x) g_d in L^2(R^d)
* `thm:gram-projections#intphi` [PROPOSED] — int phi >= (2s/(N+1))^{2d}
* `thm:gram-projections#nu` [PROPOSED] — nu_j = J z_j: omega(z_j,w) = nu_j.w, abs(nu_i - nu_j) = abs(z_i - z_j); Q in B(0,r)
* `thm:gram-projections#phi-expansion` [PROPOSED] — On Q, phi = sum_q a_q e^{2 pi i xi_q.w} with a_q >= 0, sum a_q = 1, abs(xi_q) <= dN/(2r)
* `thm:gram-projections#phi-smooth` [PROPOSED] — Cutoff phi = prod cos^N on Q is C^{N-1}, supported in Q, derivatives <= N-1 vanish on dQ

### Assumption boundary leaves

* _(none)_

### External boundary leaves

* `eq:fock-orth` [PROPOSED] — Orthogonality of monomials in the Fock space L^2(C^d, mu_d)
* `eq:hermite-coef` [PROPOSED] — Hermite coefficients of rho(z)g_d: <rho(z)g_d, h_alpha> = e^{-|zeta|^2/2} zeta^alpha / sqrt(alpha!)
* `ext:eig-continuity` [PROPOSED] — Eigenvalues of Hermitian matrices depend continuously on the entries
* `ext:exppoly-indep` [PROPOSED] — The functions x^gamma e^{w.x} (gamma in N_0^d, w in C^d) are linearly independent on R^d
* `ext:hermite-onb` [PROPOSED] — The Hermite functions h_alpha are an orthonormal basis of L^2(R^d), and h_0 = g_d
* `ext:hrt96` [PROPOSED] — Finite Gabor systems of the Gaussian are linearly independent
* `ext:kyfan` [PROPOSED] — Ky Fan maximum principle
* `ext:lojasiewicz` [PROPOSED] — Lojasiewicz gradient inequality for real-analytic functions
* `ext:moyal` [PROPOSED] — Moyal's identity for the short-time Fourier transform
* `ext:poincare-separation` [PROPOSED] — Poincare separation theorem (Cauchy interlacing for compressions)
* `ext:reciprocal-exppoly` [PROPOSED] — Reciprocal exponential polynomials are monomials
* `ext:riemann-lebesgue` [PROPOSED] — Riemann-Lebesgue lemma
* `ext:stft-c0` [PROPOSED] — V_g f is in C_0(R^{2d}) for f, g in L^2(R^d)
* `ext:strong-continuity` [PROPOSED] — Strong continuity of z -> pi(z)f in L^2
* `lem:chi.1` [PROPOSED] — V_f f(0) = 1
* `lem:chi.3` [PROPOSED] — |V_f f(-w)| = |V_f f(w)|

### Uncovered graph nodes

* _(none)_

### Nodes outside every root closure

* _(none)_

### Explicit source gaps

* `eq:Rk` [PROPOSED] — R_n(s) = 1 - e^{-s} sum_{l<n} s^l/l! <= s^n/n!
* `eq:fwp` [PROPOSED] — Fourier-Wigner Plancherel identity int |S X|^2 = ||X||_HS^2
* `eq:modulus` [PROPOSED] — |<pi(z)f, pi(w)f>| = |V_f f(w - z)|
* `lem:kyfan#ttstar` [PROPOSED] — T^*T = G; nonzero eigenvalues of TT^* and G coincide; trace identity for dist^2
* `prop:ellipsoid#KM-volume` [PROPOSED] — abs(K_M) = omega_{2d} det(M)^{-1/2} for M positive definite
* `prop:gauss-hausdorff#source` [PROPOSED] — Proposition 5.2 rate, source route: Hermite expansion, Lojasiewicz descent, Thm 4.3 cover
* `rem:sharp#Rm` [PROPOSED] — R_m strictly increasing, R_m(0) = 0, R_m(s)/s^m -> 1/m!; R_m(t_eps) = eps^2 solvable
* `sec2.1#weyl` [PROPOSED] — Composition law of time-frequency shifts
* `sec4.1#gauss-norm` [PROPOSED] — The Gaussian window g_d(x) = 2^{d/4} e^{-pi|x|^2} has norm 1
* `sec4.1#theta-bound` [PROPOSED] — Theta_0(delta) = 1 and Theta_k(delta) <= delta^{-2k} Theta_k(1) for 0 < delta <= 1
* `sec5#Eeps-limit` [PROPOSED] — Standing facts of Section 5: dist formula, E_eps compact and decreasing to E, d_H -> 0
* `sec5.2#M-ident` [PROPOSED] — M of l.1348 equals M_{z_0} of Theorem D; z -> pi(z_0+z)f differentiable at 0
* `sec5.2#Vm-dim` [PROPOSED] — dim V_m = m for V_m = span{x^k g_1 : k < m}
* `sec5.2#gauss-H1` [PROPOSED] — g_d in H^1(R^d) and abs(x) g_d in L^2(R^d)
* `sec5.2#gauss-shift-order` [PROPOSED] — Gaussian-shift spans: d_H(E, E_eps) of exact order eps and the volume asymptotics of Corollary 5.4
* `sec5.2#rho-expansion` [PROPOSED] — rho(z)g = g + L_z g + o(abs(z)) in L^2 for g = rho(z_0)f, z_0 in E
* `thm:global#h-analytic` [PROPOSED] — h is real analytic, h -> int_Q abs(V_ff)^2 > 0 at infinity, small sublevel sets compact
* `thm:gram-projections#phi-smooth` [PROPOSED] — Cutoff phi = prod cos^N on Q is C^{N-1}, supported in Q, derivatives <= N-1 vanish on dQ
<!-- END PROOF DEPGRAPH GENERATED -->
