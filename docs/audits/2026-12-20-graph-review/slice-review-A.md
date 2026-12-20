# Slice A topology review (reviewer tag: slice-review-A)

Slice: source sections 1 to 3, lines 1 to 810 of `arxiv_version.tex` (sha256 365cb4a3...dc18).
Owned files: `slice-A-nodes.md` (33 nodes), `slice-A-coverage.md` (72 items).
Totals: nodes 17 PASS / 16 FAIL; coverage items 68 PASS / 4 FAIL; plus 13 proposed new
coverage items and 16 proposed new node blocks (sections 4 and 5).

Convention in fragments below: a field value longer than 100 characters continues on the next
line, indented by two spaces. Locators are written `S#anchor@Lx-Ly` with
`S = source/arxiv_version.tex` and `X = external:HRTLean-DEVIATIONS`; expand on import.

## 1. Source spans read

- `arxiv_version.tex` L1-L817 read in full (contiguous chunks 1-260, 260-419, 419-618, 618-817).
- Outside the slice, for cross-references only: L819-L823, L896-L900, L1140-L1146,
  L1175-L1178, L1207-L1250, L1406-L1411; and grep hits for every `\label`, `\cite` and
  `\ref` to slice-A labels in the whole file (e.g. L845, L876, L899, L936, L992, L1017, L1057,
  L1089, L1119, L1123, L1183, L1187, L1215, L1223, L1509-L1510).
- Packet: `BRIEF.md`; `slice-A-nodes.md` (all 33 blocks); `slice-A-coverage.md` (all 72 items);
  `DEVIATIONS.md` (all rows: D-1..D-26, PR-1..PR-23, S-1..S-4, I-1); `DEPGRAPH_COVERAGE.md`
  (header and the items cite:HRT96, cite:Fo89, thm:B, thm:C, thm:D, sec* items); `all-nodes.md`
  (header; blocks ext:eig-continuity, ext:poincare-separation, ext:hrt96, ext:exppoly-indep,
  ext:lojasiewicz, thm:global, thm:global#pr23, thm:global#l2ball, sec4#Rf, cor:measure#beta,
  prop:localization; grep of DEPS/EDGE lines naming slice-A nodes).
- Frozen declarations (statement part only, up to the proof marker): Prop31, Thm35, Cor36,
  Cor38, Prop39, GramEigSpec, Lemma22, Thm33, and `Defs/GramBeta.lean` (the beta that Thm33's
  statement imports). File names of `Frozen/` and `Frozen/Defs/` were listed;
  `TfShiftApplyAe.lean` and `GramEigUnique.lean` were not opened.

## 2. Node verdicts

| node | verdict | reason |
|---|---|---|
| sec2.1#weyl | FAIL | conclusion prints a pi-law absent from L262-L282; omits L268, L281 |
| eq:modulus | FAIL | minor: unproved ("readily verify", L288); no SOURCE_GAP; refilled edge |
| ext:strong-continuity | FAIL | minor: used uncited at L604; [Gr01] attribution not printed |
| lem:chi.1 | PASS | cited item (1); fields match L295-L297 |
| lem:chi.4 | FAIL | drops norm(f)=1; edge used by no source proof; PR-5 route unmodeled |
| lem:chi.2 | PASS | DEPS weyl, chi.4 match L303; see O-5 |
| prop:indep#trace | PASS | matches L362-L365; weyl edge at L364 correct |
| prop:indep#expsum | FAIL | 1-D form loses the L371-L374 generic-direction step and PR-1's form |
| prop:indep | PASS | fields match L349-L351; edges at L364-L370 correct |
| thm:count#le-msq | FAIL | minor: conclusion omits the End(V) embedding that #pq consumes |
| thm:count#translate | PASS | matches L529-L533 |
| thm:count#pq | FAIL | minor: two EDGE locators (L535) lie outside its proof range |
| thm:count#analytic | PASS | matches L573-L581; edges at L575, L577 correct |
| ext:reciprocal-exppoly | PASS | matches the L581 citation; see O-6 |
| thm:count | FAIL | #pq locator wrong; lem:chi.1 at L589 missing; PR-3/PR-4 unmodeled |
| cor:ae | PASS | matches L595-L617; PR-8 needs the same nodes |
| cor:rank | PASS | matches L633-L639 |
| sec3#N1 | PASS | matches the two lower bounds of L649; see O-8 |
| prop:superadd#decay | PASS | matches L680-L683; see O-9 |
| prop:superadd | FAIL | weyl edge missing (L677: V = V1 + pi(z)V2); PR-7 route unmodeled |
| ext:moyal | PASS | matches the L311 citation; NOTE carries Lean status (X-9) |
| eq:fwp | PASS | matches L307-L319; see O-7 |
| lem:chi.3 | FAIL | minor: cited item given a refilled weyl edge located at its statement |
| sec2.3#gram-eig | PASS | matches L323 and gramEig_spec; companion anchor missing (C-1) |
| ext:kyfan | FAIL | finite-dim hypotheses do not cover the use on TT* in H (L337-L341) |
| lem:kyfan | FAIL | gram-eig edge cites L323; PR-9 unmodeled; L333 bridge unproved |
| thm:gram-projections#cAc | PASS | ROUTES model the source and PR-14(a) as alternatives |
| thm:gram-projections#hs | PASS | edges at L415-L417 correct |
| thm:gram-projections#moyal | PASS | DEPS match PR-14(a); ROUTE_FOR correct |
| thm:gram-projections#intphi | FAIL | bundles unproved L433 smoothness with eq:intphi |
| thm:gram-projections#dual | FAIL | range omits L455-L458; PR-14(b) route unmodeled |
| thm:gram-projections#psinorm | FAIL | minor: nu-separation (L419), cos expansion: no edges |
| thm:gram-projections | FAIL | CONSTANT_SCOPE none despite beta(d,N,r,kappa,delta); no F-bound |

## 3. Coverage verdicts

| item | verdict | reason |
|---|---|---|
| conj:hrt | PASS | background conjecture; no proof uses it |
| lem:chi | PASS | four items -> lem:chi.1..4 |
| lem:kyfan | PASS | correct; extend if F-12 is adopted |
| prop:indep | PASS | statement and both proof steps |
| rem:mishra | PASS | no \ref after L387; unused (S-1's "used in §4-5" is inaccurate, X-10) |
| thm:gram-projections | PASS | correct; extend if F-13..F-16 are adopted |
| rem:riesz | PASS | unused by any proof (only L186 intro) |
| thm:count | PASS | statement and steps; extend if F-8 is adopted |
| cor:ae | PASS | correct |
| cor:subspace | PASS | alias under R5; Thm 3.5's proof never uses V = span G (checked) |
| cor:rank | PASS | correct |
| prop:superadd | PASS | mapping right; REASON's "defined ... (l.649)": definition is L641-L644 |
| rem:tensor-counting | PASS | unused (only L160 intro) |
| thm:A | PASS | alias of thm:count (L150-L154 adds "Fix d >= 1") |
| sec2.1#weyl | PASS | mapped to its node |
| sec2.3#gram-eig | FAIL | second frozen anchor gramEig_unique (D-7) unmapped; see C-1 |
| eq:linearboundEg | PASS | intro equivalence; unused |
| eq:modulus | PASS | consumers verified |
| eq:fwp | PASS | source route only |
| eq:radius | PASS | hypothesis display of Thm 3.3 |
| eq:beta | PASS | explicit beta; L412 bound re-derived at L1142-L1145 (cor:measure#beta) |
| eq:cAc | PASS | -> #cAc |
| eq:cube | FAIL | derived in the theorem's own proof (L423-L426), not inside #cAc |
| eq:intphi | PASS | -> #intphi |
| eq:dual | PASS | -> #dual |
| eq:psinorm | PASS | -> #psinorm |
| eq:trRRs1 | PASS | inside #pq |
| eq:trRRs2 | PASS | inside #pq |
| eq:pq | PASS | -> #pq |
| eq:recip | PASS | -> #analytic |
| eq:abs | PASS | closing display of thm:count |
| cite:Li99 | PASS | lines 99, 101, 1410 verified; all exposition |
| cite:Ba08 | PASS | L99 only |
| cite:BS13 | PASS | L99 only |
| cite:DZ12 | PASS | L99 only |
| cite:Liu19 | PASS | L99 only |
| cite:Ou26d | PASS | L99 only |
| cite:He06 | PASS | L99 only |
| cite:HS15 | PASS | L99 only |
| cite:FPVV26 | PASS | 11 lines verified; intro, remarks, §5 intro, §6 |
| cite:Ou26a | PASS | 11 lines verified; L715 is the unused growth discussion |
| cite:WDDSY26 | PASS | L99, L117, L715 verified |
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
| cite:GO26 | PASS | L120, L122, L822 (§4 motivation) verified |
| cite:Mishra2025LinearIO | PASS | L158, L386 verified |
| cite:DePalma2017TheWE | PASS | L198 only |
| cite:Abreu2026TheII | PASS | L198 only |
| cite:Gr01 | FAIL | wrongly lists ext:strong-continuity; omits lem:chi.2 and the L899 uses |
| cite:BAKO20 | FAIL | L292 co-cites all of Lemma 2.1, not item (1) only |
| cite:Fan49 | PASS | L337 -> ext:kyfan |
| cite:BDGY20 | PASS | L511, L1512 verified |
| cite:LL21 | PASS | L511, L1512 verified |
| cite:KN20 | PASS | L511, L1512 verified |
| cite:FornasieroTerzo2025 | PASS | L581 -> ext:reciprocal-exppoly |
| heading#introduction | PASS | L68 |
| heading#background-and-motivations | PASS | L69 |
| heading#contributions-and-outline | PASS | L144 |
| heading#notation | PASS | L242 |
| heading#preliminaries | PASS | L258 |
| heading#time-frequency-shifts-and-weyl-shifts | PASS | L260 |
| heading#fourier-wigner-transform | PASS | L306 |
| heading#gram-matrices-and-distance-estimates | PASS | L322 |
| heading#counting-hrt-exceptional-sets | PASS | L345 |

Missing from the inventory (proposed items in C-5): the labeled display `equi:chi` (L285-L287;
the manifest says labeled displays are inventoried mechanically), the definition of pi(z)
(L72-L75, which carries a frozen anchor, see N-1), and other definitions and unlabeled §3
results that the manifest header says get a disposition.

## 4. Replacement fragments for each FAIL

### F-1 sec2.1#weyl [major]
L262-L282 print: rho(a,b) = e^{-pi i a.b} pi(a,b) (L268), the composition law (L277), and the
adjoint law (L281). The record's first clause pi(w)pi(z) = e^{2 pi i(a.b'-a'.b)} pi(z)pi(w) is
printed nowhere (its a, b, a', b' are undefined in the record). L268 and L281 are what
prop:indep#trace (L364) and thm:count#pq (L549) consume.
```
SOURCE_CONCLUSION: rho(a,b) = e^{-pi i a.b} pi(a,b) and rho unitary;
  rho(z)rho(w) = e^{-pi i omega(z,w)} rho(z+w); rho(z)^* rho(w) = e^{pi i omega(z,w)} rho(w-z)
NOTE: SOURCE_GAP: the identities are asserted without proof (L266-L282, "satisfies the relation").
```

### F-2 eq:modulus [minor]
"One can readily verify" (L288): no source proof and no named ingredient.
```
DEPS: -
(remove: EDGE: sec2.1#weyl | S#eq:modulus@L288-L291 | ...)
NOTE: SOURCE_GAP: asserted without proof (L288). Any proof would use sec2.1#weyl and (equi:chi);
  that edge is a reconstruction, not a source use.
```
(Acceptable alternative: keep the edge, but its NOTE must say it is a reconstruction.)

### F-3 ext:strong-continuity [minor]
L604 uses strong continuity without a citation; [Gr01, Ch.3] is cited only for Lemma 2.1 (L292).
```
STATEMENT_SOURCE: external:standard#strong-continuity
PROOF_SOURCE: external:standard#strong-continuity
NOTE: Used without citation at L604 (cor:ae) and L992 (lem:blocks); input of the Lean route
  lem:chi.4#pr5 (PR-5). Must be proved in Lean (EXTERNAL_POLICY).
```

### F-4 lem:chi.4 [major]
The source premise (L295) is norm(f) = 1 with g arbitrary; the record drops it. Item (4) is cited
(L292) with no printed proof, so the edge to ext:strong-continuity (located at its own statement,
L300) is a reconstruction. That dependency belongs to the PR-5 route, which also uses the
commutation law (sigma(z,w) = 1/2 gives V_g f(z) = -V_{pi(w)g} pi(w) f(z)). This is not recorded.
```
SOURCE_HYPOTHESES: ||f|| = 1; g in L^2
SOURCE_QUANTIFIERS: for all g
DEPS: -
ROUTES: lem:chi.4#cited, lem:chi.4#pr5
(remove: EDGE: ext:strong-continuity | S#lem:chi@L300-L300 | continuity part)
EDGE: lem:chi.4#cited | external:Gr01#ch3 | printed proof is the citation (L292)
EDGE: lem:chi.4#pr5 | X#PR-5 | Lean route (half-period trick)
```
```
NODE: lem:chi.4#cited
KIND: route
TITLE: Lemma 2.1(4) by citation of [Gr01, Ch.3] and [BAKO20, Ch.1]
STATEMENT_SOURCE: S#lem:chi@L294-L302
PROOF_SOURCE: external:Gr01#ch3
CONTRACT_ID: src.lem:chi.4#cited
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: ||f|| = 1; g in L^2
SOURCE_QUANTIFIERS: for all g
SOURCE_CONCLUSION: V_g f in C_0(R^{2d})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: lem:chi.4
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-review-A
REVIEWER: -
NOTE: The printed route (L292). Credited only if the cited proof is formalized (EXTERNAL_POLICY).
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -

NODE: lem:chi.4#pr5
KIND: route
TITLE: Lemma 2.1(4), Lean route PR-5: half-period trick and strong continuity
STATEMENT_SOURCE: S#lem:chi@L294-L302
PROOF_SOURCE: X#PR-5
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
EDGE: ext:strong-continuity | X#PR-5 | norm(g - pi(w)g) -> 0; continuity of z -> V_g f(z)
EDGE: sec2.1#weyl | X#PR-5 | sigma(z,w) = 1/2 gives V_g f(z) = -V_{pi(w)g} pi(w) f(z)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-review-A
REVIEWER: -
NOTE: Not in the source; added for the Lean proof (ledger row PR-5). Proves the norm-free form.
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
```

### F-5 prop:indep#expsum [major]
The record states a 1-D lemma (alpha_i distinct). The located span L370-L382 also contains the
step "choose p off the hyperplanes omega(z_j - z_k, .) = 0, so alpha_i = omega(z_i,p) are
distinct" (L371-L374). That step uses the nondegeneracy of omega and the fact that finitely many
proper hyperplanes do not cover R^{2d}, and the record does not contain it. PR-1 proves the 2d
statement directly, so as written Lean never proves this node's own statement.
```
TITLE: Exponential sums with distinct symplectic frequencies vanishing near 0 have zero coefficients
STATEMENT_SOURCE: S#prop:indep-proof@L371-L382
PROOF_SOURCE: S#prop:indep-proof@L371-L382
SOURCE_HYPOTHESES: z_1..z_N distinct in R^{2d}; sum_i c_i e^{2 pi i omega(z_i,w)} = 0 for all w
  in a neighbourhood of 0
SOURCE_QUANTIFIERS: for all N, z, c
SOURCE_CONCLUSION: c_1 = ... = c_N = 0
NOTE: Source route: generic direction p off the hyperplanes omega(z_j - z_k, .) = 0
  (nondegeneracy of omega, L371-L374), restriction to w = tp, N-1 derivatives at 0 and an
  invertible Vandermonde matrix (L378-L382). Lean route PR-1: identity theorem on the connected
  phase space, then Dedekind independence. Neither route has graph prerequisites. Also reused by
  thm:count#pr3-4 (PR-4) and implicit in L581 ("the product has only the frequency 0").
```

### F-6 thm:count#le-msq [minor]
#pq (L535, "by Proposition 3.1 and the first part of the proof") consumes the identification of
P_z with an element of End(V) and dim End(V) = m^2. The record's conclusion is only #E <= m^2.
```
SOURCE_CONCLUSION: for z in E(f,V), P_z maps into V and vanishes on V^perp, so it restricts to an
  element of End(V) (dim m^2); the restrictions are linearly independent; hence #E(f,V) <= m^2
```

### F-7 thm:count#pq [minor]
The EDGE locators for #le-msq and prop:indep cite L535, which is outside this node's PROOF_SOURCE
(L537-L572). The basis is formed at L535 and used at L541-L543.
```
SOURCE_HYPOTHESES: ||f|| = 1; dim V = m; #E = m^2; 0 in E; z' in E \ {0}
PROOF_SOURCE: S#thm:count-proof@L535-L572
EDGE: thm:count#le-msq | S#thm:count-proof@L535-L543 | P_z in End(V), dim m^2; expand R, R^*
EDGE: prop:indep | S#thm:count-proof@L535-L543 | independence makes {P_z : z in E} a basis
```

### F-8 thm:count [major]
(a) The EDGE to #pq cites L560-L572, which is where eq:pq is stated. thm:count uses it at
L585-L587 ("Then (eq:pq) implies (eq:abs)"). (b) L589 iterates (eq:abs) from w = 0, so it uses
V_ff(0) = 1 directly; the direct edge to lem:chi.1 is missing. (c) The source uses lem:chi.2 at
L589 for the bound |V_ff| <= 1 that forces |c| = 1. The contradiction comes from lem:chi.4, not
from lem:chi.2's equality case. (d) PR-3/PR-4 (approved) prove this frozen statement without
#translate, #pq and #analytic as stated. They use lem:chi.2's equality case and the Dedekind
step, so the conjunctive DEPS demand steps that the Lean proof never proves. PR-3 and PR-4 are
not mentioned in any node of `all-nodes.md`.
```
DEPS: -
ROUTES: thm:count#source, thm:count#pr3-4
EDGE: thm:count#source | S#thm:count-proof@L525-L590 | printed argument
EDGE: thm:count#pr3-4 | X#PR-3 | Lean route (PR-3 with PR-4)
(remove the seven current EDGE lines; they move to thm:count#source)

NODE: thm:count#source
KIND: route
TITLE: Theorem 3.5, printed proof
STATEMENT_SOURCE: S#thm:count@L514-L523
PROOF_SOURCE: S#thm:count-proof@L525-L590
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
DEPS: thm:count#le-msq, thm:count#translate, thm:count#pq, thm:count#analytic,
  ext:reciprocal-exppoly, lem:chi.1, lem:chi.2, lem:chi.4
ROUTES: -
ROUTE_FOR: thm:count
EDGE: thm:count#le-msq | S#thm:count-proof@L527-L527 | first bound #E <= m^2
EDGE: thm:count#translate | S#thm:count-proof@L529-L535 | reduce to 0 in E
EDGE: thm:count#pq | S#thm:count-proof@L585-L587 | (eq:pq) with p = c e^{2 pi i alpha.w}
  gives (eq:abs)
EDGE: thm:count#analytic | S#thm:count-proof@L578-L581 | p(w)q(w+z') = 1 everywhere
EDGE: ext:reciprocal-exppoly | S#thm:count-proof@L581-L585 | p is a single exponential
EDGE: lem:chi.1 | S#thm:count-proof@L589-L589 | |V_ff(kz')| = |c|^k |V_ff(0)| = |c|^k
EDGE: lem:chi.2 | S#thm:count-proof@L589-L589 | |V_ff| <= 1 forces |c| = 1
EDGE: lem:chi.4 | S#thm:count-proof@L589-L589 | |V_ff(kz')| = 1 for all k contradicts C_0
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-review-A
REVIEWER: -
NOTE: The printed argument.
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -

NODE: thm:count#pr3-4
KIND: route
TITLE: Theorem 3.5, Lean route PR-3/PR-4: no translation; group-algebra reciprocity; k = +-1
STATEMENT_SOURCE: S#thm:count@L514-L523
PROOF_SOURCE: X#PR-3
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
DEPS: thm:count#le-msq, prop:indep, prop:indep#trace, sec2.1#weyl, prop:indep#expsum,
  ext:reciprocal-exppoly, lem:chi.1, lem:chi.2, lem:chi.4
ROUTES: -
ROUTE_FOR: thm:count
EDGE: thm:count#le-msq | X#PR-3 | {P_z : z in E} spans End(V) when #E = m^2
EDGE: prop:indep | X#PR-3 | independence of the P_z (basis)
EDGE: prop:indep#trace | X#PR-3 | pairing with pi(w): trace on a finite span (PR-2)
EDGE: sec2.1#weyl | X#PR-3 | phases of pi(w)pi(z1) and of the rank-one map at z0, z1
EDGE: prop:indep#expsum | X#PR-4 | identity theorem + Dedekind: function identity to group algebra
EDGE: ext:reciprocal-exppoly | X#PR-4 | p is a single term (TwoUniqueSums form)
EDGE: lem:chi.1 | X#PR-4 | |S(0)| = 1
EDGE: lem:chi.4 | X#PR-4 | continuity: S nonzero near 0
EDGE: lem:chi.2 | X#PR-4 | |S| <= 1 and |S(delta)| = 1 force delta = 0
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-review-A
REVIEWER: -
NOTE: Not in the source; added for the Lean proof (ledger rows PR-3 and PR-4).
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
```

### F-9 prop:superadd [minor; route part recommended]
L677: "By the composition law of time-frequency shifts, we have V = V_1 + pi(z)V_2". This is a
direct use of sec2.1#weyl, distinct from the L692 use, which goes through #translate.
Minimal fix:
```
DEPS: thm:count, thm:count#translate, prop:superadd#decay, sec3#N1, sec2.1#weyl
EDGE: sec2.1#weyl | S#prop:superadd-proof@L677-L677 | span G(f, z + Lambda_2) = pi(z) V_2
EDGE: sec3#N1 | S#prop:superadd-proof@L663-L703 | admissible Lambda exist, N(1) finite; N(1) = 1
```
PR-7 drops Corollary 3.6, but the graph still reaches it through sec3#N1. To record that, apply
the F-8 pattern: owner `DEPS: -`, with `ROUTES: prop:superadd#source` (the DEPS above) and
`prop:superadd#pr7`:
```
NODE: prop:superadd#pr7
KIND: route
TITLE: Proposition 3.9, Lean route PR-7 (with PR-6): glue every admissible pair; no Cor 3.6
STATEMENT_SOURCE: S#prop:superadd@L654-L660
PROOF_SOURCE: X#PR-7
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
EDGE: thm:count | X#PR-7 | E(f,V) finite when dim V >= 2
EDGE: lem:chi.2 | X#PR-7 | at most one point when dim V <= 1 (never proportional)
EDGE: eq:modulus | X#PR-7 | at most one point when dim V <= 1 (never proportional)
EDGE: thm:count#translate | X#PR-7 | E(f, pi(z)V_2) = z + E(f,V_2)
EDGE: sec2.1#weyl | X#PR-7 | span G(f, z + Lambda_2) = pi(z) V_2; gluing copies of {0}
EDGE: prop:superadd#decay | X#PR-6 | V_1 meets pi(z)V_2 only in 0 for |z| large
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-review-A
REVIEWER: -
NOTE: Not in the source (PR-7, PR-6). The row does not say how "at most one point when
  dim <= 1" is proved; lem:chi.2 + eq:modulus is the source's argument (L610). Confirm.
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
```

### F-10 lem:chi.3 [minor]
Item (3) is cited (L292). The weyl edge is located at the statement line L299, and no source proof
uses it. lem:chi.1 is cited too and has DEPS "-".
```
DEPS: -
(remove: EDGE: sec2.1#weyl | S#lem:chi@L299-L299 | ...)
NOTE: Cited ([Gr01, Ch.3], [BAKO20, Ch.1], L292); no printed proof. Only consumer
  prop:localization (L845), whose Lean route PR-10 does not use it (S-1 deferral).
```

### F-11 ext:kyfan [major]
The source applies Ky Fan to TT^* on H (L337-L341), where H is any complex Hilbert space, e.g.
L^2(R^d) or the HS class (L1123). The record's "S on a finite-dimensional space" does not cover
that use. "#thm1" is not printed; the source cites [Fan49] with no theorem number.
```
STATEMENT_SOURCE: external:Fan49#cited
PROOF_SOURCE: external:Fan49#cited
SOURCE_HYPOTHESES: S positive semidefinite of finite rank on a complex Hilbert space H;
  P orthogonal projection on H of rank <= m
SOURCE_CONCLUSION: tr(P S P) <= lambda_1(S) + ... + lambda_m(S) (nonzero eigenvalues of S in
  nonincreasing order, padded with 0)
NOTE: Cited at L337 as [Fan49] (no theorem number). Applied to S = TT^* at L337-L341. Consumed
  only by lem:kyfan#fan; the Lean route lem:kyfan#pr9 (PR-9) proves its own special case.
```
(Alternative: keep the finite-dimensional statement and add a SOURCE_GAP step that reduces to
the finite-dimensional space ran T + V.)

### F-12 lem:kyfan [major]
(a) The EDGE to sec2.3#gram-eig cites `sec2.3-gram@L323`, which is the prerequisite's own site.
The uses are at L328 and L339. (b) L333 asserts, without proof, that the nonzero eigenvalues of
TT^* and G coincide. That is a bridge on a possibly infinite-dimensional H, and it has no node.
(c) PR-9 avoids T, TT^* and ext:kyfan as stated. Under EXTERNAL_POLICY, the conjunctive edge to
ext:kyfan blocks crediting by a Lean proof that never proves ext:kyfan. PR-9 is not mentioned in
any node.
```
DEPS: -
ROUTES: lem:kyfan#fan, lem:kyfan#pr9
EDGE: lem:kyfan#fan | S#lem:kyfan-proof@L332-L342 | printed argument (Ky Fan)
EDGE: lem:kyfan#pr9 | X#PR-9 | Lean route (eigenbasis rotation, inline Ky Fan)

NODE: lem:kyfan#fan
KIND: route
TITLE: Lemma 2.2, printed proof via T, TT^* and Ky Fan's maximum principle
STATEMENT_SOURCE: S#lem:kyfan@L325-L330
PROOF_SOURCE: S#lem:kyfan-proof@L332-L342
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
EDGE: sec2.3#gram-eig | S#lem:kyfan@L328-L328 | lambda_i nonincreasing, >= 0: first inequality
EDGE: lem:kyfan#ttstar | S#lem:kyfan-proof@L333-L335 | spectra of TT^* and G; trace identity
EDGE: ext:kyfan | S#lem:kyfan-proof@L337-L341 | tr(P_V TT^* P_V) <= sum_{i<=m} lambda_i(G)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-review-A
REVIEWER: -
NOTE: The printed argument.
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -

NODE: lem:kyfan#ttstar
KIND: step
TITLE: T^*T = G; nonzero eigenvalues of TT^* and G coincide; trace identity for dist^2
STATEMENT_SOURCE: S#lem:kyfan-proof@L333-L335
PROOF_SOURCE: S#lem:kyfan-proof@L333-L335
CONTRACT_ID: src.lem:kyfan#ttstar
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: v_1..v_N in H; Tc = sum_j c_j v_j; V finite-dimensional
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: T^*T = G; nonzero eigenvalues of TT^* and G agree with multiplicity;
  sum_j ||(I-P_V)v_j||^2 = tr(TT^*) - tr(P_V TT^* P_V)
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
NOTE: SOURCE_GAP: the coincidence of the nonzero spectra of TT^* and T^*T is asserted at L333
  without proof (H may be infinite-dimensional). The trace identity is displayed at L335.
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -

NODE: lem:kyfan#pr9
KIND: route
TITLE: Lemma 2.2, Lean route PR-9: rotate along an eigenbasis of G; Ky Fan proved inline
STATEMENT_SOURCE: S#lem:kyfan@L325-L330
PROOF_SOURCE: X#PR-9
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
EDGE: sec2.3#gram-eig | X#PR-9 | eigenbasis u_k of G with ||g_k||^2 = lambda_k, ordered
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-review-A
REVIEWER: -
NOTE: Not in the source (ledger row PR-9); no T, TT^* or ext:kyfan. If the eigenbasis is
  matched to gramEig through the uniqueness anchor, add sec2.3#gram-eig-unique (N-2).
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
```

### F-13 thm:gram-projections#intphi [major]
L433 asserts, without proof, that phi is C^{N-1} and that its derivatives up to order N-1
vanish on dQ. L434-L447 state and prove (eq:intphi). The two claims have different consumers:
#dual's source route uses L433, and the theorem uses (eq:intphi). They also have different Lean
fates: S-2 and PR-14 leave L433 unformalized. Bundled together, they block crediting of every
consumer.
```
TITLE: int phi >= (2s/(N+1))^{2d}
STATEMENT_SOURCE: S#eq:intphi@L434-L436
PROOF_SOURCE: S#thm:gram-projections-proof@L437-L447
SOURCE_CONCLUSION: int_{R^{2d}} phi >= (2s/(N+1))^{2d}
NOTE: Concavity bound cos(pi t/(2s)) >= 1 - |t|/s on [-s,s] (L439). Smoothness split off
  into thm:gram-projections#phi-smooth.

NODE: thm:gram-projections#phi-smooth
KIND: step
TITLE: Cutoff phi = prod cos^N on Q is C^{N-1}, supported in Q, derivatives <= N-1 vanish on dQ
STATEMENT_SOURCE: S#thm:gram-projections-proof@L429-L433
PROOF_SOURCE: S#thm:gram-projections-proof@L429-L433
CONTRACT_ID: src.thm:gram-projections#phi-smooth
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: N >= 2; s > 0; phi as defined at L431
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: phi in C^{N-1}(R^{2d}); supp phi in Q; d^alpha phi = 0 on dQ for |alpha| <= N-1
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
NOTE: SOURCE_GAP: asserted at L433 without proof. Consumed only by the source route
  thm:gram-projections#dual-ibp; not formalized after PR-14 (S-2).
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
```

### F-14 thm:gram-projections#dual [major]
SOURCE_CONCLUSION includes the identity psi_i-hat(nu_k) = delta_ik int phi, which is printed at
L455-L458, outside STATEMENT_SOURCE (L460-L462). PR-14(b) proves the identity
int_Q F conj(psi_i) = c_i int_Q phi with no smoothness and no boundary claim: conj(psi_i) is
defined by its expansion, and the proof uses a one-variable FTC and binomial sums. The record
names only the source route.
```
STATEMENT_SOURCE: S#thm:gram-projections-proof@L455-L462
DEPS: -
ROUTES: thm:gram-projections#dual-ibp, thm:gram-projections#dual-pr14
(remove: EDGE: thm:gram-projections#intphi | ...L455-L455 | ...)
EDGE: thm:gram-projections#dual-ibp | S#thm:gram-projections-proof@L451-L462 | printed route
EDGE: thm:gram-projections#dual-pr14 | X#PR-14 | Lean route (b)

NODE: thm:gram-projections#dual-ibp
KIND: route
TITLE: (eq:dual), printed route: integration by parts against the order-(N-1) operator
STATEMENT_SOURCE: S#thm:gram-projections-proof@L455-L462
PROOF_SOURCE: S#thm:gram-projections-proof@L451-L462
CONTRACT_ID: src.thm:gram-projections#dual-ibp
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: nu_1..nu_N distinct; phi as at L431
SOURCE_QUANTIFIERS: for all i
SOURCE_CONCLUSION: hat psi_i(nu_k) = delta_ik int phi; |c_i| int phi <= ||F||_{L^2(Q)} ||psi_i||_2
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:gram-projections#phi-smooth
ROUTES: -
ROUTE_FOR: thm:gram-projections#dual
EDGE: thm:gram-projections#phi-smooth | S#thm:gram-projections-proof@L455-L455 | no boundary terms
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-review-A
REVIEWER: -
NOTE: The printed argument.
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -

NODE: thm:gram-projections#dual-pr14
KIND: route
TITLE: (eq:dual), Lean route PR-14(b): psi_i by its expansion; one-variable FTC identity
STATEMENT_SOURCE: S#thm:gram-projections-proof@L455-L462
PROOF_SOURCE: X#PR-14
CONTRACT_ID: src.thm:gram-projections#dual-pr14
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: nu_1..nu_N distinct; phi as at L431
SOURCE_QUANTIFIERS: for all i
SOURCE_CONCLUSION: int_Q F conj(psi_i) = c_i int_Q phi; |c_i| int phi <= ||F||_{L^2(Q)} ||psi_i||
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:gram-projections#phi-expansion
ROUTES: -
ROUTE_FOR: thm:gram-projections#dual
EDGE: thm:gram-projections#phi-expansion | X#PR-14 | conj psi_i = e_{-nu_i} sum_q A_q m_i e_{-Xi_q}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-review-A
REVIEWER: -
NOTE: Not in the source (PR-14(b)); boundary terms vanish because sum_q (-1)^q C(N,q) p(q) = 0
  for deg p < N; C^{N-1} smoothness of phi is not used.
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -

NODE: thm:gram-projections#phi-expansion
KIND: step
TITLE: On Q, phi = sum_q a_q e^{2 pi i xi_q.w} with a_q >= 0, sum a_q = 1, |xi_q| <= dN/(2r)
STATEMENT_SOURCE: S#thm:gram-projections-proof@L464-L479
PROOF_SOURCE: S#thm:gram-projections-proof@L464-L479
CONTRACT_ID: src.thm:gram-projections#phi-expansion
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: N >= 2; s = r/sqrt(2d), r > 0
SOURCE_QUANTIFIERS: for all w in Q
SOURCE_CONCLUSION: phi(w) = sum_q a_q e^{2 pi i xi_q.w}; a_q >= 0; sum_q a_q = 1; |xi_q| <= dN/(2r)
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
NOTE: Binomial expansion of cos^N; shared by #psinorm (source) and #dual-pr14 (Lean).
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
```

### F-15 thm:gram-projections#psinorm [minor]
L487 bounds |e_ij . xi_q| / |nu_i - nu_j| by dN/(2r delta). That uses the delta-separation of the
nu_j, which is derived at L419, outside this node's proof (L464-L492). The bound also rests on
the cosine expansion.
```
SOURCE_HYPOTHESES: nu_1..nu_N delta-separated; s = r/sqrt(2d)
DEPS: thm:gram-projections#phi-expansion, thm:gram-projections#nu
EDGE: thm:gram-projections#phi-expansion | S#thm:gram-projections-proof@L481-L487 | expand psi_i
EDGE: thm:gram-projections#nu | S#thm:gram-projections-proof@L487-L487 | |nu_i - nu_j| >= delta
```

### F-16 thm:gram-projections [major]
(a) CONSTANT_SCOPE is "none", but L400 introduces beta = beta(d,N,r,kappa,delta), and R10 fixes
it by (eq:beta). (b) The key lemma is the lower bound for ||F||_{L^2(Q)} with delta-separated
frequencies (L494-L497; Remark 3.4 calls it "the key step", L511). It has no node, and
cross-slice consumers use it rather than the theorem's statement: thm:global at L1238-L1240
("the lower bound for ||F||_{L^2(Q)} in the proof of Theorem 3.3") and thm:global#l2ball
(PR-20(4), "cube bound"). (c) The nu_j = J z_j change and Q in B(0,r) (L419) have no node.
PR-14(c) is a Lean construction for exactly this.
```
CONSTANT_SCOPE: beta = beta(d,N,r,kappa,delta), explicit by (eq:beta) (R10); independent of f, Z
DEPS: thm:gram-projections#cAc, thm:gram-projections#nu, thm:gram-projections#Fbound
(remove the EDGE lines to #intphi, #dual, #psinorm; they move to #Fbound)
EDGE: thm:gram-projections#nu | S#thm:gram-projections-proof@L419-L426 | F with nu_j; Q in B(0,r)
EDGE: thm:gram-projections#Fbound | S#thm:gram-projections-proof@L494-L498 | with (eq:cube): beta

NODE: thm:gram-projections#nu
KIND: step
TITLE: nu_j = J z_j: omega(z_j,w) = nu_j.w, |nu_i - nu_j| = |z_i - z_j|; Q in B(0,r)
STATEMENT_SOURCE: S#thm:gram-projections-proof@L419-L419
PROOF_SOURCE: S#thm:gram-projections-proof@L419-L419
CONTRACT_ID: src.thm:gram-projections#nu
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z = {z_1..z_N} delta-separated; r > 0; s = r/sqrt(2d)
SOURCE_QUANTIFIERS: for all j
SOURCE_CONCLUSION: unique nu_j with omega(z_j,w) = nu_j.w; z -> nu orthogonal, so the nu_j are
  delta-separated; Q = [-s,s]^{2d} is contained in B(0,r)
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
NOTE: Lean: PR-14(c) (measure-preserving isometry sending J z_j to nu_j).
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -

NODE: thm:gram-projections#Fbound
KIND: step
TITLE: Exponential sums with delta-separated frequencies: lower bound for ||F||_{L^2(Q)}
STATEMENT_SOURCE: S#thm:gram-projections-proof@L494-L497
PROOF_SOURCE: S#thm:gram-projections-proof@L494-L497
CONTRACT_ID: src.thm:gram-projections#Fbound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: N >= 2; delta > 0; r > 0; s = r/sqrt(2d); nu_1..nu_N delta-separated
SOURCE_QUANTIFIERS: for all c in C^N
SOURCE_CONCLUSION: F = sum_j c_j e^{2 pi i nu_j.w} satisfies ||F||_{L^2(Q)}^2 >=
  (1/N)(2s/(N+1)^2)^{2d}(1 + dN/(2 r delta))^{-2(N-1)} ||c||_2^2
CONSTANT_SCOPE: the factor depends only on d, N, r, delta
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:gram-projections#intphi, thm:gram-projections#dual, thm:gram-projections#psinorm
ROUTES: -
ROUTE_FOR: -
EDGE: thm:gram-projections#dual | S#thm:gram-projections-proof@L494-L496 | i with
  |c_i|^2 >= ||c||^2/N
EDGE: thm:gram-projections#intphi | S#thm:gram-projections-proof@L496-L496 | lower bound on int phi
EDGE: thm:gram-projections#psinorm | S#thm:gram-projections-proof@L496-L496 | bound on ||psi_i||
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-review-A
REVIEWER: -
NOTE: Independent of f. Consumed by thm:gram-projections (L498), thm:global (L1238-L1240) and
  thm:global#l2ball (PR-20(4)); "the key step" per L511.
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
```

### Coverage fixes

C-1 sec2.3#gram-eig. D-7 names two sealed anchors, `gramEig_spec` and `gramEig_unique`. The
frozen file `GramEigUnique.lean` is the only file in `Frozen/` besides TfShiftApplyAe.lean that
no graph node references (checked by name). Add node N-2 and:
```
DISPOSITION: NODE sec2.3#gram-eig, sec2.3#gram-eig-unique
REASON: Gram-matrix eigenvalue convention (R7, D-7): characterization and uniqueness anchors
```
C-2 eq:cube
```
DISPOSITION: NODE thm:gram-projections, thm:gram-projections#nu
REASON: derived in the theorem's proof (L423-L426) from (eq:cAc), (eq:radius) and Q in B(0,r)
```
C-3 cite:Gr01. [Gr01] is cited at L292 (all four items of Lemma 2.1), at L311 and L1215
(Moyal), and at L899 (with [Fo89], for the facts used in eq:hermite-coef and eq:fock-orth).
It is not cited at L604.
```
DISPOSITION: NODE lem:chi.1, lem:chi.2, lem:chi.3, lem:chi.4, ext:moyal, eq:hermite-coef,
  eq:fock-orth
REASON: Lemma 2.1 (L292), Moyal's identity (L311, L1215), Hermite/Bargmann facts (L899);
  strong continuity (L604) is uncited
```
C-4 cite:BAKO20
```
DISPOSITION: NODE lem:chi.1, lem:chi.2, lem:chi.3, lem:chi.4
REASON: co-cited with [Gr01, Ch.3] for all of Lemma 2.1 (L292)
```
C-5 Proposed new items. Each block carries COVERAGE_STATUS: PROPOSED,
EXTRACTOR: slice-review-A, REVIEWER: - (omitted below for brevity).
```
ITEM: equi:chi
KIND: display
SOURCE: S#equi:chi@L285-L287
DISPOSITION: NODE prop:indep#trace, thm:count#pq, eq:modulus
REASON: labeled display missed by the mechanical inventory: V_ff(w) = <f, pi(w)f> and
  <pi(w)f,f> = conj V_ff(w), consumed at L364, L548-L549, L290

ITEM: sec1#tfshift
KIND: definition
SOURCE: S#sec1-tfshift@L72-L75
DISPOSITION: NODE sec1#tfshift
REASON: definition of pi(z); its frozen characterization is the sixth Phase 1 anchor (S-1)

ITEM: sec1#exceptional-set
KIND: definition
SOURCE: S#sec1-exceptional-set@L81-L84
DISPOSITION: NODE thm:count, cor:rank, sec3#N1
REASON: E(f,V), used in the statements of Section 3 (restated at L624)

ITEM: sec1#eff-exceptional-set
KIND: definition
SOURCE: S#sec1-eff-exceptional-set@L129-L135
DISPOSITION: EXCLUDED
REASON: introductory; the operative definition is restated at L816-L819 (Section 4, slice B)

ITEM: sec1#gabor-system
KIND: definition
SOURCE: S#conj:hrt@L94-L97
DISPOSITION: NODE cor:ae, cor:rank
REASON: G(f,Lambda) (L94, extended to R^{2d} at L97), used in both statements

ITEM: sec1.3#separation
KIND: definition
SOURCE: S#heading-notation@L244-L247
DISPOSITION: NODE thm:gram-projections
REASON: delta-separation and closed balls (R9, D-9), used in the statement of Theorem 3.3

ITEM: sec1.3#Pz
KIND: definition
SOURCE: S#heading-notation@L251-L251
DISPOSITION: NODE prop:indep
REASON: P_z = projection onto pi(z)f, used in the statement of Proposition 3.1

ITEM: sec1.3#fourier
KIND: definition
SOURCE: S#heading-notation@L253-L256
DISPOSITION: NODE thm:gram-projections#dual
REASON: Fourier convention, used for hat psi_i (L456-L457)

ITEM: sec3#standing
KIND: claim
SOURCE: S#sec:counting@L346-L346
DISPOSITION: NODE thm:count
REASON: Section 3 standing assumption V = span G(f,Lambda); ruling R5 (D-5)

ITEM: sec3#counting-fn
KIND: definition
SOURCE: S#sec3-counting-fn@L641-L644
DISPOSITION: NODE sec3#N1, prop:superadd
REASON: definition of N_{d,f}(m), supremum in ENat (R6, D-6)

ITEM: sec1#bijection
KIND: claim
SOURCE: S#sec:1.1@L85-L89
DISPOSITION: EXCLUDED
REASON: introductory remark (#E = #(O_f cap V)); used by no in-scope proof

ITEM: sec3#after-cor-ae
KIND: claim
SOURCE: S#sec3-after-cor-ae@L619-L619
DISPOSITION: EXCLUDED
REASON: refinement of Corollary 3.6's proof; not frozen; used by no in-scope proof

ITEM: sec3#growth
KIND: claim
SOURCE: S#sec3-growth@L706-L757
DISPOSITION: EXCLUDED
REASON: m <= N <= m^2-1, N_{1,f}(2) = 2, counterexample bounds, Fekete limit and the LI
  characterization; not frozen; used by no in-scope proof; no explicit scope row (Q-3)
```

### New nodes for frozen anchors with no node

N-1 sec1#tfshift. S-1 lists six Phase 1 anchors, including "pi(z) characterization".
FROZEN_ANCHORS lists five. `Frozen/TfShiftApplyAe.lean` exists and no node references it. I
saw the name in a directory listing and did not open the file.
```
NODE: sec1#tfshift
KIND: claim
TITLE: Time-frequency shift: pi(a,b)f(t) = e^{2 pi i b.t} f(t-a)
STATEMENT_SOURCE: S#sec1-tfshift@L72-L75
PROOF_SOURCE: S#sec1-tfshift@L72-L75
CONTRACT_ID: TBD (definition-characterization contract, as for sec2.3#gram-eig)
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: f in L^2(R^d); z = (a,b) in R^d x R^d
SOURCE_QUANTIFIERS: for all z, f
SOURCE_CONCLUSION: pi(z)f(t) = e^{2 pi i b.t} f(t-a) (for a.e. t, as an L^2 class)
CONSTANT_SCOPE: none
FROZEN_FILE: HRTLean/Frozen/TfShiftApplyAe.lean (to confirm against the manifest)
FROZEN_DECL: TBD
FROZEN_ANCHOR_ID: TBD
FROZEN_ABI_SHA256: TBD
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-review-A
REVIEWER: -
NOTE: Sixth Phase 1 anchor (S-1). Add it to FROZEN_ANCHORS and ROOTS.
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
```
N-2 sec2.3#gram-eig-unique
```
NODE: sec2.3#gram-eig-unique
KIND: claim
TITLE: The nonincreasing eigenvalue list of a Gram matrix is unique
STATEMENT_SOURCE: S#sec2.3-gram@L323-L323
PROOF_SOURCE: S#sec2.3-gram@L323-L323
CONTRACT_ID: TBD
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: v_1..v_N in a complex Hilbert space H
SOURCE_QUANTIFIERS: for all N, v
SOURCE_CONCLUSION: a nonincreasing real N-tuple over which charpoly(G) splits equals
  (lambda_1(G), ..., lambda_N(G))
CONSTANT_SCOPE: none
FROZEN_FILE: HRTLean/Frozen/GramEigUnique.lean (to confirm against the manifest)
FROZEN_DECL: TBD (D-7 names gramEig_unique)
FROZEN_ANCHOR_ID: TBD
FROZEN_ABI_SHA256: TBD
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: slice-review-A
REVIEWER: -
NOTE: Companion of gramEig_spec (R7, D-7); "we arrange its eigenvalues in nonincreasing order".
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
```

## 5. Cross-slice observations and open questions

Cross-slice:
- X-1 (slice C) thm:global (L1238-L1240) and thm:global#l2ball (PR-20(4)) consume the cube
  exponential-sum bound, not Theorem 3.3's statement. Retarget both edges to the proposed
  thm:gram-projections#Fbound. thm:global also lacks edges for ext:moyal (L1215-L1219),
  prop:indep#trace (eq:stft-shift, L1222-L1226), and lem:chi.4 (L1187, L1228). L1228 also uses
  the Riemann-Lebesgue lemma and an entire-extension fact, both uncited and with no ext nodes.
- X-2 (slice B) prop:localization's edge to lem:chi.3 (L845) is source-faithful. PR-10 avoids
  it, and PR-10 is not mentioned in any node, so the Lean route is unmodeled.
- X-3 (all) PR-1..PR-10 have no route nodes. PR-3, PR-4, PR-6, PR-9 and PR-10 are not
  mentioned anywhere in `all-nodes.md`. Only PR-11..PR-23 (except PR-13) are modeled, so the
  brief's PR-route check is empty for Phase 1 and early Phase 2. Routes that change the
  dependency set need route nodes: PR-3/4, PR-5, PR-7, PR-9 (F-4, F-8, F-9, F-12) and PR-10. No
  route node is needed for PR-1, PR-2, PR-6 or PR-8: their routes use the same graph nodes. I
  checked PR-8: its "at most one point when dim V <= 1" still needs lem:chi.2 and eq:modulus.
- X-4 The EDGE rationales of cor:ae and prop:superadd carry "(Lean: ... route PR-n)" notes.
  That mixes route information into conjunctive source edges; once routes are modeled, move it.
- X-5 (slice C) The cite:HRT96 REASON mentions only the Gaussian result. Its in-slice uses at
  L713 and L715 cite other [HRT96] results (half-line support; three shifts in L^2(R)) inside
  the unused growth discussion.
- X-6 sec1#H1-weak (L204) and thm:B/C/D (L179-L230) lie inside lines 1-810 but are owned
  elsewhere. They are present in DEPGRAPH_COVERAGE, and I did not review them.
- X-7 thm:global carries both source DEPS and a Lean ROUTE on one node, while #cAc uses
  DEPS "-" with both routes. Under the header semantics the first is ambiguous. One convention
  should be used; this report follows #cAc.
- X-8 (slice C) L1183 cites Corollary 3.7. Under R5 its consumers should edge to thm:count.
- X-9 NOTE fields carry Lean proof status (ext:moyal: "Proved in Lean ... Infra/Moyal"; eq:fwp:
  "not formalized"). I did not and may not verify these. Topology records should not carry them.
- X-10 S-1 says Remarks 3.2 and 3.4 are "used only in §4-5". No proof refers to either; the
  coverage exclusions are right, but the S-1 wording is not supported by the source.

Open questions and observations:
- Q-1 Fill FROZEN_DECL/ID/ABI for N-1 and N-2 from the manifest, and confirm that
  TfShiftApplyAe is the "pi(z) characterization" of S-1.
- Q-2 Does the Lean proof of lem:kyfan (PR-9) go through gramEig_unique? If so, add the edge.
- Q-3 L160 advertises the Fekete-based characterization (L731-L745) as a result of the paper.
  It is not frozen and no S-row mentions it. An explicit scope line would close C-5's sec3#growth.
- Q-4 "d >= 1" sits in SOURCE_HYPOTHESES for thm:count, cor:ae, cor:rank and prop:superadd (R2
  or Theorem A). It is absent for prop:indep, thm:gram-projections and lem:kyfan, although
  Prop31 and Thm33 carry `hd`. CONVENTIONS already lists d >= 1. Use one convention.
- O-5 lem:chi.2: L303 proves only "|V_ff(w)| = 1 implies w = 0". The bound <= 1 and the "if"
  half (lem:chi.1) come from the L292 citation. Consider noting the citation in PROOF_SOURCE.
- O-6 ext:reciprocal-exppoly: the in-source argument (L581, "the product has only the frequency
  0") assumes unique exponential-polynomial coefficients, which is prop:indep#expsum in 2d form.
  Add an edge if externals may carry DEPS.
- O-7 eq:fwp: the extension to all HS operators and "SX(w) = tr(X pi(w)) for trace-class X" (L315,
  L319) are only sketched. The only use is finite-rank, so this is harmless unless formalized.
- O-8 sec3#N1 leaves out L649's third clause, N(m) <= m^2 - 1 for m >= 2. That clause is unused
  because prop:superadd cites thm:count directly; say so in the NOTE.
- O-9 prop:superadd#decay states the step for arbitrary u, v (the source has orthonormal basis
  vectors). This is harmless by scaling once lem:chi.4 keeps norm(f) = 1 (F-4).

Materials not used: no implementation Lean, Provider, Infra, README, docs/audits or manifest
state fields were read. The memory index (`MEMORY.md`) was opened once; it carries one-line
project status headlines, which were not used, and no linked memory file was opened.
