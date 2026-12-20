# Dependency graph topology review (2026-12-20)

Graph: `graph/DEPGRAPH.md`. Coverage manifest: `graph/DEPGRAPH_COVERAGE.md` (new).
Source: `source/arxiv_version.tex` (sha256 365cb4a3...dc18). Protocol: Armstrong,
build-proof-dependency-graph (slice topology reviews, global root-closure review, orchestrator
merge checklist, Phase 7 gate). Requested by the author on 2026-12-20 ("Do the dependency graph
review").

## Result

The graph passes the publication gate:

```
python3 scripts/proof_depgraph.py --db graph/DEPGRAPH.md --manifest graph/DEPGRAPH_COVERAGE.md \
  --source-root . --require-reviewed --require-complete-coverage --require-all-reachable --check
```

| measure | before | after |
|---|---|---|
| nodes | 94 (all PROPOSED) | 132 (all REVIEWED) |
| edges | 171 | 277 |
| frozen anchors in the graph | 33 (tfShift_apply_ae, gramEig_unique missing) | 35 |
| roots / root closure | 31 / 94 | 34 / 132 |
| route nodes | 22 | 36 |
| dependency leaves (external) | not computed | 41 (16) |
| explicit SOURCE_GAP nodes | 0 | 18 |
| coverage items | none (no manifest) | 172, 74 EXCLUDED, all REVIEWED |

No frozen statement changed. The frozen-anchor guard passes and the FROZEN_MANIFEST pin is
unchanged. Graph roots are the author-frozen anchors only.

## Who did what

| identity | role | independence |
|---|---|---|
| orchestrator-session-01R5qLAp | WRITER: built the coverage inventory, merged and adjudicated | - |
| slice-review-A | Sections 1-3 (L1-L810): 33 nodes, 72 items | fresh agent |
| slice-review-B | Section 4 (L811-L1175), Theorems B, C: 35 nodes, 32 items | fresh agent |
| slice-review-C | Section 5, Section 6, Theorem D, H^1: 26 nodes, 28 items | fresh agent |
| global-review-1 | root closure of the 23 Section 1-4 anchors (92 nodes), 126 items | fresh agent |
| global-review-2 | root closure of the 12 Section 5 anchors (89 nodes), 42 items | fresh agent |
| confirm-review-3 | every node and item changed after the global reviews | fresh agent |
| final-check-4 | every change made after confirm-review-3 | fresh agent |

Every reviewer was a separate agent with no earlier role in this review, worked from the raw
LaTeX, read only declaration statements of `HRTLean/Frozen/`, and read no implementation Lean,
proof bodies, audits, approvals or Lean proof status (each report confirms this). Packets had
the graph's LEAN_* fields removed. GLOBAL_REVIEWER is global-review-1 and global-review-2.
REVIEWER on each node and item is the last reviewer that passed its current text: 73 nodes
global-review-1, 22 global-review-2, 23 confirm-review-3, 14 final-check-4; no REVIEWER equals
its EXTRACTOR. The reports and briefs are in `docs/audits/2026-12-20-graph-review/`.

## Stages

1. Coverage inventory (writer): 132 items made mechanically from the LaTeX (theorem-like
   environments, labeled displays, citations, headings) plus the unlabeled claims carried as
   nodes.
2. Slice reviews: nodes 41 PASS / 53 FAIL; items 115 PASS / 17 FAIL. Main defects: printed
   proofs and approved Lean routes conjoined in DEPS (AND instead of OR); Lean routes PR-3/PR-4,
   PR-5, PR-7, PR-9, PR-10 and PR-14(b) had no route node; missing proof steps (the cube bound
   of Theorem 3.3 that Theorem 5.1 actually uses, the Section 5 standing facts, the
   first-order expansion, the M = M_{z_0} identification, and others); two frozen anchors
   (tfShift_apply_ae, gramEig_unique) had no node; dropped premises (norm(f) = 1), missing
   constant scopes, wrong locators, and unmarked source gaps.
3. Merge (writer, `2d642ac`): all three reports' fragments accepted, 37 new nodes. Owners with
   alternatives now carry only common DEPS, with ROUTES to a printed-proof route and to the
   Lean route. Where two slices proposed the same node (thm:gram-projections#Fbound,
   ext:hermite-onb) one version was kept and the other's notes folded in.
4. Global reviews: no major finding. Root verdicts 27 PASS / 8 FAIL (all minor); 25 distinct
   node FAILs (minor or nit). Applied in `9abe4e5`: positivity of existential constants, missing
   edges (pi definition, unique exponential-sum coefficients at L581, the nu_j rotation in
   Theorem 5.1, Remark 4.4 and the phase in the Prop 5.2 sharpness route, g_d != 0 for Theorem
   A), local locators for Theorem 4.7, SOURCE_GAP markers, cited results as external nodes (new
   ext:stft-c0), a policy for uncited standard facts in EXTERNAL_POLICY, 11 coverage items.
5. Confirmation review: nothing blocking; 4 minor (eps range of Theorem 4.3, norm(g_d) = 1
   supplied to (eq:first-order) in the printed proof of Prop 5.5, remaining positivity lines,
   the Section 5 standing hypotheses item) and 13 nits. All applied in `e9a2153`.
6. Final check: all of the above applied faithfully; 5 wording nits, applied with reviewer
   identities in the closing commit.

## Adjudication notes

- Accepted with a variant: slice A F-2 (eq:modulus keeps its edge to the composition law,
  marked as a reconstruction with a SOURCE_GAP, as the reviewer allowed).
- Merged: global-review-1 M7 (L234) replaced by global-review-2's split of L232-L238.
- Not changed, recorded as intended: sec4#Rf and sec2.3#gram-eig-unique stay unconsumed
  roots; sec5.2#Vm-dim stays an owner-level dependency of cor:gauss-measure.sharp (the frozen
  witness needs dim V = m; the printed route gets it from ext:hermite-onb); the sec3#N1
  dependency of prop:counting-covering over-approximates the Lean route PR-12; Lean status text
  inside some NOTE fields (slice A X-9) was left in place.
- Corrections were made directly, not as AMEND records, because the graph had never passed
  the publication gate before this review.

## Questions for the author (none blocks the gate)

1. Remark 3.10 and the growth discussion L706-L757 (including the Fekete-based
   characterization advertised at L160) are excluded as unused and not frozen, but no scope
   row S-1..S-4 names them.
2. Prop 4.1 evaluates R_f at t = sqrt((1 - eps^2) lambda_min(G)/m) without checking t <= 1
   (L825 defines R_f on (0,1]); the extended-real reading of D-8 makes this moot in Lean.
3. The graph reads V_m as span{x^k g_1} (R28) where Remark 4.4 has span{h_0..h_{m-1}}; D-25
   says the identification is read, not formalized.

## Lean planning fields

The Lean fields are planning metadata and were not part of the topology review. The writer
set them for new nodes (route nodes of approved Lean routes PROVED_HELPER_BY_ROUTE; printed
routes and source-only steps NOT_STARTED with "not used in Lean"; steps used by Lean routes
NOT_MAPPED) and corrected existing ones that the new topology contradicted: thm:count#pq and
#analytic REPLACED_BY_ROUTE (route thm:count#pr3-4 proves variants inline), thm:count#translate
PARTIAL (only the inclusion used by PR-7), ext:kyfan REPLACED_BY_ROUTE with its Lean refs moved
to lem:kyfan#pr9, prop:localization#proj REPLACED_BY_ROUTE with its Lean note moved to
prop:localization#rayleigh, prop:indep#expsum now the multi-dimensional statement of
HRT.Provider.coeffs_eq_zero_of_sum_sympChar, prop:gauss-nondeg#coeff-bound mapped to
HRT.Gauss.norm_sq_coeff_le_gen. The Phase 7 flag `--require-initial-lean-status` is not used:
this graph was reviewed after all 60 anchors were sealed, so its Lean fields hold real
statuses rather than initial values.

## Also fixed

`docs/DEVIATIONS.md` row PR-16 named a node `prop:gauss-eig#order`; it is `prop:gauss-eig.order`.
