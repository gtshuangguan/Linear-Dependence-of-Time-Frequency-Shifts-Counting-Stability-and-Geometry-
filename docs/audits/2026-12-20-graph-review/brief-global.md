# Global root-closure review brief (Armstrong build-proof-dependency-graph, "Global root-closure review")

You are a fresh, independent reviewer. You did not extract or merge these records and you did no
earlier review of this graph. Do not edit any file except your own report.

Trace every designated frozen root in YOUR ROOT SET (below) backward through the complete proposed
graph and compare the closure with the source. Try to find a global modeling error.

Audit root identity, statement strength, quantifier order, carriers, normalizations, convention
changes, induction hypotheses, cross-section edges, external-input boundaries, AND/OR routes, and
nodes outside the root closure. Reconstruct every root's source-statement fields directly from the
source and compare all four fields (SOURCE_HYPOTHESES, SOURCE_QUANTIFIERS, SOURCE_CONCLUSION,
CONSTANT_SCOPE) before reviewing topology. At every application of a conditional result, check
where each premise is supplied. Check that EDGE evidence points to the consumer's use site. Check
that every proof paragraph contributing a substantive obligation appears in the graph or has an
explicit exclusion in the coverage manifest, and that plausible but unstated arguments remain
SOURCE_GAP nodes (do not fill gaps from your own knowledge).

Verify every root is an author-frozen anchor (listed in FROZEN_ANCHORS with FROZEN_FILE/DECL/ID/ABI
filled) and every non-anchor has FROZEN_*: -. Do not inspect implementation Lean, proof bodies,
`sorry`, axioms, or Lean proof status.

## Inputs (all under /tmp/graphrev/gpacket/)
- arxiv_version.tex: the pinned source. Read every line your root closures use.
- DEPGRAPH-stripped.md: the full merged graph (131 nodes; Lean planning fields removed). Header:
  conventions, roots, frozen anchors. Field meanings: DEPS = conjunctive direct prerequisites
  (NODE -> prerequisite); ROUTES = alternative derivations (one suffices), each a KIND: route node
  whose ROUTE_FOR names its owner; DEPS of an owner with ROUTES are needed by every route.
  EDGE = <dep-or-route> | <locator where the CONSUMER's proof uses it> | rationale. Locators are
  `source/arxiv_version.tex#<anchor>@Lx-Ly` (the anchor name is a label; only the line range is
  checked against the text) or `external:<source>#<item>`.
  `external:HRTLean-DEVIATIONS#PR-n` means the author-approved Lean proof-route row PR-n in
  DEVIATIONS.md: such route nodes are Lean routes, not source routes; check that their DEPS/EDGEs
  match what the PR-n row says the route uses and that they are alternatives (ROUTES) of the
  right owner. External nodes (KIND external) carry no DEPS or ROUTES by schema.
- DEPGRAPH_COVERAGE.md: the coverage manifest (every theorem-like unit, definition, reused display,
  citation, heading and substantive proof paragraph, mapped to nodes or EXCLUDED with a reason).
- DEVIATIONS.md: the author's rulings (R-numbers, D-rows), scope rows S-1..S-4 (why some source
  items are deliberately not nodes), and the approved Lean proof-route rows PR-1..PR-23.
- Optional: the frozen Lean declaration files named in FROZEN_FILE (under
  /home/user/HRTLean/HRTLean/Frozen/ and HRTLean/Frozen/Defs/), to confirm root identity and
  statement strength. Read only the declaration statements (docstring and signature, up to the
  proof marker). Do NOT read HRTLean/Provider, HRTLean/Infra, vendor/, proof bodies, README,
  docs/audits, docs/approvals, the manifest's state fields, project memory, or anything about Lean
  proof status. Topology status is not proof status.

## Root sets
- global-review-1 (Sections 1-4 roots): prop:indep, thm:count, cor:ae, cor:rank, prop:superadd,
  lem:kyfan, thm:gram-projections, prop:localization, prop:hrt-equiv, thm:hrt-volume,
  prop:counting-covering, cor:quant.dist-sum, cor:quant.in-particular, cor:measure,
  prop:gauss-eig.lower, prop:gauss-eig.order, cor:gauss-measure.bound, cor:gauss-measure.sharp,
  sec4.1#gauss-norm, sec4#Rf, sec1#tfshift, sec2.3#gram-eig-unique, and the non-root anchor
  sec2.3#gram-eig. Coverage items: every item whose SOURCE lies in L1-L1175, plus the citation and
  heading items for those lines.
- global-review-2 (Section 5 roots): prop:gauss-nondeg, thm:global, thm:global#loj,
  prop:gauss-hausdorff, prop:gauss-hausdorff#loj, prop:gauss-hausdorff#sharp, prop:ellipsoid,
  cor:total-volume, sec5.2#gauss-shift-order, sec5.2#hermite-M0, sec1#H1-weak, sec5.2#Vm-dim.
  Coverage items: every item whose SOURCE lies in L1176-L1521 (Sections 5 and 6), the Theorem D
  and H^1 items of the introduction, and the citation and heading items for those lines.
Both closures reach back into shared Sections 2-4 nodes: review every node in your closure, not
only those in your sections.

## Output
Write /tmp/graphrev/gout/<your tag>.md with:
1. Source spans you actually read.
2. Root-by-root verdict: root | PASS/FAIL | one line (identity, four statement fields, closure).
3. A table with one row for EVERY node in the union of your roots' closures (following DEPS and
   all ROUTES): node id | PASS/FAIL | one-line reason. The orchestrator uses this table to record
   you as the reviewer of each node, so do not omit nodes.
4. A table for your coverage items: item | PASS/FAIL | one-line reason.
5. For each FAIL: a concrete correction fragment (corrected field lines, added/removed DEPS with
   EDGE lines, or a new node block in the same schema with TOPOLOGY_STATUS: PROPOSED,
   EXTRACTOR: <your tag>, REVIEWER: -, LEAN_STATUS: NOT_STARTED, LEAN_REF: -, LEAN_NOTE: -).
   Write locators in full. EDGE rationales must not contain the character `|` (write abs(x),
   norm(x)).
6. Unreachable or out-of-closure nodes, and the final unresolved-question list.
Mark severity on each FAIL: major (wrong topology, wrong statement fields, missing obligation),
minor (locator, wording, missing gap marker), or nit. Keep lines at most 100 characters.
Your final message: root verdict counts, node and item PASS/FAIL counts, the FAILs with one line
each (severity first), and the report path. Confirm you read no implementation Lean or
proof-status material and changed no file besides your report.

## Constraints
No network. Do not spawn agents. Do not modify anything under /home/user/HRTLean or the packet.
