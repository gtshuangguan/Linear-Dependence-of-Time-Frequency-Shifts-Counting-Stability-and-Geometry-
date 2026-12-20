# Confirmation review brief (after the global root-closure reviews)

You are a fresh, independent reviewer, tag `confirm-review-3`. You did not extract, merge or
review this graph before. Two global reviewers (reports global-review-1.md and global-review-2.md
here) proposed corrections; the graph writer adjudicated them and applied the accepted ones. Your
job: adversarially check those changes against the raw source, and check the adjudication.
Edit no file except your own report.

## Inputs (all under /tmp/graphrev/cpacket/)
- arxiv_version.tex: the pinned source.
- DEPGRAPH-stripped.md: the current graph (132 nodes; Lean planning fields removed). Schema:
  DEPS conjunctive; ROUTES alternatives, each a KIND: route node with ROUTE_FOR = owner;
  EDGE = <dep-or-route> | <locator where the CONSUMER's proof uses it> | rationale.
  `external:HRTLean-DEVIATIONS#PR-n` = an author-approved Lean proof-route row in DEVIATIONS.md.
  External nodes carry no DEPS/ROUTES.
- DEPGRAPH_COVERAGE.md: the current coverage manifest.
- global-fixes.diff: the exact changes made after the global reviews (zero-context diff).
- global-review-1.md, global-review-2.md: the global reports (their sections 5 and 6 hold the
  proposals and open questions).
- DEVIATIONS.md: author rulings, scope rows S-1..S-4, Lean route rows PR-1..PR-23.
- Optional: declaration statements only (docstring and signature, up to the first `:=`) of files
  under /home/user/HRTLean/HRTLean/Frozen/. Do NOT read HRTLean/Provider, HRTLean/Infra, vendor/,
  proof bodies, README, docs/audits, docs/approvals, project memory, or Lean proof status.

## The writer's adjudication (check it)
Accepted and applied: global-review-1 N1-N6, C1-C4, M1-M6, M8 and the cosmetic EDGE fixes;
global-review-2 F1-F12 and its open question 6 (the L1198 identity added to sec5#Eeps-limit).
Also from global-review-1 Q3: lem:chi.1 and lem:chi.3 (cited, no printed proof) became KIND
external, like eq:hermite-coef and eq:fock-orth (F9). From global-review-1 Q2: the header
EXTERNAL_POLICY now states one policy for uncited standard facts.
Merged: global-review-1 M7 (L234) is replaced by global-review-2's split of L232-L238 into
sec1#thmD-gauss-order (NODE) and sec1#thmD-sketch (EXCLUDED).
Not changed, recorded as open or intended: global-review-1 Q1 (definition anchors sec4#Rf and
sec2.3#gram-eig-unique stay unconsumed roots), Q4 (R_f presuppositions made unnecessary by the
extended-real reading D-8), Q5 (sec5.2#Vm-dim stays an owner-level dependency of
cor:gauss-measure.sharp because both routes need dim V = m of the frozen witness), Q7 and C2
(no scope row for sec3#growth and Remark 3.10: an author question), and the harmless
over-approximation of sec3#N1 under prop:counting-covering; global-review-2 questions 4 and 7
(D-25 reading of V_m; closed versus open ball in prop:ellipsoid, harmless because rho is
existential).

## What to check
1. Every node changed or added in global-fixes.diff (32 nodes, including the new ext:stft-c0):
   reconstruct the changed fields from the source; check every added or changed EDGE (use site,
   direction, necessity); check that no source premise or quantifier was dropped. Mark each node
   PASS or FAIL.
2. Every coverage item added or changed in the diff, plus item eq:cAc (no global reviewer gave
   it a verdict): is the mapping right, and is every EXCLUDED reason true?
3. Whether each accepted proposal was applied faithfully, and whether any rejected or deferred
   item should block publication (a source-topology failure).
4. Anything the changes broke elsewhere (a consumer whose premise is no longer supplied, a
   route whose owner changed, a node that became unreachable).

## Output
Write /tmp/graphrev/cout/confirm-review-3.md with: source spans read; a node table
(node | PASS/FAIL | reason) covering every node changed or added in the diff; an item table for
the items in point 2; adjudication verdicts; corrections for each FAIL (concrete field lines or
EDGE lines; rationales must not contain `|`); blocking issues, if any. Severity on each FAIL:
major, minor or nit. Keep lines at most 100 characters. Final message: counts, each FAIL in one
line with severity first, whether anything blocks publication, the report path, and confirmation
that you read no implementation Lean or proof-status material and changed nothing else.
No network. Do not spawn agents.
