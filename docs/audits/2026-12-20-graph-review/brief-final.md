# Final check brief (after the confirmation review)

You are a fresh, independent reviewer, tag `final-check-4`. You have not seen this graph before.
A confirmation reviewer (report confirm-review-3.md here, section 7 = corrections K1-K17) proposed
corrections; the graph writer accepted all of them and applied them. Check, adversarially and
against the raw source, that:

1. every change in final-fixes.diff (a zero-context diff) is a faithful and correct application of
   K1-K17, and that each changed field or EDGE is right by the source (check locators: an EDGE
   locator must point where the CONSUMER's proof uses the prerequisite);
2. the three coverage items that confirm-review-3 itself proposed are right: sec5#standing,
   sec2.1#stft, sec2.4#fw-def (mapping, source range, reason); and the changed items
   sec1.3#notation, eq:modulus, lem:chi, sec1#hausdorff-dist, sec1#thmD-gauss-order, sec3#hs-gram,
   cite:HRT96, heading#local-geometry-of-effective-exceptional-sets;
3. nothing in the diff breaks a consumer elsewhere (premise no longer supplied, wrong route owner).

## Inputs (all under /tmp/graphrev/fpacket/)
arxiv_version.tex (source), DEPGRAPH-stripped.md (current graph, Lean planning fields removed;
DEPS conjunctive, ROUTES alternatives, EDGE = target | consumer use-site locator | rationale),
DEPGRAPH_COVERAGE.md, DEVIATIONS.md (rulings, scope rows, Lean route rows PR-n),
confirm-review-3.md, final-fixes.diff. Optional: declaration statements only (up to the first
`:=`) under /home/user/HRTLean/HRTLean/Frozen/. Do NOT read HRTLean/Provider, HRTLean/Infra,
vendor/, proof bodies, README, docs/audits, docs/approvals, project memory or Lean proof status.

## Output
Write /tmp/graphrev/fout/final-check-4.md: spans read; a table of every node changed in the diff
(node | PASS/FAIL | reason); a table of the eleven items in point 2; corrections for each FAIL
(severity major/minor/nit; concrete field or EDGE lines; rationales without `|`); blocking issues.
Lines at most 100 characters. Final message: counts, each FAIL in one line with severity first,
whether anything blocks publication, the report path, and confirmation that you read no
implementation Lean or proof-status material and changed nothing else. No network. No agents.
