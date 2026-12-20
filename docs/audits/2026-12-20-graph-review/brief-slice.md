# Slice topology review brief (Armstrong build-proof-dependency-graph, "Slice topology review")

You are a fresh, independent reviewer. You did not extract these records. Adversarially review
the proposed proof-topology slice against the raw source. Try to refute completeness and edge
correctness. Do not edit any file except your own report.

## Inputs (all under /tmp/graphrev/packet/)
- arxiv_version.tex: the pinned source (the paper). Read your slice's line range in full, plus
  any other lines you need for cross-references.
- slice-<X>-nodes.md: the graph header (conventions, roots, frozen anchors) and the node blocks
  you own. Field meanings: DEPS = conjunctive direct prerequisites (NODE -> prerequisite);
  ROUTES = alternative derivations (one suffices), each a KIND: route node whose ROUTE_FOR names
  its owner; EDGE = <dep-or-route> | <locator where the TARGET's proof uses it> | rationale.
  SOURCE_HYPOTHESES / SOURCE_QUANTIFIERS / SOURCE_CONCLUSION / CONSTANT_SCOPE must be read from
  the source statement, not its proof.
- all-nodes.md: every node of the graph (read-only context for cross-slice references).
- slice-<X>-coverage.md: the coverage items assigned to your slice (inventory of the source:
  theorem-like units, labeled displays, citations, headings; each mapped to nodes or EXCLUDED
  with a reason). DEPGRAPH_COVERAGE.md is the full manifest.
- DEVIATIONS.md: the author's rulings (R-numbers, D-rows, S-rows = scope) and the
  author-approved Lean proof-route rows PR-1..PR-23. Nodes whose PROOF_SOURCE is
  external:HRTLean-DEVIATIONS#PR-n are Lean proof routes, not source routes: check that their
  DEPS/EDGEs match what the PR-n row says the route uses, and that they are modeled as
  alternatives (ROUTES) of the right owner. Scope rows S-1..S-4 explain why some source items
  are deliberately not nodes.
- Optional: the frozen Lean declaration files named in FROZEN_FILE (under
  /home/user/HRTLean/HRTLean/Frozen/ and HRTLean/Frozen/Defs/) to identify anchors. Read only
  those declaration statements. Do NOT read HRTLean/Provider, HRTLean/Infra, proof bodies,
  README, docs/audits, the manifest's state fields, or anything about Lean proof status; topology
  status is not proof status.

## What to check
Check every node you own and every coverage item in your slice file:
- node boundaries and source locators (STATEMENT_SOURCE / PROOF_SOURCE line ranges match text);
- source-statement fields reconstructed independently from the raw statement: fail any record
  that adds a proof ingredient as a hypothesis, drops a source premise, changes quantifier order,
  weakens the conclusion, or lets a constant depend on data outside its source scope;
- substantive proof steps that are missing (a step whose omission would hide a plausible Lean
  lemma or an independently failing obligation), and bridges the source asserts without proof
  (these must be step nodes with "SOURCE_GAP:" in NOTE; do not fill gaps from your own knowledge);
- each direct edge: missing, reversed, merely transitive, or unnecessary dependencies; EDGE
  locators must cite where the target's proof uses the prerequisite, not where the prerequisite is
  proved;
- hidden assumptions or external inputs (citations used in proofs must be explicit external
  nodes);
- alternatives wrongly modeled as conjunctions (AND vs OR), and route ownership;
- cycles between definitions and consequences; cross-slice references;
- every coverage disposition: is the mapping right, and is every EXCLUDED reason true (check the
  cited lines; an excluded item must really be unused by in-scope proofs or ruled out of scope).

## Output
Write /tmp/graphrev/out/slice-<X>.md with:
1. Source spans you actually read.
2. A table: node id | PASS/FAIL | one-line reason. Every owned node appears once.
3. A table: coverage item | PASS/FAIL | one-line reason. Every item in your slice file appears.
4. For each FAIL: a concrete replacement fragment (corrected field lines, added/removed DEPS
   with EDGE lines, or a new node block in the same schema with TOPOLOGY_STATUS: PROPOSED,
   EXTRACTOR: <your reviewer tag>, LEAN_STATUS: NOT_STARTED, LEAN_REF: -, LEAN_NOTE: -).
5. Cross-slice observations and open questions.
Keep lines at most 100 characters. Your final message: counts of PASS/FAIL for nodes and items,
the list of FAILs with one line each, and the report path. Confirm you read no implementation
Lean or proof-status material and changed no file besides your report.

## Constraints
No network. Do not spawn agents. Do not modify anything under /home/user/HRTLean.
